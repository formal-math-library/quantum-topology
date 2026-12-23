import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Canon.Lemmas.SSet.CircleSmash
import Canon.Lemmas.SSet.CocycleLoop
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Lemmas.SSet.ConstantMaps
import Canon.Lemmas.SSet.EdgeTime
import Canon.Lemmas.SSet.SmashCubeSphere
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-! # Tests for spectra of simplicial sets and the homotopy category of Ω-spectra

* What the two laws of `SSet.Spectrum` force: both ends of a cylinder go to the basepoint, no
  structure map is a monomorphism, and the adjoint structure map is pointed.
* The printed form: a structure map is the same as a pointed map out of the smash product
  `S¹ ∧ Xₙ`, every sequence of such maps is a spectrum, and the maps of spectra are the levelwise
  pointed maps commuting with them.
* Examples: the suspension spectrum of a pointed simplicial set, the sphere spectrum with a
  structure map that is not constant, and a codiscrete Ω-spectrum with a level equivalence that
  is no isomorphism.
* Near misses: a discrete spectrum that is levelwise Kan but no Ω-spectrum, a spectrum whose adjoint
  structure maps are weak equivalences but whose levels are not Kan, a map of spectra that is no
  level equivalence, and one that fails to be one at level 0 only.
* `Ho(ΩSp^N)`: its objects, the maps that become invertible, and its universal property.
* The Eilenberg–MacLane spectrum of an abelian group `A` in the cocycle model: an Ω-spectrum whose
  zeroth level is the discrete simplicial set on `A`, so not contractible for `A ≠ 0`; it is not
  isomorphic in `Ho(ΩSp^N)` to the codiscrete Ω-spectrum.
* Spectra of topological spaces: the singular spectrum of a sequential spectrum of spaces, and the
  maps of spectra of spaces as the levelwise continuous maps whose singular maps are a map of the
  singular spectra. -/

namespace SSet.Spectrum.Tests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial TypeCat Opposite Limits

/-- Both ends of the cylinder go to the basepoint: for a vertex `x` of `Xₙ`, the structure map
sends `(x, 0)` and `(x, 1)` to the basepoint of `Xₙ₊₁`. -/
theorem σ_app_vertex (E : Spectrum.{u}) (n : ℕ) (x : E.X n _⦋0⦌) (i : Fin 2) :
    (E.σ n).app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm i) =
      (E.base (n + 1)).app (op ⦋0⦌) PUnit.unit := by
  have hp : stdSimplex.obj₀Equiv.symm i ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [boundary_obj_eq_univ 0 1]
    trivial
  exact congrArg (fun F => F.app (op ⦋0⦌) (x, ⟨_, hp⟩)) (E.σ_boundary n)

/-- A structure map is never a monomorphism: it identifies the two ends of the cylinder over the
basepoint. So the identity of a cylinder, or the inclusion of one, is not the structure map of a
spectrum. -/
theorem not_mono_σ (E : Spectrum.{u}) (n : ℕ) : ¬ Mono (E.σ n) := fun h => by
  have e := (σ_app_vertex E n ((E.base n).app (op ⦋0⦌) PUnit.unit) 0).trans
    (σ_app_vertex E n ((E.base n).app (op ⦋0⦌) PUnit.unit) 1).symm
  have hm : Mono ((E.σ n).app (op ⦋0⦌)) := (NatTrans.mono_iff_mono_app _).1 h _
  have := congrArg Prod.snd ((mono_iff_injective _).1 hm e)
  exact absurd (stdSimplex.obj₀Equiv.symm.injective this) (by decide)

/-- The adjoint structure map `σ̃ₙ : Xₙ → ΩXₙ₊₁` is pointed: it sends the basepoint of `Xₙ`, in
every degree, to the constant loop at the basepoint of `Xₙ₊₁`. -/
theorem adjointStructureMap_base (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ((adjointStructureMap E n).app k ((E.base n).app k PUnit.unit)).1 =
      toUnit _ ≫ E.base (n + 1) := by
  change ((SSet.yonedaEquiv (n := k.unop)).symm ((E.base n).app k PUnit.unit) ▷ Δ[1]) ≫ E.σ n = _
  have h : (SSet.yonedaEquiv (n := k.unop)).symm ((E.base n).app k PUnit.unit) =
      toUnit _ ≫ E.base n := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [h, comp_whiskerRight, Category.assoc, E.σ_base, comp_toUnit_assoc]

/-- The adjoint structure map read with the circle on the left, as printed: the loop `σ̃ₙ(x)`
precomposed with the symmetry `Δ[1] ⊗ Δ[k] ≅ Δ[k] ⊗ Δ[1]` is `Δ[1] ⊗ x` followed by the symmetry
and `σₙ`. -/
theorem braiding_adjointStructureMap (E : Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (E.X n).obj k) :
    (β_ Δ[1] (SSet.stdSimplex.obj k.unop)).hom ≫ ((adjointStructureMap E n).app k x).1 =
      (Δ[1] ◁ (SSet.yonedaEquiv (n := k.unop)).symm x) ≫ (β_ Δ[1] (E.X n)).hom ≫ E.σ n := by
  change (β_ Δ[1] (SSet.stdSimplex.obj k.unop)).hom ≫
    ((SSet.yonedaEquiv (n := k.unop)).symm x ▷ Δ[1]) ≫ E.σ n = _
  rw [BraidedCategory.braiding_naturality_right_assoc]

/-- The print suspends on the left: the printed map `Δ[1] ⊗ Xₙ ⟶ Xₙ₊₁`, the symmetry followed by
`σₙ`, kills `Δ[1] ⊗ ∗` and `∂Δ[1] ⊗ Xₙ`. -/
theorem _root_.SSet.Spectrum.braiding_σ_kills (E : Spectrum.{u}) (n : ℕ) :
    (Δ[1] ◁ E.base n) ≫ (β_ Δ[1] (E.X n)).hom ≫ E.σ n = toUnit _ ≫ E.base (n + 1) ∧
      ((∂Δ[1]).ι ▷ E.X n) ≫ (β_ Δ[1] (E.X n)).hom ≫ E.σ n = toUnit _ ≫ E.base (n + 1) := by
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, E.σ_base, E.σ_boundary, comp_toUnit_assoc,
    comp_toUnit_assoc]
  exact ⟨rfl, rfl⟩

/-- The two handednesses carry the same conditions: a map `s : A ⊗ Δ[1] ⟶ B` kills `∗ ⊗ Δ[1]` and
`A ⊗ ∂Δ[1]` exactly when the symmetry `Δ[1] ⊗ A ≅ A ⊗ Δ[1]` followed by `s` kills `Δ[1] ⊗ ∗` and
`∂Δ[1] ⊗ A`. -/
theorem _root_.SSet.Spectrum.swap_kills_iff {A B : SSet.{u}} (a : 𝟙_ SSet.{u} ⟶ A)
    (b : 𝟙_ SSet.{u} ⟶ B) (s : A ⊗ Δ[1] ⟶ B) :
    ((a ▷ Δ[1]) ≫ s = toUnit _ ≫ b ∧ (A ◁ (∂Δ[1]).ι) ≫ s = toUnit _ ≫ b) ↔
      ((Δ[1] ◁ a) ≫ (β_ Δ[1] A).hom ≫ s = toUnit _ ≫ b ∧
        ((∂Δ[1]).ι ▷ A) ≫ (β_ Δ[1] A).hom ≫ s = toUnit _ ≫ b) := by
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc,
    ← comp_toUnit_assoc (β_ Δ[1] (𝟙_ SSet.{u})).hom,
    ← comp_toUnit_assoc (β_ (∂Δ[1] : SSet.{u}) A).hom, cancel_epi, cancel_epi]

/-- The printed structure map of a spectrum: the map `S¹ ∧ Xₙ → Xₙ₊₁` induced on the smash
product, the quotient of `Δ[1] ⊗ Xₙ` by `∂Δ[1] ⊗ Xₙ ∪ Δ[1] ⊗ ∗`, by the symmetry followed by
`σₙ`. -/
noncomputable def pointedStructureMap (E : Spectrum.{u}) (n : ℕ) :
    circleSmash (E.X n) (E.base n) ⟶ E.X (n + 1) :=
  pushout.desc ((β_ Δ[1] (E.X n)).hom ≫ E.σ n) (E.base (n + 1))
    ((smashCollapse_kill_iff _ _ _ _ _).2 (braiding_σ_kills E n))

/-- On the quotient map `Δ[1] ⊗ Xₙ → S¹ ∧ Xₙ`, the printed structure map is the symmetry followed
by `σₙ`, and it is pointed. -/
theorem pointedStructureMap_fac (E : Spectrum.{u}) (n : ℕ) :
    pushout.inl _ _ ≫ pointedStructureMap E n = (β_ Δ[1] (E.X n)).hom ≫ E.σ n ∧
      pushout.inr _ _ ≫ pointedStructureMap E n = E.base (n + 1) :=
  ⟨pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩

/-- The printed structure map is the only map out of the smash product that restricts to the
symmetry followed by `σₙ` and is pointed: `σₙ` and the pointed map `S¹ ∧ Xₙ → Xₙ₊₁` determine
each other. -/
theorem pointedStructureMap_unique (E : Spectrum.{u}) (n : ℕ)
    (g : circleSmash (E.X n) (E.base n) ⟶ E.X (n + 1))
    (h₁ : pushout.inl _ _ ≫ g = (β_ Δ[1] (E.X n)).hom ≫ E.σ n)
    (h₂ : pushout.inr _ _ ≫ g = E.base (n + 1)) : g = pointedStructureMap E n :=
  pushout.hom_ext (h₁.trans (pointedStructureMap_fac E n).1.symm)
    (h₂.trans (pointedStructureMap_fac E n).2.symm)

/-- The spectrum with given pointed levels and given pointed maps `gₙ : S¹ ∧ Xₙ → Xₙ₊₁` out of the
smash products. -/
noncomputable def ofPointedMaps (X : ℕ → SSet.{u}) (b : ∀ n, 𝟙_ SSet.{u} ⟶ X n)
    (g : ∀ n, circleSmash (X n) (b n) ⟶ X (n + 1))
    (hg : ∀ n, pushout.inr _ _ ≫ g n = b (n + 1)) : Spectrum.{u} where
  X := X
  base := b
  σ n := (β_ (X n) Δ[1]).hom ≫ pushout.inl _ _ ≫ g n
  σ_base n := by
    have h := ((smashCollapse_kill_iff (X n) (X (n + 1)) (b n) (b (n + 1))
      (pushout.inl _ _ ≫ g n)).1 (by rw [pushout.condition_assoc, hg])).1
    rw [BraidedCategory.braiding_naturality_left_assoc, h, comp_toUnit_assoc]
  σ_boundary n := by
    have h := ((smashCollapse_kill_iff (X n) (X (n + 1)) (b n) (b (n + 1))
      (pushout.inl _ _ ≫ g n)).1 (by rw [pushout.condition_assoc, hg])).2
    rw [BraidedCategory.braiding_naturality_right_assoc, h, comp_toUnit_assoc]

/-- Every sequence of pointed simplicial sets with pointed maps `gₙ : S¹ ∧ Xₙ → Xₙ₊₁` is a
spectrum whose printed structure maps are the `gₙ`: the source's data are given back. -/
theorem pointedStructureMap_ofPointedMaps (X : ℕ → SSet.{u}) (b : ∀ n, 𝟙_ SSet.{u} ⟶ X n)
    (g : ∀ n, circleSmash (X n) (b n) ⟶ X (n + 1))
    (hg : ∀ n, pushout.inr _ _ ≫ g n = b (n + 1)) (n : ℕ) :
    pointedStructureMap (ofPointedMaps X b g hg) n = g n := by
  refine (pointedStructureMap_unique (ofPointedMaps X b g hg) n (g n) ?_ (hg n)).symm
  change _ = (β_ Δ[1] (X n)).hom ≫ (β_ (X n) Δ[1]).hom ≫ pushout.inl _ _ ≫ g n
  rw [SymmetricCategory.symmetry_assoc]
  rfl

/-- The smash `S¹ ∧ f : S¹ ∧ X → S¹ ∧ X'` of a pointed map `f`, induced by `Δ[1] ◁ f`. -/
noncomputable def smashMap {X X' : SSet.{u}} {b : 𝟙_ SSet.{u} ⟶ X} {b' : 𝟙_ SSet.{u} ⟶ X'}
    (f : X ⟶ X') (hf : b ≫ f = b') : circleSmash X b ⟶ circleSmash X' b' :=
  have key := (smashCollapse_kill_iff X' _ b' (pushout.inr _ _) (pushout.inl _ _)).1
    pushout.condition
  pushout.desc ((Δ[1] ◁ f) ≫ pushout.inl _ _) (pushout.inr _ _)
    ((smashCollapse_kill_iff X _ b _ _).2 ⟨by rw [← whiskerLeft_comp_assoc, hf]; exact key.1,
      by rw [← whisker_exchange_assoc, key.2, comp_toUnit_assoc]⟩)

/-- A map of spectra gives the printed square: `σ ≫ fₙ₊₁ = (S¹ ∧ fₙ) ≫ σ` as maps
`S¹ ∧ Xₙ → Yₙ₊₁`. -/
theorem pointedStructureMap_comp {E F : Spectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    pointedStructureMap E n ≫ Hom.app f (n + 1) =
      smashMap (Hom.app f n) (Hom.base f n) ≫ pointedStructureMap F n := by
  apply pushout.hom_ext
  · rw [reassoc_of% (pointedStructureMap_fac E n).1, smashMap, pushout.inl_desc_assoc,
      Category.assoc, (pointedStructureMap_fac F n).1, Hom.σ f,
      BraidedCategory.braiding_naturality_right_assoc]
  · rw [reassoc_of% (pointedStructureMap_fac E n).2, smashMap, pushout.inr_desc_assoc,
      (pointedStructureMap_fac F n).2, Hom.base f]

/-- The converse: levelwise pointed maps that commute with the printed structure maps are a map
of spectra. -/
theorem exists_hom_of_pointedStructureMap_comp {E F : Spectrum.{u}} (app : ∀ n, E.X n ⟶ F.X n)
    (hb : ∀ n, E.base n ≫ app n = F.base n)
    (h : ∀ n, pointedStructureMap E n ≫ app (n + 1) =
      smashMap (app n) (hb n) ≫ pointedStructureMap F n) :
    ∃ f : E ⟶ F, ∀ n, Hom.app f n = app n := by
  refine ⟨⟨app, hb, fun n => ?_⟩, fun _ => rfl⟩
  have e := congrArg (fun g => pushout.inl _ _ ≫ g) (h n)
  simp only [reassoc_of% (pointedStructureMap_fac E n).1, smashMap, pushout.inl_desc_assoc,
    Category.assoc, (pointedStructureMap_fac F n).1] at e
  rw [BraidedCategory.braiding_naturality_right_assoc] at e
  exact (cancel_epi _).1 e

/-- The suspension spectrum `Σ^∞K` of a pointed simplicial set `(K, k₀)`: the underlying spectrum
of the symmetric suspension spectrum, with levels `K ∧ Sⁿ`. -/
noncomputable def suspension (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) : Spectrum.{u} :=
  SymmetricSpectrum.underlying.obj (SymmetricSpectrum.suspensionSpectrum K k₀)

/-- The levels of the suspension spectrum are the smash products `K ∧ Sⁿ`, based at the collapsed
class, and its structure maps append a circle coordinate. -/
theorem suspension_levels (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) (n : ℕ) :
    (suspension K k₀).X n = smashCube K k₀ n ∧ (suspension K k₀).base n = smashCubeBase K k₀ n ∧
      (suspension K k₀).σ n = smashCubeSnoc K k₀ n :=
  ⟨rfl, rfl, rfl⟩

/-- The sphere spectrum, the suspension spectrum of the 0-sphere (two points, based at
`false`). -/
noncomputable def sphere : Spectrum.{u} := suspension twoPoints twoPointsBase

/-- Level 0 of the sphere spectrum is the 0-sphere: it has exactly two vertices. -/
theorem sphere_zero_vertices :
    ∃ x y : (sphere.{u}.X 0) _⦋0⦌, x ≠ y ∧ ∀ z, z = x ∨ z = y :=
  smashCube_twoPoints_zero_vertices

/-- Level 1 of the sphere spectrum is a circle: it has one vertex only (both ends of `Δ[1]` are
collapsed to the basepoint), while by `sphere_σ_zero_ne` it has a 1-simplex off the basepoint. -/
theorem sphere_one_vertices (x y : (sphere.{u}.X 1) _⦋0⦌) : x = y :=
  smashCube_twoPoints_one_vertices x y

/-- The structure map `S⁰ ∧ S¹ → S¹` of the sphere spectrum is not constant: the cylinder over
the point `true` of `S⁰` goes to the 1-simplex `(true, id)` of `S¹ = S⁰ ∧ S¹`, which is not the
basepoint. -/
theorem sphere_σ_zero_ne : sphere.{u}.σ 0 ≠ toUnit _ ≫ sphere.{u}.base 1 := fun h =>
  smashCubeSnoc_twoPoints_ne (congrArg (fun F => F.app (op ⦋1⦌)
    (Quotient.mk _ ((⟨true⟩ : ULift.{u} Bool), Fin.elim0), stdSimplex.objMk (m := op ⦋1⦌) .id)) h)

/-- The law is about the chosen basepoint: the structure map of the sphere spectrum kills the
cylinder over the basepoint `false` of `S⁰`, but not the cylinder over the other point `true`. So
the same levels and maps, with level 0 based at `true`, are not a spectrum. -/
theorem sphere_σ_zero_other_ne :
    (twoPointsOther.{u} ▷ Δ[1]) ≫ sphere.{u}.σ 0 ≠ toUnit _ ≫ sphere.{u}.base 1 := fun h =>
  smashCubeSnoc_twoPoints_ne (congrArg (fun F => F.app (op ⦋1⦌)
    (PUnit.unit, stdSimplex.objMk (m := op ⦋1⦌) .id)) h)

/-- There is a spectrum with a structure map that is not constant at the basepoint. -/
theorem exists_σ_ne_const :
    ∃ (E : Spectrum.{u}) (n : ℕ), E.σ n ≠ toUnit _ ≫ E.base (n + 1) :=
  ⟨sphere, 0, sphere_σ_zero_ne⟩

/-- The square of a map of spectra in the printed form: for levelwise maps `fₙ`, the square
`σₙ ≫ fₙ₊₁ = (fₙ ▷ Δ[1]) ≫ σₙ` of `Hom` holds iff the printed square
`σ'ₙ ≫ fₙ₊₁ = (Δ[1] ◁ fₙ) ≫ σ'ₙ` holds, where `σ'` is the symmetry followed by `σ`. -/
theorem hom_σ_iff_left {E F : Spectrum.{u}} (app : ∀ n, E.X n ⟶ F.X n) (n : ℕ) :
    E.σ n ≫ app (n + 1) = (app n ▷ Δ[1]) ≫ F.σ n ↔
      ((β_ Δ[1] (E.X n)).hom ≫ E.σ n) ≫ app (n + 1) =
        (Δ[1] ◁ app n) ≫ (β_ Δ[1] (F.X n)).hom ≫ F.σ n := by
  rw [BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
  exact ⟨fun h => by rw [h], fun h => (cancel_epi _).1 h⟩

/-- The underlying spectrum of a symmetric spectrum keeps the levels, the basepoints and the
structure maps. -/
theorem underlying_levels (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) :
    (SymmetricSpectrum.underlying.obj X).X n = X.X n ∧
      (SymmetricSpectrum.underlying.obj X).base n = X.base n ∧
        (SymmetricSpectrum.underlying.obj X).σ n = X.σ n :=
  ⟨rfl, rfl, rfl⟩

/-- The codiscrete spectrum `E`: every level the codiscrete simplicial set on `{0, 1}` (two
vertices, contractible), based at the vertex `0`, with the structure maps constant at the
basepoint. -/
noncomputable def codiscrete : Spectrum.{u} where
  X _ := codisc (ULift.{u} Bool)
  base _ := codisc.pt ⟨false⟩
  σ _ := toUnit _ ≫ codisc.pt ⟨false⟩
  σ_base _ := codisc.hom_ext fun _ => rfl
  σ_boundary _ := codisc.hom_ext fun _ => rfl

/-- The levels of `E` are not points: each has the two distinct vertices `0` and `1`. -/
theorem codiscrete_vertices_ne (n : ℕ) : ∃ x y : (codiscrete.{u}.X n) _⦋0⦌, x ≠ y :=
  ⟨fun _ => ⟨false⟩, fun _ => ⟨true⟩, fun h => by simpa using congrFun h 0⟩

/-- `E` is an Ω-spectrum: each level is a Kan complex, and `σ̃ₙ : Eₙ → ΩEₙ₊₁` is a homotopy
equivalence, with homotopy inverse `ΩEₙ₊₁ ⟶ ∗ ⟶ Eₙ`. -/
theorem isOmegaSpectrum_codiscrete : IsOmegaSpectrum codiscrete.{u} := fun n => by
  refine ⟨codisc.kanComplex (ULift.{u} Bool),
    isWeakEquivalence_of_simplicialHomotopyEquiv _ (toUnit _ ≫ codisc.pt ⟨false⟩) (codisc.homotopy _ _) ?_⟩
  refine RelativeMorphism.Homotopy.ofEq ?_
  congr 1
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact @Subsingleton.elim _
    (codisc.loopLevel_subsingleton (ULift.{u} Bool) (codisc.pt ⟨false⟩) k) _ _

/-- `σ̃ₙ` of `E` is a weak equivalence but not an isomorphism: it identifies the two vertices of
`Eₙ`. So the Ω-spectrum condition asks for weak equivalences, not isomorphisms. -/
theorem adjointStructureMap_codiscrete_not_isIso (n : ℕ) :
    ¬ IsIso (adjointStructureMap codiscrete.{u} n) := by
  intro h
  obtain ⟨x, y, hxy⟩ := codiscrete_vertices_ne.{u} n
  have e : ∀ z, (inv (adjointStructureMap codiscrete.{u} n)).app _
      ((adjointStructureMap codiscrete.{u} n).app _ z) = z := fun z =>
    congrArg (fun F => F.app (op ⦋0⦌) z) (IsIso.hom_inv_id (adjointStructureMap codiscrete.{u} n))
  have hs := @Subsingleton.elim _
    (codisc.loopLevel_subsingleton (ULift.{u} Bool) (codisc.pt ⟨false⟩) (op ⦋0⦌))
    ((adjointStructureMap codiscrete.{u} n).app _ x)
    ((adjointStructureMap codiscrete.{u} n).app _ y)
  exact hxy ((e x).symm.trans ((congrArg _ hs).trans (e y)))

/-- The collapse `c : E ⟶ E`, every level the constant map at the basepoint. -/
noncomputable def collapse : codiscrete.{u} ⟶ codiscrete.{u} :=
  ⟨fun _ => toUnit _ ≫ codisc.pt ⟨false⟩, fun _ => codisc.hom_ext fun _ => rfl,
    fun _ => codisc.hom_ext fun _ => rfl⟩

/-- The collapse is a level equivalence: each level is homotopic to the identity. -/
theorem levelEquivalences_collapse : levelEquivalences collapse.{u} := fun _ =>
  isWeakEquivalence_of_simplicialHomotopyEquiv _ (𝟙 _) (codisc.homotopy _ _) (codisc.homotopy _ _)

/-- The collapse is not an isomorphism of spectra: it identifies the two vertices of `E₀`. -/
theorem collapse_not_isIso : ¬ IsIso collapse.{u} := by
  intro h
  obtain ⟨x, y, hxy⟩ := codiscrete_vertices_ne.{u} 0
  have e : ∀ z, (Hom.app (inv collapse.{u}) 0).app _ ((Hom.app collapse.{u} 0).app _ z) = z :=
    fun z => congrArg (fun F => (Hom.app F 0).app (op ⦋0⦌) z) (IsIso.hom_inv_id collapse.{u})
  exact hxy ((e x).symm.trans (e y))

/-- The discrete spectrum `D`: every level the constant simplicial set on `{0, 1}`, based at `0`,
with the structure maps constant at the basepoint. -/
noncomputable def discrete : Spectrum.{u} where
  X _ := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)
  base _ := { app := fun _ => ↾fun _ => ⟨false⟩, naturality := fun _ _ _ => rfl }
  σ _ := toUnit _ ≫ { app := fun _ => ↾fun _ => ⟨false⟩, naturality := fun _ _ _ => rfl }
  σ_base _ := by rw [← Category.assoc, comp_toUnit]
  σ_boundary _ := by rw [← Category.assoc, comp_toUnit]

/-- Where the structure map `σₙ` is constant at the basepoint, `σ̃ₙ` takes one value on vertices:
every vertex goes to the constant loop. -/
theorem adjointStructureMap_app_eq_of_const (E : Spectrum.{u}) (n : ℕ)
    (hσ : E.σ n = toUnit _ ≫ E.base (n + 1)) (x y : (E.X n) _⦋0⦌) :
    (adjointStructureMap E n).app _ x = (adjointStructureMap E n).app _ y := by
  apply Subtype.ext
  change ((SSet.yonedaEquiv (n := ⦋0⦌)).symm x ▷ Δ[1]) ≫ E.σ n =
    ((SSet.yonedaEquiv (n := ⦋0⦌)).symm y ▷ Δ[1]) ≫ E.σ n
  rw [hσ, comp_toUnit_assoc, comp_toUnit_assoc]

/-- An Ω-spectrum whose zeroth structure map is constant has a connected zeroth level: every map
from `X₀` to a discrete simplicial set takes one value on vertices, since `σ̃₀` is a weak
equivalence that takes one value. -/
theorem connected_zero_of_σ_const (X : OmegaSpectrum.{u})
    (hσ : X.obj.σ 0 = toUnit _ ≫ X.obj.base 1) (T : Type u)
    (h : X.obj.X 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) (x y : (X.obj.X 0) _⦋0⦌) :
    h.app _ x = h.app _ y := by
  have hK := kanComplex_const T
  obtain ⟨h', hh⟩ := ((X.property 0).2 _).1 h
  have key : ∀ z : (X.obj.X 0) _⦋0⦌,
      h'.app _ ((adjointStructureMap X.obj 0).app _ z) = h.app _ z := fun z => by
    have := congrArg SSet.yonedaEquiv
      (vertex_comp_eq_of_eqvGen_const ((SSet.yonedaEquiv (n := ⦋0⦌)).symm z) hh)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    exact this
  rw [← key x, ← key y, adjointStructureMap_app_eq_of_const X.obj 0 hσ x y]

/-- A near miss: the discrete spectrum `D` is levelwise Kan and its structure maps are constant,
but its zeroth level has two components, so `D` is not an Ω-spectrum. -/
theorem discrete_near_miss :
    (∀ n, KanComplex (discrete.{u}.X n)) ∧ ¬ IsOmegaSpectrum discrete.{u} := by
  refine ⟨fun _ => kanComplex_const _, fun hΩ => ?_⟩
  have e : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ :=
    connected_zero_of_σ_const ⟨discrete, hΩ⟩ rfl (ULift.{u} Bool) (𝟙 _) ⟨true⟩ ⟨false⟩
  exact absurd (congrArg ULift.down e) (by decide)

/-- Maps into `Δ[1]` agree if they agree on vertices. -/
theorem hom_edge_ext {X : SSet.{u}} {f g : X ⟶ Δ[1]}
    (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine stdSimplex.ext _ _ fun i => ?_
  have hf := fun f : X ⟶ Δ[1] => congrArg (fun F => F x)
    (f.naturality (SimplexCategory.const ⦋0⦌ k.unop i).op)
  have key := (hf f).symm.trans ((h _).trans (hf g))
  exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => z 0) key

/-- The interval spectrum `J`: every level the standard 1-simplex, based at the vertex `0`, with the
structure maps constant at the basepoint. -/
noncomputable def interval : Spectrum.{u} where
  X _ := Δ[1]
  base _ := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  σ _ := toUnit _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)
  σ_base _ := by rw [← Category.assoc, comp_toUnit]
  σ_boundary _ := by rw [← Category.assoc, comp_toUnit]

/-- The standard 1-simplex contracts to the vertex `0`. -/
noncomputable def edgeHomotopy : SSet.Homotopy
    (toUnit _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (𝟙 _) where
  h :=
    { app k := ↾fun p => stdSimplex.objMk (stdSimplex.asOrderHom p.1 ⊓ stdSimplex.asOrderHom p.2)
      naturality _ _ _ := rfl }
  h₀ := hom_edge_ext fun _ => stdSimplex.ext _ _ fun _ => min_eq_right (Fin.zero_le _)
  h₁ := hom_edge_ext fun _ => stdSimplex.ext _ _ fun _ => min_eq_left (Fin.le_last _)
  rel := by
    ext k p
    exact absurd p.1.2 (by simp)

/-- A near miss: every `σ̃ₙ` of the interval spectrum is a weak equivalence, but its levels are no
Kan complexes, so it is not an Ω-spectrum. -/
theorem exists_adjoint_not_isOmegaSpectrum : ∃ X : Spectrum.{u},
    (∀ n, IsWeakEquivalence (adjointStructureMap X n)) ∧ ¬ IsOmegaSpectrum X := by
  refine ⟨interval, fun n => isWeakEquivalence_of_simplicialHomotopyEquiv _
    (toUnit _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)) ?_ ?_, fun h => ?_⟩
  · exact edgeHomotopy
  · refine RelativeMorphism.Homotopy.ofEq ?_
    congr 1
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hs : Subsingleton ((SSet.SymmetricSpectrum.loopLevel (interval.{u}.X (n + 1))
        (interval.{u}.base (n + 1))).obj k) := by
      constructor
      rintro ⟨l, hl⟩ ⟨l', hl'⟩
      refine Subtype.ext (hom_edge_ext fun p => ?_)
      have hp : p.2 ∈ (∂Δ[1]).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 1]
        trivial
      exact congrArg (fun F => F.app (op ⦋0⦌) (p.1, ⟨p.2, hp⟩)) (hl.trans hl'.symm)
    exact Subsingleton.elim _ _
  · have : KanComplex (Δ[1] : SSet.{u}) := (h 0).1
    let v : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    have hc : horn.IsCompatible (n := 1) (i := 0) (X := (Δ[1] : SSet.{u}))
        fun j _ => if j = 1 then v else 𝟙 _ := by
      intro j k hj hk hjk
      obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by
        revert j k
        decide
      refine hom_edge_ext fun x => stdSimplex.ext _ _ fun i => ?_
      obtain ⟨y, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases y
      fin_cases i
      rfl
    obtain ⟨φ, hφ⟩ := hc.exists_desc
    obtain ⟨s, hs⟩ := KanComplex.hornFilling φ
    have key (j : Fin 3) (hj : j ≠ 0) : stdSimplex.δ j ≫ s = if j = 1 then v else 𝟙 _ := by
      rw [← hφ j hj, hs, horn.ι_ι_assoc]
    let t := stdSimplex.asOrderHom (s.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 _)))
    have ht (i : Fin 3) : t i = s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) 0 :=
      (congrArg (fun F => F (stdSimplex.objEquiv.symm (𝟙 _)) 0)
        (s.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op)).symm
    have h1 : t 1 = 1 := (ht 1).trans
      (congrArg (fun F => F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) 0) (key 2 (by decide)))
    have h2 : t 2 = 0 := (ht 2).trans
      (congrArg (fun F => F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) 0) (key 1 (by decide)))
    have := t.monotone (show (1 : Fin 3) ≤ 2 by decide)
    rw [h1, h2] at this
    exact absurd this (by decide)

/-- The map `D ⟶ E` that is the identity on vertices at every level. -/
noncomputable def incl : discrete.{u} ⟶ codiscrete.{u} :=
  ⟨fun _ => codisc.ofVertices _ fun b => b, fun _ => codisc.hom_ext fun _ => rfl,
    fun _ => codisc.hom_ext fun _ => rfl⟩

/-- A near miss for level equivalences: `D ⟶ E` is no level equivalence (`D₀` has two
components, `E₀` is contractible). -/
theorem incl_not_levelEquivalences : ¬ levelEquivalences incl.{u} := fun hw => by
  have hK := kanComplex_const (ULift.{u} Bool)
  obtain ⟨h, hh⟩ := ((hw 0) _).1 (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)))
  have key : ∀ b : ULift.{u} Bool,
      h.app _ ((Hom.app incl.{u} 0).app _
        (SSet.yonedaEquiv ((SSet.yonedaEquiv (n := ⦋0⦌)).symm b))) =
        SSet.yonedaEquiv ((SSet.yonedaEquiv (n := ⦋0⦌)).symm b) := fun b => by
    have := congrArg SSet.yonedaEquiv
      (vertex_comp_eq_of_eqvGen_const ((SSet.yonedaEquiv (n := ⦋0⦌)).symm b) hh)
    exact this
  have e := (key ⟨true⟩).symm.trans
    ((codisc.to_const_app_eq h (⟨true⟩ : ULift.{u} Bool) ⟨false⟩).trans (key ⟨false⟩))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  exact absurd e (by simp)

/-- The spectrum `M` that is the discrete spectrum at level 0 and the codiscrete one above. -/
noncomputable def mixed : Spectrum.{u} where
  X n := n.casesOn (discrete.X 0) fun _ => codisc (ULift.{u} Bool)
  base n := n.casesOn (discrete.base 0) fun _ => codisc.pt ⟨false⟩
  σ _ := toUnit _ ≫ codisc.pt ⟨false⟩
  σ_base _ := codisc.hom_ext fun _ => rfl
  σ_boundary _ := codisc.hom_ext fun _ => rfl

/-- The map `M ⟶ E` that is the identity on vertices at level 0 and the identity above. -/
noncomputable def mixedIncl : mixed.{u} ⟶ codiscrete.{u} where
  app n := n.casesOn (Hom.app incl.{u} 0) fun _ => 𝟙 (codisc (ULift.{u} Bool))
  base n := n.casesOn (codisc.hom_ext fun _ => rfl) fun _ => codisc.hom_ext fun _ => rfl
  σ _ := codisc.hom_ext fun _ => rfl

/-- A near miss for level equivalences: `M ⟶ E` is a weak equivalence at every level but the zeroth,
so it is no level equivalence. -/
theorem exists_succ_not_levelEquivalences : ∃ (E F : Spectrum.{u}) (f : E ⟶ F),
    (∀ n, IsWeakEquivalence (Hom.app f (n + 1))) ∧ ¬ levelEquivalences f :=
  ⟨_, _, mixedIncl, fun _ => isWeakEquivalence_of_simplicialHomotopyEquiv _ (𝟙 _)
    (codisc.homotopy _ _) (codisc.homotopy _ _), fun h => incl_not_levelEquivalences fun _ => h 0⟩

/-- `E` as an object of `ΩSp^N`. -/
noncomputable def omega : OmegaSpectrum.{u} := ⟨codiscrete, isOmegaSpectrum_codiscrete⟩

/-- The objects of `Ho(ΩSp^N)` are the Ω-spectra: every object is the image of exactly one
Ω-spectrum under the localization functor. -/
theorem existsUnique_Q_obj (Y : OmegaHomotopyCategory.{u}) :
    ∃! X : OmegaSpectrum.{u}, omegaLevelEquivalences.Q.obj X = Y :=
  (Localization.Construction.objEquiv omegaLevelEquivalences).bijective.existsUnique Y

/-- The localization functor `ΩSp^N ⥤ Ho(ΩSp^N)` inverts the level equivalences between
Ω-spectra, the maps with every level a weak equivalence. -/
theorem isIso_Q_map {X Y : OmegaSpectrum.{u}} (f : X ⟶ Y)
    (hf : ∀ n, IsWeakEquivalence (Hom.app f.hom n)) :
    @IsIso OmegaHomotopyCategory.{u} _ _ _ (omegaLevelEquivalences.Q.map f) :=
  omegaLevelEquivalences.Q_inverts _ hf

/-- Ω-spectra joined by a level equivalence are isomorphic in `Ho(ΩSp^N)`. -/
theorem nonempty_iso_of_levelEquivalence {X Y : OmegaSpectrum.{u}} (f : X ⟶ Y)
    (hf : ∀ n, IsWeakEquivalence (Hom.app f.hom n)) :
    Nonempty (@Iso OmegaHomotopyCategory.{u} _ (omegaLevelEquivalences.Q.obj X)
      (omegaLevelEquivalences.Q.obj Y)) :=
  have := isIso_Q_map f hf
  ⟨asIso (omegaLevelEquivalences.Q.map f)⟩

/-- The localization functor inverts maps that are not isomorphisms of spectra: the collapse of
the codiscrete Ω-spectrum is one. So `Ho(ΩSp^N)` is not `ΩSp^N`, and inverting the levelwise
isomorphisms in place of the level equivalences gives another category. -/
theorem exists_not_isIso_isIso_Q_map :
    ∃ (X : OmegaSpectrum.{u}) (f : X ⟶ X), ¬ IsIso f ∧
      @IsIso OmegaHomotopyCategory.{u} _ _ _ (omegaLevelEquivalences.Q.map f) :=
  ⟨omega, ObjectProperty.homMk collapse.{u},
    fun _ => collapse_not_isIso (Functor.map_isIso IsOmegaSpectrum.ι
      (ObjectProperty.homMk collapse.{u} : omega.{u} ⟶ omega)),
    omegaLevelEquivalences.Q_inverts _ levelEquivalences_collapse⟩

/-- The universal property of `Ho(ΩSp^N)`: a functor on `ΩSp^N` that inverts the level
equivalences factors through the localization functor. -/
theorem exists_lift {D : Type*} [Category D] (G : OmegaSpectrum.{u} ⥤ D)
    (hG : omegaLevelEquivalences.IsInvertedBy G) :
    ∃ G' : OmegaHomotopyCategory.{u} ⥤ D, omegaLevelEquivalences.Q ⋙ G' = G :=
  ⟨Localization.Construction.lift G hG, Localization.Construction.fac G hG⟩

/-- The factorization through `Ho(ΩSp^N)` is unique: inverses are adjoined formally, and nothing
else. -/
theorem lift_unique {D : Type*} [Category D] (G₁ G₂ : OmegaHomotopyCategory.{u} ⥤ D)
    (h : omegaLevelEquivalences.Q ⋙ G₁ = omegaLevelEquivalences.Q ⋙ G₂) : G₁ = G₂ :=
  Localization.Construction.uniq G₁ G₂ h

section MapsOfSpectra

/-- The identity of a spectrum is the identity at every level, and the composite of two maps of
spectra is the composite at every level. -/
theorem hom_id_comp_app {E F G : Spectrum.{u}} (f : Spectrum.Hom E F) (g : Spectrum.Hom F G)
    (n : ℕ) :
    Hom.app (𝟙 E) n = 𝟙 (E.X n) ∧
      Hom.app (CategoryStruct.comp (obj := Spectrum.{u}) f g) n = Hom.app f n ≫ Hom.app g n :=
  ⟨rfl, rfl⟩

/-- A map of spectra is determined by its levels. -/
theorem hom_eq_of_app {E F : Spectrum.{u}} (f g : Spectrum.Hom E F)
    (h : ∀ n, Hom.app f n = Hom.app g n) : f = g :=
  Hom.ext (funext h)

/-- The trivial map: the constant maps at the basepoints are a map of spectra between any two
spectra. -/
theorem exists_hom_const (E F : Spectrum.{u}) :
    ∃ f : Spectrum.Hom E F, ∀ n, Hom.app f n = toUnit _ ≫ F.base n :=
  ⟨⟨fun n => toUnit _ ≫ F.base n,
    fun n => by rw [← Category.assoc, Subsingleton.elim (E.base n ≫ toUnit _) (𝟙 _),
      Category.id_comp],
    fun n => by rw [comp_whiskerRight, Category.assoc, F.σ_base, comp_toUnit_assoc,
      comp_toUnit_assoc]⟩, fun _ => rfl⟩

/-- The square at level `n` ties level `n + 1` to level `n`: a map of spectra that is constant at
the basepoint at level `n` is constant at the basepoint on the image of the structure map
`σₙ : Xₙ ⊗ Δ[1] ⟶ Xₙ₊₁`. -/
theorem hom_σ_of_app_const {E F : Spectrum.{u}} (f : Spectrum.Hom E F) (n : ℕ)
    (h : Hom.app f n = toUnit _ ≫ F.base n) :
    E.σ n ≫ Hom.app f (n + 1) = toUnit _ ≫ F.base (n + 1) := by
  rw [Hom.σ f, h, comp_whiskerRight, Category.assoc, F.σ_base, comp_toUnit_assoc]

/-- Levelwise pointed maps need not be a map of spectra: no map of spectra from the sphere
spectrum to itself is constant at level 0 and the identity at level 1, since the structure map
`S⁰ ∧ S¹ → S¹` is not constant. -/
theorem not_exists_hom_sphere_const_id :
    ¬ ∃ f : Spectrum.Hom sphere.{u} sphere.{u},
      Hom.app f 0 = toUnit _ ≫ sphere.{u}.base 0 ∧ Hom.app f 1 = 𝟙 _ := by
  rintro ⟨f, h0, h1⟩
  have h := hom_σ_of_app_const f 0 h0
  rw [h1, Category.comp_id] at h
  exact sphere_σ_zero_ne h

/-- The collapse of the codiscrete spectrum and the map `D ⟶ E` from the discrete spectrum are
maps of spectra with the levels they were built from: the constant map, and the identity on
vertices. -/
theorem collapse_incl_app (n : ℕ) :
    Hom.app collapse.{u} n = toUnit _ ≫ codisc.pt ⟨false⟩ ∧
      Hom.app incl.{u} n = codisc.ofVertices _ fun b => b :=
  ⟨rfl, rfl⟩

end MapsOfSpectra

/-- The structure map of the singular spectrum: `(s, τ) ↦ (p ↦ σₙ(t_τ(p), s(p)))` on
`k`-simplices, where `t_τ(p)` is the time of `p` under `τ`. -/
noncomputable def singularσ (X : SequentialSpectrum.{u}) (n : ℕ) :
    TopCat.toSSet.obj (TopCat.of (X.space n)) ⊗ Δ[1] ⟶
      TopCat.toSSet.obj (TopCat.of (X.space (n + 1))) where
  app k := TypeCat.ofHom fun xt => (TopCat.toSSetObjEquiv _ k).symm
    ⟨fun p => X.structMap n (edgeTime xt.2 p, TopCat.toSSetObjEquiv _ k xt.1 p),
      (X.structMap n).continuous.comp
        ((continuous_edgeTime xt.2).prodMk (ContinuousMap.continuous _))⟩
  naturality k k' θ := by
    ext ⟨x, t⟩
    apply (TopCat.toSSetObjEquiv _ k').injective
    ext p
    change X.structMap n (edgeTime ((Δ[1] : SSet.{u}).map θ t) p, _) =
      X.structMap n (edgeTime t _, _)
    rw [edgeTime_map]
    rfl

/-- The singular spectrum of a sequential spectrum of topological spaces: the singular simplicial
sets of the levels, based at the constant simplices at the base points, with the structure maps
`singularσ`. -/
noncomputable def singular (X : SequentialSpectrum.{u}) : Spectrum.{u} where
  X n := TopCat.toSSet.obj (TopCat.of (X.space n))
  base n := { app k := TypeCat.ofHom fun _ =>
    (TopCat.toSSetObjEquiv _ k).symm (ContinuousMap.const _ (X.base n)) }
  σ := singularσ X
  σ_base n := by
    ext k ⟨u, t⟩
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    exact X.structMap_base n _
  σ_boundary n := by
    ext k ⟨x, t⟩
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    change X.structMap n (edgeTime t.1 p, _) = _
    rcases edgeTime_of_mem_boundary t.1 t.2 p with h | h
    · rw [h]
      exact X.structMap_zero n _
    · rw [h]
      exact X.structMap_one n _

/-- The map of singular spectra induced by a map of sequential spectra of topological spaces: at
each level the singular map of the level map. -/
noncomputable def singularMap {X Y : SequentialSpectrum.{u}} (f : SequentialSpectrum.Hom X Y) :
    Spectrum.Hom (singular X) (singular Y) where
  app n := TopCat.toSSet.map (TopCat.ofHom (f.app n))
  base n := by
    ext k u
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    exact f.app_base n
  σ n := by
    ext k ⟨x, t⟩
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    exact f.app_structMap n _ _

/-- Link with the maps of sequential spectra of topological spaces (`SequentialSpectrum.Hom`):
levelwise continuous maps `gₙ : Xₙ → Yₙ` between two such spectra are a map of spectra of spaces
exactly when their singular maps `S(gₙ)` are a map between the singular spectra. -/
theorem exists_hom_singular_iff {X Y : SequentialSpectrum.{u}}
    (g : ∀ n, C(X.space n, Y.space n)) :
    (∃ f : Spectrum.Hom (singular X) (singular Y),
        ∀ n, f.app n = TopCat.toSSet.map (TopCat.ofHom (g n))) ↔
      ∃ f : SequentialSpectrum.Hom X Y, ∀ n, f.app n = g n := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨⟨g, fun n => ?_, fun n t x => ?_⟩, fun n => rfl⟩
    · have h := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ (singular Y).X n =>
        TopCat.toSSetObjEquiv _ _ (φ.app (op ⦋0⦌) PUnit.unit) (_root_.stdSimplex.vertex 0))
        (F.base n)
      rw [hF n] at h
      exact h
    · have h := congrArg (fun φ : (singular X).X n ⊗ Δ[1] ⟶ (singular Y).X (n + 1) =>
        TopCat.toSSetObjEquiv _ _ (φ.app (op ⦋1⦌)
          ((TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ x),
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
          (stdSimplexHomeomorphUnitInterval.symm t)) (F.σ n)
      rw [hF n, hF (n + 1)] at h
      change g (n + 1) (X.structMap n (edgeTime (k := op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌)) (stdSimplexHomeomorphUnitInterval.symm t), x)) =
        Y.structMap n (edgeTime (k := op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌)) (stdSimplexHomeomorphUnitInterval.symm t),
            g n x) at h
      rw [edgeTime_id] at h
      exact h
  · rintro ⟨f, hf⟩
    exact ⟨singularMap f, fun n => by rw [← hf n]; rfl⟩

/-- A map of sequential spectra of topological spaces is determined by the induced map of
singular spectra. -/
theorem singularMap_injective {X Y : SequentialSpectrum.{u}} :
    Function.Injective (singularMap : SequentialSpectrum.Hom X Y → _) := by
  intro f f' h
  refine SequentialSpectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => ?_)
  have h' := congrArg (fun F : Spectrum.Hom (singular X) (singular Y) =>
    TopCat.toSSetObjEquiv _ _ ((F.app n).app (op ⦋0⦌)
      ((TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ x)))
      (_root_.stdSimplex.vertex 0)) h
  exact h'

section EilenbergMacLane

variable (A : Type u) [AddCommGroup A]

/-- The Eilenberg–MacLane spectrum `HA` of an abelian group `A`, in the cocycle model: the
`k`-simplices of level `n` are the `A`-valued `n`-cocycles of `Δ[k]`, the basepoint is the zero
cocycle, and the structure map classifies the coboundary of the cone of the tautological cocycle
(see `cocycle_σ`). -/
noncomputable def eilenbergMacLane : Spectrum.{u} where
  X n := cocycleSpace A n
  base n := cocycleSpace.base A n
  σ n := cocycleSpace.σ A n
  σ_base _ := cocycleSpace.base_whiskerRight_σ
  σ_boundary _ := cocycleSpace.whiskerLeft_boundary_σ

variable {A} in
/-- The cocycle of a map `f` from a simplicial set `X` to the `n`-th level of `HA`: its value on
an `n`-simplex `x` of `X` is the value of the cocycle `f x` of `Δ[n]` on the nondegenerate
`n`-simplex. -/
def cocycle {n : ℕ} {X : SSet.{u}} (f : X ⟶ (eilenbergMacLane A).X n) (x : X _⦋n⦌) : A :=
  (f.app _ x).1 (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))

/-- The cocycle of a composite is the pullback of the cocycle. -/
theorem cocycle_comp {n : ℕ} {X Y : SSet.{u}} (g : X ⟶ Y) (f : Y ⟶ (eilenbergMacLane A).X n)
    (x : X _⦋n⦌) : cocycle (g ≫ f) x = cocycle f (g.app _ x) :=
  rfl

/-- The levels of `HA` represent cocycles: a function `c` on the `n`-simplices of `X` with values
in `A` is the cocycle of a map from `X` to the `n`-th level exactly when its alternating sum over
the faces of every `(n + 1)`-simplex vanishes, and then the map is unique. -/
theorem existsUnique_cocycle_eq_iff {n : ℕ} {X : SSet.{u}} (c : X _⦋n⦌ → A) :
    (∃! f : X ⟶ (eilenbergMacLane A).X n, cocycle f = c) ↔
      ∀ y : X _⦋n + 1⦌, ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • c (X.δ j y) = 0 := by
  constructor
  · rintro ⟨f, rfl, -⟩ y
    exact congrFun (cocycleSpace.coboundary_pullCochain_gen f) y
  · intro hc
    exact ⟨cocycleSpace.lift c (funext hc), cocycleSpace.pullCochain_lift c (funext hc),
      fun f hf => cocycleSpace.hom_ext (hf.trans (cocycleSpace.pullCochain_lift c _).symm)⟩

/-- The basepoint of each level of `HA` is the zero cocycle. -/
theorem cocycle_base (n : ℕ) (x : (𝟙_ SSet.{u}) _⦋n⦌) :
    cocycle ((eilenbergMacLane A).base n) x = 0 :=
  congrFun (cocycleSpace.pullCochain_lift (0 : (𝟙_ SSet.{u}) _⦋n⦌ → A) coboundary_zero) x

/-- The structure map of `HA`: its cocycle is the coboundary of the cone of the tautological
cocycle `ι` of the `n`-th level. On an `(n + 1)`-simplex `p` of the cylinder it is the alternating
sum, over the faces of `p` that lie in the end `1` of the cylinder, of the values of `ι`. -/
theorem cocycle_σ (n : ℕ) (p : ((eilenbergMacLane A).X n ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌) :
    cocycle ((eilenbergMacLane A).σ n) p = ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
      (if ∀ i, (((eilenbergMacLane A).X n ⊗ Δ[1] : SSet.{u}).δ j p).2 i = 1 then
        cocycle (𝟙 ((eilenbergMacLane A).X n))
          (((eilenbergMacLane A).X n ⊗ Δ[1] : SSet.{u}).δ j p).1 else 0) :=
  congrFun (cocycleSpace.pullCochain_σ (A := A) (n := n)) p

/-- `HA` is an Ω-spectrum: each level is a Kan complex (it is a simplicial abelian group), and
`σ̃ₙ` is a homotopy equivalence, with homotopy inverse the integration of the cocycle of a loop
along the cylinder. -/
theorem isOmegaSpectrum_eilenbergMacLane : IsOmegaSpectrum (eilenbergMacLane A) := fun n =>
  ⟨cocycleSpace.kanComplex A n, cocycleSpace.isWeakEquivalence_adjoint A n⟩

/-- The zeroth level of `HA` is the discrete simplicial set on `A`: a 0-cocycle of `Δ[k]` takes
one value on the vertices. -/
theorem nonempty_iso_eilenbergMacLane_zero :
    Nonempty ((eilenbergMacLane A).X 0 ≅ (Functor.const SimplexCategoryᵒᵖ).obj A) :=
  ⟨cocycleSpace.zeroIso A⟩

/-- A level of an Ω-spectrum that is not contractible: for `A ≠ 0` the map from the zeroth level
of `HA` to the point is not a weak equivalence. -/
theorem eilenbergMacLane_zero_not_contractible [Nontrivial A] :
    ¬ IsWeakEquivalence (toUnit ((eilenbergMacLane A).X 0)) :=
  not_isWeakEquivalence_toUnit_of_iso_const (cocycleSpace.zeroIso A)

/-- By contrast every level of the codiscrete Ω-spectrum `E` is contractible. -/
theorem codiscrete_contractible (n : ℕ) : IsWeakEquivalence (toUnit (codiscrete.{u}.X n)) :=
  isWeakEquivalence_of_simplicialHomotopyEquiv _ (codisc.pt ⟨false⟩) (codisc.homotopy _ _)
    (RelativeMorphism.Homotopy.ofEq (congrArg _ (toUnit_unique _ _)))

/-- `HA` as an object of `ΩSp^N`. -/
noncomputable def eilenbergMacLaneOmega : OmegaSpectrum.{u} :=
  ⟨eilenbergMacLane A, isOmegaSpectrum_eilenbergMacLane A⟩

/-- The zeroth structure map of `HA` is not constant for `A ≠ 0`: an Ω-spectrum with constant
zeroth structure map has a connected zeroth level. -/
theorem eilenbergMacLane_σ_zero_ne [Nontrivial A] :
    (eilenbergMacLane A).σ 0 ≠ toUnit _ ≫ (eilenbergMacLane A).base 1 := fun hσ => by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  have key : ∀ t : A, (cocycleSpace.zeroIso A).hom.app (op ⦋0⦌)
      ((cocycleSpace.zeroIso A).inv.app (op ⦋0⦌) t) = t := fun t =>
    congrArg (fun F => F.app (op ⦋0⦌) t) (cocycleSpace.zeroIso A).inv_hom_id
  have e := connected_zero_of_σ_const (eilenbergMacLaneOmega A) hσ A (cocycleSpace.zeroIso A).hom
    ((cocycleSpace.zeroIso A).inv.app (op ⦋0⦌) a) ((cocycleSpace.zeroIso A).inv.app (op ⦋0⦌) b)
  exact hab ((key a).symm.trans (e.trans (key b)))

/-- The maps from the zeroth level of an Ω-spectrum to the discrete simplicial set on `T`, as a
functor from `ΩSp^N` to the opposite of the category of types. -/
noncomputable def homZeroConst (T : Type u) : OmegaSpectrum.{u} ⥤ (Type u)ᵒᵖ where
  obj X := op (X.obj.X 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)
  map f := (↾fun h => Hom.app f.hom 0 ≫ h).op
  map_id X := Quiver.Hom.unop_inj (by
    refine ConcreteCategory.hom_ext _ _ fun h => ?_
    exact Category.id_comp h)
  map_comp f g := Quiver.Hom.unop_inj (by
    refine ConcreteCategory.hom_ext _ _ fun h => ?_
    exact Category.assoc _ _ h)

/-- The functor `homZeroConst T` inverts the level equivalences between Ω-spectra: a weak
equivalence induces a bijection on maps into a discrete simplicial set. -/
theorem isInvertedBy_homZeroConst (T : Type u) :
    omegaLevelEquivalences.IsInvertedBy (homZeroConst.{u} T) := fun X Y f hf => by
  refine (isIso_unop_iff _).1 ((isIso_iff_bijective _).2 ?_)
  exact comp_const_bijective_of_isWeakEquivalence _ (hf 0) T

/-- An invariant of the objects of `Ho(ΩSp^N)`: Ω-spectra that are isomorphic in `Ho(ΩSp^N)` have
the same maps from the zeroth level to a discrete simplicial set. -/
theorem nonempty_equiv_of_iso_Q (T : Type u) {X Y : OmegaSpectrum.{u}}
    (e : @Iso OmegaHomotopyCategory.{u} _ (omegaLevelEquivalences.Q.obj X)
      (omegaLevelEquivalences.Q.obj Y)) :
    Nonempty ((X.obj.X 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) ≃
      (Y.obj.X 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)) := by
  have i : (homZeroConst.{u} T).obj X ≅ (homZeroConst.{u} T).obj Y :=
    (Localization.Construction.lift (homZeroConst.{u} T) (isInvertedBy_homZeroConst T)).mapIso e
  have j : (X.obj.X 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) ≅
      (Y.obj.X 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) := i.unop.symm
  exact ⟨j.toEquiv⟩

/-- `Ho(ΩSp^N)` has objects that are not isomorphic: for `A ≠ 0` the Eilenberg–MacLane spectrum
`HA` and the codiscrete Ω-spectrum `E` are not isomorphic in `Ho(ΩSp^N)`. The maps from the zeroth
level to the discrete simplicial set on `A` are the constant maps for `E` and all functions
`A → A` for `HA`. -/
theorem isEmpty_iso_Q_eilenbergMacLane_omega [Nontrivial A] :
    IsEmpty (@Iso OmegaHomotopyCategory.{u} _
      (omegaLevelEquivalences.Q.obj (eilenbergMacLaneOmega A))
      (omegaLevelEquivalences.Q.obj omega.{u})) := by
  classical
  refine ⟨fun e => ?_⟩
  obtain ⟨φ⟩ := nonempty_equiv_of_iso_Q A e
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let χ : Set A → ((eilenbergMacLane A).X 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A) :=
    fun S => (cocycleSpace.zeroIso A).hom ≫
      (Functor.const SimplexCategoryᵒᵖ).map (↾fun x => if x ∈ S then a else b)
  have hχ : Function.Injective χ := fun S S' h => by
    ext x
    have h' := (cancel_epi (cocycleSpace.zeroIso A).hom).1 h
    have hx' : (if x ∈ S then a else b) = if x ∈ S' then a else b :=
      congrArg (fun F => SSet.yonedaEquiv ((SSet.yonedaEquiv (n := ⦋0⦌)).symm x ≫ F)) h'
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ S' <;> simp_all
  let ev : (omega.{u}.obj.X 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A) → A :=
    fun h => h.app (op ⦋0⦌) (fun _ => ⟨false⟩)
  have hev : Function.Injective ev := fun h h' hh => by
    refine hom_const_ext fun v => SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    have hv : SSet.yonedaEquiv v = fun _ => SSet.yonedaEquiv v 0 :=
      funext fun i => congrArg _ (Subsingleton.elim (α := Fin 1) i 0)
    rw [hv]
    exact (codisc.to_const_app_eq h _ ⟨false⟩).trans
      (hh.trans (codisc.to_const_app_eq h' _ ⟨false⟩).symm)
  exact Function.cantor_injective (fun S => ev (φ (χ S)))
    (hev.comp (φ.injective.comp hχ))

end EilenbergMacLane

end SSet.Spectrum.Tests
