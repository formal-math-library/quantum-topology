import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Canon.Lemmas.SatakeTheory.FibreGrading
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RepresentationTheory.FDRep
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Examples of graded fibre functors

The forgetful functor of finite-dimensional vector spaces is a neutral fibre functor; the line
graded by `ℤ` adds degrees and its degree is a derivation; degree one everywhere is not monoidal,
and neither the identity transformation is a derivation nor all vector spaces are Tannakian.
The representations of a group are Tannakian, those of the monoid `ℕ` are not.
The parts of a grading determine natural endomorphisms and a nonzero element has one degree.
The weights of a homomorphism from a diagonalisable group grade the representations of an affine
group, degrees add, and every such grading is one of these. The derivations of the forgetful functor
are the elements of the Lie algebra of the group.
The dimension is no grading of vector spaces, as a map may change it.
-/

namespace CategoryTheory.Functor.FibreFunctorSanity

universe u

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

variable (k : Type u) [Field k]

/-- Finite-dimensional spaces, with their inclusion into all spaces, are neutral Tannakian. -/
theorem isNeutralTannakian_fgModuleCat :
    Functor.IsNeutralTannakian k (ModuleCat.isFG.{u} k).ι where
  symmetry X Y := SymmetricCategory.symmetry X Y
  monoidalPreadditive := inferInstance
  monoidalLinear := inferInstance
  exists_dual X := ⟨FGModuleCat.FGModuleCatDual k X, ⟨inferInstance⟩⟩
  bijective_smul_id_unit := by
    constructor
    · intro a b h
      have := LinearMap.congr_fun (congrArg (fun f => f.hom.hom) h) (1 : k)
      change a • (1 : k) = b • (1 : k) at this
      simpa using this
    · intro f
      refine ⟨f.hom.hom (1 : k), FGModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
      change f.hom.hom (1 : k) • (1 : k) = f.hom.hom (1 : k)
      exact mul_one _
  additive := inferInstance
  linear := { map_smul := fun _ _ => rfl }
  preservesFiniteLimits :=
    show PreservesFiniteLimits (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) from inferInstance
  preservesFiniteColimits :=
    show PreservesFiniteColimits (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) from
      inferInstance
  faithful := inferInstance
  finite X := X.property

/-- All vector spaces with the identity functor are not Tannakian: there is an infinite
dimensional one. -/
theorem not_isNeutralTannakian_moduleCat :
    ¬ Functor.IsNeutralTannakian k (𝟭 (ModuleCat.{u} k)) := fun h => by
  have hf : _root_.Module.Finite k (ℕ →₀ k) := h.finite (ModuleCat.of k (ℕ →₀ k))
  exact not_finite_iff_infinite.mpr inferInstance
    ((Finsupp.basisSingleOne (R := k) (ι := ℕ)).linearIndependent.finite)

/-- The finite-dimensional representations of a group, with the functor that forgets the action,
are neutral Tannakian. -/
theorem isNeutralTannakian_fdRep (G : Type u) [Group G] :
    Functor.IsNeutralTannakian k
      (Action.forget (FGModuleCat.{u} k) G ⋙ (ModuleCat.isFG.{u} k).ι) where
  symmetry X Y := Action.hom_ext _ _ (SymmetricCategory.symmetry X.V Y.V)
  monoidalPreadditive := inferInstance
  monoidalLinear := inferInstance
  exists_dual X := ⟨Xᘁ, ⟨inferInstance⟩⟩
  bijective_smul_id_unit := by
    obtain ⟨hi, hs⟩ := (isNeutralTannakian_fgModuleCat k).bijective_smul_id_unit
    refine ⟨fun a b h => hi (congrArg Action.Hom.hom h), fun f => ?_⟩
    obtain ⟨a, ha⟩ := hs f.hom
    exact ⟨a, Action.hom_ext _ _ ha⟩
  additive := inferInstance
  linear := { map_smul := fun _ _ => rfl }
  preservesFiniteLimits :=
    haveI := (isNeutralTannakian_fgModuleCat k).preservesFiniteLimits
    comp_preservesFiniteLimits _ _
  preservesFiniteColimits :=
    haveI := (isNeutralTannakian_fgModuleCat k).preservesFiniteColimits
    comp_preservesFiniteColimits _ _
  faithful := inferInstance
  finite X := X.V.property

/-- The finite-dimensional representations of the monoid `ℕ`, that is, the spaces with an
endomorphism, are not neutral Tannakian: the line with the endomorphism zero has no dual. -/
theorem not_isNeutralTannakian_natRep :
    ¬ Functor.IsNeutralTannakian k
      (Action.forget (FGModuleCat.{u} k) (Multiplicative ℕ) ⋙ (ModuleCat.isFG.{u} k).ι) :=
  fun h => by
  let X : Action (FGModuleCat.{u} k) (Multiplicative ℕ) :=
    ⟨FGModuleCat.of k k, powersHom (End (FGModuleCat.of k k)) 0⟩
  let t : Multiplicative ℕ := Multiplicative.ofAdd 1
  obtain ⟨Y, ⟨p⟩⟩ := h.exists_dual X
  have hX : X.ρ t = 0 := pow_one _
  have h1 : η_ X Y = 0 := Action.hom_ext _ _ <| by
    have h2 := (η_ X Y).comm t
    rw [Action.tensor_ρ, hX, MonoidalPreadditive.zero_tensor, comp_zero, Action.tensorUnit_ρ] at h2
    exact (Category.id_comp _).symm.trans h2
  have h3 := ExactPairing.evaluation_coevaluation X Y
  rw [h1, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h3
  have h4 : (𝟙 X : X ⟶ X) = 0 := by
    have h5 := congrArg (fun f => (λ_ X).inv ≫ f ≫ (ρ_ X).hom) h3
    simpa using h5.symm
  have h6 := LinearMap.congr_fun (congrArg (fun f : X ⟶ X => f.hom.hom.hom) h4) (1 : k)
  exact one_ne_zero (α := k) h6

/-- An isomorphism carries each part of a grading onto the part of the same degree. -/
theorem map_part_of_iso {C : Type*} [Category C] {ω : C ⥤ ModuleCat.{u} k} {ι : Type}
    (g : ω.Grading ι) {X Y : C} (f : X ≅ Y) (i : ι) :
    Submodule.map (ω.map f.hom).hom (g.part X i) = g.part Y i := by
  refine le_antisymm ?_ fun y hy => ⟨_, g.map_mem f.inv hy, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact g.map_mem f.hom hx
  · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ω.mapIso f).inv_hom_id) y

section Weights

variable {k} {A : Type u} [CommRing A] [Bialgebra k A] {X : Type u} [AddCommMonoid X]
  (φ : A →ₐc[k] AddMonoidAlgebra k X)

/-- A homomorphism to an affine group from the diagonalisable group with characters `X` grades
the forgetful functor of the representations of the group by the weights. -/
@[reducible]
noncomputable def weights : (FDComod.forgetModule (k := k) (A := A)).Grading X where
  part M := FDComod.weightSpace φ M
  independent M := FDComod.iSupIndep_weightSpace φ M
  iSup_eq_top M := FDComod.iSup_weightSpace φ M
  map_mem f _ _ hx := FDComod.map_mem_weightSpace φ f hx

/-- Weights add in tensor products. -/
theorem isMonoidal_weights : (weights φ).IsMonoidal where
  ε_mem := FDComod.mem_weightSpace_unitObj φ (1 : k)
  μ_mem hx hy := FDComod.tmul_mem_weightSpace_tensorObj φ hx hy

/-- Conversely, a grading of the forgetful functor for which degrees add is the grading by the
weights of exactly one such homomorphism.  The gradings by `ℤ` are the one-parameter subgroups. -/
theorem existsUnique_weights_eq (g : (FDComod.forgetModule (k := k) (A := A)).Grading X)
    (hg : g.IsMonoidal) : ∃! φ : A →ₐc[k] AddMonoidAlgebra k X, weights φ = g := by
  obtain ⟨φ, hφ, huniq⟩ := SatakeTheory.FibreGrading.existsUnique_weightSpace_eq_part hg
  refine ⟨φ, ?_, fun ψ hψ => huniq ψ fun M χ => by rw [← hψ]⟩
  obtain ⟨part, _, _, _⟩ := g
  obtain rfl : FDComod.weightSpace φ = part := funext fun M => funext (hφ M)
  rfl

end Weights

section LieAlgebra

variable {k}

/-- The derivations of the forgetful functor of the representations of an affine group are the
elements of its Lie algebra: the functionals `φ` on its functions with
`φ (a b) = φ a · ε b + ε a · φ b`, each acting in exactly one way. -/
theorem existsUnique_pointDerivation {A : Type*} [Ring A] [Bialgebra k A]
    (c : FDComod.forgetModule (k := k) (A := A) ⟶ FDComod.forgetModule)
    (hc : Functor.IsMonoidalDerivation _ c) :
    ∃! φ : A →ₗ[k] k, (∀ a b, φ (a * b) = φ a * Coalgebra.counit b + Coalgebra.counit a * φ b) ∧
      ∀ (M : FDComod k A) (m : M),
        (c.app M).hom m = TensorProduct.rid k M (φ.lTensor M (M.coact m)) := by
  obtain ⟨φ, hφ⟩ := FDComod.exists_act_eq (fun M => (c.app M).hom) fun {_ _} f =>
    congrArg ModuleCat.Hom.hom (c.naturality f).symm
  refine ⟨φ, ⟨fun a b => ?_, fun M m => LinearMap.congr_fun (hφ M) m⟩, fun ψ hψ =>
    FDComod.act_injective fun M => (LinearMap.ext (hψ.2 M)).symm.trans (hφ M)⟩
  have hst : ∀ (a : A), ∀ φ : A →ₗ[k] k, ∀ w ∈ FDComod.orbitSpan (k := k) a,
      FDComod.regAct φ w ∈ FDComod.orbitSpan (k := k) a :=
    fun a φ _ hw => FDComod.regAct_mem_orbitSpan a φ hw
  obtain ⟨x, hx⟩ := FDComod.exists_regularSubIncl_eq _ (hst a) (FDComod.self_mem_orbitSpan a)
  obtain ⟨y, hy⟩ := FDComod.exists_regularSubIncl_eq _ (hst b) (FDComod.self_mem_orbitSpan b)
  let M := FDComod.regularSub _ (hst a)
  let N := FDComod.regularSub _ (hst b)
  let ξ : M →ₗ[k] k := Coalgebra.counit ∘ₗ FDComod.regularSubIncl _ (hst a)
  let ζ : N →ₗ[k] k := Coalgebra.counit ∘ₗ FDComod.regularSubIncl _ (hst b)
  have ha : FDComod.coeffMap M ξ x = a := (FDComod.coeffMap_counit_comp _ _ _).trans hx
  have hb : FDComod.coeffMap N ζ y = b := (FDComod.coeffMap_counit_comp _ _ _).trans hy
  have h1 : FDComod.act φ (FDComod.tensorObj M N) (x ⊗ₜ[k] y) =
      FDComod.act φ M x ⊗ₜ[k] y + x ⊗ₜ[k] FDComod.act φ N y := by
    rw [← hφ, ← hφ, ← hφ]
    exact hc.app_μ M N x y
  calc φ (a * b) = (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ)
        (FDComod.act φ (FDComod.tensorObj M N) (x ⊗ₜ[k] y)) := by
        refine Eq.trans ?_ (FDComod.apply_act (FDComod.tensorObj M N) _ φ _).symm
        rw [FDComod.coeffMap_tensor, ha, hb]
    _ = ξ (FDComod.act φ M x) * ζ y + ξ x * ζ (FDComod.act φ N y) := by rw [h1]; simp
    _ = φ a * Coalgebra.counit b + Coalgebra.counit a * φ b := by
        rw [FDComod.apply_act, FDComod.apply_act, ha, hb]
        exact congrArg₂ (fun p q => φ a * Coalgebra.counit (R := k) p +
          Coalgebra.counit (R := k) q * φ b) hy hx

end LieAlgebra

/-- The inclusion of finite-dimensional spaces into all spaces has only trivial gradings: all
spaces lie in one and the same degree. -/
theorem exists_part_eq_top {ι : Type} (g : (ModuleCat.isFG.{u} k).ι.Grading ι) :
    ∃ i, ∀ V, g.part V i = ⊤ := by
  let K : FGModuleCat.{u} k := FGModuleCat.of k k
  obtain ⟨i, c, hc, hc0⟩ : ∃ i, ∃ c : k, c ∈ (g.part K i : Submodule k k) ∧ c ≠ 0 := by
    by_contra! h
    have hbot : ∀ i, (g.part K i : Submodule k k) = ⊥ := fun i =>
      (Submodule.eq_bot_iff _).2 (h i)
    have htop : (⨆ i, g.part K i : Submodule k k) = ⊤ := g.iSup_eq_top K
    rw [iSup_congr hbot, iSup_bot] at htop
    exact bot_ne_top htop
  refine ⟨i, fun V => eq_top_iff.2 fun v _ => ?_⟩
  have h := g.map_mem (FGModuleCat.ofHom (LinearMap.toSpanSingleton k V v) : K ⟶ V)
    (Submodule.smul_mem _ c⁻¹ hc)
  change (c⁻¹ * c) • v ∈ g.part V i at h
  rwa [inv_mul_cancel₀ hc0, one_smul] at h

/-- Putting each finite-dimensional space in the degree of its dimension is compatible with all
isomorphisms, but it is no grading: the inclusion of a line into a plane changes the degree. -/
theorem not_exists_part_finrank_eq_top :
    ¬ ∃ g : (ModuleCat.isFG.{u} k).ι.Grading ℕ,
      ∀ V, g.part V (Module.finrank k V.obj) = ⊤ := by
  rintro ⟨g, hg⟩
  obtain ⟨i, hi⟩ := exists_part_eq_top k g
  have h : ∀ n : ℕ, i = n + 1 := fun n => by
    by_contra hne
    let V : FGModuleCat.{u} k := FGModuleCat.of k (ULift.{u} (Fin (n + 1)) → k)
    have hV : Module.finrank k V.obj = n + 1 := by
      change Module.finrank k (ULift.{u} (Fin (n + 1)) → k) = n + 1
      simp
    have hd := (g.independent V).pairwiseDisjoint hne
    have htop := hg V
    rw [hV] at htop
    rw [Function.onFun, hi V, htop, disjoint_self] at hd
    exact top_ne_bot (α := Submodule k (ULift.{u} (Fin (n + 1)) → k)) hd
  exact absurd ((h 0).symm.trans (h 1)) (by omega)

/-- The line in each integer degree, as a functor on the discrete category of `ℤ`. -/
def line : Discrete ℤ ⥤ ModuleCat.{u} k := Discrete.functor fun _ => 𝟙_ (ModuleCat.{u} k)

noncomputable instance : (line k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (ModuleCat.{u} k))
      μIso_hom_natural_left := fun {X Y} f Z => by
        obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
        simp [line, Subsingleton.elim f (𝟙 X)]
      μIso_hom_natural_right := fun {X Y} Z f => by
        obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
        simp [line, Subsingleton.elim f (𝟙 X)]
      associativity := fun X Y Z => by
        simp only [line, Discrete.addMonoidal_associator, Discrete.eqToIso, eqToIso.hom,
          eqToHom_map, eqToHom_refl, Category.comp_id]
        monoidal
      left_unitality := fun X => by
        simp only [line, Discrete.addMonoidal_leftUnitor, Discrete.eqToIso, eqToIso.hom,
          eqToHom_map, eqToHom_refl, Category.comp_id]
        monoidal
      right_unitality := fun X => by
        simp only [line, Discrete.addMonoidal_rightUnitor, Discrete.eqToIso, eqToIso.hom,
          eqToHom_map, eqToHom_refl, Category.comp_id]
        monoidal }

/-- A grading concentrated in the degree `d X` at each object. -/
@[reducible]
def concentrated {ι : Type} [DecidableEq ι] (d : Discrete ℤ → ι) : (line k).Grading ι where
  part X i := if i = d X then ⊤ else ⊥
  independent X i := by
    by_cases hi : i = d X
    · subst hi
      have : (⨆ (j) (_ : j ≠ d X), if j = d X then (⊤ : Submodule k ((line k).obj X)) else ⊥)
          = ⊥ := by
        simp +contextual
      rw [this]
      exact disjoint_bot_right
    · simp [hi]
  iSup_eq_top X := eq_top_iff.mpr (le_trans (by simp) (le_iSup _ (d X)))
  map_mem {X Y} f i x hx := by
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    simpa [Subsingleton.elim f (𝟙 X)] using hx

/-- With the line of `n` in degree `n` the monoidal structure adds degrees. -/
theorem isMonoidal_concentrated : (concentrated k fun X => X.as).IsMonoidal where
  ε_mem := by simp
  μ_mem {X Y i j x y} hx hy := by
    by_cases hi : i = X.as
    · by_cases hj : j = Y.as
      · simp [hi, hj]
      · have hy0 : y = 0 := by simpa [concentrated, hj] using hy
        simp [hy0]
    · have hx0 : x = 0 := by simpa [concentrated, hi] using hx
      simp [hx0]

/-- Everything in degree one is a grading whose degrees the monoidal structure does not add. -/
theorem not_isMonoidal_concentrated_one :
    ¬ (concentrated k fun _ => (1 : ℤ)).IsMonoidal := fun h => by
  have h1 := h.ε_mem
  simp at h1
  exact one_ne_zero (α := k) h1

/-- With everything in an idempotent degree other than zero, degrees add in products, but the
unit is not in degree zero: the monoidal structure does not add degrees. -/
theorem not_isMonoidal_of_part_top_eq_top (g : (𝟭 (ModuleCat.{u} k)).Grading (WithTop ℕ))
    (hg : ∀ X, g.part X ⊤ = ⊤) : ¬ g.IsMonoidal := fun h => by
  have h0 : g.part (𝟙_ (ModuleCat.{u} k)) 0 = ⊥ := by
    have hd : Disjoint (g.part (𝟙_ (ModuleCat.{u} k)) 0) (g.part (𝟙_ (ModuleCat.{u} k)) ⊤) :=
      (g.independent _).pairwiseDisjoint (WithTop.zero_ne_top)
    rwa [hg, disjoint_top] at hd
  have h1 := h.ε_mem
  rw [h0, Submodule.mem_bot] at h1
  exact one_ne_zero (α := k) h1

/-- The degree of the line of `n` as an endomorphism of the functor. -/
noncomputable def degree : line k ⟶ line k :=
  Discrete.natTrans fun X => (X.as : k) • 𝟙 (𝟙_ (ModuleCat.{u} k))

/-- The degree is a derivation. -/
theorem isMonoidalDerivation_degree : Functor.IsMonoidalDerivation (line k) (degree k) where
  app_unit := show ((0 : ℤ) : k) • (1 : k) = 0 by simp
  app_μ X Y x y := by
    revert x y
    show ∀ x y : k, ((X.as + Y.as : ℤ) : k) • (x • y) =
      ((X.as : k) • x) • y + x • ((Y.as : k) • y)
    intro x y
    simp only [Int.cast_add, smul_eq_mul]
    ring

/-- The identity is not a derivation: it fixes the unit. -/
theorem not_isMonoidalDerivation_id :
    ¬ Functor.IsMonoidalDerivation (line k) (𝟙 (line k)) := fun h =>
  one_ne_zero (α := k) h.app_unit

/-- For a grading by integers that the monoidal structure adds, a natural endomorphism acting on
each part by its degree is a derivation. -/
theorem isMonoidalDerivation_of_degree {C : Type*} [Category C] [MonoidalCategory C]
    {ω : C ⥤ ModuleCat.{u} k} [ω.Monoidal] (g : ω.Grading ℤ) (hg : g.IsMonoidal) (c : ω ⟶ ω)
    (hc : ∀ (X : C) (i : ℤ), ∀ x ∈ g.part X i, (c.app X).hom x = (i : k) • x) :
    Functor.IsMonoidalDerivation ω c where
  app_unit := by rw [hc _ _ _ hg.ε_mem]; simp
  app_μ X Y x y := by
    let B : ω.obj X →ₗ[k] ω.obj Y →ₗ[k] ω.obj (X ⊗ Y) :=
      (TensorProduct.mk k (ω.obj X) (ω.obj Y)).compr₂ (LaxMonoidal.μ ω X Y).hom
    change (c.app (X ⊗ Y)).hom (B x y) = B ((c.app X).hom x) y + B x ((c.app Y).hom y)
    have hx : x ∈ ⨆ i, g.part X i := g.iSup_eq_top X ▸ Submodule.mem_top
    refine Submodule.iSup_induction (g.part X) (motive := fun x =>
      (c.app (X ⊗ Y)).hom (B x y) = B ((c.app X).hom x) y + B x ((c.app Y).hom y)) hx ?_ (by simp)
      (fun a b ha hb => ?_)
    on_goal 2 =>
      rw [_root_.map_add B, LinearMap.add_apply, _root_.map_add, ha, hb, _root_.map_add (c.app X).hom, _root_.map_add B,
        LinearMap.add_apply, LinearMap.add_apply]
      abel
    intro i a ha
    have hy : y ∈ ⨆ j, g.part Y j := g.iSup_eq_top Y ▸ Submodule.mem_top
    refine Submodule.iSup_induction (g.part Y) (motive := fun y =>
      (c.app (X ⊗ Y)).hom (B a y) = B ((c.app X).hom a) y + B a ((c.app Y).hom y)) hy ?_ (by simp)
      (fun p q hp hq => ?_)
    on_goal 2 =>
      rw [_root_.map_add (B a), _root_.map_add, hp, hq, _root_.map_add (c.app Y).hom, _root_.map_add (B a), _root_.map_add (B _)]
      abel
    intro j b hb
    have hab : B a b ∈ g.part (X ⊗ Y) (i + j) := hg.μ_mem ha hb
    rw [hc _ _ _ hab, hc _ _ _ ha, hc _ _ _ hb]
    simp [add_smul]

/-- A natural endomorphism is determined by its values on the parts of a grading. -/
theorem eq_of_eq_on_parts {C : Type*} [Category C] {ω : C ⥤ ModuleCat.{u} k} {ι : Type}
    (g : ω.Grading ι) (c c' : ω ⟶ ω)
    (h : ∀ X i, ∀ x ∈ g.part X i, (c.app X).hom x = (c'.app X).hom x) : c = c' := by
  ext X x
  have hx : x ∈ ⨆ i, g.part X i := g.iSup_eq_top X ▸ Submodule.mem_top
  refine Submodule.iSup_induction (g.part X)
    (motive := fun x => (c.app X).hom x = (c'.app X).hom x) hx (h X) (by simp) ?_
  intro a b ha hb
  simp [ha, hb]

/-- A nonzero element has at most one degree. -/
theorem degree_unique {C : Type*} [Category C] {ω : C ⥤ ModuleCat.{u} k} {ι : Type}
    (g : ω.Grading ι) {X : C} {x : ω.obj X} (hx : x ≠ 0) {i j : ι} (hi : x ∈ g.part X i)
    (hj : x ∈ g.part X j) : i = j := by
  by_contra hij
  exact hx (Submodule.disjoint_def.mp ((g.independent X).pairwiseDisjoint hij) x hi hj)

/-- A scalar is a derivation of the identity functor exactly when it is zero. -/
theorem isMonoidalDerivation_smul_id_iff (a : k) :
    Functor.IsMonoidalDerivation (𝟭 (ModuleCat.{u} k)) (a • 𝟙 (𝟭 (ModuleCat.{u} k))) ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨?_, fun X Y x y => ?_⟩⟩
  · have h1 := h.app_unit
    change a • (1 : k) = 0 at h1
    simpa using h1
  · subst h
    change (0 : k) • (1 : k) = 0
    simp
  · subst h
    simp

end CategoryTheory.Functor.FibreFunctorSanity
