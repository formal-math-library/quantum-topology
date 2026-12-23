import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.AlgebraicTopology.Spectrum.Symmetric.Sequence
import Canon.AlgebraicTopology.Spectrum.Symmetric.Simplicial
import Canon.Topology.Category.CompactlyGenerated
import Canon.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

universe u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite PointedSSet

namespace PointedSSet

/-- An `n`-simplex of `Map_{S∗}(X, Y)` read as the map `X × Δ[n] → Y` killing `∗ × Δ[n]`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.8.
Catalogue: ht-def-pointed-simplicial-functor-s-functor. -/
abbrev simplexHom {X Y : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ}
    (f : (mappingSpaceObj X Y).obj n) : X.right ⊗ SSet.stdSimplex.obj n.unop ⟶ Y.right := f.1

/-- A pointed simplicial functor (S∗-functor): a functor `R : S∗ → S∗` with based maps
`Map_{S∗}(X, Y) → Map_{S∗}(RX, RY)` (adjoint to `h`) extending `R` on `0`-simplices and preserving
identities (HSS's unit law) and composites (HSS's associativity law); ⸢based⸣ is `R` pointed.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.8.
Catalogue: ht-def-pointed-simplicial-functor-s-functor. -/
structure PointedSimplicialFunctor where
  /-- The underlying functor `R : S∗ ⥤ S∗`. -/
  toFunctor : PointedSSet.{u} ⥤ PointedSSet.{u}
  /-- The enrichment `Map_{S∗}(X, Y) → Map_{S∗}(RX, RY)`, a based map (adjoint to `h`). -/
  map (X Y : PointedSSet.{u}) : mappingSpace X Y ⟶ mappingSpace (toFunctor.obj X) (toFunctor.obj Y)
  /-- On `0`-simplices the enrichment is `R`: the constant simplex at `g` goes to `R g`. -/
  map_zero {X Y : PointedSSet.{u}} (g : X ⟶ Y) (f : (mappingSpaceObj X Y).obj (op ⦋0⦌)) :
    simplexHom f = fst _ _ ≫ g.right →
      simplexHom ((map X Y).right.app _ f) = fst _ _ ≫ (toFunctor.map g).right
  /-- Unit law: identity simplices go to identity simplices. -/
  map_id {X : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ} (f : (mappingSpaceObj X X).obj n) :
    simplexHom f = fst _ _ → simplexHom ((map X X).right.app n f) = fst _ _
  /-- Associativity law: simplex-wise composites go to composites. -/
  map_comp {X Y Z : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ} (f : (mappingSpaceObj X Y).obj n)
    (g : (mappingSpaceObj Y Z).obj n) (h : (mappingSpaceObj X Z).obj n) :
    simplexHom h = lift (simplexHom f) (snd _ _) ≫ simplexHom g →
      simplexHom ((map X Z).right.app n h) =
        lift (simplexHom ((map X Y).right.app n f)) (snd _ _) ≫
          simplexHom ((map Y Z).right.app n g)

/-- An S∗-natural transformation `τ : R → R'`: a natural transformation of the underlying functors
with `τ h = h' (τ ∧ K)`, in adjoint form `τ_Y ∘ R(f) = R'(f) ∘ (τ_X × Δ[n])` on `n`-simplices.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.8 (natural transformation clause).
Catalogue: ht-def-pointed-simplicial-natural-transformation-s-natural-transfor. -/
structure PointedSimplicialNatTrans (R R' : PointedSimplicialFunctor.{u}) where
  /-- The underlying natural transformation `τ : R ⟶ R'`. -/
  app : R.toFunctor ⟶ R'.toFunctor
  /-- S∗-naturality `τ_Y ∘ R(f) = R'(f) ∘ (τ_X × Δ[n])` on every `n`-simplex `f`. -/
  map_app {X Y : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ} (f : (mappingSpaceObj X Y).obj n) :
    simplexHom ((R.map X Y).right.app n f) ≫ (app.app Y).right =
      ((app.app X).right ▷ _) ≫ simplexHom ((R'.map X Y).right.app n f)

/-- The pushout product `f □ g : V ∧ X ∐_{U ∧ X} U ∧ Y → V ∧ Y` of `f : U → V` and `g : X → Y`,
the Leibniz pushout of the smash bifunctor of `S∗`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.3.3.
Catalogue: ht-def-pushout-product. -/
noncomputable abbrev pushoutProduct {U V X Y : PointedSSet.{u}} (f : U ⟶ V) (g : X ⟶ Y) :
    Arrow PointedSSet.{u} :=
  ((Functor.curry.obj smash.{u}).leibnizPushout.obj (Arrow.mk f)).obj (Arrow.mk g)

end PointedSSet

namespace SSet.SymmetricSpectrum

/-- The level `Xₙ` of a symmetric spectrum, pointed at its basepoint.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.9.
Catalogue: ht-def-prolongation-of-an-s-functor-to-symmetric-spectra. -/
abbrev level (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) : PointedSSet.{u} := Under.mk (X.base n)

/-- The structure map `σₙ : Xₙ ∧ S¹ → Xₙ₊₁` as a `1`-simplex of `Map_{S∗}(Xₙ, Xₙ₊₁)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.9.
Catalogue: ht-def-prolongation-of-an-s-functor-to-symmetric-spectra. -/
def structureSimplex (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) :
    (mappingSpaceObj (X.level n) (X.level (n + 1))).obj (op ⦋1⦌) := ⟨X.σ n, X.σ_base n⟩

/-- The prolongation `RX` of a symmetric spectrum `X` along an S∗-functor `R`: a symmetric spectrum
with based isomorphisms `(RX)ₙ ≅ R(Xₙ)` under which `Σₙ` acts by `R` of the action on `Xₙ` and the
structure map is `R(σₙ)`, the image of the `1`-simplex `σₙ` (that is `Rσ ∘ h`).
This is narrower than the definition in the source.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.9.
Catalogue: ht-def-prolongation-of-an-s-functor-to-symmetric-spectra. -/
structure _root_.PointedSSet.PointedSimplicialFunctor.Prolongation
    (R : PointedSimplicialFunctor.{u}) (X : SSet.SymmetricSpectrum.{u}) where
  /-- The spectrum `RX`. -/
  spectrum : SSet.SymmetricSpectrum.{u}
  /-- The based level isomorphisms `(RX)ₙ ≅ R(Xₙ)`. -/
  iso (n : ℕ) : spectrum.level n ≅ R.toFunctor.obj (X.level n)
  /-- `Σₙ` acts on `(RX)ₙ` by `R` of the action on `Xₙ`. -/
  act (n : ℕ) (γ : Equiv.Perm (Fin n)) : (spectrum.act n γ).hom ≫ (iso n).hom.right =
    (iso n).hom.right ≫ (R.toFunctor.map (Under.homMk (X.act n γ).hom (X.act_base n γ))).right
  /-- The structure map of `RX` is the image `R(σₙ)` of the `1`-simplex `σₙ`. -/
  σ (n : ℕ) : spectrum.σ n ≫ (iso (n + 1)).hom.right = ((iso n).hom.right ▷ Δ[1]) ≫
    simplexHom ((R.map _ _).right.app _ (X.structureSimplex n))

/-- The power (cotensor) `X^K` of a symmetric spectrum by a pointed simplicial set, the prolongation
of `(−)^K = Map_{S∗}(K, −)`: a symmetric spectrum with based isomorphisms `(X^K)ₙ ≅ Map_{S∗}(K, Xₙ)`
under which `Σₙ` acts by postcomposition and `σ(f, t) = σₙ ∘ (f, t) : K × Δ[k] → Xₙ₊₁`.
This is narrower than the definition in the source.
See more: Schwede, Symmetric spectra, Example 3.6.
Catalogue: ht-def-smash-product-with-a-space-cotensor-by-a-space-for-spectra. -/
structure Power (X : SSet.SymmetricSpectrum.{u}) (K : PointedSSet.{u}) where
  /-- The spectrum `X^K`. -/
  spectrum : SSet.SymmetricSpectrum.{u}
  /-- The based level isomorphisms `(X^K)ₙ ≅ Map_{S∗}(K, Xₙ)`. -/
  iso (n : ℕ) : spectrum.level n ≅ mappingSpace K (X.level n)
  /-- `Σₙ` acts on `(X^K)ₙ` by postcomposition with the action on `Xₙ`. -/
  act (n : ℕ) (γ : Equiv.Perm (Fin n)) (k : SimplexCategoryᵒᵖ) (f : (spectrum.X n).obj k) :
    simplexHom ((iso n).hom.right.app k ((spectrum.act n γ).hom.app k f)) =
      simplexHom ((iso n).hom.right.app k f) ≫ (X.act n γ).hom
  /-- The structure map is `σ(f, t) = σₙ ∘ (f, t) : K × Δ[k] → Xₙ₊₁`. -/
  σ (n : ℕ) (k : SimplexCategoryᵒᵖ) (f : (spectrum.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    simplexHom ((iso (n + 1)).hom.right.app k ((spectrum.σ n).app k (f, t))) =
      lift (simplexHom ((iso n).hom.right.app k f))
        (snd _ _ ≫ (SSet.yonedaEquiv (n := k.unop)).symm t) ≫ X.σ n

/-- A map `X ∧ K₊ → Y` of symmetric spectra: based `Σₙ`-equivariant `Hₙ : Xₙ × K → Yₙ` killing
`∗ × K`, with `σₙ(Hₙ(x, c), s) = Hₙ₊₁(σₙ(x, s), c)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.3, unnumbered.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
See more: Schwede, Symmetric spectra, Example 3.36.
Catalogue: ht-def-mapping-space-of-spectra. -/
@[ext]
structure HalfSmashHom (X : SSet.SymmetricSpectrum.{u}) (K : SSet.{u})
    (Y : SSet.SymmetricSpectrum.{u}) where
  /-- The level maps `Hₙ : Xₙ × K → Yₙ`. -/
  app (n : ℕ) : X.X n ⊗ K ⟶ Y.X n
  /-- `Hₙ` kills `∗ × K`. -/
  base (n : ℕ) : (X.base n ▷ K) ≫ app n = toUnit _ ≫ Y.base n
  /-- `Hₙ` is `Σₙ`-equivariant. -/
  act (n : ℕ) (γ : Equiv.Perm (Fin n)) : ((X.act n γ).hom ▷ K) ≫ app n = app n ≫ (Y.act n γ).hom
  /-- `σₙ(Hₙ(x, c), s) = Hₙ₊₁(σₙ(x, s), c)`. -/
  σ (n : ℕ) : (app n ▷ Δ[1]) ≫ Y.σ n = lift (lift (fst _ _ ≫ fst _ _) (snd _ _))
    (fst _ _ ≫ snd _ _) ≫ (X.σ n ▷ K) ≫ app (n + 1)

/-- The simplicial set `Map(X, Y)_k = Sp^Σ(X ∧ Δ[k]₊, Y)`; `θ` acts by restriction along `Δ[θ]`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.3, unnumbered.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
See more: Schwede, Symmetric spectra, Example 3.36.
Catalogue: ht-def-mapping-space-of-spectra. -/
@[simps obj]
def mappingSpaceObj (X Y : SSet.SymmetricSpectrum.{u}) : SSet.{u} where
  obj k := HalfSmashHom X (SSet.stdSimplex.obj k.unop) Y
  map {k _} θ := ↾fun H =>
    { app n := (X.X n ◁ SSet.stdSimplex.map θ.unop) ≫ H.app n
      base n := by rw [← whisker_exchange_assoc, H.base, ← Category.assoc, comp_toUnit]
      act n γ := by rw [← whisker_exchange_assoc, H.act, Category.assoc]
      σ n := by
        have e : ((X.X n ◁ SSet.stdSimplex.map θ.unop) ▷ Δ[1]) ≫ lift (lift (fst _ _ ≫ fst _ _)
            (snd _ _)) (fst _ _ ≫ snd _ _) = lift (lift (fst _ _ ≫ fst _ _) (snd _ _))
              (fst _ _ ≫ snd _ _) ≫ ((X.X n ⊗ Δ[1]) ◁ SSet.stdSimplex.map θ.unop) := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp only [whisker_assoc, comp_lift, Category.assoc, associator_inv_fst_fst,
              whiskerLeft_fst, associator_hom_fst, associator_inv_snd, whiskerLeft_snd_assoc,
              whiskerRight_snd, associator_hom_snd_snd, associator_inv_fst_snd, whiskerRight_fst,
              associator_hom_snd_fst_assoc, lift_fst, lift_snd, tensor_whiskerLeft,
              lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc, lift_whiskerLeft,
              lift_lift_associator_inv]
        rw [comp_whiskerRight, Category.assoc, H.σ, ← whisker_exchange_assoc, reassoc_of% e] }
  map_id k := ConcreteCategory.hom_ext _ _ fun H => HalfSmashHom.ext <| funext fun n => by
    change (X.X n ◁ SSet.stdSimplex.map (𝟙 k).unop) ≫ H.app n = H.app n
    rw [show SSet.stdSimplex.map (𝟙 k).unop = 𝟙 _ from CategoryTheory.Functor.map_id _ _]
    simp only [whiskerLeft_id, Category.id_comp]
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun H => HalfSmashHom.ext <| funext fun n => by
    change (X.X n ◁ SSet.stdSimplex.map (θ ≫ θ').unop) ≫ H.app n =
      (X.X n ◁ SSet.stdSimplex.map θ'.unop) ≫ (X.X n ◁ SSet.stdSimplex.map θ.unop) ≫ H.app n
    rw [show SSet.stdSimplex.map (θ ≫ θ').unop = SSet.stdSimplex.map θ'.unop ≫
      SSet.stdSimplex.map θ.unop from CategoryTheory.Functor.map_comp _ _ _]
    simp only [whiskerLeft_comp, Category.assoc]

/-- The mapping space `Map_{Sp^Σ}(X, Y) = Sp^Σ(X ∧ Δ[−]₊, Y)`, pointed at the zero maps.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.3, unnumbered.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
See more: Schwede, Symmetric spectra, Example 3.36.
Catalogue: ht-def-mapping-space-of-spectra. -/
def mappingSpace (X Y : SSet.SymmetricSpectrum.{u}) : PointedSSet.{u} := Under.mk
    { app := fun _ => ↾fun _ =>
        { app n := toUnit _ ≫ Y.base n
          base n := by rw [← Category.assoc, comp_toUnit]
          act n γ := by rw [← Category.assoc, comp_toUnit, Category.assoc, Y.act_base]
          σ n := by
            rw [comp_whiskerRight, Category.assoc, Y.σ_base]
            simp only [← Category.assoc, comp_toUnit] }
      naturality := fun _ _ θ => by
        ext x
        refine HalfSmashHom.ext (funext fun n => ?_)
        change toUnit _ ≫ Y.base n = (X.X n ◁ SSet.stdSimplex.map θ.unop) ≫ toUnit _ ≫ Y.base n
        rw [← Category.assoc, comp_toUnit] : 𝟙_ SSet.{u} ⟶ mappingSpaceObj X Y }

/-- A monomorphism of symmetric spectra: every `fₙ` is a monomorphism of simplicial sets.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 10, prose.
Catalogue: ht-def-monomorphism-of-symmetric-spectra. -/
def levelMonomorphisms : MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ f =>
  ∀ n, Mono (Hom.app f n)

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

/-- A point of `Hom_Σ(X, Y)ₙ = C^Σ_{T∗}(GₙS⁰ ⊗ X, Y) ≅ C^Σ_{T∗}(X ⊗ GₙS⁰, Y)` (through the shuffle):
based maps `fₖ : Xₖ → Yₙ₊ₖ`, `Σₖ`-equivariant for `Σₖ ≤ Σₙ₊ₖ` acting on the last `k` letters.
This is the mirror of the print, whose points are `gₖ : Xₖ → Yₖ₊ₙ` with `Σₖ` on the first `k`
letters; `gₖ = χ_{n,k} ∘ fₖ` (the block shuffle, up to `n + k = k + n`). `X`, `Y` are spectra of
which only levels, basepoints and actions are read (their `σ` is unused); the topology and the
leftover `Σₙ`-action are the instance below and `SeqShiftHom.permAct`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-x-y-for-topological-symmetric-sequences. -/
@[ext] structure SeqShiftHom (X Y : SymmetricSpectrum.{u}) (n : ℕ) where
  /-- The components `fₖ : Xₖ → Yₙ₊ₖ`. -/
  app (k : ℕ) : C(X.X k, Y.X (n + k))
  /-- `fₖ` is based. -/
  base (k : ℕ) : app k (X.base k) = Y.base (n + k)
  /-- `fₖ` is `Σₖ`-equivariant, `Σₖ` acting on the last `k` letters of `n + k`. -/
  act (k : ℕ) (γ : Equiv.Perm (Fin k)) (x : X.X k) :
    app k (X.act k γ x) = Y.act (n + k) (Equiv.Perm.blockSum n k (1, γ)) (app k x)

/-- The topology of `Hom_Σ(X, Y)ₙ`: the k-ification of the subspace topology of `∏ₖ C(Xₖ, Yₙ₊ₖ)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-x-y-for-topological-symmetric-sequences. -/
instance (X Y : SymmetricSpectrum.{u}) (n : ℕ) : TopologicalSpace (SeqShiftHom X Y n) :=
  @TopologicalSpace.compactlyGenerated.{u} _ (.induced SeqShiftHom.app inferInstance)

/-- `γ ∈ Σₙ` acting on a degree-`n` map, `(γ · f)ₖ = (γ + 1) ∘ fₖ`. Side swap: `γ` acts on
the first `n` letters of `n + k`; through `χ_{n,k}` it is `1 + γ` on the last `n` letters of
`k + n`, by `γ` and not `γ⁻¹` (the source's leftover action unwound). The source only
names this action; its identification with right multiplication on `GₙS⁰` is not formalized
here.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-x-y-for-topological-symmetric-sequences. -/
def SeqShiftHom.smul {X Y : SymmetricSpectrum.{u}} {n : ℕ} (γ : Equiv.Perm (Fin n))
    (f : SeqShiftHom X Y n) : SeqShiftHom X Y n where
  app k := (⟨Y.act (n + k) (Equiv.Perm.blockSum n k (γ, 1)), (Y.act _ _).continuous⟩ :
    C(Y.X (n + k), Y.X (n + k))).comp (f.app k)
  base k := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, f.base, Y.act_base]
  act k τ x := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, f.act,
      ← Homeomorph.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- The leftover `Σₙ`-action on `Hom_Σ(X, Y)ₙ`, `(γ · f)ₖ = (γ + 1) ∘ fₖ` through `Σₙ × 1 ≤ Σₙ₊ₖ`;
it commutes with the `Σₖ`-action `1 + Σₖ` on the last `k` letters, and it is continuous because
postcomposition is continuous for the compact-open topologies and k-ification is functorial.
The print's `X ⊗ GₙS⁰` is replaced by `GₙS⁰ ⊗ X`: `Σₙ` sits in the first block, not the last.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-x-y-for-topological-symmetric-sequences. -/
def SeqShiftHom.permAct (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    Equiv.Perm (Fin n) →* (SeqShiftHom X Y n ≃ₜ SeqShiftHom X Y n) :=
  have hs (γ : Equiv.Perm (Fin n)) (f : SeqShiftHom X Y n) (k : ℕ) (x : X.X k) :
      (f.smul γ).app k x = Y.act (n + k) (Equiv.Perm.blockSum n k (γ, 1)) (f.app k x) := rfl
  have hc (γ : Equiv.Perm (Fin n)) : Continuous (SeqShiftHom.smul (X := X) (Y := Y) γ) := by
    let _ : TopologicalSpace (SeqShiftHom X Y n) := .induced SeqShiftHom.app inferInstance
    exact (TopCat.toCompactlyGenerated.{u, u}.map (TopCat.ofHom ⟨SeqShiftHom.smul γ,
      continuous_induced_rng.2 <| continuous_pi fun k =>
        (ContinuousMap.continuous_postcomp (⟨Y.act (n + k) (Equiv.Perm.blockSum n k (γ, 1)),
          (Y.act _ _).continuous⟩ : C(Y.X (n + k), Y.X (n + k)))).comp
            ((continuous_apply k).comp continuous_induced_dom)⟩)).hom.hom.continuous
  { toFun γ :=
      { toFun := SeqShiftHom.smul γ
        invFun := SeqShiftHom.smul γ⁻¹
        left_inv f := SeqShiftHom.ext <| funext fun k => ContinuousMap.ext fun x => by
          simp only [hs, ← Homeomorph.mul_apply, ← map_mul, Prod.mk_mul_mk, inv_mul_cancel,
            mul_one, Prod.mk_one_one, map_one, Homeomorph.one_apply]
        right_inv f := SeqShiftHom.ext <| funext fun k => ContinuousMap.ext fun x => by
          simp only [hs, ← Homeomorph.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_inv_cancel,
            mul_one, Prod.mk_one_one, map_one, Homeomorph.one_apply]
        continuous_toFun := hc γ
        continuous_invFun := hc γ⁻¹ }
    map_one' := Homeomorph.ext fun f => SeqShiftHom.ext <| funext fun k =>
      ContinuousMap.ext fun x => by
        change (f.smul 1).app k x = f.app k x
        simp only [hs, Prod.mk_one_one, map_one, Homeomorph.one_apply]
    map_mul' γ γ' := Homeomorph.ext fun f => SeqShiftHom.ext <| funext fun k =>
      ContinuousMap.ext fun x => by
        change (f.smul (γ * γ')).app k x = ((f.smul γ').smul γ).app k x
        simp only [hs, ← Homeomorph.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one] }

/-- The basepoint of `Hom_Σ(X, Y)ₙ`, the constant family `fₖ = ∗ ∈ Yₙ₊ₖ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-x-y-for-topological-symmetric-sequences. -/
def SeqShiftHom.zero (X Y : SymmetricSpectrum.{u}) (n : ℕ) : SeqShiftHom X Y n where
  app k := ContinuousMap.const _ (Y.base (n + k))
  base _ := rfl
  act _ _ _ := (Y.act_base _ _).symm

/-- A bijection `e : Fin m ≃ Fin n` with `m = n` acts `Hom_Σ(X, Y)ₘ ≃ₜ Hom_Σ(X, Y)ₙ`, by
the leftover action of `e` once `n` is replaced by `m`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-x-y-for-topological-symmetric-sequences. -/
def SeqShiftHom.transport (X Y : SymmetricSpectrum.{u}) {m n : ℕ} (h : m = n) (e : Fin m ≃ Fin n) :
    SeqShiftHom X Y m ≃ₜ SeqShiftHom X Y n :=
  match n, h, e with
  | _, rfl, e => SeqShiftHom.permAct X Y m e

/-- The function object `Hom_Σ(X, Y)`: the symmetric sequence of based spaces `n ↦ Hom_Σ(X, Y)ₙ`,
based at the zero family, on which a bijection `Fin m ≃ Fin n` (so `m = n`) acts through the
leftover `Σₙ`-action `(γ · f)ₖ = (γ + 1) ∘ fₖ` (on the first `n` letters: the mirror of the print).
Narrowing: `X`, `Y` are spectra read only through levels, basepoints and actions; a bare sequence,
or this function object itself, is not accepted as input.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-x-y-for-topological-symmetric-sequences. -/
def seqInternalHom (X Y : SymmetricSpectrum.{u}) : SymmetricSequence PointedTopCat.{u} :=
  have hz {a b : ℕ} (h : a = b) (e : Fin a ≃ Fin b) :
      SeqShiftHom.transport X Y h e (SeqShiftHom.zero X Y a) = SeqShiftHom.zero X Y b := by
    subst h
    exact SeqShiftHom.ext (funext fun _ => ContinuousMap.ext fun _ => Y.act_base _ _)
  have hid {a : ℕ} (h : a = a) (f : SeqShiftHom X Y a) :
      SeqShiftHom.transport X Y h (Equiv.refl _) f = f :=
    DFunLike.congr_fun (map_one (SeqShiftHom.permAct X Y a)) f
  have hcomp {a b c : ℕ} (h : a = c) (h₁ : a = b) (h₂ : b = c) (e : Fin a ≃ Fin b)
      (e' : Fin b ≃ Fin c) (f : SeqShiftHom X Y a) :
      SeqShiftHom.transport X Y h (e.trans e') f =
        SeqShiftHom.transport X Y h₂ e' (SeqShiftHom.transport X Y h₁ e f) := by
    subst h₁ h₂
    exact DFunLike.congr_fun (map_mul (SeqShiftHom.permAct X Y a) e' e) f
  { obj m := PointedTopCat.of (SeqShiftHom X Y m.len) (SeqShiftHom.zero X Y m.len)
    map {m n} e := Under.homMk (TopCat.ofHom
        ⟨_, (SeqShiftHom.transport X Y (Fin.equiv_iff_eq.mp ⟨e⟩) e).continuous⟩)
      (by ext ⟨⟩; exact hz _ e)
    map_id m := Under.UnderMorphism.ext (by ext f; exact hid _ f)
    map_comp e e' := Under.UnderMorphism.ext (by ext f; exact hcomp _ _ _ e e' f) }

/-- A point of `Hom_S(X, Y)ₙ = C_{Sp^Σ_{T∗}}(FₙS⁰ ∧ X, Y) ≅ C_{Sp^Σ_{T∗}}(X ∧ FₙS⁰, Y)` (through the
shuffle): a degree-`n` map commuting with the structure maps, `fₖ₊₁(σ(x, t)) = σ(fₖ(x), t)`.
The library's spectra are right-handed (`σ : Xₙ ∧ S¹ → Xₙ₊₁`), the print's left-handed
(`S¹ ∧ Xₙ → X₁₊ₙ`): here the shift block comes first, `X`'s block second, the sphere last. A dictionary with
left-handed spectra is not proved here.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-s-x-y-for-topological-symmetric-spectra. -/
@[ext] structure ShiftHom (X Y : SymmetricSpectrum.{u}) (n : ℕ) where
  /-- The underlying point `f` of `Hom_Σ(X, Y)ₙ`. -/
  toSeqShiftHom : SeqShiftHom X Y n
  /-- `f` commutes with the structure maps, `fₖ₊₁(σ(x, t)) = σ(fₖ(x), t)`. -/
  comm_σ (k : ℕ) (x : X.X k) (t : OnePoint.sphere 1) :
    toSeqShiftHom.app (k + 1) (X.σ k x t) = Y.σ (n + k) (toSeqShiftHom.app k x) t

/-- The topology of `Hom_S(X, Y)ₙ`: k-ification of the subspace topology from `Hom_Σ(X, Y)ₙ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-s-x-y-for-topological-symmetric-spectra. -/
instance (X Y : SymmetricSpectrum.{u}) (n : ℕ) : TopologicalSpace (ShiftHom X Y n) :=
  @TopologicalSpace.compactlyGenerated.{u} _ (.induced ShiftHom.toSeqShiftHom inferInstance)

/-- `γ ∈ Σₙ` acting on a point of `Hom_S(X, Y)ₙ`, `(γ · f)ₖ = (γ + 1) ∘ fₖ`; it still
commutes with the structure maps since `σ(γ' · y, t) = (γ' + 1) · σ(y, t)` (the `m = 1` case of
the equivariance of `σᵐ`) and `(γ + 1) + 1 = γ + 1` in `Σₙ₊ₖ₊₁`. Mirrored side: `γ` acts on
the first `n` letters of `n + k`, where the print's leftover action sits on the last `n`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-s-x-y-for-topological-symmetric-spectra. -/
def ShiftHom.smul {X Y : SymmetricSpectrum.{u}} {n : ℕ} (γ : Equiv.Perm (Fin n))
    (f : ShiftHom X Y n) : ShiftHom X Y n where
  toSeqShiftHom := f.toSeqShiftHom.smul γ
  comm_σ k x t := by
    have one_val {a b : ℕ} (α : Equiv.Perm (Fin a)) (i : Fin (a + b)) :
        (Equiv.Perm.blockSum a b (α, 1) i : ℕ) =
          if h : (i : ℕ) < a then ((α ⟨i, h⟩ : Fin a) : ℕ) else (i : ℕ) := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd, j.isLt,
          dif_pos]
      · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Equiv.Perm.coe_one, Sum.map_inr, id_eq,
          finSumFinEquiv_apply_right, Fin.val_natAdd]
        rw [dif_neg (by omega)]
    have castSucc_one : Equiv.Perm.blockSum (n + k) 1 (Equiv.Perm.blockSum n k (γ, 1), 1) =
        Equiv.Perm.blockSum n (k + 1) (γ, 1) := by
      ext i
      rw [one_val, one_val]
      split_ifs with h1 h2 h2
      · rw [one_val]; simp only [h2, dif_pos]
      · rw [one_val]; simp only [h2, dif_neg, not_false_eq_true]
      · omega
      · rfl
    have σ_act (m : ℕ) (α : Equiv.Perm (Fin m)) (y : Y.X m) (t : OnePoint.sphere 1) :
        Y.σ m (Y.act m α y) t = Y.act (m + 1) (Equiv.Perm.blockSum m 1 (α, 1)) (Y.σ m y t) := by
      have h := Y.equivariant m 1 α 1 y t
      induction t using OnePoint.rec with
      | infty => simp only [Y.σ_infty, Y.act_base]
      | coe v =>
        have hv : ((fun _ => v 0 : Fin 1 → ℝ)) = v := funext fun i => by
          rw [Subsingleton.elim i 0]
        simpa only [iterStructureMap, Nat.reduceAdd, map_one, Homeomorph.one_apply, Nat.add_zero,
          OnePoint.elim_some, Fin.last_zero, Fin.isValue, hv] using h
    change Y.act _ _ (f.toSeqShiftHom.app (k + 1) (X.σ k x t)) =
      Y.σ (n + k) (Y.act _ _ (f.toSeqShiftHom.app k x)) t
    rw [f.comm_σ, σ_act, castSucc_one]
    rfl

/-- The leftover `Σₙ`-action on `Hom_S(X, Y)ₙ`, restricted from `Hom_Σ(X, Y)ₙ`: `(γ + 1) ∘ fₖ` still
commutes with the structure maps, since `σ(γ' · y, t) = (γ' + 1) · σ(y, t)` in `Y`. It is a left
action by `γ` on the first `n` letters of `n + k` (right-handed spectra, the mirror of the print).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 67, unnumbered.
Catalogue: ht-def-function-object-hom-s-x-y-for-topological-symmetric-spectra. -/
def ShiftHom.permAct (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    Equiv.Perm (Fin n) →* (ShiftHom X Y n ≃ₜ ShiftHom X Y n) :=
  have hc (γ : Equiv.Perm (Fin n)) : Continuous (ShiftHom.smul (X := X) (Y := Y) γ) := by
    let _ : TopologicalSpace (ShiftHom X Y n) := .induced ShiftHom.toSeqShiftHom inferInstance
    exact (TopCat.toCompactlyGenerated.{u, u}.map (TopCat.ofHom ⟨ShiftHom.smul γ,
      continuous_induced_rng.2 ((SeqShiftHom.permAct X Y n γ).continuous.comp
        continuous_induced_dom)⟩)).hom.hom.continuous
  { toFun γ :=
      { toFun := ShiftHom.smul γ
        invFun := ShiftHom.smul γ⁻¹
        left_inv f := ShiftHom.ext ((SeqShiftHom.permAct X Y n γ).left_inv f.1)
        right_inv f := ShiftHom.ext ((SeqShiftHom.permAct X Y n γ).right_inv f.1)
        continuous_toFun := hc γ
        continuous_invFun := hc γ⁻¹ }
    map_one' := Homeomorph.ext fun f =>
      ShiftHom.ext (DFunLike.congr_fun (map_one (SeqShiftHom.permAct X Y n)) f.1)
    map_mul' γ γ' := Homeomorph.ext fun f =>
      ShiftHom.ext (DFunLike.congr_fun (map_mul (SeqShiftHom.permAct X Y n) γ γ') f.1) }

end SymmetricSpectrum
