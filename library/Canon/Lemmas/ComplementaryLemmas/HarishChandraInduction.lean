/-
Induction of Harish-Chandra modules is left adjoint to restriction.
-/
import Canon.RepresentationTheory.HarishChandraModule.Profinite

/-!
# Induction is left adjoint to restriction

For a homomorphism `f : h₁ → h₂` of Lie algebras and an `h₁`-module `M`, the `h₂`-linear maps from
the induced module to an `h₂`-module `W` are the linear maps `M → W` that commute with `h₁`. If `f`
belongs to a morphism of Harish-Chandra pairs with the same group `K`, this restricts to the maps
that commute with `K`.

## Main definitions

* `inducedHomEquiv`: the adjunction for a morphism of Harish-Chandra pairs.
* `inductionHomEquiv`: the adjunction for induction from the representations of `K`.
-/

noncomputable section

open TensorProduct LieAlgebra LieModule

namespace ComplementaryLemmas.HarishChandraInduction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k h₁ h₂ M W : Type*} [Field k] [LieRing h₁] [LieAlgebra k h₁] [LieRing h₂]
  [LieAlgebra k h₂] [AddCommGroup M] [Module k M] [LieRingModule h₁ M] [AddCommGroup W] [Module k W]
  [LieRingModule h₂ W] [LieModule k h₂ W] {f : h₁ →ₗ⁅k⁆ h₂}

variable (h₂) in
/-- The map `u ⊗ m ↦ u · g m` for a linear map `g`. -/
def extendTensor (g : M →ₗ[k] W) : UniversalEnvelopingAlgebra k h₂ ⊗[k] M →ₗ[k] W :=
  TensorProduct.lift (LinearMap.lcomp k W g ∘ₗ
    (UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k h₂ W)).toLinearMap)

/-- The map `u ⊗ m ↦ u · g m` is linear over the enveloping algebra. -/
theorem extendTensor_smul (g : M →ₗ[k] W) (u : UniversalEnvelopingAlgebra k h₂)
    (t : UniversalEnvelopingAlgebra k h₂ ⊗[k] M) : extendTensor h₂ g (u • t) =
      UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k h₂ W) u (extendTensor h₂ g t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, map_zero]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, map_add]
  | tmul a m =>
    change UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k h₂ W) (u * a) (g m) = _
    rw [map_mul]
    rfl

/-- If `g` commutes with `h₁`, the map `u ⊗ m ↦ u · g m` kills the relations of the induced
module. -/
theorem extendTensor_eq_zero {g : M →ₗ[k] W} (hg : ∀ y m, g ⁅y, m⁆ = ⁅f y, g m⁆)
    {t : UniversalEnvelopingAlgebra k h₂ ⊗[k] M} (ht : t ∈ inductionRelations k f M) :
    extendTensor h₂ g t = 0 := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨y, m, rfl⟩ := ht
    rw [map_sub, sub_eq_zero]
    change UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k h₂ W)
      (UniversalEnvelopingAlgebra.ι k (f y)) (g m) =
        UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k h₂ W) 1 (g ⁅y, m⁆)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, map_one, hg]
    rfl
  | zero => exact map_zero _
  | add s t _ _ hs ht => rw [map_add, hs, ht, add_zero]
  | smul u t _ ht => rw [extendTensor_smul, ht, map_zero]

/-- The map from the induced module that extends a linear map commuting with `h₁`. -/
def extend (g : M →ₗ[k] W) (hg : ∀ y m, g ⁅y, m⁆ = ⁅f y, g m⁆) : Induced k f M →ₗ[k] W :=
  ((inductionRelations k f M).restrictScalars k).liftQ (extendTensor h₂ g)
      (fun _ ht => extendTensor_eq_zero hg ht) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (inductionRelations k f M)).symm.toLinearMap

variable (k f) in
/-- The map `m ↦ 1 ⊗ m` to the induced module. -/
def unit : M →ₗ[k] Induced k f M :=
  (inductionRelations k f M).mkQ.restrictScalars k ∘ₗ
    TensorProduct.mk k (UniversalEnvelopingAlgebra k h₂) M 1

/-- A map and its extension agree on `M`. -/
theorem extend_unit (g : M →ₗ[k] W) (hg : ∀ y m, g ⁅y, m⁆ = ⁅f y, g m⁆) (m : M) :
    extend g hg (unit k f m) = g m := by
  change UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k h₂ W) 1 (g m) = g m
  rw [map_one]
  rfl

/-- The extension commutes with `h₂`. -/
theorem extend_lie (g : M →ₗ[k] W) (hg : ∀ y m, g ⁅y, m⁆ = ⁅f y, g m⁆) (x : h₂)
    (v : Induced k f M) : extend g hg ⁅x, v⁆ = ⁅x, extend g hg v⁆ := by
  induction v using Submodule.Quotient.induction_on with | _ t => ?_
  change extendTensor h₂ g (UniversalEnvelopingAlgebra.ι k x • t) = ⁅x, extendTensor h₂ g t⁆
  rw [extendTensor_smul, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

variable (k f) in
/-- The image of `M` commutes with `h₁`. -/
theorem unit_lie (y : h₁) (m : M) : unit k f ⁅y, m⁆ = ⁅f y, unit k f m⁆ := by
  refine (Induced.mk_ι_tmul k f M y m).symm.trans ?_
  change _ = Submodule.Quotient.mk ((UniversalEnvelopingAlgebra.ι k (f y) * 1) ⊗ₜ[k] m)
  rw [mul_one]

/-- A property of the vectors of the induced module that holds on `M` and is kept by sums, multiples
and brackets holds everywhere. -/
theorem induced_induction {p : Induced k f M → Prop} (v : Induced k f M)
    (unit : ∀ m, p (unit k f m)) (add : ∀ v w, p v → p w → p (v + w))
    (smul : ∀ (c : k) v, p v → p (c • v)) (lie : ∀ (x : h₂) v, p v → p ⁅x, v⁆) : p v := by
  have hv : v ∈ LieSubmodule.lieSpan k h₂ (Set.range fun m : M =>
      (Submodule.Quotient.mk (1 ⊗ₜ[k] m) : Induced k f M)) := by
    rw [Induced.lieSpan_eq_top]
    trivial
  induction hv using LieSubmodule.lieSpan_induction with
  | mem v hv =>
    obtain ⟨m, rfl⟩ := hv
    exact unit m
  | zero => exact map_zero (ComplementaryLemmas.HarishChandraInduction.unit k f (M := M)) ▸ unit 0
  | add v w _ _ hv hw => exact add v w hv hw
  | smul c v _ hv => exact smul c v hv
  | lie x v _ hv => exact lie x v hv

omit [LieModule k h₂ W] in
/-- Two `h₂`-linear maps from the induced module that agree on `M` are equal. -/
theorem hom_ext {g g' : Induced k f M →ₗ[k] W} (hg : ∀ (x : h₂) v, g ⁅x, v⁆ = ⁅x, g v⁆)
    (hg' : ∀ (x : h₂) v, g' ⁅x, v⁆ = ⁅x, g' v⁆) (h : ∀ m, g (unit k f m) = g' (unit k f m)) :
    g = g' :=
  LinearMap.ext fun v => by
    induction v using induced_induction with
    | unit m => exact h m
    | add v w hv hw => rw [map_add, map_add, hv, hw]
    | smul c v hv => rw [map_smul, map_smul, hv]
    | lie x v hv => rw [hg, hg', hv]

omit [LieModule k h₂ W] in
/-- An `h₂`-linear map from the induced module commutes with `h₁` on `M`. -/
theorem comp_unit_lie {g : Induced k f M →ₗ[k] W} (hg : ∀ (x : h₂) v, g ⁅x, v⁆ = ⁅x, g v⁆) (y : h₁)
    (m : M) : (g ∘ₗ unit k f) ⁅y, m⁆ = ⁅f y, (g ∘ₗ unit k f) m⁆ :=
  (congrArg g (unit_lie k f y m)).trans (hg _ _)

variable {K : Type*} [Group K] {P₁ : HarishChandraPair k h₁ K} {P₂ : HarishChandraPair k h₂ K}
  [LieModule k h₁ M] {φ : P₁.Hom P₂} {G : P₁.GKModule M} {N : P₂.GKModule W}

variable (φ G) in
/-- The group acts on the image of `M` as on `M`. -/
theorem unit_rep (κ : K) (m : M) :
    unit k φ.toLieHom (G.rep κ m) = Induced.rep φ G κ (unit k φ.toLieHom m) := by
  change _ = Submodule.Quotient.mk (P₂.envelopingAd κ 1 ⊗ₜ[k] G.rep κ m)
  rw [map_one (P₂.envelopingAd κ)]
  rfl

/-- If a map commutes with the group, so does its extension. -/
theorem extend_rep (hAd : ∀ x : h₂, ∃ U : Submodule k h₂, x ∈ U ∧ FiniteDimensional k U ∧
      ∀ κ, U ≤ U.comap (P₂.Ad κ : Module.End k h₂)) {g : M →ₗ[k] W}
    (hg : ∀ y m, g ⁅y, m⁆ = ⁅φ.toLieHom y, g m⁆) (hK : ∀ κ m, g (G.rep κ m) = N.rep κ (g m)) (κ : K)
    (v : Induced k φ.toLieHom M) :
    extend g hg (Induced.rep φ G κ v) = N.rep κ (extend g hg v) := by
  induction v using induced_induction with
  | unit m => rw [← unit_rep, extend_unit, extend_unit, hK]
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | smul c v hv => rw [map_smul, map_smul, hv, map_smul, map_smul]
  | lie x v hv =>
    have h : Induced.rep φ G κ ⁅x, v⁆ = ⁅(P₂.Ad κ : Module.End k h₂) x, Induced.rep φ G κ v⁆ :=
      (φ.inducedGKModule hAd G).rep_lie κ x v
    rw [h, extend_lie, hv, extend_lie, N.rep_lie]

variable (φ) in
/-- **Induction is left adjoint to restriction** along a morphism of Harish-Chandra pairs: the
morphisms from the induced module are the linear maps on `M` that commute with `h₁` and `K`. -/
def inducedHomEquiv (hAd : ∀ x : h₂, ∃ U : Submodule k h₂, x ∈ U ∧ FiniteDimensional k U ∧
      ∀ κ, U ≤ U.comap (P₂.Ad κ : Module.End k h₂)) (G : P₁.GKModule M) (N : P₂.GKModule W) :
    {g : Induced k φ.toLieHom M →ₗ[k] W // (φ.inducedGKModule hAd G).IsHom N g} ≃
      {g : M →ₗ[k] W // (∀ y m, g ⁅y, m⁆ = ⁅φ.toLieHom y, g m⁆) ∧
        ∀ κ m, g (G.rep κ m) = N.rep κ (g m)} where
  toFun g := ⟨g.1 ∘ₗ unit k φ.toLieHom, comp_unit_lie g.2.1,
    fun κ m => (congrArg g.1 (unit_rep φ G κ m)).trans (g.2.2 κ _)⟩
  invFun g := ⟨extend g.1 g.2.1, extend_lie g.1 g.2.1, extend_rep hAd g.2.1 g.2.2⟩
  left_inv g := Subtype.ext (hom_ext (extend_lie _ (comp_unit_lie g.2.1)) g.2.1
    (extend_unit _ (comp_unit_lie g.2.1)))
  right_inv g := Subtype.ext (LinearMap.ext (extend_unit g.1 g.2.1))

/-- **Induction from representations of `K` is left adjoint to the forgetful functor**: morphisms
from `ind V` are the linear maps on `V` that commute with `𝔨` and `K`. -/
def inductionHomEquiv {P : HarishChandraPair k h₂ K}
    (hAd : ∀ x : h₂, ∃ U : Submodule k h₂, x ∈ U ∧ FiniteDimensional k U ∧
      ∀ κ, U ≤ U.comap (P.Ad κ : Module.End k h₂)) {V : Type*} [AddCommGroup V] [Module k V]
    [LieRingModule P.lieAlgebra V] [LieModule k P.lieAlgebra V] (G : P.KModule V)
    (N : P.GKModule W) : {g : P.Induction V →ₗ[k] W // (G.induction hAd).IsHom N g} ≃
      {g : V →ₗ[k] W // G.IsHom N.oblv g} :=
  inducedHomEquiv (HarishChandraPair.incl P P.lieAlgebra le_rfl P.Ad_mem) hAd G N

/-- The adjunction sends a morphism `g` to `v ↦ g (1 ⊗ v)`. -/
theorem inductionHomEquiv_apply {P : HarishChandraPair k h₂ K}
    (hAd : ∀ x : h₂, ∃ U : Submodule k h₂, x ∈ U ∧ FiniteDimensional k U ∧
      ∀ κ, U ≤ U.comap (P.Ad κ : Module.End k h₂)) {V : Type*} [AddCommGroup V] [Module k V]
    [LieRingModule P.lieAlgebra V] [LieModule k P.lieAlgebra V] (G : P.KModule V)
    (N : P.GKModule W) (g : {g : P.Induction V →ₗ[k] W // (G.induction hAd).IsHom N g}) (v : V) :
    (inductionHomEquiv hAd G N g).1 v = g.1 (Submodule.Quotient.mk (1 ⊗ₜ[k] v)) :=
  rfl

end ComplementaryLemmas.HarishChandraInduction
