/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.NonUnitalMap
import Canon.Lemmas.KTheory.Sections.Maps
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Restriction and pull-back of twisted equivariant `K`-theory

A continuous homomorphism `φ : G' → G` makes every `G`-space a `G'`-space and every twisting a
twisting for `G'`, with the same sections.  Together with an equivariant map `f : Y → X` it is a map
of quotient stacks `Y//G' → X//G`.  If `f` is proper, sections that vanish at infinity pull back
along it, and so do the classes of the twisted groups, in every degree.

## Main definitions

* `KTheory.Along φ X`: the space `X` with the action through `φ`.
* `KTheory.equivariantK0.restrict φ`: restriction of classes along `φ`.
* `KTheory.CompactOperatorBundle.along τ φ`: the twisting `τ` as one for `G'`.
* `KTheory.CompactOperatorBundle.IsBundleMap.twistedMap`: pull-back along a map of twistings.
* `KTheory.CompactOperatorBundle.alongClass τ φ d`: restriction of twisted classes.
* `KTheory.CompactOperatorBundle.pullbackClass τ φ f d`: pull-back of twisted classes.
-/

noncomputable section

open scoped Topology

namespace KTheory

/-- The space `X` with the action of `G'` through a homomorphism `φ : G' → G`. -/
def Along {G' G : Type*} [Monoid G'] [Monoid G] [TopologicalSpace G'] [TopologicalSpace G]
    (_φ : G' →ₜ* G) (X : Type*) : Type _ :=
  X

namespace Along

variable {G' G X : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  (φ : G' →ₜ* G)

/-- The point of the space with the action through `φ` given by a point of the space. -/
def mk (x : X) : Along φ X :=
  x

variable {φ}

/-- The point of the space given by a point of the space with the action through `φ`. -/
def out (x : Along φ X) : X :=
  x

instance [t : TopologicalSpace X] : TopologicalSpace (Along φ X) :=
  t

instance [TopologicalSpace X] [T2Space X] : T2Space (Along φ X) :=
  ‹T2Space X›

instance [TopologicalSpace X] [CompactSpace X] : CompactSpace (Along φ X) :=
  ‹CompactSpace X›

instance [h : AddCommGroup X] : AddCommGroup (Along φ X) :=
  h

instance instModule {R : Type*} [Semiring R] [AddCommGroup X] [h : Module R X] :
    Module R (Along φ X) :=
  h

instance [Unique X] : Unique (Along φ X) :=
  ‹Unique X›

instance instMulAction [MulAction G X] : MulAction G' (Along φ X) :=
  MulAction.compHom X φ.toMonoidHom

/-- The action is the one through `φ`. -/
@[simp]
theorem out_smul [MulAction G X] (g : G') (x : Along φ X) :
    Along.out (g • x) = φ g • (Along.out x : X) :=
  rfl

/-- The action through `φ` is continuous when that of `G` is. -/
theorem continuous_smul_of [TopologicalSpace X] [MulAction G X]
    (h : Continuous fun q : G × X => q.1 • q.2) : Continuous fun q : G' × Along φ X => q.1 • q.2 :=
  h.comp (((map_continuous φ).comp continuous_fst).prodMk continuous_snd)

instance [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    ContinuousSMul G' (Along φ X) :=
  ⟨continuous_smul_of continuous_smul⟩

end Along

namespace equivariantK0

variable {G' G R : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [Semiring R] [Algebra ℂ R] {α : G →* (R →ₐ[ℂ] R)}

/-- An equivariant idempotent as one for the group `G'`, the representation being composed with
`φ : G' → G`. -/
def restrictIdempotent (φ : G' →ₜ* G) (P : EquivariantIdempotent α) :
    EquivariantIdempotent (α.comp φ.toMonoidHom) where
  rank := P.rank
  rep := P.rep.comp φ.toMonoidHom
  continuous_rep := P.continuous_rep.comp (map_continuous φ)
  matrix := P.matrix
  isIdempotentElem := P.isIdempotentElem
  equivariant g := P.equivariant (φ g)

/-- **Restriction along a continuous homomorphism** `φ : G' → G`: the map
`K_0^G(R) → K_0^{G'}(R)` that reads a module with an action of `G` as one with an action of `G'`.

See more: standard textbooks -/
def restrict (φ : G' →ₜ* G) : equivariantK0 α →+ equivariantK0 (α.comp φ.toMonoidHom) :=
  lift (fun P => of (restrictIdempotent φ P))
    (fun _ _ ⟨u, v, hvu, huv, hu, hv⟩ =>
      of_eq_of_equivalent ⟨u, v, hvu, huv, fun g => hu (φ g), fun g => hv (φ g)⟩)
    (fun P Q => by
      rw [← of_sum]
      rfl)

/-- The restriction of the class of an idempotent. -/
@[simp]
theorem restrict_of (φ : G' →ₜ* G) (P : EquivariantIdempotent α) :
    restrict φ (of P) = of (restrictIdempotent φ P) :=
  lift_of _ _ _ P

end equivariantK0

namespace CompactOperatorBundle

section along

variable {G' G X H P : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (φ : G' →ₜ* G)

/-- The twisting `τ` as a twisting for `G'` through `φ : G' → G`: the bundle of algebras is the
same, and `G'` acts on the space and on the frames through `φ`.

See more: standard textbooks -/
def along : CompactOperatorBundle G' (Along φ X) H (Along φ P) where
  proj p := Along.mk φ (τ.proj p.out)
  continuous_proj := τ.continuous_proj
  act p u := Along.mk φ (τ.act p.out u)
  act_one := τ.act_one
  act_mul := τ.act_mul
  proj_act := τ.proj_act
  exists_trivialization := τ.exists_trivialization
  proj_smul _ _ := τ.proj_smul _ _
  smul_act _ _ _ := τ.smul_act _ _ _
  continuous_smul := Along.continuous_smul_of τ.continuous_smul

end along

/-- The projection of the frames of a pull-back is a map of twistings. -/
theorem isBundleMap_pullback {G X Y H P : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
    (f : EquivariantMap G Y X) :
    IsBundleMap (τ.pullback f) τ f.1 (fun q : τ.PullbackFrames f => q.1.2) where
  continuous_map := continuous_snd.comp continuous_subtype_val
  proj_map q := q.2.symm
  map_act _ _ := rfl
  map_smul _ _ := rfl

namespace IsBundleMap

variable {G' G X Y H P Q : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G' Y]
  [ContinuousSMul G' Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G' Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G' Y H Q} {φ : G' →ₜ* G}
  {f : Y → Along φ X} {F : Q → Along φ P} (hF : IsBundleMap σ (τ.along φ) f F) (hf : IsProperMap f)

include hF in
/-- A map of twistings times the identity of `ℝ^d`. -/
theorem suspension (hf : Continuous f) (d : ℕ) :
    IsBundleMap (σ.suspension d) ((τ.suspension d).along φ)
      (fun y => Along.mk φ ((f y.1).out, WithTrivialAction.mk y.2.out))
      (fun q => Along.mk φ ⟨(((f q.1.1.1).out, WithTrivialAction.mk q.1.1.2.out), (F q.1.2).out),
        (congrArg f q.2).trans (hF.proj_map q.1.2).symm⟩) where
  continuous_map := Continuous.subtype_mk (((hf.comp (continuous_fst.comp (continuous_fst.comp
    continuous_subtype_val))).prodMk (continuous_snd.comp (continuous_fst.comp
    continuous_subtype_val))).prodMk (hF.continuous_map.comp (continuous_snd.comp
    continuous_subtype_val))) _
  proj_map _ := rfl
  map_act q u := Subtype.ext (Prod.ext rfl (hF.map_act q.1.2 u))
  map_smul g q := by
    have h (r : σ.PullbackFrames (EquivariantMap.fst : EquivariantMap G' (Suspended G' Y d) Y)) :
        f r.1.1.1 = (τ.along φ).proj (F r.1.2) :=
      (congrArg f r.2).trans (hF.proj_map r.1.2).symm
    refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) (hF.map_smul g q.1.2))
    exact (h (g • q)).trans ((congrArg _ (hF.map_smul g q.1.2)).trans
      (((τ.along φ).proj_smul g _).trans (congrArg (g • ·) (h q).symm)))

/-- The sections of `τ` pulled back along a map of twistings over a proper map. -/
def sectionMap : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra where
  toFun s := ⟨fun q => s.1 (F q).out, hF.isSection_comp hf s.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The sections with a unit adjoined pulled back along a map of twistings over a proper map. -/
def unitMap : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] Unitization ℂ σ.sectionAlgebra :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ σ.sectionAlgebra).comp (hF.sectionMap hf))

/-- Pull-back of sections commutes with the translations. -/
theorem unitMap_action (g : G') (x : Unitization ℂ τ.sectionAlgebra) :
    hF.unitMap hf ((τ.action.comp φ.toMonoidHom) g x) = σ.action g (hF.unitMap hf x) := by
  have key : ∀ s, hF.sectionMap hf (τ.translate (φ g) s) = σ.translate g (hF.sectionMap hf s) :=
    fun s => Subtype.ext <| funext fun q => by
      change s.1 ((φ g)⁻¹ • (F q).out) = s.1 (F (g⁻¹ • q)).out
      rw [hF.map_smul, Along.out_smul, map_inv]
  ext
  · simp [unitMap, action, Unitization.algebraMap_eq_inl]
  · simp [unitMap, action, Unitization.algebraMap_eq_inl, key]

/-- The classes of the sections with a unit adjoined, pulled back along a map of twistings over a
proper map. -/
def k0Map : equivariantK0 τ.action →+ equivariantK0 σ.action :=
  (equivariantK0.map (hF.unitMap hf) (hF.unitMap_action hf)).comp (equivariantK0.restrict φ)

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G'] [CompactSpace G']

/-- Pull-back keeps classes of rank zero. -/
theorem k0Map_mem {x : equivariantK0 τ.action} (hx : x ∈ τ.twistedK) :
    hF.k0Map hf x ∈ σ.twistedK := by
  have key : σ.augmentation.comp (hF.k0Map hf) =
      ((equivariantK0.map (AlgHom.id ℂ ℂ) fun _ _ => rfl).comp (equivariantK0.restrict φ)).comp
        τ.augmentation :=
    equivariantK0.hom_ext fun P => by
      simp only [AddMonoidHom.comp_apply, augmentation, k0Map, equivariantK0.restrict_of,
        equivariantK0.map_of]
      refine congrArg equivariantK0.of ?_
      simp only [EquivariantIdempotent.map, equivariantK0.restrictIdempotent]
      congr 1
      ext i j
      simp [unitMap, Unitization.algebraMap_eq_inl]
  exact (DFunLike.congr_fun key x).trans (by
    rw [AddMonoidHom.comp_apply, show τ.augmentation x = 0 from hx, map_zero])

/-- **Pull-back of twisted classes along a map of twistings** `F` from `σ` to `τ`, over a proper map
`f : Y → X` and along a homomorphism `φ : G' → G` of compact groups: the map from `K_G^τ(X)` to
`K_{G'}^σ(Y)` that composes the sections of the bundle of algebras with `F`.  The groups are those
with compact supports, which are functorial for proper maps only.

See more: teleman-five-lectures-tft p.12; segal-equivariant-k-theory p.9; segal-equivariant-k-theory p.5
Convention: as in Segal, the groups of a space that is not compact are those with compact supports, so `f` is proper; `σ` is the pull-back `f^*τ`, with which `F` identifies it; degree `-d` is this map for the twistings suspended by `ℝ^d`; classes are idempotent matrices of sections, not Fredholm operators. -/
def twistedMap : τ.twistedK →+ σ.twistedK :=
  ((hF.k0Map hf).comp τ.twistedK.subtype).codRestrict σ.twistedK fun x => hF.k0Map_mem hf x.2

/-- The twisted classes in degree `-d` pulled back along a map of twistings over a proper map. -/
def classMap (d : ℕ) : τ.TwistedKDegree d →+ σ.TwistedKDegree d :=
  (hF.suspension hf.continuous d).twistedMap (hf.prodMap isProperMap_id)

end IsBundleMap

section degree

variable {G' G X H P : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G'] [CompactSpace G']
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (φ : G' →ₜ* G)

/-- **Restriction of twisted classes** along a homomorphism `φ : G' → G`, in every degree: the map
`K_G^{τ-d}(X) → K_{G'}^{τ-d}(X)` that reads a twisted bundle with an action of `G` as one with the
action of `G'` through `φ`. The classes lie in the group `K_0` of the sections over `X × ℝ^d`, which
vanish at infinity, with a unit adjoined; restriction commutes with the augmentations and so keeps
the twisted groups, those of rank zero.

See more: teleman-five-lectures-tft p.12; segal-equivariant-k-theory p.5; segal-equivariant-k-theory p.9
Convention: the pull-back along `X//G' → X//G`, as the source restricts from `G × G` to the diagonal; `φ` is any continuous homomorphism of compact groups; as in Segal, the groups of a space `X` that is not compact are those with compact supports. -/
def alongClass (d : ℕ) : τ.TwistedKDegree d →+ (τ.along φ).TwistedKDegree d :=
  IsBundleMap.classMap (f := id) (F := id)
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ isProperMap_id d

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MulAction G' Y] [ContinuousSMul G' Y]
  [T2Space X]

/-- **Pull-back of twisted classes** along the map of quotient stacks `Y//G' → X//G` given by a
homomorphism `φ : G' → G` and an equivariant map `f : Y → X` over it, in every degree: the map
`f^* : K_G^{τ-d}(X) → K_{G'}^{f^*τ-d}(Y)` that pulls back the sections of the bundles of algebras.
The classes lie in the group `K_0` of these sections with a unit adjoined. They are sections over
`X × ℝ^d` that vanish at infinity, and so are their composites with the proper map `f × id`.

See more: teleman-five-lectures-tft p.12; segal-equivariant-k-theory p.5
Convention: `X` and `Y` are compact as in Segal, `X` Hausdorff (proper maps: `twistedMap`); degrees `-d` are all up to Bott periodicity; any map `Y//G' → X//G` has this form on the equivalent `Q//(G' × G)`, `Q` its `G`-bundle over `Y`; classes are idempotent matrices of sections, not Fredholm operators. -/
@[nolint unusedArguments]
def pullbackClass [CompactSpace X] (f : EquivariantMap G' Y (Along φ X)) (d : ℕ) :
    τ.TwistedKDegree d →+ ((τ.along φ).pullback f).TwistedKDegree d :=
  IsBundleMap.classMap (F := fun q => q.1.2) ((τ.along φ).isBundleMap_pullback f)
    f.1.continuous.isProperMap d

end degree

end CompactOperatorBundle

end KTheory
