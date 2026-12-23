import Canon.FiniteGauge.Holonomy
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.OrbitCount
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Endomorphism

/-!
# Principal bundles with discrete group and their holonomy

Over a path-connected, locally path-connected, semilocally simply connected space `X` with base
point `x`, the principal `Γ`-bundles are classified by the conjugacy classes of homomorphisms
`π₁(X, x) →* Γ`, and the automorphisms of a bundle correspond to the centraliser of the image
of its holonomy.

## Main results

* `FiniteGauge.PrincipalBundleB.holonomy_smul`, `FiniteGauge.PrincipalBundleB.holonomy_eq_of_hom`:
  the holonomy `FiniteGauge.PrincipalBundleB.holonomy` of a bundle at a point of the fibre over
  `x` is conjugated when the point moves, and is preserved by morphisms.
* `FiniteGauge.PrincipalBundleB.isIso_hom`: every morphism of principal bundles is invertible.
* `FiniteGauge.PrincipalBundleB.autEquivCentralizer`: the automorphism group of a bundle is the
  centraliser of the image of its holonomy.
* `FiniteGauge.PrincipalBundleB.isIsomorphic_iff_conj`,
  `FiniteGauge.PrincipalBundleB.exists_holonomy_eq`,
  `FiniteGauge.PrincipalBundleB.isoClassEquivConjClass`: isomorphism classes of bundles
  correspond to conjugacy classes of homomorphisms.
* `FiniteGauge.PrincipalBundleB.exists_bijective_isoClass_holonomy`,
  `FiniteGauge.PrincipalBundleB.exists_bijective_isoClass`: the bijection from isomorphism
  classes to any set of conjugacy representatives of homomorphisms.
* `FiniteGauge.PrincipalBundleB.finsum_isoClass_eq_finsum_mem`: a sum over isomorphism classes
  of a quantity that depends only on the holonomy is a sum over conjugacy representatives.
-/

universe u v

namespace FiniteGauge

open CategoryTheory MulOpposite

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

namespace PrincipalBundleB

/-- The fibre of a principal bundle over any point of the base is non-empty. -/
theorem nonempty_fiber (P : PrincipalBundleB Γ X) (x : X) : Nonempty (P.proj ⁻¹' {x}) := by
  obtain ⟨e, he⟩ := P.isQuotientCoveringMap.surjective x
  exact ⟨⟨e, he⟩⟩

/-- The holonomy in `Γ` gives back Mathlib's holonomy in `Γᵐᵒᵖᵐᵒᵖ`. -/
theorem op_op_holonomy (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    op (op (P.holonomy e γ)) = P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e γ :=
  rfl

/-- The holonomy of a loop class `γ` at `e` is the element of `Γ` which moves `e`, from the
right, to the end point of the lift of `γ` starting at `e`. -/
theorem op_holonomy_smul (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    op (P.holonomy e γ) • (e : P.TotalSpace) =
      P.isQuotientCoveringMap.isCoveringMap.monodromy γ e :=
  P.isQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := γ)

/-- Moving the point of the fibre by `g` conjugates the holonomy by `g`. -/
theorem holonomy_smul (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) (g : Γ)
    (γ : FundamentalGroup X x) :
    P.holonomy ⟨op g • (e : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul (op g)).trans e.2⟩ γ =
      g⁻¹ * P.holonomy e γ * g := by
  apply op_injective
  apply op_injective
  rw [op_op_holonomy, P.isQuotientCoveringMap.fundamentalGroupToMulOpposite_smul e (op g) γ,
    ← op_op_holonomy]
  simp

/-- The holonomies of a principal bundle at two points of one fibre are conjugate. -/
theorem holonomy_conj (P : PrincipalBundleB Γ X) {x : X} (e e' : P.proj ⁻¹' {x}) :
    ∃ g : Γ, ∀ γ, P.holonomy e' γ = g * P.holonomy e γ * g⁻¹ := by
  obtain ⟨c, hc⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp (e'.2.trans e.2.symm)
  refine ⟨c.unop⁻¹, fun γ => ?_⟩
  have h := P.holonomy_smul e c.unop γ
  have he' : (⟨op c.unop • (e : P.TotalSpace),
      (P.isQuotientCoveringMap.map_smul (op c.unop)).trans e.2⟩ : P.proj ⁻¹' {x}) = e' :=
    Subtype.ext hc
  rw [he'] at h
  rw [h, inv_inv]

/-- A morphism of principal bundles carries a point of a fibre to a point with the same
holonomy. -/
theorem holonomy_eq_of_hom {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) {x : X}
    (e : P.proj ⁻¹' {x}) :
    Q.holonomy ⟨f.toFun e, (f.proj_toFun e).trans e.2⟩ = P.holonomy e := by
  unfold holonomy
  rw [P.isQuotientCoveringMap.fundamentalGroupToMulOpposite_eq_of_map Q.isQuotientCoveringMap
    f.continuous_toFun f.proj_toFun f.map_smul' e ((f.proj_toFun e).trans e.2)]

/-- Every morphism of principal bundles over the same base is an isomorphism. -/
theorem isIso_hom {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) : IsIso f := by
  have hf : IsHomeomorph f.toFun :=
    P.isQuotientCoveringMap.isHomeomorph_of_equivariant Q.isQuotientCoveringMap
      f.continuous_toFun f.map_smul' f.proj_toFun
  let h := hf.homeomorph
  have hh : ∀ a, h a = f.toFun a := fun a => rfl
  refine ⟨⟨⟨h.symm, h.symm.continuous, fun g q => ?_, fun q => ?_⟩, ?_, ?_⟩⟩
  · apply h.injective
    rw [h.apply_symm_apply, hh, f.map_smul', ← hh, h.apply_symm_apply]
  · rw [← f.proj_toFun, ← hh, h.apply_symm_apply]
  · apply Hom.ext
    funext a
    exact h.symm_apply_apply a
  · apply Hom.ext
    funext a
    exact h.apply_symm_apply a

/-- The automorphisms of a principal bundle are the continuous equivariant self-maps of its
total space over the identity of the base. -/
noncomputable def autEquivSelfMap (P : PrincipalBundleB Γ X) :
    Aut P ≃ {φ : P.TotalSpace → P.TotalSpace // Continuous φ ∧ (∀ a, P.proj (φ a) = P.proj a) ∧
      ∀ (g : Γᵐᵒᵖ) (a : P.TotalSpace), φ (g • a) = g • φ a} where
  toFun α := ⟨α.hom.toFun, α.hom.continuous_toFun, α.hom.proj_toFun, α.hom.map_smul'⟩
  invFun φ :=
    haveI := isIso_hom (⟨φ.1, φ.2.1, φ.2.2.2, φ.2.2.1⟩ : P ⟶ P)
    asIso (⟨φ.1, φ.2.1, φ.2.2.2, φ.2.2.1⟩ : P ⟶ P)
  left_inv α := by
    apply Iso.ext
    rfl
  right_inv φ := rfl

section Classification

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Over a path-connected, locally path-connected base, the automorphism group of a principal
bundle is the centraliser of the image of its holonomy at `e`: an automorphism `α` corresponds
to the element `g` of `Γ` with `α e = e · g`. -/
noncomputable def autEquivCentralizer (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    Aut P ≃* Subgroup.centralizer (Set.range (P.holonomy e)) where
  toFun α :=
    ⟨(P.isQuotientCoveringMap.selfMapEquivCentralizer e (P.autEquivSelfMap α) :
        Γᵐᵒᵖᵐᵒᵖ).unop.unop, by
      have h := (P.isQuotientCoveringMap.selfMapEquivCentralizer e (P.autEquivSelfMap α)).2
      rw [Subgroup.mem_centralizer_iff] at h ⊢
      rintro _ ⟨γ, rfl⟩
      have := h _ ⟨γ, rfl⟩
      rw [← op_op_holonomy] at this
      apply op_injective
      apply op_injective
      simpa using this⟩
  invFun c :=
    P.autEquivSelfMap.symm ((P.isQuotientCoveringMap.selfMapEquivCentralizer e).symm
      ⟨op (op (c : Γ)), by
        have h := c.2
        rw [Subgroup.mem_centralizer_iff] at h ⊢
        rintro _ ⟨γ, rfl⟩
        have := h _ ⟨γ, rfl⟩
        rw [← op_op_holonomy]
        simp only [← op_mul]
        rw [this]⟩)
  left_inv α := by
    simp
  right_inv c := by
    simp
  map_mul' α α' := by
    apply Subtype.ext
    change (((P.isQuotientCoveringMap.selfMapEquivCentralizer e
      (P.autEquivSelfMap (α * α')) : Γᵐᵒᵖᵐᵒᵖ)).unop.unop : Γ) = _
    have h2 : (P.isQuotientCoveringMap.selfMapEquivCentralizer e
        (P.autEquivSelfMap (α * α')) : Γᵐᵒᵖᵐᵒᵖ) =
        (P.isQuotientCoveringMap.selfMapEquivCentralizer e (P.autEquivSelfMap α) : Γᵐᵒᵖᵐᵒᵖ) *
          (P.isQuotientCoveringMap.selfMapEquivCentralizer e (P.autEquivSelfMap α') : Γᵐᵒᵖᵐᵒᵖ) :=
      P.isQuotientCoveringMap.selfMapEquivCentralizer_comp e (P.autEquivSelfMap α)
        (P.autEquivSelfMap α')
    rw [h2]
    simp

/-- The element of the centraliser attached to an automorphism `α` moves `e`, from the right,
to `α e`. -/
theorem op_autEquivCentralizer_smul (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (α : Aut P) :
    op (P.autEquivCentralizer e α : Γ) • (e : P.TotalSpace) = α.hom.toFun e :=
  P.isQuotientCoveringMap.unop_selfMapEquivCentralizer_smul e (P.autEquivSelfMap α)

/-- The automorphism group of a principal bundle over a path-connected, locally path-connected
base has as many elements as the centraliser of the image of its holonomy. -/
theorem card_aut (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    Nat.card (Aut P) = Nat.card (Subgroup.centralizer (Set.range (P.holonomy e))) :=
  Nat.card_congr (P.autEquivCentralizer e).toEquiv

/-- Two principal bundles over a path-connected, locally path-connected base are isomorphic
exactly when their holonomies, at any points over a common base point, are conjugate. -/
theorem isIsomorphic_iff_conj (P Q : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (e' : Q.proj ⁻¹' {x}) :
    IsIsomorphic P Q ↔ ∃ g : Γ, ∀ γ, Q.holonomy e' γ = g * P.holonomy e γ * g⁻¹ := by
  have key := P.isQuotientCoveringMap.exists_equivariant_iff_conj Q.isQuotientCoveringMap e e'
  constructor
  · rintro ⟨α⟩
    obtain ⟨c, hc⟩ := key.mp ⟨α.hom.toFun, α.hom.continuous_toFun, α.hom.proj_toFun,
      α.hom.map_smul'⟩
    refine ⟨c.unop.unop, fun γ => ?_⟩
    have h := hc γ
    rw [← op_op_holonomy, ← op_op_holonomy] at h
    have h' := congrArg (fun z => z.unop.unop) h
    simp only [unop_op, unop_mul, MulOpposite.unop_inv] at h'
    rw [h']
    group
  · rintro ⟨g, hg⟩
    obtain ⟨φ, hφ, hφp, hφG⟩ := key.mpr ⟨op (op g), fun γ => by
      rw [← op_op_holonomy, ← op_op_holonomy, hg γ]
      simp only [op_mul, MulOpposite.op_inv]
      group⟩
    have := isIso_hom (⟨φ, hφ, hφG, hφp⟩ : P ⟶ Q)
    exact ⟨asIso (⟨φ, hφ, hφG, hφp⟩ : P ⟶ Q)⟩

/-- Over a path-connected, locally path-connected, semilocally simply connected base, every
homomorphism from the fundamental group to `Γ` is the holonomy of a principal `Γ`-bundle. -/
theorem exists_holonomy_eq (hX : SemilocallySimplyConnected X) {x : X}
    (β : FundamentalGroup X x →* Γ) :
    ∃ (P : PrincipalBundleB Γ X) (e : P.proj ⁻¹' {x}), P.holonomy e = β := by
  obtain ⟨E, hE, hA, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Γᵐᵒᵖ)
      ((MulEquiv.opOp Γ).toMonoidHom.comp β) hX
  refine ⟨⟨E, p, hp⟩, e, ?_⟩
  ext γ
  change ((MulEquiv.opOp Γ).symm (hp.fundamentalGroupToMulOpposite e γ)) = β γ
  rw [he]
  rfl

/-- **Classification of principal bundles.** Let `X` be path-connected, locally path-connected
and semilocally simply connected, with base point `x`, and let `s` be a set of homomorphisms
`π₁(X, x) →* Γ` containing exactly one representative of every conjugacy class.  Then there is
a bijection from the isomorphism classes of principal `Γ`-bundles over `X` to `s` which sends
the class of a bundle `P` to a holonomy of `P` at some point of the fibre over `x`. -/
theorem exists_bijective_isoClass_holonomy (hX : SemilocallySimplyConnected X) (x : X)
    (s : Set (FundamentalGroup X x →* Γ))
    (hs : ∀ β : FundamentalGroup X x →* Γ, ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹) :
    ∃ F : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → s, Function.Bijective F ∧
      ∀ P : PrincipalBundleB Γ X, ∃ e : P.proj ⁻¹' {x},
        (F (Quotient.mk (isIsomorphicSetoid _) P) : FundamentalGroup X x →* Γ) =
          P.holonomy e := by
  classical
  -- a bundle and a point of its fibre for every isomorphism class
  let bun : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → PrincipalBundleB Γ X :=
    Quotient.out
  let pt : ∀ c, (bun c).proj ⁻¹' {x} := fun c => Classical.choice ((bun c).nonempty_fiber x)
  -- the representative in `s` of the holonomy of that bundle
  let R : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → s := fun c =>
    ⟨(hs ((bun c).holonomy (pt c))).choose, (hs ((bun c).holonomy (pt c))).choose_spec.1.1⟩
  have hR : ∀ c, ∃ g : Γ, ∀ γ, (R c : FundamentalGroup X x →* Γ) γ =
      g * (bun c).holonomy (pt c) γ * g⁻¹ := fun c =>
    (hs ((bun c).holonomy (pt c))).choose_spec.1.2
  refine ⟨R, ⟨?_, ?_⟩, fun P => ?_⟩
  · intro c c' h
    obtain ⟨g, hg⟩ := hR c
    obtain ⟨g', hg'⟩ := hR c'
    have hiso : IsIsomorphic (bun c) (bun c') := by
      rw [isIsomorphic_iff_conj (bun c) (bun c') (pt c) (pt c')]
      refine ⟨g'⁻¹ * g, fun γ => ?_⟩
      have h1 := hg γ
      have h2 := hg' γ
      rw [h] at h1
      have h3 : (bun c').holonomy (pt c') γ =
          g'⁻¹ * (g * (bun c).holonomy (pt c) γ * g⁻¹) * g' := by
        rw [← h1, h2]
        group
      rw [h3]
      group
    have : (Quotient.mk'' (bun c) : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) =
        Quotient.mk'' (bun c') := Quotient.sound' hiso
    simpa [bun, Quotient.out_eq'] using this
  · rintro ⟨r, hr⟩
    obtain ⟨P, e, hPe⟩ := exists_holonomy_eq hX r
    refine ⟨Quotient.mk'' P, Subtype.ext ?_⟩
    have hiso : IsIsomorphic (bun (Quotient.mk'' P)) P :=
      Quotient.mk_out (s := isIsomorphicSetoid _) P
    obtain ⟨g, hg⟩ := (isIsomorphic_iff_conj _ P (pt (Quotient.mk'' P)) e).mp hiso
    obtain ⟨r', -, huniq⟩ := hs ((bun (Quotient.mk'' P)).holonomy (pt (Quotient.mk'' P)))
    have h1 : (R (Quotient.mk'' P) : FundamentalGroup X x →* Γ) = r' :=
      huniq _ ⟨(R (Quotient.mk'' P)).2, hR (Quotient.mk'' P)⟩
    have h2 : r = r' := huniq _ ⟨hr, g, fun γ => by rw [← hPe, hg γ]⟩
    rw [h1]
    exact h2.symm
  · -- the representative is a holonomy of `P` itself, at a suitable point of the fibre
    obtain ⟨g, hg⟩ := hR (Quotient.mk _ P)
    have hiso : IsIsomorphic (bun (Quotient.mk _ P)) P :=
      Quotient.mk_out (s := isIsomorphicSetoid _) P
    obtain ⟨e₀⟩ := P.nonempty_fiber x
    obtain ⟨g', hg'⟩ := (isIsomorphic_iff_conj _ P (pt (Quotient.mk _ P)) e₀).mp hiso
    refine ⟨⟨op (g * g'⁻¹)⁻¹ • (e₀ : P.TotalSpace),
      (P.isQuotientCoveringMap.map_smul (op (g * g'⁻¹)⁻¹)).trans e₀.2⟩, ?_⟩
    ext γ
    rw [holonomy_smul, hg γ, hg' γ]
    group

/-- The classification of principal bundles, with the number of automorphisms: the bijection
from isomorphism classes to a set `s` of conjugacy representatives of homomorphisms
`π₁(X, x) →* Γ` sends the class of `P` to a homomorphism whose image has a centraliser with as
many elements as `P` has automorphisms. -/
theorem exists_bijective_isoClass (hX : SemilocallySimplyConnected X) (x : X)
    (s : Set (FundamentalGroup X x →* Γ))
    (hs : ∀ β : FundamentalGroup X x →* Γ, ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹) :
    ∃ F : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → s, Function.Bijective F ∧
      ∀ P : PrincipalBundleB Γ X, Nat.card (Aut P) =
        Nat.card (Subgroup.centralizer (Set.range
          (F (Quotient.mk (isIsomorphicSetoid _) P) : FundamentalGroup X x →* Γ))) := by
  obtain ⟨F, hF, hhol⟩ := exists_bijective_isoClass_holonomy hX x s hs
  refine ⟨F, hF, fun P => ?_⟩
  obtain ⟨e, he⟩ := hhol P
  rw [he, P.card_aut e]

/-- **Sums over isomorphism classes.** Let `X` be path-connected, locally path-connected and
semilocally simply connected, with base point `x`, and let `s` be a set of homomorphisms
`π₁(X, x) →* Γ` containing exactly one representative of every conjugacy class.  If a function
`F` on the isomorphism classes of principal `Γ`-bundles is given on the class of `P` by a
function `W` of the holonomy of `P` at the points over `x`, then the sum of `F` over all
classes is the sum of `W` over `s`. -/
theorem finsum_isoClass_eq_finsum_mem {A : Type*} [AddCommMonoid A]
    (hX : SemilocallySimplyConnected X) (x : X) (s : Set (FundamentalGroup X x →* Γ))
    (hs : ∀ β : FundamentalGroup X x →* Γ, ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹)
    (F : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → A)
    (W : (FundamentalGroup X x →* Γ) → A)
    (hF : ∀ (P : PrincipalBundleB Γ X) (e : P.proj ⁻¹' {x}),
      F (Quotient.mk (isIsomorphicSetoid _) P) = W (P.holonomy e)) :
    ∑ᶠ c, F c = ∑ᶠ r ∈ s, W r := by
  obtain ⟨R, hR, hhol⟩ := exists_bijective_isoClass_holonomy hX x s hs
  rw [← finsum_set_coe_eq_finsum_mem]
  refine finsum_eq_of_bijective R hR fun c => ?_
  induction c using Quotient.inductionOn with | h P =>
  obtain ⟨e, he⟩ := hhol P
  rw [he]
  exact hF P e

/-- **Isomorphism classes of principal bundles and conjugacy classes of homomorphisms.** Over a
path-connected, locally path-connected and semilocally simply connected space with base point
`x`, sending a principal `Γ`-bundle to the conjugacy class of its holonomy is a bijection from
the isomorphism classes of bundles to the orbits of `Γ` acting by conjugation on the
homomorphisms `π₁(X, x) →* Γ`. -/
noncomputable def isoClassEquivConjClass (hX : SemilocallySimplyConnected X) (x : X) :
    Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) ≃
      @MulAction.orbitRel.Quotient Γ (FundamentalGroup X x →* Γ) _
        (MonoidHom.conjMulAction (FundamentalGroup X x) Γ) := by
  classical
  letI := MonoidHom.conjMulAction (FundamentalGroup X x) Γ
  let pt : ∀ P : PrincipalBundleB Γ X, P.proj ⁻¹' {x} := fun P => (P.nonempty_fiber x).some
  refine Equiv.ofBijective
    (Quotient.lift (fun P : PrincipalBundleB Γ X =>
      (Quotient.mk'' (P.holonomy (pt P)) : MulAction.orbitRel.Quotient Γ _)) ?_) ⟨?_, ?_⟩
  · intro P Q hPQ
    obtain ⟨g, hg⟩ := (P.isIsomorphic_iff_conj Q (pt P) (pt Q)).mp hPQ
    refine (Quotient.sound' ?_).symm
    exact (MonoidHom.mem_orbit_conjMulAction_iff _ _).mpr ⟨g, hg⟩
  · intro c c'
    induction c using Quotient.inductionOn with | h P =>
    induction c' using Quotient.inductionOn with | h Q =>
    intro h
    have h' := Quotient.exact' h
    obtain ⟨g, hg⟩ := (MonoidHom.mem_orbit_conjMulAction_iff _ _).mp h'
    exact Quotient.sound (((Q.isIsomorphic_iff_conj P (pt Q) (pt P)).mpr ⟨g, hg⟩).map Iso.symm)
  · intro ω
    induction ω using Quotient.inductionOn' with | h β =>
    obtain ⟨P, e, he⟩ := exists_holonomy_eq hX β
    refine ⟨Quotient.mk _ P, ?_⟩
    obtain ⟨g, hg⟩ := P.holonomy_conj (pt P) e
    refine Quotient.sound' ?_
    rw [← he]
    exact (MonoidHom.mem_orbit_conjMulAction_iff _ _).mpr ⟨g⁻¹, fun γ => by rw [hg γ]; group⟩

/-- The bijection `isoClassEquivConjClass` sends the class of a bundle to the conjugacy class of
its holonomy at any point of the fibre over the base point. -/
theorem isoClassEquivConjClass_mk (hX : SemilocallySimplyConnected X) (x : X)
    (P : PrincipalBundleB Γ X) (e : P.proj ⁻¹' {x}) :
    isoClassEquivConjClass hX x (Quotient.mk _ P) =
      (Quotient.mk'' (P.holonomy e) : @MulAction.orbitRel.Quotient Γ
        (FundamentalGroup X x →* Γ) _ (MonoidHom.conjMulAction (FundamentalGroup X x) Γ)) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup X x) Γ
  obtain ⟨g, hg⟩ := P.holonomy_conj e (P.nonempty_fiber x).some
  refine Quotient.sound' ?_
  exact (MonoidHom.mem_orbit_conjMulAction_iff _ _).mpr ⟨g, hg⟩

end Classification

end PrincipalBundleB

end FiniteGauge
