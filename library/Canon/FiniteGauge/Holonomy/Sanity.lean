/-
Tests for the holonomy of a principal bundle with discrete structure group.
-/
import Canon.FiniteGauge.Holonomy
import Canon.FiniteGauge.PrincipalBundle.Sanity
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Lemmas.FiniteGauge.Sections
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Surface.AntipodalQuotient

namespace FiniteGauge

universe u v

namespace PrincipalBundleB

open CategoryTheory MulOpposite Topology unitInterval

section Lifts

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The defining property, on any lift: if a path `L` in the total space starts at `e` and lies
over the loop `γ`, then it ends at `e` moved by the holonomy of the class of `γ`. -/
theorem op_holonomy_smul_eq_of_lift (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (γ : Path x x) {L : I → P.TotalSpace} (hL : Continuous L) (hLγ : ∀ t, P.proj (L t) = γ t)
    (hL0 : L 0 = e) :
    op (P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) •
      (e : P.TotalSpace) = L 1 :=
  (P.op_holonomy_smul e _).trans
    (P.isQuotientCoveringMap.isCoveringMap.monodromy_mk_eq_of_lift γ e hL hLγ hL0)

/-- The action being free, the end point of a lift determines the holonomy: it is `h` exactly
when the lift from `e` ends at `e` moved by `h`. -/
theorem holonomy_eq_iff_of_lift (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (γ : Path x x) {L : I → P.TotalSpace} (hL : Continuous L) (hLγ : ∀ t, P.proj (L t) = γ t)
    (hL0 : L 0 = e) (h : Γ) :
    P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = h ↔
      L 1 = op h • (e : P.TotalSpace) := by
  rw [← P.op_holonomy_smul_eq_of_lift e γ hL hLγ hL0]
  constructor
  · intro h1
    rw [h1]
  · intro h1
    have := P.isQuotientCoveringMap.isCancelSMul
    exact op_injective (IsCancelSMul.right_cancel _ _ _ h1)

/-- A loop whose lift from `e` closes up has trivial holonomy at `e`. -/
theorem holonomy_eq_one_of_lift (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (γ : Path x x) {L : I → P.TotalSpace} (hL : Continuous L) (hLγ : ∀ t, P.proj (L t) = γ t)
    (hL0 : L 0 = e) (hL1 : L 1 = e) :
    P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  rw [P.holonomy_eq_iff_of_lift e γ hL hLγ hL0, hL1, op_one, one_smul]

/-- The holonomy of the constant loop is trivial. -/
theorem holonomy_refl (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))) = 1 :=
  map_one (P.holonomy e)

/-- Products: the holonomy of the loop `q` followed by the loop `p` is the product of the
holonomy of `p` and the holonomy of `q`, in this order. -/
theorem holonomy_trans (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (p q : Path x x) :
    P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.trans p))) =
      P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) *
        P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) :=
  map_mul (P.holonomy e) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))

/-- The holonomy of the reversed loop is the inverse. -/
theorem holonomy_symm (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) (p : Path x x) :
    P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p.symm)) =
      (P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))⁻¹ :=
  map_inv (P.holonomy e) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))

/-- Change of base point: if a path `L` in the total space starts at `e` and lies over a path
`q` of the base from `x` to `y`, then the holonomy at the end point of `L` is the holonomy at
`e` carried along `q`: the class of a loop `γ` at `x`, moved to the loop at `y` that runs back
along `q`, around `γ` and again along `q`, has at the end point of `L` the holonomy of `γ` at
`e`. -/
theorem holonomy_mulEquivOfPath_of_lift (P : PrincipalBundleB Γ X) {x y : X} (q : Path x y)
    (e : P.proj ⁻¹' {x}) {L : I → P.TotalSpace} (hL : Continuous L)
    (hLq : ∀ t, P.proj (L t) = q t) (hL0 : L 0 = e) (γ : FundamentalGroup X x) :
    P.holonomy ⟨L 1, (hLq 1).trans q.target⟩
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ) = P.holonomy e γ := by
  have cov := P.isQuotientCoveringMap.isCoveringMap
  have he' : cov.monodromy (Path.Homotopic.Quotient.mk q) e =
      ⟨L 1, (hLq 1).trans q.target⟩ :=
    Subtype.ext (cov.monodromy_mk_eq_of_lift q e hL hLq hL0)
  have hsymm : cov.monodromy (Path.Homotopic.Quotient.mk q).symm
      ⟨L 1, (hLq 1).trans q.target⟩ = e := by
    rw [← he', ← cov.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
      cov.monodromy_refl]
    rfl
  apply op_injective
  apply op_injective
  rw [op_op_holonomy, op_op_holonomy,
    IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
  change _ = (cov.monodromy ((Path.Homotopic.Quotient.mk q).symm.trans
    ((FundamentalGroup.toPath γ).trans (Path.Homotopic.Quotient.mk q))) _ : P.TotalSpace)
  rw [cov.monodromy_trans_apply, cov.monodromy_trans_apply, hsymm]
  have hγ : cov.monodromy (FundamentalGroup.toPath γ) e =
      ⟨(P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e γ).unop • (e : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans e.2⟩ :=
    Subtype.ext P.isQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul.symm
  rw [hγ, P.isQuotientCoveringMap.monodromy_smul, he']

end Lifts

section Properties

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- Moving the point of the fibre by a group element `g` conjugates the holonomy by `g⁻¹`: a
bundle determines its holonomy only up to conjugation. -/
theorem holonomy_op_smul (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) (g : Γ)
    (γ : FundamentalGroup X x) :
    P.holonomy ⟨op g • (e : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul (op g)).trans e.2⟩ γ =
      g⁻¹ * P.holonomy e γ * g :=
  P.holonomy_smul e g γ

/-- A morphism of principal bundles carries a point of a fibre to a point with the same
holonomy. -/
theorem holonomy_hom_apply {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) {x : X}
    (e : P.proj ⁻¹' {x}) :
    Q.holonomy ⟨f.toFun e, (f.proj_toFun e).trans e.2⟩ = P.holonomy e :=
  holonomy_eq_of_hom f e

/-- Over a path-connected, locally path-connected base, two bundles are isomorphic exactly when
their holonomies at points over one base point are conjugate. -/
theorem isIsomorphic_iff_exists_holonomy_eq_conj [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (P Q : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (e' : Q.proj ⁻¹' {x}) :
    IsIsomorphic P Q ↔ ∃ g : Γ, ∀ γ, Q.holonomy e' γ = g * P.holonomy e γ * g⁻¹ :=
  P.isIsomorphic_iff_conj Q e e'

/-- The arrows of the groupoid of bundles in terms of the holonomy: over a path-connected,
locally path-connected base, a morphism from `P` to `Q` sending the point `e` to the point `e'`
moved by `g` exists exactly when the holonomy of `Q` at `e'` is the conjugate by `g` of the
holonomy of `P` at `e`; it is then unique. -/
theorem existsUnique_hom_apply_eq_op_smul_iff [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (P Q : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (e' : Q.proj ⁻¹' {x}) (g : Γ) :
    (∃! φ : P ⟶ Q, φ.toFun e = op g • (e' : Q.TotalSpace)) ↔
      ∀ γ, Q.holonomy e' γ = g * P.holonomy e γ * g⁻¹ := by
  rw [← exists_hom_apply_eq_smul_iff P Q e e' g]
  constructor
  · rintro ⟨φ, hφ, -⟩
    exact ⟨φ, hφ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, hφ, fun ψ hψ => hom_ext_of_apply_eq ψ φ (e : P.TotalSpace) (hψ.trans hφ.symm)⟩

/-- Over a path-connected, locally path-connected base, the automorphism group of a bundle is
isomorphic to the centraliser of the image of its holonomy. -/
theorem nonempty_aut_mulEquiv_centralizer_range_holonomy [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    Nonempty (Aut P ≃* Subgroup.centralizer (Set.range (P.holonomy e))) :=
  ⟨P.autEquivCentralizer e⟩

/-- Over a connected manifold every homomorphism from the fundamental group to `Γ` is the
holonomy of a principal `Γ`-bundle at some point of the fibre. -/
theorem exists_bundle_holonomy_eq (n : ℕ) [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {x : X} (ρ : FundamentalGroup X x →* Γ) :
    ∃ (P : PrincipalBundleB Γ X) (e : P.proj ⁻¹' {x}), P.holonomy e = ρ :=
  exists_holonomy_eq_of_chartedSpace n ρ

/-- The identification of the isomorphism classes of bundles with the homomorphisms up to
conjugation, through the holonomy: over a connected manifold with base point `x`, for every set
`s` of homomorphisms from the fundamental group at `x` to `Γ` containing exactly one member of
each conjugacy class, there is a bijection from the isomorphism classes of principal
`Γ`-bundles to `s` sending the class of a bundle to a holonomy of this bundle. -/
theorem exists_bijective_isoClass_holonomy_of_manifold (n : ℕ) [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x : X) (s : Set (FundamentalGroup X x →* Γ))
    (hs : ∀ β : FundamentalGroup X x →* Γ, ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹) :
    ∃ F : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → s, Function.Bijective F ∧
      ∀ P : PrincipalBundleB Γ X, ∃ e : P.proj ⁻¹' {x},
        (F (Quotient.mk (isIsomorphicSetoid _) P) : FundamentalGroup X x →* Γ) =
          P.holonomy e := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact exists_bijective_isoClass_holonomy
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin n)) X) x s hs

/-- If the total space is path-connected, the holonomy is surjective: the bundle is then the
quotient of a connected covering by its full group of deck transformations. -/
theorem holonomy_surjective_of_pathConnectedSpace (P : PrincipalBundleB Γ X)
    [PathConnectedSpace P.TotalSpace] {x : X} (e : P.proj ⁻¹' {x}) :
    Function.Surjective (P.holonomy e) := fun h => by
  obtain ⟨γ, hγ⟩ := P.isQuotientCoveringMap.fundamentalGroupToMulOpposite_surjective e (op (op h))
  exact ⟨γ, op_injective (op_injective ((P.op_op_holonomy e γ).trans hγ))⟩

/-- If the total space is simply connected, the holonomy is an isomorphism from the fundamental
group of the base onto the structure group. -/
theorem holonomy_bijective_of_simplyConnectedSpace (P : PrincipalBundleB Γ X)
    [SimplyConnectedSpace P.TotalSpace] {x : X} (e : P.proj ⁻¹' {x}) :
    Function.Bijective (P.holonomy e) := by
  refine ⟨fun γ γ' h => ?_, P.holonomy_surjective_of_pathConnectedSpace e⟩
  apply P.isQuotientCoveringMap.fundamentalGroupToMulOpposite_injective e
  rw [← P.op_op_holonomy e γ, ← P.op_op_holonomy e γ', h]

end Properties

section Values

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The trivial bundle has trivial holonomy at every point: the lift of a loop `γ` from the
point `(x, g)` is `t ↦ (γ t, g)`, which closes up. -/
theorem holonomy_trivial {x : X} (e : (trivial Γ X).proj ⁻¹' {x}) :
    (trivial Γ X).holonomy e = 1 := by
  ext γ
  induction γ using Quotient.inductionOn with
  | h γ =>
    let _ : TopologicalSpace Γ := ⊥
    let a : X × Γ := e.1
    have h0 : a.1 = x := e.2
    have hcont : Continuous fun t : I => (((γ t, a.2) : X × Γ) : (trivial Γ X).TotalSpace) :=
      γ.continuous.prodMk continuous_const
    refine (trivial Γ X).holonomy_eq_one_of_lift e γ hcont (fun t => rfl) ?_ ?_
    · exact Prod.ext (by rw [γ.source, h0]) rfl
    · exact Prod.ext (by rw [γ.target, h0]) rfl

/-- The point of the double cover of the circle at which holonomies are taken below: the class
of `0`, which lies over the class of `0`. -/
noncomputable def circleDoubleCoverZero :
    circleDoubleCover.proj ⁻¹' {((0 : ℝ) : AddCircle (1 : ℝ))} :=
  ⟨((0 : ℝ) : AddCircle (1 : ℝ)), by
    change (2 : ℕ) • ((0 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_nsmul, nsmul_zero]⟩

/-- A value: on the connected double cover `x ↦ 2 • x` of the circle `ℝ/ℤ`, the loop
`t ↦ k * t`, which winds `k` times around the circle, has holonomy the `k`-th power of the half
turn: its lift from the class of `0` is `t ↦ k * t / 2`, ending at the class of `k / 2`. -/
theorem holonomy_circleDoubleCover_loop (k : ℤ) :
    circleDoubleCover.holonomy circleDoubleCoverZero
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop 1 0 k))) =
      circleHalf ^ k := by
  let L : I → circleDoubleCover.TotalSpace :=
    fun t => (((k * (t : ℝ) / 2 : ℝ)) : AddCircle (1 : ℝ))
  have hL : Continuous L := (AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)
  have hLγ : ∀ t, circleDoubleCover.proj (L t) = AddCircle.loop 1 0 k t := by
    intro t
    change (2 : ℕ) • (((k * (t : ℝ) / 2 : ℝ)) : AddCircle (1 : ℝ)) =
      ((0 + k * (t : ℝ) * 1 : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hL0 : L 0 = circleDoubleCoverZero := by
    change (((k * ((0 : I) : ℝ) / 2 : ℝ)) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
    simp
  rw [circleDoubleCover.holonomy_eq_iff_of_lift circleDoubleCoverZero (AddCircle.loop 1 0 k) hL
    hLγ hL0]
  change (((k * ((1 : I) : ℝ) / 2 : ℝ)) : AddCircle (1 : ℝ)) =
    ((Multiplicative.toAdd (circleHalf ^ k) : (nsmulAddMonoidHom (α := AddCircle (1 : ℝ)) 2).ker) :
      AddCircle (1 : ℝ)) + ((0 : ℝ) : AddCircle (1 : ℝ))
  rw [toAdd_zpow, AddSubgroup.coe_zsmul]
  change (((k * ((1 : I) : ℝ) / 2 : ℝ)) : AddCircle (1 : ℝ)) =
    k • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((0 : ℝ) : AddCircle (1 : ℝ))
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add]
  congr 1
  simp only [Set.Icc.coe_one, zsmul_eq_mul]
  ring

/-- The loop running once around the circle has non-trivial holonomy on the double cover,
unlike on the trivial bundle. -/
theorem holonomy_circleDoubleCover_loop_one_ne_one :
    circleDoubleCover.holonomy circleDoubleCoverZero
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop 1 0 1))) ≠ 1 := by
  rw [holonomy_circleDoubleCover_loop, zpow_one]
  exact circleHalf_ne_one

/-- Non-example: the trivial homomorphism is not the holonomy of the double cover of the circle
at any point of the fibre over the class of `0`, although it is the holonomy of the trivial
bundle at every point. -/
theorem holonomy_circleDoubleCover_ne_one
    (e : circleDoubleCover.proj ⁻¹' {((0 : ℝ) : AddCircle (1 : ℝ))}) :
    circleDoubleCover.holonomy e ≠ 1 := by
  intro h
  obtain ⟨g, hg⟩ := circleDoubleCover.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
    (e.2.trans circleDoubleCoverZero.2.symm)
  have he : e = ⟨op g.unop • (circleDoubleCoverZero : circleDoubleCover.TotalSpace),
      (circleDoubleCover.isQuotientCoveringMap.map_smul (op g.unop)).trans
        circleDoubleCoverZero.2⟩ :=
    Subtype.ext hg.symm
  have h1 := circleDoubleCover.holonomy_op_smul circleDoubleCoverZero g.unop
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop 1 0 1)))
  rw [← he, h, MonoidHom.one_apply] at h1
  refine holonomy_circleDoubleCover_loop_one_ne_one ?_
  have h2 := congrArg (fun a => g.unop * a * g.unop⁻¹) h1
  simpa [mul_assoc] using h2.symm

/-- Non-example: the holonomy of the double cover of the circle is not injective, so the
holonomy of a bundle is not an identification of the fundamental group with the structure
group: the loop running twice around the circle has trivial holonomy, though its class is not
trivial. -/
theorem not_injective_holonomy_circleDoubleCover :
    ¬ Function.Injective (circleDoubleCover.holonomy circleDoubleCoverZero) := by
  intro hinj
  have h2 : circleHalf ^ (2 : ℤ) = 1 := by
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    change (2 : ℤ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop 1 0 2)) = 1 :=
    hinj (by rw [holonomy_circleDoubleCover_loop, h2, map_one])
  have h3 := AddCircle.fundamentalGroupEquiv_loop 1 0 2
  rw [h1, map_one] at h3
  have : (0 : ℤ) = 2 := congrArg Multiplicative.toAdd h3
  exact absurd this (by decide)

/-- Some principal bundle has a non-trivial holonomy. -/
theorem exists_holonomy_ne_one :
    ∃ (Γ : Type) (_ : Group Γ) (X : Type) (_ : TopologicalSpace X) (P : PrincipalBundleB Γ X)
      (x : X) (e : P.proj ⁻¹' {x}) (γ : FundamentalGroup X x), P.holonomy e γ ≠ 1 :=
  ⟨_, _, _, _, circleDoubleCover, _, circleDoubleCoverZero, _,
    holonomy_circleDoubleCover_loop_one_ne_one⟩

end Values

section ProjectiveSpace

/-- The relation on the unit sphere of `ℝ⁴` that identifies every point with its antipode. -/
def antipodalSetoid : Setoid (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  r v w := w = v ∨ w = -v
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {v w} h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by rw [h, neg_neg])
      trans := fun {u v w} h1 h2 => by
        rcases h1 with rfl | rfl
        · exact h2
        · rcases h2 with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (neg_neg u) }

/-- Real projective space of dimension three: the quotient of the unit sphere of `ℝ⁴` by the
antipodal map. -/
abbrev ProjectiveSpace3 : Type :=
  Quotient antipodalSetoid

/-- The antipodal bundle: the unit sphere of `ℝ⁴` over real projective space of dimension
three, a principal bundle for the group `{1, -1}` of the real numbers of absolute value one,
which acts on the sphere by multiplication. -/
noncomputable def antipodalBundle :
    PrincipalBundleB (Metric.sphere (0 : ℝ) 1) ProjectiveSpace3 :=
  @PrincipalBundleB.mk (Metric.sphere (0 : ℝ) 1) _ ProjectiveSpace3 _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) _
    (MulAction.compHom (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (MulOpposite.opMulEquiv (M := Metric.sphere (0 : ℝ) 1)).symm.toMonoidHom)
    (Quotient.mk antipodalSetoid)
    ((Surface.isQuotientCoveringMap_of_antipodal isQuotientMap_quotient_mk'
      (fun _ _ => Quotient.eq (r := antipodalSetoid))).comp_mulEquiv _)

/-- An example over a closed 3-manifold, with a finite group: the holonomy of the antipodal
bundle, at any point, is an isomorphism from the fundamental group of real projective space of
dimension three onto the group `{1, -1}`, the sphere being simply connected. -/
theorem holonomy_antipodalBundle_bijective {x : ProjectiveSpace3}
    (e : antipodalBundle.proj ⁻¹' {x}) : Function.Bijective (antipodalBundle.holonomy e) := by
  have : SimplyConnectedSpace antipodalBundle.TotalSpace :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact antipodalBundle.holonomy_bijective_of_simplyConnectedSpace e

/-- A value over this 3-manifold: for every point `v` of the sphere and every path `L` on the
sphere from `v` to its antipode `-v`, the image of `L` in projective space is a loop, and the
holonomy of its class at `v` is `-1`. -/
theorem holonomy_antipodalBundle_of_path (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (L : Path v (-v)) :
    antipodalBundle.holonomy (x := Quotient.mk antipodalSetoid v) ⟨v, rfl⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((L.map (f := Quotient.mk antipodalSetoid) continuous_quotient_mk').cast rfl
            (Quotient.sound (Or.inr rfl))))) = -1 := by
  rw [antipodalBundle.holonomy_eq_iff_of_lift (x := Quotient.mk antipodalSetoid v) ⟨v, rfl⟩ _
    (L := fun t => (L t : antipodalBundle.TotalSpace)) L.continuous (fun t => rfl) L.source]
  change L 1 = (-1 : Metric.sphere (0 : ℝ) 1) • v
  rw [L.target]
  apply Subtype.ext
  change -(v : EuclideanSpace ℝ (Fin 4)) =
    ((-1 : Metric.sphere (0 : ℝ) 1) : ℝ) • (v : EuclideanSpace ℝ (Fin 4))
  rw [coe_neg_sphere, Metric.unitSphere.coe_one, neg_one_smul]

end ProjectiveSpace

section Circle

variable {Γ : Type v} [Group Γ]

/-- A homomorphism from the fundamental group of the circle is determined by its value on the
class of the loop running once around the circle. -/
theorem monoidHom_eq_of_apply_circle_loop_eq
    {ρ ρ' : FundamentalGroup Circle (Circle.exp 0) →* Γ}
    (h : ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))) =
      ρ' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))) :
    ρ = ρ' := by
  have hgen : ∀ γ : FundamentalGroup Circle (Circle.exp 0), ∃ k : ℤ,
      γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) ^ k := by
    intro γ
    refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv (Circle.exp 0) γ),
      (Circle.fundamentalGroupEquiv (Circle.exp 0)).injective ?_⟩
    rw [map_zpow, Circle.fundamentalGroupEquiv_loop, ← ofAdd_zsmul, smul_eq_mul, mul_one,
      ofAdd_toAdd]
  ext γ
  obtain ⟨k, rfl⟩ := hgen γ
  rw [map_zpow, map_zpow, h]

/-- The holonomy map of bundles with a base point over the circle: two principal bundles over
the circle with points over the base point are related by a morphism preserving these points,
which is then unique, exactly when the loop running once around the circle has the same
holonomy at the two points. -/
theorem existsUnique_hom_apply_eq_iff_holonomy_circle_loop_eq (P Q : PrincipalBundleB Γ Circle)
    (e : P.proj ⁻¹' {Circle.exp 0}) (e' : Q.proj ⁻¹' {Circle.exp 0}) :
    (∃! φ : P ⟶ Q, φ.toFun e = e') ↔
      P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))) =
        Q.holonomy e'
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))) := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  rw [existsUnique_hom_apply_eq_iff P Q e e']
  exact ⟨fun h => by rw [h], monoidHom_eq_of_apply_circle_loop_eq⟩

/-- Every element of the group is the holonomy, around the circle, of some principal bundle
over the circle with a point over the base point. -/
theorem exists_holonomy_circle_loop_eq (g : Γ) :
    ∃ (P : PrincipalBundleB Γ Circle) (e : P.proj ⁻¹' {Circle.exp 0}),
      P.holonomy e
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))) = g := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨P, e, he⟩ := exists_holonomy_eq
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1)) Circle)
    ((zpowersHom Γ g).comp (Circle.fundamentalGroupEquiv (Circle.exp 0)).toMonoidHom)
  refine ⟨P, e, ?_⟩
  rw [he, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Circle.fundamentalGroupEquiv_loop,
    zpowersHom_apply, toAdd_ofAdd, zpow_one]

end Circle

end PrincipalBundleB

end FiniteGauge
