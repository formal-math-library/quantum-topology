/-
Boundary quotients of pieces that are virtually boundary.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Piece
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.BoundaryIndex
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Separation

/-!
# Pieces with a boundary group of finite index

A piece with a boundary group of finite index is the product of the torus with the interval,
where every boundary group is the whole group, or it has connected boundary whose groups have
index two.  In both cases the boundary groups are one normal free abelian subgroup of rank two,
and its powers by an exponent are kernels of finite quotients that meet it in these powers.

## Main results

* `Group.hasPairPowerQuotients_of_normal_eq`: the algebra.
* `NormalSurfaces.TorusUniqueness.IsVirtuallyBoundary.hasBoundaryQuotients`: the pieces.
-/

open Set Topology Filter FundamentalGroup
open scoped unitInterval

noncomputable section

/-- A group with a normal free abelian subgroup of rank two and finite index has pair quotients
for every family all of whose members are that subgroup. -/
theorem Group.hasPairPowerQuotients_of_normal_eq {H : Type*} [Group H] {J : Type*}
    {P : J → Subgroup H} (E : Subgroup H) [E.Normal] [E.FiniteIndex]
    (f : E ≃* Multiplicative (ℤ × ℤ)) (hP : ∀ j, P j = E) : Group.HasPairPowerQuotients P := by
  classical
  intro S T hS hT
  -- elements of `E` other than one stop being powers
  let size : H → ℕ := fun s => if h : s ∈ E then
    (f ⟨s, h⟩).toAdd.1.natAbs + (f ⟨s, h⟩).toAdd.2.natAbs else 0
  refine Nat.eventually_primePairs.2 ⟨S.sup size + 1, fun q hq hNq => ⟨0, fun p hp _ => ?_⟩⟩
  set n := q * p
  have hn : S.sup size < n := lt_of_lt_of_le hNq (Nat.le_mul_of_pos_right q hp.pos)
  have : NeZero n := ⟨by omega⟩
  let red : E →* Multiplicative (ZMod n × ZMod n) :=
    (AddMonoidHom.toMultiplicative
      ((Int.castAddHom (ZMod n)).prodMap (Int.castAddHom (ZMod n)))).comp f.toMonoidHom
  have hker : ∀ u : E, red u = 1 ↔ ∃ y : E, y ^ n = u := fun u => by
    constructor
    · intro h
      have h' := congrArg Multiplicative.toAdd h
      obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 (congrArg Prod.fst h')
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 (congrArg Prod.snd h')
      refine ⟨f.symm (Multiplicative.ofAdd (a, b)), f.injective ?_⟩
      rw [map_pow, MulEquiv.apply_symm_apply, ← ofAdd_nsmul]
      refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_)
      · rw [toAdd_ofAdd, Prod.smul_fst, nsmul_eq_mul]
        exact ha.symm
      · rw [toAdd_ofAdd, Prod.smul_snd, nsmul_eq_mul]
        exact hb.symm
    · rintro ⟨y, rfl⟩
      rw [map_pow]
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_pow, toAdd_one]
      ext <;> simp
  let K := red.ker.map E.subtype
  have hmem : ∀ x, x ∈ K ↔ ∃ y ∈ E, y ^ n = x := fun x => by
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨y, rfl⟩ := (hker u).1 hu
      exact ⟨y, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩ ^ n, (hker _).2 ⟨_, rfl⟩, rfl⟩
  have hKE : K ≤ E := Subgroup.map_subtype_le _
  refine ⟨K, ⟨fun x hx g => ?_⟩, ?_, fun j x _ => by rw [hP]; exact hmem x, fun s hs hsK => ?_,
    fun t ht htK => hT t ht ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (hmem x).1 hx
    exact (hmem _).2 ⟨g * y * g⁻¹, Subgroup.Normal.conj_mem inferInstance y hy g, conj_pow⟩
  · refine ⟨?_⟩
    show (red.ker.map E.subtype).index ≠ 0
    rw [Subgroup.index_map, MonoidHom.ker_eq_bot_iff _ |>.2 E.subtype_injective, sup_bot_eq,
      Subgroup.range_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  · obtain ⟨y, hy, rfl⟩ := (hmem s).1 hsK
    have hyn := E.pow_mem hy n
    have hle : size (y ^ n) < n := (Finset.le_sup hs).trans_lt hn
    simp only [size, dif_pos hyn] at hle
    rw [show (⟨y ^ n, hyn⟩ : E) = ⟨y, hy⟩ ^ n from rfl, map_pow, toAdd_pow] at hle
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_natCast] at hle
    have h1 : (f ⟨y, hy⟩).toAdd.1.natAbs = 0 := by
      by_contra h
      have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero h)
      omega
    have h2 : (f ⟨y, hy⟩).toAdd.2.natAbs = 0 := by
      by_contra h
      have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero h)
      omega
    have hy1 : (⟨y, hy⟩ : E) = 1 := f.injective (by
      rw [map_one]
      exact Multiplicative.toAdd.injective
        (Prod.ext (Int.natAbs_eq_zero.1 h1) (Int.natAbs_eq_zero.1 h2)))
    have hy1' : y = 1 := congrArg Subtype.val hy1
    exact hS (by simpa [hy1'] using hs)
  · rw [hP] at htK ⊢
    exact (sup_le hKE le_rfl) htK

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- In the thickened torus every boundary group is the whole group. -/
theorem range_eq_top_of_homeomorph_torus_prod (hX : IsToralPiece X)
    (e : X ≃ₜ (Circle × Circle) × I) (a : Canon.manifoldBoundary 3 X) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Canon.manifoldBoundary 3 X, X)) a).range = ⊤ := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have hbd : ∀ z, z ∈ Canon.manifoldBoundary 3 X ↔ (e z).2 = 0 ∨ (e z).2 = 1 := fun z => by
    rw [← hM.boundary_eq_other, ← e.injective.mem_set_image, TopManifold.image_boundary e,
      TopManifold.boundary_torus_prod_unitInterval]
    rfl
  refine eq_top_iff.2 fun g _ => ?_
  induction g using Path.Homotopic.Quotient.ind with | mk w => ?_
  set i := (e a).2
  have hw : ∀ t, e.symm ((e (w t)).1, i) ∈ Canon.manifoldBoundary 3 X := fun t => by
    rw [hbd, e.apply_symm_apply]
    exact (hbd a).1 a.2
  have hend : ∀ t, w t = a → (⟨_, hw t⟩ : Canon.manifoldBoundary 3 X) = a := fun t ht =>
    Subtype.ext (by
      show e.symm ((e (w t)).1, i) = a
      rw [ht]
      exact e.symm_apply_apply _)
  let l : Path a a :=
    { toFun := fun t => ⟨_, hw t⟩
      continuous_toFun := (e.symm.continuous.comp
        (((continuous_fst.comp e.continuous).comp w.continuous).prodMk
          continuous_const)).subtype_mk _
      source' := hend 0 w.source
      target' := hend 1 w.target }
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l), ?_⟩
  refine Path.Homotopic.Quotient.eq.2 ?_
  -- slide along the interval
  refine ⟨{
    toFun := fun q => e.symm ((e (w q.2)).1,
      ⟨(1 - (q.1 : ℝ)) * (i : ℝ) + (q.1 : ℝ) * ((e (w q.2)).2 : ℝ),
        (convex_Icc (0 : ℝ) 1) i.2 (e (w q.2)).2.2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)⟩)
    continuous_toFun := by fun_prop
    map_zero_left := fun t => by
      show e.symm _ = e.symm ((e (w t)).1, i)
      congr 2
      exact Subtype.ext (by simp)
    map_one_left := fun t => by
      show e.symm _ = w t
      refine Eq.trans (congrArg e.symm (Prod.ext (y := e (w t)) rfl (Subtype.ext ?_)))
        (e.symm_apply_apply (w t))
      simp
    prop' := fun s t ht => by
      have hwt : w t = a := by
        rcases ht with rfl | rfl
        exacts [w.source, w.target]
      show e.symm _ = e.symm ((e (w t)).1, i)
      congr 2
      exact Subtype.ext (by simp [hwt, i]; ring) }⟩

/-- All boundary groups of a piece that is virtually boundary are one normal subgroup of finite
index. -/
theorem IsVirtuallyBoundary.exists_normal_eq (hX : IsToralPiece X) (h : IsVirtuallyBoundary X)
    (x : X) : ∃ (E : Subgroup (FundamentalGroup X x)) (_ : E.Normal) (_ : E.FiniteIndex),
      Nonempty (E ≃* Multiplicative (ℤ × ℤ)) ∧
        ∀ (a : Canon.manifoldBoundary 3 X) (γ : Path (a : X) x),
          peripheralSubgroupB (Canon.manifoldBoundary 3 X) a γ = E := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := hX.isOrientableManifold.1
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨a₀, ha₀⟩ := hX.boundary_nonempty
  let γ₀ : Path a₀ x := PathConnectedSpace.somePath _ _
  obtain ⟨f⟩ := hX.nonempty_mulEquiv_peripheralSubgroupB rfl ⟨a₀, ha₀⟩ γ₀
  set E := peripheralSubgroupB (Canon.manifoldBoundary 3 X) ⟨a₀, ha₀⟩ γ₀ with hE
  rcases h.product_or_index_eq_two hX with ⟨⟨e⟩⟩ | ⟨hconn, hidx⟩
  · have htop : ∀ (a : Canon.manifoldBoundary 3 X) (γ : Path (a : X) x),
        peripheralSubgroupB (Canon.manifoldBoundary 3 X) a γ = ⊤ := fun a γ => by
      rw [peripheralSubgroupB, range_eq_top_of_homeomorph_torus_prod hX e a]
      exact Subgroup.map_top_of_surjective _ (MulEquiv.surjective _)
    have hEt : E = ⊤ := htop _ _
    exact ⟨E, hEt ▸ inferInstance, hEt ▸ inferInstance, ⟨f⟩,
      fun a γ => (htop a γ).trans hEt.symm⟩
  · have hindex : ∀ (a : Canon.manifoldBoundary 3 X) (γ : Path (a : X) x),
        (peripheralSubgroupB (Canon.manifoldBoundary 3 X) a γ).index = 2 := fun a γ =>
      (Subgroup.index_map_equiv _ (fundamentalGroupMulEquivOfPath γ)).trans (hidx a)
    have hn : E.Normal := Subgroup.normal_of_index_eq_two (hindex _ _)
    have : ConnectedSpace (Canon.manifoldBoundary 3 X) := isConnected_iff_connectedSpace.1 hconn
    have : LocallyPathConnectedSpace (Canon.manifoldBoundary 3 X) :=
      (hM.isClosedTopologicalManifold_boundary
        (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
    have : PathConnectedSpace (Canon.manifoldBoundary 3 X) :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    refine ⟨E, hn, ⟨by rw [hE, hindex]; norm_num⟩, ⟨f⟩, fun a γ => ?_⟩
    let δ : Path (⟨a₀, ha₀⟩ : Canon.manifoldBoundary 3 X) a := PathConnectedSpace.somePath _ _
    rw [← peripheralSubgroup_path_in _ δ γ, peripheralSubgroup_eq_map_conj _ _ γ₀]
    exact Subgroup.normal_iff_map_conj_eq.1 hn _

/-- **Pieces that are virtually boundary have boundary quotients.** -/
theorem IsVirtuallyBoundary.hasBoundaryQuotients (hX : IsToralPiece X) (h : IsVirtuallyBoundary X)
    (x : X) : Manifold3.HasBoundaryQuotients x := by
  obtain ⟨E, hn, hf, ⟨f⟩, hE⟩ := h.exists_normal_eq hX x
  exact Group.hasPairPowerQuotients_of_normal_eq E f fun j =>
    (Manifold3.boundaryGroup_eq_peripheralSubgroupB j).trans (hE _ _)

end NormalSurfaces.TorusUniqueness

end
