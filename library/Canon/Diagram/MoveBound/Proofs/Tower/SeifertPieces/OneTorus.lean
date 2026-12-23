/-
The two kinds of a level with one torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Induction
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Meridian
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Orders
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Commutative
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.SmallBoundary
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberFibre

/-!
# Levels with one torus

A level with one torus is a solid torus or a toral piece.  The group of the first is infinite
cyclic, so with two exceptional orders their least common multiple is one; the second is Seifert
fibred over a disc with two cones, so has two orders whose least common multiple is not one.
Hence two matched levels with one torus are of the same kind, and the map for one torus is that
of two solid tori or that of two cabled pieces.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.toral_or_solidTorus`: the two kinds.
* `LowDimensionalTopology.Tower.IsSeifertLevel.isConnected_frontier_of_solidTorus`: a solid torus has one
  torus.
* `LowDimensionalTopology.Tower.IsSeifertMatched.solidTorus_iff`: matched levels are of one kind.
* `LowDimensionalTopology.Tower.exists_pieces_one_torus`: one torus, from the two bottoms.
-/

open Set Topology Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered
open NormalSurfaces.SeifertClass
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The least positive exponents of elements into the powers of one. -/
def exponentSet {G : Type*} [Group G] (x : G) : Set ℕ :=
  {k | 0 < k ∧ ∃ a : G, a ^ k ∈ Subgroup.zpowers x ∧
    ∀ m, 0 < m → a ^ m ∈ Subgroup.zpowers x → k ≤ m}

/-- In an infinite cyclic group the exponents have least common multiples. -/
theorem lcm_mem_exponentSet_of_cyclic {G : Type*} [Group G] (f : G ≃* Multiplicative ℤ) {x : G}
    (hx : x ≠ 1) {a b : ℕ} (ha : a ∈ exponentSet x) (hb : b ∈ exponentSet x) :
    Nat.lcm a b ∈ exponentSet x := by
  set k : ℤ := (f x).toAdd
  have hk : k ≠ 0 := fun h => hx (f.injective (by
    rw [map_one]
    exact Multiplicative.toAdd.injective h))
  have hmem : ∀ (u : G) (n : ℕ), u ^ n ∈ Subgroup.zpowers x ↔ k ∣ (f u).toAdd * n := fun u n => by
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨j, hj⟩
      have := congrArg (fun v => (f v).toAdd) hj
      simp only [map_zpow, map_pow, toAdd_zpow, toAdd_pow, smul_eq_mul, nsmul_eq_mul] at this
      exact ⟨j, by rw [mul_comm, ← this, mul_comm]⟩
    · rintro ⟨j, hj⟩
      refine ⟨j, f.injective (Multiplicative.toAdd.injective ?_)⟩
      simp only [map_zpow, map_pow, toAdd_zpow, toAdd_pow, smul_eq_mul, nsmul_eq_mul]
      rw [mul_comm, ← hj, mul_comm]
  have hdvd : ∀ n, n ∈ exponentSet x ↔ n ∣ k.natAbs ∧ 0 < n := fun n => by
    constructor
    · rintro ⟨hn, u, hu, hmin⟩
      refine ⟨?_, hn⟩
      set z := (f u).toAdd
      obtain ⟨q, hq⟩ : (Int.gcd k z : ℤ) ∣ z := Int.gcd_dvd_right k z
      obtain ⟨m, hm⟩ : (Int.gcd k z : ℤ) ∣ k := Int.gcd_dvd_left k z
      have hm0 : m.natAbs ≠ 0 := fun h => hk (by rw [hm, Int.natAbs_eq_zero.1 h, mul_zero])
      have hmn : n ≤ m.natAbs := hmin _ (Nat.pos_of_ne_zero hm0) ((hmem _ _).2 (by
        rcases Int.natAbs_eq m with h | h
        · exact ⟨q, by rw [← h]; linear_combination m * hq - q * hm⟩
        · exact ⟨-q, by
            rw [show ((m.natAbs : ℤ)) = -m by omega]
            linear_combination -m * hq + q * hm⟩))
      -- the least exponent divides every other
      have hk' : u ^ k.natAbs ∈ Subgroup.zpowers x :=
        (hmem _ _).2 ((Int.dvd_natAbs.2 dvd_rfl).mul_left _)
      by_contra hne
      have hr : 0 < k.natAbs % n := Nat.pos_of_ne_zero fun h => hne (Nat.dvd_of_mod_eq_zero h)
      refine absurd (hmin _ hr ?_) (not_le.2 (Nat.mod_lt _ hn))
      rw [← Nat.mod_add_div k.natAbs n, pow_add, pow_mul] at hk'
      exact (Subgroup.mul_mem_cancel_right _ (pow_mem hu _)).1 hk'
    · rintro ⟨⟨j, hj⟩, hn⟩
      refine ⟨hn, f.symm (.ofAdd (j : ℤ)), (hmem _ _).2 ?_, fun m hm hmem' => ?_⟩
      · simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]
        exact Int.natAbs_dvd.1 ⟨1, by rw [hj]; push_cast; ring⟩
      · have h := (hmem _ _).1 hmem'
        simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd] at h
        have h' : k.natAbs ∣ j * m := by
          have := Int.natAbs_dvd_natAbs.2 h
          rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
        rw [hj, mul_comm n j] at h'
        exact Nat.le_of_dvd hm (Nat.dvd_of_mul_dvd_mul_left
          (Nat.pos_of_ne_zero fun h0 => hk (Int.natAbs_eq_zero.1 (by simp [hj, h0]))) h')
  obtain ⟨ha, ha0⟩ := (hdvd a).1 ha
  obtain ⟨hb, hb0⟩ := (hdvd b).1 hb
  exact (hdvd _).2 ⟨Nat.lcm_dvd ha hb, Nat.lcm_pos ha0 hb0⟩

/-- Over a disc with two coprime cones the exponents into the powers of a power of the fibre have
not all their least common multiples. -/
theorem exists_lcm_notMem_exponentSet {α : Fin 2 → ℕ} {β : Fin 2 → ℤ} (hα : ∀ i, 2 ≤ α i)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) (hcop : Pairwise fun i k => Nat.Coprime (α i) (α k))
    {q : ℤ} (hq : q ≠ 0) :
    ∃ a b, a ∈ exponentSet ((fibre : BorderedGroup true 0 1 α β) ^ q) ∧
      b ∈ exponentSet ((fibre : BorderedGroup true 0 1 α β) ^ q) ∧
      Nat.lcm a b ∉ exponentSet ((fibre : BorderedGroup true 0 1 α β) ^ q) := by
  obtain ⟨ρ, -, hker, hρ⟩ := exists_toFreeProduct true 0 0 α β
  have hfib : ρ fibre = 1 := MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_zpowers _)
  have hsub : ∀ {a : BorderedGroup true 0 1 α β}, a ∈ Subgroup.zpowers (fibre ^ q) → ρ a = 1 :=
    fun {a} ha => by
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
      rw [map_zpow, map_zpow, hfib, one_zpow, one_zpow]
  have hα0 : ∀ i, 0 < α i := fun i => two_pos.trans_le (hα i)
  -- a root of the fibre at each cone
  have hroot : ∀ i, α i * q.natAbs ∈ exponentSet ((fibre : BorderedGroup true 0 1 α β) ^ q) := by
    intro i
    obtain ⟨t, s, hst⟩ := hco i
    set c : BorderedGroup true 0 1 α β := PresentedGroup.of (some (cone (Fin.castAdd 1 i))) with hc
    have hcp : c ^ α i = fibre ^ (-β i) := by
      simpa [hc, liftWord, coneGen, PresentedGroup.of] using
        (cone_pow_eq (ε := true) (g := 0) (n := 1) (α := α) (β := β) i)
    have hcf : Commute c fibre := by
      refine commute_fibre_of_sign ?_
      rw [hc, sign_of]
      rfl
    set u := c ^ (-s) * fibre ^ t
    have hu : u ^ α i = fibre := by
      rw [(hcf.zpow_zpow _ _).mul_pow, ← zpow_natCast (c ^ _), ← zpow_mul, mul_comm (-s),
        zpow_mul, zpow_natCast, hcp, ← zpow_mul, ← zpow_natCast (fibre ^ t), ← zpow_mul, ← zpow_add]
      conv_rhs => rw [← zpow_one fibre]
      congr 1
      linarith
    have hρc : ρ c = factorUnit (.inl i) := hρ (.inl i)
    have hord : α i ∣ orderOf (ρ u) := by
      have hru : ρ u = ρ c ^ (-s) := by rw [map_mul, map_zpow, map_zpow, hfib, one_zpow, mul_one]
      have hback : ρ c = ρ u ^ (-β i) := by
        have h1 : ρ c ^ (α i : ℤ) = 1 := by
          rw [zpow_natCast, hρc]
          simpa only [orderOf_factorUnit_inl] using
            pow_orderOf_eq_one (factorUnit (.inl i) : FactorProduct true 0 0 α)
        rw [hru, ← zpow_mul, show -s * -β i = 1 + (α i : ℤ) * -t by linarith, zpow_add, zpow_mul,
          h1, one_zpow, mul_one, zpow_one]
      have h := orderOf_dvd_of_mem_zpowers (hback ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers (ρ u))
        (-β i) : ρ c ∈ Subgroup.zpowers (ρ u))
      rwa [hρc, orderOf_factorUnit_inl] at h
    refine ⟨Nat.mul_pos (hα0 i) (Int.natAbs_pos.2 hq), u, ?_, fun m hm hmem => ?_⟩
    · rw [pow_mul, hu, ← zpow_natCast, Subgroup.mem_zpowers_iff]
      rcases Int.natAbs_eq q with h | h
      · exact ⟨1, by rw [zpow_one, ← h]⟩
      · exact ⟨-1, by rw [← zpow_mul]; congr 1; omega⟩
    · obtain ⟨j, hj⟩ := (hord.trans (orderOf_dvd_of_pow_eq_one
        (by rw [← map_pow]; exact hsub hmem)))
      rw [hj, pow_mul, hu, Subgroup.mem_zpowers_iff] at hmem
      obtain ⟨l, hl⟩ := hmem
      rw [← zpow_natCast, ← zpow_mul] at hl
      have hjl : q * l = j := sub_eq_zero.1 (fibre_zpow_eq_one (ε := true) (g := 0) (β := β)
        (fun i => (hα0 i).ne') one_pos (by rw [zpow_sub, hl, mul_inv_cancel]))
      rw [hj]
      refine Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => ?_) ?_)
      · subst h0
        simp at hj
        omega
      · rw [← Int.natAbs_natCast j, ← hjl, Int.natAbs_mul]
        exact dvd_mul_right _ _
  refine ⟨_, _, hroot 0, hroot 1, fun hmem => ?_⟩
  obtain ⟨hpos, a, ha, hmin⟩ := hmem
  set L := Nat.lcm (α 0 * q.natAbs) (α 1 * q.natAbs) with hL
  have hLval : L = α 0 * α 1 * q.natAbs := by
    rw [hL, Nat.lcm_mul_right, (hcop (by decide : (0 : Fin 2) ≠ 1)).lcm_eq_mul]
  have hfin : IsOfFinOrder (ρ a) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨L, hpos, by rw [← map_pow]; exact hsub ha⟩
  obtain ⟨i, hi⟩ : ∃ i, orderOf (ρ a) ∣ α i := by
    rcases exists_dvd_cone_of_isOfFinOrder hfin with h | h
    · exact ⟨0, by rw [h, orderOf_one]; exact one_dvd _⟩
    · exact h
  obtain ⟨j, hj⟩ : a ^ α i ∈ Subgroup.zpowers (fibre : BorderedGroup true 0 1 α β) := by
    rw [← hker, MonoidHom.mem_ker, map_pow]
    exact orderOf_dvd_iff_pow_eq_one.1 hi
  have hle : L ≤ α i * q.natAbs := hmin _ (Nat.mul_pos (hα0 i) (Int.natAbs_pos.2 hq)) (by
    simp only at hj
    rw [pow_mul, ← hj, ← zpow_natCast, ← zpow_mul, Subgroup.mem_zpowers_iff]
    rcases Int.natAbs_eq q with h | h
    · exact ⟨j, by rw [← zpow_mul, ← h, mul_comm]⟩
    · exact ⟨-j, by rw [← zpow_mul]; congr 1; rw [show ((q.natAbs : ℤ)) = -q by omega]; ring⟩)
  have hlt : α i < α 0 * α 1 := by
    have h0 := hα 0
    have h1 := hα 1
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith
  rw [hLval] at hle
  exact absurd (Nat.le_of_mul_le_mul_right hle (Int.natAbs_pos.2 hq)) (not_le.2 hlt)

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- The orders of a level are the exponents at any one point. -/
theorem fibreOrders_eq_exponentSet (hh : IsFibreClass X h) (hX : IsPathConnected X) (x₀ : X) :
    fibreOrders h = exponentSet (h x₀) :=
  Set.ext fun _ => mem_fibreOrders_iff_at hh hX x₀

namespace IsSeifertLevel

variable (hX : IsSeifertLevel t X h)
include hX

/-- A level is path connected. -/
theorem isPathConnected : IsPathConnected X := by
  have := isConnected_iff_connectedSpace.1 hX.isConnected
  exact isPathConnected_iff_pathConnectedSpace.2 hX.isManifold.pathConnectedSpace

/-- The boundary of a level is its frontier. -/
theorem manifoldBoundary_eq : Canon.manifoldBoundary 3 X = Subtype.val ⁻¹' frontier X := by
  rw [← hX.isManifold.boundary_eq_other]
  exact Set.ext fun x =>
    mem_boundary_iff_mem_frontier hX.polyhedron.isCompact.isClosed hX.isManifold x

/-- The frontier of a level that is a solid torus is its boundary torus. -/
theorem mem_frontier_iff_norm (e : X ≃ₜ Canon.SolidTorus) (y : X) :
    (y : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ↔ ‖((e y).2 : ℂ)‖ = 1 := by
  have h1 : y ∈ Canon.manifoldBoundary 3 X ↔
      e y ∈ Canon.manifoldBoundary 3 Canon.SolidTorus := by
    rw [← Canon.image_manifoldBoundary e, e.injective.mem_set_image]
  rw [← Canon.mem_manifoldBoundary_solidTorus_iff, ← h1, hX.manifoldBoundary_eq]
  rfl

/-- The frontier of a level that is a solid torus is connected. -/
theorem isConnected_frontier_of_solidTorus (e : X ≃ₜ Canon.SolidTorus) :
    IsConnected (frontier X) := by
  have hbd : Subtype.val '' Canon.manifoldBoundary 3 X = frontier X := by
    rw [hX.manifoldBoundary_eq, image_preimage_eq_of_subset]
    rw [Subtype.range_coe]
    exact hX.polyhedron.isClosed.frontier_subset
  rw [← hbd, ← Canon.image_manifoldBoundary (n := 3) e.symm]
  refine (IsConnected.image ?_ _ e.symm.continuous.continuousOn).image _
    continuous_subtype_val.continuousOn
  rw [show Canon.manifoldBoundary 3 Canon.SolidTorus = range Canon.SolidTorus.boundaryMap from
    Set.ext fun q => by
      rw [Canon.mem_manifoldBoundary_solidTorus_iff]
      exact ⟨fun hq => ⟨(q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 hq⟩), rfl⟩,
        fun ⟨v, hv⟩ => hv ▸ v.2.norm_coe⟩]
  exact isConnected_range Canon.SolidTorus.continuous_boundaryMap

/-- The boundary of a level with one torus is a torus. -/
theorem exists_boundary_homeomorph (hc : IsConnected (frontier X)) :
    IsConnected (Canon.manifoldBoundary 3 X) ∧
      Nonempty (Canon.manifoldBoundary 3 X ≃ₜ Circle × Circle) := by
  have hsub : frontier X ⊆ X := hX.polyhedron.isCompact.isClosed.frontier_subset
  rw [hX.manifoldBoundary_eq]
  let e : (Subtype.val ⁻¹' frontier X : Set X) ≃ₜ frontier X :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
      (image_preimage_eq_of_subset (by rwa [Subtype.range_coe])))
  have : ConnectedSpace (frontier X) := isConnected_iff_connectedSpace.1 hc
  refine ⟨isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous), ?_⟩
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨T⟩ := hX.tori x hx
  exact ⟨(e.trans (Homeomorph.setCongr
    (hc.isPreconnected.connectedComponentIn hx).symm)).trans T⟩

/-- At a point of the frontier the fibre comes from the boundary. -/
theorem mem_range_boundary (z : Canon.manifoldBoundary 3 X) :
    h z ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) z).range := by
  have hz : ((z : X) : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := hX.manifoldBoundary_eq.subset z.2
  obtain ⟨l, hl, -, hcls⟩ := hX.isFibreClass.exists_loop z hz
  let l' : Path z z := ⟨⟨fun s => ⟨l s, hX.manifoldBoundary_eq.superset (hl s)⟩, by fun_prop⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  exact ⟨fromPath (qmk l'), hcls⟩

/-- The fibre is central. -/
theorem commute_fibreClass (x : X) (a : FundamentalGroup X x) : a * h x = h x * a := by
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  have hn := hX.isFibreClass.natural x x l
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, hl] at hn
  calc a * h x = a * h x * a⁻¹ * a := by group
    _ = h x * a := by rw [show a * h x * a⁻¹ = h x from hn]

/-- **A level with one torus is a toral piece with a fibration, or a solid torus.** -/
theorem toral_or_solidTorus (hc : IsConnected (frontier X)) :
    (IsToralPiece X ∧ Nonempty (Manifold3.SeifertFibration X)) ∨
      Nonempty (X ≃ₜ Canon.SolidTorus) := by
  have hcp := hX.polyhedron.isCompact
  have := isCompact_iff_compactSpace.1 hcp
  have := isConnected_iff_connectedSpace.1 hX.isConnected
  obtain ⟨hb, ⟨T⟩⟩ := hX.exists_boundary_homeomorph hc
  obtain ⟨z, hz⟩ := hb.nonempty
  refine (Chambers.exists_chamberFibre (isOrientableManifold_of_isClosed hcp.isClosed hX.isManifold)
    (hX.isIrreducible.toOther hX.isManifold) hb.nonempty (fun y hy => ⟨(Homeomorph.setCongr
      (hb.isPreconnected.connectedComponentIn hy)).trans T⟩) (h z) (hX.isFibreClass.infinite z)
    ⟨fun v hv a => ?_⟩ fun w => ⟨⟨z, hz⟩, ?_, Path.refl z, ?_⟩).imp_left fun h => ⟨h.1, h.2.1⟩
  · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
    rw [← conj_zpow, hX.commute_fibreClass z a, mul_inv_cancel_right]
    exact zpow_mem (Subgroup.mem_zpowers _) _
  · have : ConnectedSpace (Canon.manifoldBoundary 3 X) := isConnected_iff_connectedSpace.1 hb
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  · refine ⟨h z, hX.mem_range_boundary ⟨z, hz⟩, ?_⟩
    exact FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _

/-- **In a solid torus the orders have their least common multiples.** -/
theorem lcm_mem_fibreOrders (e : X ≃ₜ Canon.SolidTorus) {a b : ℕ} (ha : a ∈ fibreOrders h)
    (hb : b ∈ fibreOrders h) : Nat.lcm a b ∈ fibreOrders h := by
  obtain ⟨x₀⟩ : Nonempty X := hX.isConnected.nonempty.to_subtype
  have : SimplyConnectedSpace Canon.ClosedDisc :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  let f : FundamentalGroup X x₀ ≃* Multiplicative ℤ :=
    (MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph e x₀)).trans
      (FundamentalGroup.circleProdEquiv (e x₀).1 (e x₀).2)
  rw [fibreOrders_eq_exponentSet hX.isFibreClass hX.isPathConnected x₀] at ha hb ⊢
  exact lcm_mem_exponentSet_of_cyclic f
    (fun h1 => hX.isFibreClass.infinite x₀ (by rw [h1]; exact IsOfFinOrder.one)) ha hb

/-- **The group of a toral piece**: a disc with two cones, with the boundary torus the peripheral
subgroup and the fibre of the level a power of the fibre. -/
theorem exists_borderedGroup_fibre (hc : IsConnected (frontier X)) (hT : IsToralPiece X)
    (S : Manifold3.SeifertFibration X) (x₀ : X) :
    ∃ (α : Fin 2 → ℕ) (β : Fin 2 → ℤ) (φ : C(Circle × Circle, X)) (p : Path (φ (1, 1)) x₀)
      (e : FundamentalGroup X x₀ ≃* BorderedGroup true 0 1 α β) (q : ℤ),
      (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      (Pairwise fun i k => Nat.Coprime (α i) (α k)) ∧
      IsClosedEmbedding φ ∧ range φ = TopManifold.boundary 3 X ∧
      ((FundamentalGroup.map φ (1, 1)).range.map
        (fundamentalGroupMulEquivOfPath p).toMonoidHom).map e.toMonoidHom = peripheralSubgroup 0 ∧
      q ≠ 0 ∧ e (h x₀) = fibre ^ q := by
  obtain ⟨hb, -⟩ := hX.exists_boundary_homeomorph hc
  obtain ⟨r, α, β, φ, p, e, -, -, hr, hα, hco, hcop, hφ, hrange, -, -, hper, -, -, -, -⟩ :=
    exists_meridian_borderedGroup hT (hX.isManifold.boundary_eq_other ▸ hb) S x₀
  -- two cones
  obtain rfl : r = 2 := by
    by_contra hne
    obtain ⟨u, -, -⟩ := Chambers.exists_ne_planes hT x₀
    obtain ⟨E⟩ := TorusTheorem.nonempty_stabilizer_equiv hT u
    set a := (E.symm (.ofAdd (1, 0)) : FundamentalGroup X x₀) with ha
    set b := (E.symm (.ofAdd (0, 1)) : FundamentalGroup X x₀) with hbdef
    have htop : ∀ x : BorderedGroup true 0 1 α β, x ∈ peripheralSubgroup 0 := fun x => by
      rw [peripheralSubgroup_eq_top_of_disc (by omega) 0]
      exact Subgroup.mem_top x
    obtain ⟨-, -, -, hn⟩ := eq_annulus_of_commute one_pos hα (fun h => absurd h (by decide))
      (fun x y => commute_of_mem_peripheralSubgroup (htop x) (htop y)) (a := e a) (b := e b)
      fun m k hmk => by
        have h1 : a ^ m * b ^ k = 1 :=
          e.injective (by rw [map_mul, map_zpow, map_zpow, map_one]; exact hmk)
        have h2 : (E.symm (.ofAdd (1, 0))) ^ m * (E.symm (.ofAdd (0, 1))) ^ k = 1 :=
          Subtype.ext (by simpa [ha, hbdef] using h1)
        have h3 := congrArg (fun v => (E v).toAdd) h2
        simpa [← ofAdd_zsmul, ← ofAdd_add] using h3
    omega
  have hL : IsLarge true 0 1 α :=
    ⟨one_pos, hα, nofun, nofun, fun _ _ => le_rfl, fun _ _ _ _ => by
      by_contra! hall
      have h0 : α 0 = 2 := le_antisymm (by have := hall 0; omega) (hα 0)
      have h1 : α 1 = 2 := le_antisymm (by have := hall 1; omega) (hα 1)
      have := hcop (show (0 : Fin 2) ≠ 1 by decide)
      simp only at this
      rw [h0, h1] at this
      exact absurd this (by decide)⟩
  -- the fibre of the level is a power of that of the bordered group
  obtain ⟨q, hq⟩ : ∃ q : ℤ, e (h x₀) = fibre ^ q := by
    have hz : φ (1, 1) ∈ Canon.manifoldBoundary 3 X :=
      hX.isManifold.boundary_eq_other.subset (hrange.subset (mem_range_self _))
    obtain ⟨w, hw⟩ := hX.mem_range_boundary ⟨φ (1, 1), hz⟩
    let φ' : Circle × Circle ≃ₜ Canon.manifoldBoundary 3 X := hφ.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (hrange.trans hX.isManifold.boundary_eq_other))
    obtain ⟨v, hv⟩ := (FundamentalGroup.map_homeomorph_bijective φ' (1, 1)).2 w
    have hφv : FundamentalGroup.map φ (1, 1) v = h (φ (1, 1)) := by
      rw [← hw, ← hv]
      exact FundamentalGroup.map_comp_apply
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X))
        (φ' : C(Circle × Circle, Canon.manifoldBoundary 3 X)) (1, 1) v
    have hmem : e (h x₀) ∈ peripheralSubgroup 0 := by
      rw [← hper]
      exact ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, congrArg e (by
        show fundamentalGroupMulEquivOfPath p _ = _
        rw [hφv, hX.isFibreClass.natural])⟩
    obtain ⟨a, q, haq⟩ := mem_peripheralSubgroup.1 hmem
    have ha0 : a = 0 := hL.exponent_eq_zero (x := e (h x₀)) (y := 1) (j := 0) (q := q)
      (by rw [← haq]; simp) ⟨fun v hv b => by
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
        obtain ⟨b, rfl⟩ := e.surjective b
        rw [← map_inv, ← map_zpow, ← map_mul, ← map_mul, ← conj_zpow, hX.commute_fibreClass x₀ b,
          mul_inv_cancel_right, map_zpow]
        exact zpow_mem (Subgroup.mem_zpowers _) _⟩
    exact ⟨q, by rw [← haq, ha0, zpow_zero, one_mul]⟩
  have hq0 : q ≠ 0 := fun h0 => hX.isFibreClass.infinite x₀ (by
    rw [show h x₀ = 1 from e.injective (by rw [hq, h0, zpow_zero, map_one])]
    exact IsOfFinOrder.one)
  exact ⟨α, β, φ, p, e, q, hα, hco, hcop, hφ, hrange, hper, hq0, hq⟩

/-- **In a toral piece the orders have not all their least common multiples.** -/
theorem exists_lcm_notMem_fibreOrders (hc : IsConnected (frontier X)) (hT : IsToralPiece X)
    (S : Manifold3.SeifertFibration X) :
    ∃ a b, a ∈ fibreOrders h ∧ b ∈ fibreOrders h ∧ Nat.lcm a b ∉ fibreOrders h := by
  obtain ⟨x₀⟩ : Nonempty X := hX.isConnected.nonempty.to_subtype
  obtain ⟨α, β, -, -, e, q, hα, hco, hcop, -, -, -, hq0, hq⟩ :=
    hX.exists_borderedGroup_fibre hc hT S x₀
  obtain ⟨a, b, ha, hb', hab⟩ := exists_lcm_notMem_exponentSet hα hco hcop hq0
  have heq : exponentSet ((fibre : BorderedGroup true 0 1 α β) ^ q) = fibreOrders h := by
    rw [fibreOrders_eq_exponentSet hX.isFibreClass hX.isPathConnected x₀, ← hq]
    have hmem := pow_mem_zpowers_map_iff e.toMonoidHom e.injective (c := h x₀) rfl
    ext k
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨u, hu, hmin⟩
      obtain ⟨u, rfl⟩ := e.surjective u
      exact ⟨u, (hmem u k).1 hu, fun m hm h' => hmin m hm ((hmem u m).2 h')⟩
    · rintro ⟨u, hu, hmin⟩
      exact ⟨e u, (hmem u k).2 hu, fun m hm h' => hmin m hm ((hmem u m).1 h')⟩
  exact ⟨a, b, heq ▸ ha, heq ▸ hb', heq ▸ hab⟩

/-- **A solid torus has a compressing loop**: a loop of the frontier, not null-homotopic in it,
that is null-homotopic in the level. -/
theorem exists_compressing_loop (e : X ≃ₜ Canon.SolidTorus) :
    ∃ (γ : C(Circle, frontier X)) (γX : C(Circle, X)),
      (∀ z, (γX z : EuclideanSpace ℝ (Fin 3)) = γ z) ∧ ¬ γ.Nullhomotopic ∧ γX.Nullhomotopic := by
  have hsub : frontier X ⊆ X := hX.polyhedron.isCompact.isClosed.frontier_subset
  have hmem := hX.mem_frontier_iff_norm e
  let disc : C(Circle, Canon.ClosedDisc) := ⟨fun z => ⟨z, by simp [Circle.norm_coe]⟩, by fun_prop⟩
  let slice : C(Canon.ClosedDisc, X) := ⟨fun w => e.symm (1, w), by fun_prop⟩
  let γX : C(Circle, X) := slice.comp disc
  let γ : C(Circle, frontier X) := ⟨fun z => ⟨γX z, (hmem _).2 (by
    simp [γX, slice, disc, Circle.norm_coe])⟩, by fun_prop⟩
  refine ⟨γ, γX, fun _ => rfl, fun hnull => ?_, ?_⟩
  · let turn : C(frontier X, Circle) := ⟨fun y => ⟨((e ⟨y.1, hsub y.2⟩).2 : ℂ),
      mem_sphere_zero_iff_norm.2 ((hmem _).1 y.2)⟩, by fun_prop⟩
    have hid : turn.comp γ = ContinuousMap.id Circle := ContinuousMap.ext fun z =>
      Subtype.ext (show ((e (e.symm (1, disc z))).2 : ℂ) = z by rw [e.apply_symm_apply]; rfl)
    have := hnull.comp_right turn
    rw [hid] at this
    exact Canon.not_nullhomotopic_id_sphere (E := ℂ) this
  · have : ContractibleSpace Canon.ClosedDisc :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    exact ((id_nullhomotopic _).comp_left disc).comp_right slice

end IsSeifertLevel

variable {t' : ℕ} {X' : Set (EuclideanSpace ℝ (Fin 3))} {h' : ∀ x : X', FundamentalGroup X' x}
  {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A matched level of one with one torus has one torus. -/
theorem IsSeifertMatched.isConnected_frontier (hm : IsSeifertMatched X h X' h' g)
    (hc : IsConnected (frontier X)) : IsConnected (frontier X') :=
  hm.bijOn.image_eq ▸ hc.image g hm.continuousOn

/-- A level matched with a solid torus is a solid torus. -/
theorem nonempty_solidTorus_of_fibreOrders_eq (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t' X' h') (heq : fibreOrders h = fibreOrders h')
    (hc' : IsConnected (frontier X')) (e : X ≃ₜ Canon.SolidTorus) :
    Nonempty (X' ≃ₜ Canon.SolidTorus) := by
  refine (hX'.toral_or_solidTorus hc').resolve_left ?_
  rintro ⟨hT, ⟨S⟩⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hX'.exists_lcm_notMem_fibreOrders hc' hT S
  rw [← heq] at ha hb hab
  exact hab (hX.lcm_mem_fibreOrders e ha hb)

/-- **Matched levels with one torus are of one kind.** -/
theorem IsSeifertMatched.solidTorus_iff (hm : IsSeifertMatched X h X' h' g)
    (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h') (hc : IsConnected (frontier X)) :
    Nonempty (X ≃ₜ Canon.SolidTorus) ↔ Nonempty (X' ≃ₜ Canon.SolidTorus) :=
  ⟨fun ⟨e⟩ => nonempty_solidTorus_of_fibreOrders_eq hX hX' hm.orders
      (hm.isConnected_frontier hc) e,
    fun ⟨e⟩ => nonempty_solidTorus_of_fibreOrders_eq hX' hX hm.orders.symm hc e⟩

/-- **One torus**, from the two bottoms: two solid tori, each with a compressing loop, and two
toral pieces. -/
theorem exists_pieces_one_torus {c : ℕ}
    (hsolid : ∀ (t N : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → IsConnected (frontier X) →
      (∃ (γ : C(Circle, frontier X)) (γX : C(Circle, X)),
        (∀ z, (γX z : EuclideanSpace ℝ (Fin 3)) = γ z) ∧ ¬ γ.Nullhomotopic ∧ γX.Nullhomotopic) →
      (∃ (γ : C(Circle, frontier X')) (γX : C(Circle, X')),
        (∀ z, (γX z : EuclideanSpace ℝ (Fin 3)) = γ z) ∧ ¬ γ.Nullhomotopic ∧ γX.Nullhomotopic) →
      ∃ f, HasPiecesOn (iteratedExp c (t + N + 10)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
        EqOn f g (frontier X))
    (hcable : ∀ (t N : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → IsConnected (frontier X) →
      IsToralPiece X → IsToralPiece X' →
      Nonempty (Manifold3.SeifertFibration X) → Nonempty (Manifold3.SeifertFibration X') →
      ∃ f, HasPiecesOn (iteratedExp c (t + N + 10)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
        EqOn f g (frontier X))
    (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3))) (h : ∀ x : X, FundamentalGroup X x)
    (X' : Set (EuclideanSpace ℝ (Fin 3))) (h' : ∀ x : X', FundamentalGroup X' x)
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t X' h') (hg : HasPiecesOn N g (frontier X))
    (hm : IsSeifertMatched X h X' h' g) (hc : IsConnected (frontier X)) :
    ∃ f, HasPiecesOn (iteratedExp c (t + N + 10)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
      EqOn f g (frontier X) := by
  have hc' := hm.isConnected_frontier hc
  rcases hX.toral_or_solidTorus hc with ⟨hT, hS⟩ | ⟨⟨e⟩⟩
  · obtain ⟨hT', hS'⟩ := (hX'.toral_or_solidTorus hc').resolve_right fun he => by
      obtain ⟨S⟩ := hS
      obtain ⟨a, b, ha, hb, hab⟩ := hX.exists_lcm_notMem_fibreOrders hc hT S
      rw [hm.orders] at ha hb hab
      exact hab (hX'.lcm_mem_fibreOrders he.some ha hb)
    exact hcable t N X X' h h' g hX hX' hg hm hc hT hT' hS hS'
  · obtain ⟨e'⟩ := (hm.solidTorus_iff hX hX' hc).1 ⟨e⟩
    exact hsolid t N X X' h h' g hX hX' hg hm hc (hX.exists_compressing_loop e)
      (hX'.exists_compressing_loop e')

end LowDimensionalTopology.Tower
