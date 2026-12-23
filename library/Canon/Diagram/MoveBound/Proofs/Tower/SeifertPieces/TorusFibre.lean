/-
The fibre of a drilled level on a separating torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandTorsion
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CablingSplit
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.LineWinding
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledGroup

/-!
# The fibre of a drilled level on a separating torus

In the tree of an inner torus that separates two boundary tori of a level the fibre runs in
both sides, so it fixes every edge and is the class of a loop of the torus.  Modulo the fibre
the group of a drilled level is a free product, in which an element of finite order commutes with
elements of finite order only, so that loop is primitive in the torus and can be taken simple.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.mem_range_innerTorus`: the fibre lies in the torus.
* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_borderedGroup_drilledFibre`: the fibre of a drilled
  level is that of its bordered group.
* `LowDimensionalTopology.Tower.IsCablingSplit.exists_loop`: the fibre is a simple loop of the torus.
-/

open Set Topology Canon
open scoped Manifold unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath mapOfEq fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered Monoid
open NormalSurfaces.TorusUniqueness (IsToralPiece IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- What commutes with a non-trivial element of finite order of the free product has finite
order. -/
theorem isOfFinOrder_of_commute_torsion {ε : Bool} {g r m : ℕ} {α : Fin r → ℕ} (hα : ∀ i, α i ≠ 0)
    {x y : FactorProduct ε g m α} (hx : IsOfFinOrder x) (hne : x ≠ 1) (hc : Commute y x) :
    IsOfFinOrder y := by
  classical
  rcases isEmpty_or_nonempty (Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) with hE | hE
  · exact absurd (CoprodI.induction_on (motive := fun x => x = 1) x rfl (fun i => hE.elim i)
      fun a b ha hb => by simp [ha, hb]) hne
  obtain ⟨f, a, u, rfl⟩ := CoprodI.exists_conj_of_isOfFinOrder
    (G := fun x => Multiplicative (ZMod (factorOrder ε g m α x))) hx
  rw [← MulAut.conj_apply] at hx hne hc
  have ha : a ≠ 1 := fun h => hne (by rw [h, map_one, map_one])
  rcases f with i | f
  · have : NeZero (α i) := ⟨hα i⟩
    have hc' : Commute ((MulAut.conj u).symm y) (CoprodI.of (i := Sum.inl i) a) := by
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
        hc.map (MulAut.conj u).symm.toMonoidHom
    obtain ⟨b, hb⟩ := CoprodI.mem_range_of_of_commute ha hc'
    have hfin : IsOfFinOrder (b : Multiplicative (ZMod (α i))) :=
      isOfFinOrder_of_finite (G := Multiplicative (ZMod (α i))) b
    rw [← orderOf_pos_iff] at hfin ⊢
    rwa [← MulEquiv.orderOf_eq (MulAut.conj u).symm, ← hb,
      orderOf_injective _ (CoprodI.of_injective _)]
  · refine absurd (?_ : a = 1) ha
    have h1 : IsOfFinOrder a := by
      rw [← orderOf_pos_iff, MulEquiv.orderOf_eq,
        orderOf_injective _ (CoprodI.of_injective _), orderOf_pos_iff] at hx
      exact hx
    exact IsOfFinOrder.eq_one' (G := Multiplicative ℤ) h1

/-- With a second circle the centre modulo the fibre is trivial. -/
theorem mem_zpowers_fibre_of_central {r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (hα : ∀ i, α i ≠ 0) {x : BorderedGroup true 0 2 α β} {k : ℤ} (hk : k ≠ 0)
    (hx : x ^ k ∈ Subgroup.zpowers fibre) (hc : ∀ g, Commute g x) :
    x ∈ Subgroup.zpowers fibre := by
  obtain ⟨ρ, hsurj, hker, -⟩ := exists_toFreeProduct true 0 1 α β
  rw [← hker, MonoidHom.mem_ker] at hx ⊢
  rw [map_zpow] at hx
  by_contra hne
  obtain ⟨y, hy⟩ := hsurj (factorUnit (.inr (.inl 0)))
  have h1 := isOfFinOrder_of_commute_torsion hα (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, hx⟩) hne
    ((hc y).map ρ)
  rw [hy, factorUnit, ← orderOf_pos_iff, orderOf_injective _ (CoprodI.of_injective _),
    orderOf_ofAdd_eq_addOrderOf] at h1
  exact h1.ne' (ZMod.addOrderOf_one 0)

/-- Of two independent commuting elements, one with a power the fibre, that power is the first
or its inverse. -/
theorem natAbs_root_eq_one {G : Type*} [Group G] {g r m : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (e : G ≃* BorderedGroup true g (m + 1) α β) (hα : ∀ i, α i ≠ 0) {c w w' : G}
    (he : Subgroup.zpowers (e c) = Subgroup.zpowers fibre) {k : ℤ} (hk : k ≠ 0)
    (hw : w ^ k = c) (hc : Commute w' w)
    (hind : ∀ a b : ℤ, w ^ a * w' ^ b = 1 → a = 0 ∧ b = 0) : k.natAbs = 1 := by
  obtain ⟨ρ, -, hker, -⟩ := exists_toFreeProduct true g m α β
  have hmem : ∀ {v}, ρ (e v) = 1 → ∃ i : ℤ, w ^ (k * i) = v := fun {v} hv => by
    rw [← MonoidHom.mem_ker, hker, ← he] at hv
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, e.injective (by rw [zpow_mul, hw, map_zpow]; exact hi)⟩
  by_cases hx : ρ (e w) = 1
  · obtain ⟨i, hi⟩ := hmem hx
    have h1 := (hind (k * i - 1) 0 (by rw [zpow_zero, mul_one, zpow_sub_one, hi,
      mul_inv_cancel])).1
    exact Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one (b := i) (by omega))
  · have hfin : IsOfFinOrder (ρ (e w)) := isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, by
      rw [← map_zpow ρ, ← map_zpow e, hw, ← MonoidHom.mem_ker, hker, ← he]
      exact Subgroup.mem_zpowers _⟩
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_zpow_eq_one.1
      (isOfFinOrder_of_commute_torsion hα hfin hx ((hc.map e.toMonoidHom).map ρ))
    obtain ⟨i, hi⟩ := hmem (v := w' ^ n) (by rw [map_zpow, map_zpow]; exact hn1)
    exact absurd (hind (-(k * i)) n (by rw [zpow_neg, hi, inv_mul_cancel])).2 hn

/-- **The fibre lies in a torus that separates two frontier points.** -/
theorem IsSeifertLevel.mem_range_innerTorus {u : ℕ} {Y : Set E3}
    {hY : ∀ y : Y, FundamentalGroup Y y} (hYl : IsSeifertLevel u Y hY) {F : Set Y}
    (hF : IsInnerTorus F) {a b : Y} (ha : (a : E3) ∈ frontier Y) (hb : (b : E3) ∈ frontier Y)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b) (y : F) :
    hY y ∈ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) y).range := by
  obtain ⟨⟨c, hc, hcin, hcF⟩, -⟩ := hF
  have hman := hYl.isManifold.toOther
  let _ : ChartedSpace (EuclideanHalfSpace 3) Y := hman.atlas
  have := hman.locallyPathConnectedSpace
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 hYl.isConnected
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ z : Y, ∃ N ∈ 𝓝 z, ∀ (b : Y) (l : Path b b), range l ⊆ N →
      l.Homotopic (Path.refl b) := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let φ : Circle × Circle ≃ₜ F :=
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hcF)
  have : PathConnectedSpace F := φ.surjective.pathConnectedSpace φ.continuous
  let C : TwoSidedCut Y :=
    { surface := F
      collar := fun z => c (φ.symm z.1, z.2)
      isCompact := hcF ▸ isCompact_range (hc.continuous.comp (by fun_prop))
      isOpenEmbedding := hc.comp (φ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
      collar_zero := fun s => congrArg Subtype.val (φ.apply_symm_apply s) }
  obtain ⟨y, hy⟩ := y
  set e₀ : Piece y C.surface := Piece.of (W := C.surface) hy (qmk (Path.refl y))
  have hcen : ∀ g : FundamentalGroup Y y, g * hY y = hY y * g := hYl.commute_fibreClass y
  have hE : ∀ e : Piece y C.surface, ∃ g : FundamentalGroup Y y, g • e₀ = e := fun e => by
    obtain ⟨z, hz, q, rfl⟩ := e.exists_of
    obtain ⟨η⟩ : Joined (⟨y, hy⟩ : F) ⟨z, hz⟩ := PathConnectedSpace.joined _ _
    exact exists_smul_eq_of_path _ _ (η.map continuous_subtype_val) fun t => (η t).2
  have hoff : ∀ {z : Y}, (z : E3) ∈ frontier Y → z ∈ C.surfaceᶜ := fun {z} hz hzF => by
    obtain ⟨k, hk⟩ := hcF.superset hzF
    have h1 : z ∈ Canon.manifoldBoundary 3 Y := hYl.manifoldBoundary_eq.superset hz
    exact h1 (hcin ⟨_, hk⟩)
  have hfix : ∀ {z : Y} (hz : (z : E3) ∈ frontier Y) (p : Path.Homotopic.Quotient y z),
      hY y • Piece.of (hoff hz) p = Piece.of (hoff hz) p := fun {z} hz p => by
    obtain ⟨l, hl, -, hlc⟩ := hYl.isFibreClass.exists_loop z hz
    exact hYl.isFibreClass.smul_of _ l (fun t => hoff (hl t)) hlc p
  have hside : ∀ v : Piece y C.surfaceᶜ, ∃ (g : FundamentalGroup Y y) (s : Piece y C.surfaceᶜ),
      (s = C.minus e₀ ∨ s = C.plus e₀) ∧ g • s = v := fun v => by
    obtain ⟨w, hw⟩ : ∃ w, (C.graph y).Adj v w := by
      obtain ⟨u, hu⟩ : ∃ u, v ≠ u := by
        by_cases hv : v = C.plus e₀
        · exact ⟨C.minus e₀, fun h' => C.minus_ne_plus_self hloc e₀ (h'.symm.trans hv)⟩
        · exact ⟨_, hv⟩
      obtain ⟨p⟩ := (C.isTree_graph hloc).connected.preconnected v u
      exact ⟨_, p.adj_snd fun hn => hu hn.eq⟩
    rcases (C.graph_adj_iff hloc).1 hw with ⟨e, he, -⟩ | ⟨e, -, he⟩ <;> obtain ⟨g, rfl⟩ := hE e
    · exact ⟨g, _, .inl rfl, by rw [← C.minus_smul, he]⟩
    · exact ⟨g, _, .inr rfl, by rw [← C.plus_smul, he]⟩
  obtain ⟨ga, sa, hsa, hga⟩ :=
    hside (Piece.of (hoff ha) (qmk (PathConnectedSpace.somePath y a)))
  obtain ⟨gb, sb, hsb, hgb⟩ :=
    hside (Piece.of (hoff hb) (qmk (PathConnectedSpace.somePath y b)))
  have hne : sa ≠ sb := by
    rintro rfl
    have h1 : (gb * ga⁻¹) • Piece.of (hoff ha) (qmk (PathConnectedSpace.somePath y a)) =
        Piece.of (hoff hb) (qmk (PathConnectedSpace.somePath y b)) := by
      rw [← hga, mul_smul, inv_smul_smul, hgb]
    rw [Piece.smul_of, Piece.of_eq_of_iff] at h1
    obtain ⟨η, hη, -⟩ := h1
    refine hab (connectedComponentIn_eq ?_)
    exact (isPreconnected_range η.continuous).subset_connectedComponentIn ⟨0, η.source⟩
      (range_subset_iff.2 hη) ⟨1, η.target⟩
  have hfixs : ∀ {g : FundamentalGroup Y y} {s : Piece y C.surfaceᶜ} {z : Y}
      (hz : (z : E3) ∈ frontier Y) (p : Path.Homotopic.Quotient y z),
      g • s = Piece.of (hoff hz) p → hY y • s = s := fun {g s z} hz p hgs => by
    rw [eq_inv_smul_iff.2 hgs, ← mul_smul, ← hcen g⁻¹, mul_smul, hfix hz p]
  have hboth : hY y • C.minus e₀ = C.minus e₀ ∧ hY y • C.plus e₀ = C.plus e₀ := by
    have ha' := hfixs ha _ hga
    have hb' := hfixs hb _ hgb
    rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
    exacts [absurd rfl hne, ⟨ha', hb'⟩, ⟨hb', ha'⟩, absurd rfl hne]
  have hedge : hY y • e₀ = e₀ := C.ends_injective hloc (by rw [C.minus_smul, hboth.1])
    (by rw [C.plus_smul, hboth.2])
  obtain ⟨g, hg⟩ := (Piece.smul_mk_eq_iff _ hy (Path.refl y)).1 hedge
  refine ⟨g, ?_⟩
  rw [← hg]
  exact ((fundamentalGroupMulEquivOfPath (Path.refl y)).symm_apply_eq.2
    (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm).symm

namespace IsCollarDrilled

variable {X : Set E3} {h : ∀ x : X, FundamentalGroup X x} {t N u : ℕ}
  {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ} {χ : ℂ → E3} {d : E3 → ℂ} {τ : SolidTori 1}
  {hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y}

/-- **The fibre of a drilled level is that of its bordered group.** -/
theorem exists_borderedGroup_drilledFibre (hd : IsCollarDrilled X h c ci N χ d τ)
    (hX : IsSeifertLevel t X h) (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y))
    (y : ↥(X \ τ.openSet)) :
    ∃ (α : Fin 2 → ℕ) (β : Fin 2 → ℤ) (φ : Fin 2 → C(Circle × Circle, ↥(X \ τ.openSet)))
      (e : FundamentalGroup ↥(X \ τ.openSet) y ≃* BorderedGroup true 0 2 α β),
      (∀ i, 2 ≤ α i) ∧ (Pairwise fun i k => Nat.Coprime (α i) (α k)) ∧ (∀ i, IsEmbedding (φ i)) ∧
      ⋃ i, range (φ i) = Canon.manifoldBoundary 3 ↥(X \ τ.openSet) ∧
      (∀ i, ∃ p : Path (φ i (1, 1)) y, (FundamentalGroup.map (φ i) (1, 1)).range.map
        (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
          peripheralSubgroup i) ∧
      Subgroup.zpowers (e (hY y)) = Subgroup.zpowers SeifertBordered.fibre := by
  classical
  have hXc := hX.polyhedron.isCompact
  have hfr := frontier_drilled hXc.isClosed hd.closure_subset
  have hYcl : IsClosed (X \ τ.openSet) := hYl.polyhedron.isCompact.isClosed
  have := isConnected_iff_connectedSpace.1 hYl.isConnected
  have := hYl.isManifold.pathConnectedSpace
  have h0 : χ 0 ∈ frontier (X \ τ.openSet) := hfr ▸ Or.inl (hd.chart_mem_frontier 0)
  suffices key : ∀ y₀ : ↥(X \ τ.openSet), (y₀ : E3) = χ 0 → ∃ (α : Fin 2 → ℕ) (β : Fin 2 → ℤ)
      (φ : Fin 2 → C(Circle × Circle, ↥(X \ τ.openSet)))
      (e : FundamentalGroup ↥(X \ τ.openSet) y₀ ≃* BorderedGroup true 0 2 α β),
      (∀ i, 2 ≤ α i) ∧ (Pairwise fun i k => Nat.Coprime (α i) (α k)) ∧ (∀ i, IsEmbedding (φ i)) ∧
      ⋃ i, range (φ i) = Canon.manifoldBoundary 3 ↥(X \ τ.openSet) ∧
      (∀ i, ∃ p : Path (φ i (1, 1)) y₀, (FundamentalGroup.map (φ i) (1, 1)).range.map
        (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
          peripheralSubgroup i) ∧
      Subgroup.zpowers (e (hY y₀)) = Subgroup.zpowers SeifertBordered.fibre by
    obtain ⟨α, β, φ, e, hα, hco, hφ, hcov, hper, he⟩ := key ⟨χ 0, hYcl.frontier_subset h0⟩ rfl
    let δ := PathConnectedSpace.somePath y (⟨χ 0, hYcl.frontier_subset h0⟩ : ↥(X \ τ.openSet))
    refine ⟨α, β, φ, (fundamentalGroupMulEquivOfPath δ).trans e, hα, hco, hφ, hcov, fun i => ?_,
      ?_⟩
    · obtain ⟨p, hp⟩ := hper i
      refine ⟨p.trans δ.symm, (congrArg (Subgroup.map · _) (MonoidHom.ext fun z => ?_)).trans hp⟩
      have hback := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply δ.symm
        (fundamentalGroupMulEquivOfPath p z)
      rw [Path.symm_symm] at hback
      show e (fundamentalGroupMulEquivOfPath δ
          (fundamentalGroupMulEquivOfPath (p.trans δ.symm) z)) =
        e (fundamentalGroupMulEquivOfPath p z)
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hback]
    · rwa [MulEquiv.trans_apply, hYl.isFibreClass.natural]
  intro y₀ hy₀
  obtain ⟨α, β, φ, e, hα, hφ, hdis, hcov, hper, i, j, hi, -, hij⟩ :=
    hd.exists_borderedGroup hX hconn hT hYl y₀
  have hco : Pairwise fun i k => Nat.Coprime (α i) (α k) :=
    (planar_of_borderedGroup hYl.polyhedron.isCompact hYl.isConnected hYl.isManifold
      (fun h => by simp at h)
      (fun a => by have := hα a; omega) φ
      (fun a => (φ a).continuous.isClosedEmbedding (hφ a).injective) hdis hcov e hper).2.2
  obtain ⟨b, hb⟩ := mem_zpowers_fibre_of_central (fun a => by have := hα a; omega) hi
    (hij.symm ▸ ⟨j, rfl⟩ : e (hY y₀) ^ i ∈ Subgroup.zpowers SeifertBordered.fibre) fun g => by
      obtain ⟨g, rfl⟩ := e.surjective g
      exact (show Commute g (hY y₀) from hYl.commute_fibreClass y₀ g).map e.toMonoidHom
  -- the circle through the base point
  have hy₀b : y₀ ∈ Canon.manifoldBoundary 3 ↥(X \ τ.openSet) :=
    hYl.manifoldBoundary_eq.superset (show (y₀ : E3) ∈ frontier (X \ τ.openSet) from hy₀ ▸ h0)
  obtain ⟨k, a, rfl⟩ := mem_iUnion.1 (hcov.superset hy₀b)
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hkX : ∀ v, (φ k v : E3) ∈ frontier X := fun v => by
    have hsub : range (fun v => (φ k v : E3)) ⊆ frontier X ∪ closure τ.openSet := by
      rintro _ ⟨v, rfl⟩
      have h1 : (φ k v : E3) ∈ frontier (X \ τ.openSet) :=
        hYl.manifoldBoundary_eq.subset (hcov.subset (mem_iUnion_of_mem k (mem_range_self v)))
      rw [hfr] at h1
      exact h1.imp id fun h => frontier_subset_closure h
    by_contra hv
    obtain ⟨z, -, hzX, hzτ⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range (continuous_subtype_val.comp (φ k).continuous)) (frontier X)
      (closure τ.openSet) isClosed_frontier isClosed_closure hsub
      ⟨_, ⟨a, rfl⟩, by simpa [hy₀] using hd.chart_mem_frontier 0⟩
      ⟨_, ⟨v, rfl⟩, (hsub ⟨v, rfl⟩).resolve_left hv⟩
    exact disjoint_left.1 (disjoint_frontier_closure_openSet hd.closure_subset) hzX hzτ
  obtain ⟨p, hp⟩ := hper k
  have hfib : (SeifertBordered.fibre : BorderedGroup true 0 2 α β) ∈ peripheralSubgroup k :=
    mem_peripheralSubgroup.2 ⟨0, 1, by simp⟩
  rw [← hp] at hfib
  obtain ⟨_, ⟨w₀, rfl⟩, hw₀⟩ := hfib
  let δ : Path ((1, 1) : Circle × Circle) a := PathConnectedSpace.somePath _ _
  let w₁ := fundamentalGroupMulEquivOfPath δ w₀
  let incl : C(↥(X \ τ.openSet), X) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  have hcentral : ∀ g : FundamentalGroup ↥(X \ τ.openSet) (φ k a),
      g * e.symm SeifertBordered.fibre = e.symm SeifertBordered.fibre * g := fun g =>
    e.injective (by
    simp only [map_mul, e.apply_symm_apply]
    exact fibre_mul_comm_of_planar (e g))
  have hw₁ : FundamentalGroup.map (φ k) a w₁ = e.symm SeifertBordered.fibre := by
    have hp₀ : fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (φ k) (1, 1) w₀) =
        e.symm SeifertBordered.fibre := e.injective (by rw [e.apply_symm_apply]; exact hw₀)
    rw [show w₁ = fundamentalGroupMulEquivOfPath δ w₀ from rfl,
      FundamentalGroup.map_fundamentalGroupMulEquivOfPath, ← hp₀]
    refine mulEquivOfPath_eq_of_central (fun g => ?_) _ _
    refine (fundamentalGroupMulEquivOfPath p).injective ?_
    simp only [map_mul]
    rw [hp₀]
    exact hcentral _
  have hpow : FundamentalGroup.map (φ k) a (w₁ ^ b) = hY (φ k a) := by
    rw [map_zpow, hw₁]
    exact e.injective (by rw [map_zpow, e.apply_symm_apply]; exact hb)
  -- in the level the power is the coordinate circle
  let φb : C(Circle × Circle, Canon.manifoldBoundary 3 X) :=
    ⟨fun v => ⟨incl (φ k v), hX.manifoldBoundary_eq.superset (hkX v)⟩,
      (incl.continuous.comp (φ k).continuous).subtype_mk _⟩
  let ι : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨l, hl, hlh⟩ := hd.fibre (ι (φb a)) hy₀
  let lb : Path (φb a) (φb a) :=
    ⟨⟨fun s => ⟨l s, hX.manifoldBoundary_eq.superset (show (l s : E3) ∈ frontier X from
      hl s ▸ hd.chart_mem_frontier _)⟩, by fun_prop⟩, Subtype.ext l.source, Subtype.ext l.target⟩
  have hwb : FundamentalGroup.map φb a (w₁ ^ b) = fromPath (qmk lb) := hT.isPi1Injective _ (by
    show FundamentalGroup.map ι _ _ = FundamentalGroup.map ι _ _
    rw [show FundamentalGroup.map ι (φb a) (fromPath (qmk lb)) = h (ι (φb a)) from hlh,
      ← FundamentalGroup.map_comp_apply,
      show FundamentalGroup.map (ι.comp φb) a (w₁ ^ b) =
        FundamentalGroup.map (incl.comp (φ k)) a (w₁ ^ b) from rfl,
      FundamentalGroup.map_comp_apply, hpow, hincl]
    rfl)
  obtain ⟨c', hc', hcc⟩ := hd.chart.exists_isLatticeCover
  obtain ⟨f, hf⟩ := hc'.exists_periods_eq (1, 0)
  obtain ⟨G, hG, hGper⟩ := hc'.exists_lift_periods f
  rw [hf] at hGper
  let fb : C(Canon.manifoldBoundary 3 X, Circle) :=
    f.comp ⟨fun v => ⟨v.1.1, hX.manifoldBoundary_eq.subset v.2⟩, by fun_prop⟩
  have hline := circleHom_line fb
    (c := fun z => (⟨⟨χ z, hXc.isClosed.frontier_subset (hd.chart_mem_frontier z)⟩,
      hX.manifoldBoundary_eq.superset (hd.chart_mem_frontier z)⟩ : Canon.manifoldBoundary 3 X))
    (G := G) (fun z => (hG z).trans (congrArg f (Subtype.ext (hcc z)))) hGper 1 0 lb
    fun s => Subtype.ext (Subtype.ext (by simp [lb, hl]))
  rw [← hwb, map_zpow, map_zpow] at hline
  have h1 := congrArg Multiplicative.toAdd hline
  simp only [toAdd_zpow, smul_eq_mul, toAdd_ofAdd, mul_one, zero_mul, add_zero] at h1
  refine ⟨α, β, φ, e, hα, hco, hφ, hcov, hper, ?_⟩
  rw [← hb]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
  · simp
  · simp

end IsCollarDrilled

namespace IsCablingSplit

variable {B : ℕ} {X T V C : Set E3} {h : ∀ x : X, FundamentalGroup X x} {t N u : ℕ}
  {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ} {χ : ℂ → E3} {d : E3 → ℂ} {τ : SolidTori 1}
  {hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y}

/-- **The fibre is a simple loop of the torus.** -/
theorem exists_loop (hs : IsCablingSplit B X τ T V C) (hd : IsCollarDrilled X h c ci N χ d τ)
    (hX : IsSeifertLevel t X h) (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y))
    (y : ↥(X \ τ.openSet)) (hy : (y : E3) ∈ T) :
    ∃ l : Path y y, (∀ s, (l s : E3) ∈ T) ∧ InjOn l {s | (s : ℝ) < 1} ∧
      fromPath (qmk l) = hY y := by
  have hXc := hX.polyhedron.isCompact
  have hfr := frontier_drilled hXc.isClosed hd.closure_subset
  have hYcl : IsClosed (X \ τ.openSet) := hYl.polyhedron.isCompact.isClosed
  set F : Set ↥(X \ τ.openSet) := Subtype.val ⁻¹' T with hF
  -- the two tori are apart
  obtain ⟨a, ha⟩ := hconn.nonempty
  obtain ⟨b, hb⟩ : (frontier τ.openSet).Nonempty := by
    rw [frontier_openSet_eq]
    exact (univ_nonempty.prod (NormedSpace.sphere_nonempty.2 zero_le_one)).image _
  have haY : a ∈ frontier (X \ τ.openSet) := hfr ▸ Or.inl ha
  have hbY : b ∈ frontier (X \ τ.openSet) := hfr ▸ Or.inr hb
  have haC : a ∈ C :=
    hs.polyhedronC.isCompact.isClosed.frontier_subset (hs.frontierC ▸ Or.inl ha)
  have hbV : b ∈ V := interior_subset (hs.tube_subset (frontier_subset_closure hb))
  have haT : a ∉ T := fun h => haY.2 (hs.subset_interior h)
  have hbT : b ∉ T := fun h => hbY.2 (hs.subset_interior h)
  have hsep : connectedComponentIn Fᶜ (⟨a, hYcl.frontier_subset haY⟩ : ↥(X \ τ.openSet)) ≠
      connectedComponentIn Fᶜ ⟨b, hYcl.frontier_subset hbY⟩ := fun he => by
    obtain ⟨z, hzO, hzC, hzV⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (F := Fᶜ)
        (x := (⟨a, hYcl.frontier_subset haY⟩ : ↥(X \ τ.openSet))))
      (Subtype.val ⁻¹' C) (Subtype.val ⁻¹' V)
      (hs.polyhedronC.isCompact.isClosed.preimage continuous_subtype_val)
      (hs.polyhedronV.isCompact.isClosed.preimage continuous_subtype_val)
      (fun z _ => (show (z : E3) ∈ V ∪ C from hs.union.symm ▸ z.2.1).symm)
      ⟨_, mem_connectedComponentIn haT, haC⟩
      ⟨⟨b, hYcl.frontier_subset hbY⟩, he.symm ▸ mem_connectedComponentIn hbT, hbV⟩
    exact connectedComponentIn_subset _ _ hzO (hs.inter.subset ⟨hzV, hzC⟩)
  obtain ⟨a₀, ha₀⟩ := hYl.mem_range_innerTorus hs.isInnerTorus haY hbY hsep ⟨y, hy⟩
  -- the loop is primitive
  have ha1 : a₀ ≠ 1 := fun h1 => hYl.isFibreClass.infinite y (by
    rw [← ha₀, h1, map_one]; exact IsOfFinOrder.one)
  obtain ⟨⟨k, hk, -, hkF⟩, hinj⟩ := id hs.isInnerTorus
  let ψ : F ≃ₜ Circle × Circle :=
    ((hk.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hkF)).symm
  obtain ⟨γ, hγ, d₀, hγi, hd₀, hγd⟩ := Chambers.exists_primitive_curve ψ ⟨y, hy⟩ ha1
  set g := mapOfEq γ hγ (Circle.positiveGenerator 1)
  let E : FundamentalGroup F ⟨y, hy⟩ ≃* Multiplicative ℤ × Multiplicative ℤ :=
    (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective ψ ⟨y, hy⟩)).trans
      (FundamentalGroup.torusEquiv (ψ ⟨y, hy⟩).1 (ψ ⟨y, hy⟩).2)
  have hg1 : E g ≠ 1 := fun h1 => ha1 (by
    rw [← hγd, show g = 1 from E.injective (h1.trans (map_one E).symm), one_zpow])
  obtain ⟨v, hv⟩ : ∃ v : Multiplicative ℤ × Multiplicative ℤ,
      ∀ i j : ℤ, E g ^ i * v ^ j = 1 → i = 0 ∧ j = 0 := by
    by_cases h1 : (E g).1.toAdd = 0
    · refine ⟨(.ofAdd 1, 1), fun i j hij => ?_⟩
      have h2 : (E g).2.toAdd ≠ 0 := fun h2 => hg1
        (Prod.ext (Multiplicative.toAdd.injective h1) (Multiplicative.toAdd.injective h2))
      have e1 := congrArg (fun v => v.1.toAdd) hij
      have e2 := congrArg (fun v => v.2.toAdd) hij
      simp [h1] at e1 e2
      exact ⟨e2.resolve_right h2, e1⟩
    · refine ⟨(1, .ofAdd 1), fun i j hij => ?_⟩
      have e1 := congrArg (fun v => v.1.toAdd) hij
      have e2 := congrArg (fun v => v.2.toAdd) hij
      simp at e1
      have hi := e1.resolve_right (by simpa using h1)
      simp [hi] at e2
      exact ⟨hi, e2⟩
  let J := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, ↥(X \ τ.openSet)))
    ⟨y, hy⟩
  obtain ⟨α, β, -, e, hα, -, -, -, -, he⟩ :=
    hd.exists_borderedGroup_drilledFibre hX hconn hT hYl hincl y
  have hd1 : d₀.natAbs = 1 := natAbs_root_eq_one e (fun i => by have := hα i; omega) he hd₀
    (w := J g) (w' := J (E.symm v)) (by rw [← map_zpow J, hγd]; exact ha₀)
    ((show Commute (E.symm v) g from E.injective (by rw [map_mul, map_mul, mul_comm])).map J)
    fun i j hij => hv i j (by
      rw [← map_zpow J, ← map_zpow J, ← map_mul J, ← map_one J] at hij
      have h1 := congrArg E (hinj ⟨y, hy⟩ hij)
      rwa [map_mul, map_zpow, map_zpow, E.apply_symm_apply, map_one] at h1)
  obtain ⟨l, hl, hsimple, hcls⟩ := exists_simple_loops
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(F, ↥(X \ τ.openSet))).comp γ)
    (congrArg Subtype.val hγ) (Subtype.val_injective.comp hγi)
    (show d₀ = 1 ∨ d₀ = -1 by omega)
  refine ⟨l, fun s => ?_, hsimple, ?_⟩
  · obtain ⟨z, hz⟩ := hl s
    rw [← hz]
    exact (γ z).2
  · rw [hcls, ← ha₀, ← hγd, map_zpow, ← NormalSurfaces.SeifertClass.mapOfEq_rfl,
      NormalSurfaces.SeifertClass.mapOfEq_mapOfEq _ γ hγ rfl]

end IsCablingSplit

end LowDimensionalTopology.Tower

end
