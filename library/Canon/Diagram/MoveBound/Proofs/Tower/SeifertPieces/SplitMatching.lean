/-
Matched maps of the sides of split levels.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideMatching
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitCharts

/-!
# Matched splits

Matched toral levels are split as a solid torus of winding `p` and an outer level of order `q`.
Then bounded maps of the new tori match the solid tori and, with the given map, the outer levels.

## Main result

* `LowDimensionalTopology.Tower.IsSolidSplit.exists_matched`: the maps of the sides.
-/

open Set Diagram
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The shear of two tori of a split of size `B` has boundedly many pieces. -/
theorem shearSize_le {B N k : ℕ} (hN : N ≤ iteratedExp 95 (B + 10))
    (hk : k ≤ iteratedExp 16 (N + 10) + iteratedExp 16 (N + 10)) :
    (2 * k + 5) ^ 2 * N * N ≤ iteratedExp 130 (B + 10) := by
  have hx : 0 < B + 10 := by omega
  have small : ∀ {a : ℕ} (j : ℕ), a ≤ 10 → a ≤ iteratedExp j (B + 10) := fun j ha =>
    (ha.trans (by omega)).trans (self_le_iteratedExp j (B + 10))
  have lift : ∀ {a i j : ℕ}, a ≤ iteratedExp i (B + 10) → i ≤ j → a ≤ iteratedExp j (B + 10) :=
    fun h hij => h.trans (iteratedExp_le_iteratedExp hij le_rfl)
  have h10 : N + 10 ≤ iteratedExp 98 (B + 10) := by
    have h : 1 * N + 10 ≤ iteratedExp 98 (B + 10) :=
      iteratedExp_linear_le hx (small 95 (by norm_num)) hN (small 95 le_rfl)
    omega
  have h16 : iteratedExp 16 (N + 10) ≤ iteratedExp 114 (B + 10) :=
    (iteratedExp_mono_right 16 h10).trans_eq (iteratedExp_add 16 98 _).symm
  have hk' : k ≤ iteratedExp 117 (B + 10) := by
    have h : 2 * iteratedExp 16 (N + 10) + 0 ≤ iteratedExp 117 (B + 10) :=
      iteratedExp_linear_le hx (small 114 (by norm_num)) h16 (Nat.zero_le _)
    omega
  have hk5 : 2 * k + 5 ≤ iteratedExp 120 (B + 10) :=
    iteratedExp_linear_le hx (small 117 (by norm_num)) hk' (small 117 (by norm_num))
  have hsq : (2 * k + 5) ^ 2 ≤ iteratedExp 123 (B + 10) :=
    iteratedExp_pow_le hx hk5 (small 120 (by norm_num))
  have h1 : (2 * k + 5) ^ 2 * N ≤ iteratedExp 125 (B + 10) :=
    iteratedExp_mul_le hx hsq (lift hN (by norm_num))
  exact lift (iteratedExp_mul_le hx h1 (lift hN (by norm_num))) (by norm_num)

/-- **Matched maps of the sides.**  Matched toral levels split with the same coprime winding and
order have bounded maps of the new tori that match the solid tori and the outer levels and agree
with the given map outside. -/
theorem IsSolidSplit.exists_matched {t t' N B : ℕ} {X X' V C V' C' : Set E3}
    {h : ∀ x : X, FundamentalGroup X x} {h' : ∀ x : X', FundamentalGroup X' x}
    {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x}
    {hV' : ∀ x : V', FundamentalGroup V' x} {hC' : ∀ x : C', FundamentalGroup C' x}
    {g : E3 → E3} (hs : IsSolidSplit B X h V C hV hC) (hs' : IsSolidSplit B X' h' V' C' hV' hC')
    (hm : IsSeifertMatched X h X' h' g) (hg : HasPiecesOn N g (frontier X))
    (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h') (hT : IsToralPiece X)
    (hT' : IsToralPiece X') (hconn : IsConnected (frontier X))
    (hcomm : ∃ (x : C) (a b : FundamentalGroup C x), ¬ Commute a b)
    (hcomm' : ∃ (x : C') (a b : FundamentalGroup C' x), ¬ Commute a b)
    {p q : ℕ} (hpq : Nat.Coprime p q)
    (hordV : ∀ k, k ∈ fibreOrders hV ↔ k ∣ p) (hordC : ∀ k, k ∈ fibreOrders hC ↔ k ∣ q)
    (hordV' : ∀ k, k ∈ fibreOrders hV' ↔ k ∣ p) (hordC' : ∀ k, k ∈ fibreOrders hC' ↔ k ∣ q) :
    ∃ gV gC : E3 → E3, HasPiecesOn (iteratedExp 130 (B + 10)) gV (frontier V) ∧
      HasPiecesOn (N + iteratedExp 130 (B + 10)) gC (frontier C) ∧
      IsSeifertMatched V hV V' hV' gV ∧ IsSeifertMatched C hC C' hC' gC ∧
      EqOn gC gV (frontier V) ∧ EqOn gC g (frontier X) := by
  classical
  have hconn' : IsConnected (frontier X') :=
    hm.bijOn.image_eq ▸ hconn.image g hm.continuousOn
  obtain ⟨χ, d, cV, dV, hχ, hcV, hfX, -, hfV, hfC⟩ := hs.exists_charts hX hconn hcomm
  obtain ⟨χ', d', cV', dV', hχ', hcV', hfX', -, hfV', hfC'⟩ :=
    hs'.exists_charts hX' hconn' hcomm'
  obtain ⟨bV, hlV, hbV⟩ := hcV.exists_isLatticeCover
  obtain ⟨bX, hlX, hbX⟩ := hχ.exists_isLatticeCover
  obtain ⟨bV', hlV', hbV'⟩ := hcV'.exists_isLatticeCover
  obtain ⟨bX', hlX', hbX'⟩ := hχ'.exists_isLatticeCover
  obtain ⟨j, δ, k, ε, -, hε, hk, hlin, hside, hpair⟩ := exists_splitShear hm hX hX' hT hT' hs hs'
    hχ hχ' hcV hcV' hfV hfC hfX hfV' hfC' hfX' hbV hbX hbV' hbX' hpq hordV hordC hordV' hordC'
  obtain ⟨gV, hgVK, hgV, hbij, hgc⟩ := hcV.exists_shear hcV' k hε
  have hordV'' : fibreOrders hV = fibreOrders hV' :=
    Set.ext fun m => (hordV m).trans (hordV' m).symm
  have hordC'' : fibreOrders hC = fibreOrders hC' :=
    Set.ext fun m => (hordC m).trans (hordC' m).symm
  let gC : E3 → E3 := (frontier V).piecewise gV g
  have hCV : EqOn gC gV (frontier V) := piecewise_eqOn _ _ _
  have hCX : EqOn gC g (frontier X) := fun z hz =>
    piecewise_eq_of_notMem _ _ _ (disjoint_left.1 hs.disjoint_frontiers hz)
  refine ⟨gV, gC, hgVK.mono (shearSize_le le_rfl hk), ?_,
    isSeifertMatched_solid hs.level_left.isFibreClass hs'.level_left.isFibreClass
      hs.level_left.polyhedron.isCompact.isClosed hs'.level_left.polyhedron.isCompact.isClosed
      hcV hcV' hfV hfV' hbV hbV' hgV hbij hgc hside hordV'',
    hm.outer hX hX' hT hT' hs hs' hχ hχ' hcV hcV' hfC hfX hfC' hfX' hbV hbV' hbX hbX' hgV hbij
      hgc hCV hCX hlin hpair hordC'', hCV, hCX⟩
  rw [hs.frontier_right]
  exact (hg.congr fun z hz => (hCX hz).symm).union
    ((hgVK.mono (shearSize_le le_rfl hk)).congr fun z hz => (hCV hz).symm)

end LowDimensionalTopology.Tower

end
