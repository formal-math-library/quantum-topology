/-
Matched toral levels from matched splits.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SolidSplit
import Canon.Lemmas.LowDimensionalTopology.Tower.Straightened

/-!
# Pieces from split levels

Two matched toral levels are split as a solid torus and a level with two tori, with matched maps of
the new tori.  The solid tori are filled; the outer levels are cut along matched bands, and as
their fibre is unique and the orders have least common multiples, what is left are solid tori
again.  The two maps glue along the torus.

## Main results

* `LowDimensionalTopology.Tower.exists_pieces_toral`: toral levels from matched splits, the bands and the
  solid tori.

This file contains auxiliary lemmas only.
-/

open Set Topology Diagram
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- A band of a level with two tori has an end in each. -/
theorem IsSeifertBand.mem_ends_of_two {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {A B : Set (EuclideanSpace ℝ (Fin 3))} (hb : IsSeifertBand X h β) (hA : IsConnected A)
    (hB : IsConnected B) (hfr : frontier X = A ∪ B) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ frontier X) :
    y ∈ connectedComponentIn (frontier X) (β (1, 0, 0)) ∪
      connectedComponentIn (frontier X) (β (1, 1, 0)) := by
  have hend : ∀ e : ℝ, e = 0 ∨ e = 1 → β (1, e, 0) ∈ A ∪ B := fun e he =>
    hfr.subset ((hb.mem_frontier_iff (1, e, 0) ⟨trivial, by rcases he with rfl | rfl <;> norm_num,
      by norm_num⟩).2 he)
  have hcomp : ∀ {S : Set E3}, IsConnected S → S ⊆ frontier X → ∀ {p}, p ∈ S →
      S ⊆ connectedComponentIn (frontier X) p := fun {S} hS hSX {p} hp =>
    (hS : IsConnected S).isPreconnected.subset_connectedComponentIn hp hSX
  have hAX : A ⊆ frontier X := hfr ▸ subset_union_left
  have hBX : B ⊆ frontier X := hfr ▸ subset_union_right
  have hne := hb.components_ne
  have hy' := hfr.subset hy
  rcases hend 0 (.inl rfl) with h0 | h0 <;> rcases hend 1 (.inr rfl) with h1 | h1
  · exact absurd (connectedComponentIn_eq (hcomp hA hAX h0 h1)) hne
  · exact hy'.imp (hcomp hA hAX h0 ·) (hcomp hB hBX h1 ·)
  · exact hy'.symm.imp (hcomp hB hBX h0 ·) (hcomp hA hAX h1 ·)
  · exact absurd (connectedComponentIn_eq (hcomp hB hBX h0 h1)) hne

/-- The outer piece of a split has two tori. -/
theorem IsSolidSplit.not_isConnected_frontier {B : ℕ} {V C : Set E3}
    {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x}
    (hs : IsSolidSplit B X h V C hV hC) (hconn : IsConnected (frontier X)) :
    ¬ IsConnected (frontier C) := fun hc => by
  obtain ⟨eV⟩ := hs.solidTorus
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hc.isPreconnected _ _ isClosed_frontier
    isClosed_frontier hs.frontier_right.subset
    (hconn.nonempty.mono fun y hy => ⟨hs.frontier_right.superset (.inl hy), hy⟩)
    ((hs.level_left.isConnected_frontier_of_solidTorus eV).nonempty.mono
      fun y hy => ⟨hs.frontier_right.superset (.inr hy), hy⟩)
  exact hy.2 (hs.subset_interior (hs.level_left.polyhedron.isClosed.frontier_subset hy'))

/-- **Toral levels from matched splits.**  `hsplit`: two matched toral levels are split, with maps
that match the two sides and agree with the given one outside, the outer side having a group that
is not commutative and orders with least common multiples.  With matched bands and maps of solid
tori they have a bounded map. -/
theorem exists_pieces_toral {cB cS cM : ℕ}
    (hband : ∀ (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → ¬ IsConnected (frontier X) →
      let B := iteratedExp cB (t + N + 10)
      ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x)
        (β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
        IsSeifertBand X h₂ β ∧ IsSeifertBand X' h₂' β' ∧
        (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
        (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
        IsPolyhedronWith B (seifertCut X β) ∧ IsPolyhedronWith B (seifertCut X' β') ∧
        HasPiecesOn B G (β '' seifertBandBox 1))
    (hsolid : ∀ (t N : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → IsConnected (frontier X) →
      (∃ (γ : C(Circle, frontier X)) (γX : C(Circle, X)),
        (∀ z, (γX z : EuclideanSpace ℝ (Fin 3)) = γ z) ∧ ¬ γ.Nullhomotopic ∧ γX.Nullhomotopic) →
      (∃ (γ : C(Circle, frontier X')) (γX : C(Circle, X')),
        (∀ z, (γX z : EuclideanSpace ℝ (Fin 3)) = γ z) ∧ ¬ γ.Nullhomotopic ∧ γX.Nullhomotopic) →
      ∃ f, HasPiecesOn (iteratedExp cS (t + N + 10)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
        EqOn f g (frontier X))
    (hsplit : ∀ (t N : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → IsConnected (frontier X) →
      IsToralPiece X → IsToralPiece X' →
      Nonempty (Manifold3.SeifertFibration X) → Nonempty (Manifold3.SeifertFibration X') →
      let B := iteratedExp cM (t + N + 10)
      ∃ (V C V' C' : Set (EuclideanSpace ℝ (Fin 3))) (hV : ∀ x : V, FundamentalGroup V x)
        (hC : ∀ x : C, FundamentalGroup C x) (hV' : ∀ x : V', FundamentalGroup V' x)
        (hC' : ∀ x : C', FundamentalGroup C' x)
        (gV gC : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsSolidSplit B X h V C hV hC ∧ IsSolidSplit B X' h' V' C' hV' hC' ∧
        HasPiecesOn B gV (frontier V) ∧ HasPiecesOn B gC (frontier C) ∧
        IsSeifertMatched V hV V' hV' gV ∧ IsSeifertMatched C hC C' hC' gC ∧
        EqOn gC gV (frontier V) ∧ EqOn gC g (frontier X) ∧ ¬ IsConnected (frontier C) ∧
        (∃ (x : C) (a b : FundamentalGroup C x), ¬ Commute a b) ∧
        ∀ a ∈ fibreOrders hC, ∀ b ∈ fibreOrders hC, Nat.lcm a b ∈ fibreOrders hC)
    (t N : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3))) (h : ∀ x : X, FundamentalGroup X x)
    (h' : ∀ x : X', FundamentalGroup X' x)
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t X' h') (hg : HasPiecesOn N g (frontier X))
    (hm : IsSeifertMatched X h X' h' g) (hc : IsConnected (frontier X))
    (hT : IsToralPiece X) (hT' : IsToralPiece X')
    (hS : Nonempty (Manifold3.SeifertFibration X))
    (hS' : Nonempty (Manifold3.SeifertFibration X')) :
    ∃ f, HasPiecesOn (iteratedExp (cB + cS + cM + 20) (t + N + 10)) f X ∧ ContinuousOn f X ∧
      BijOn f X X' ∧ EqOn f g (frontier X) := by
  obtain ⟨V, C, V', C', hV, hC, hV', hC', gV, gC, hs, hs', hgV, hgC, hmV, hmC, hVC, hCg, hnc,
    hcomm, hlcm⟩ := hsplit t N X X' h h' g hX hX' hg hm hc hT hT' hS hS'
  set x := t + N + 10 with hx
  set B := iteratedExp cM x with hB
  obtain ⟨eV⟩ := hs.solidTorus
  obtain ⟨eV'⟩ := hs'.solidTorus
  have hfrV := hs.level_left.isConnected_frontier_of_solidTorus eV
  have hfrV' := hs'.level_left.isConnected_frontier_of_solidTorus eV'
  -- the solid tori
  obtain ⟨fV, hfVK, hfVc, hfV, hfVg⟩ := hsolid B B V V' hV hV' gV hs.level_left hs'.level_left hgV
    hmV hfrV (hs.level_left.exists_compressing_loop eV) (hs'.level_left.exists_compressing_loop eV')
  -- the outer levels, cut along matched bands
  obtain ⟨h₂, h₂', β, β', G, hC₂, hC₂', hm₂, hb, hb', hends, hG, hP, hP', hGB⟩ :=
    hband B B C hC C' hC' gC hs.level_right hs'.level_right hgC hmC hnc
  set B₁ := iteratedExp cB (B + B + 10)
  obtain ⟨h₁, h₁', g₁, hl₁, hl₁', hg₁, hm₁, -, hback⟩ :=
    exists_matched_seifertCut hC₂ hC₂' hgC hm₂ hb hb' hends hG hP hP' hGB
  have horders : fibreOrders h₂ = fibreOrders hC := by
    rcases hs.level_right.eq_or_eq_inv_of_not_commute hC₂ hnc hcomm with he | he
    · rw [show h₂ = hC from funext he]
    · exact fibreOrders_eq_of_forall_eq_inv he
  obtain ⟨hc₁, ⟨e₁⟩⟩ := hb.nonempty_solidTorus_seifertCut hC₂ hP
    (fun y hy => hb.mem_ends_of_two hc hfrV hs.frontier_right hy) (horders.symm ▸ hlcm)
  obtain ⟨e₁'⟩ := (hm₁.solidTorus_iff hl₁ hl₁' hc₁).1 ⟨e₁⟩
  obtain ⟨f₁, hf₁K, hf₁c, hf₁, hf₁g⟩ := hsolid B₁ (B + B₁) _ _ h₁ h₁' g₁ hl₁ hl₁' hg₁ hm₁ hc₁
    (hl₁.exists_compressing_loop e₁) (hl₁'.exists_compressing_loop e₁')
  obtain ⟨fC, hfCK, hfCc, hfC, hfCg⟩ := hback _ f₁ hf₁K hf₁c hf₁ hf₁g
  -- glued along the torus
  have hVC' : frontier V ⊆ frontier C := hs.frontier_right ▸ subset_union_right
  have hXC : frontier X ⊆ frontier C := hs.frontier_right ▸ subset_union_left
  have hagree : EqOn fV fC (V ∩ C) := fun y hy => by
    rw [hs.inter_eq] at hy
    rw [hfVg hy, hfCg (hVC' hy), hVC hy]
  have himage : fV '' (V ∩ C) = V' ∩ C' := by
    rw [hs.inter_eq, hs'.inter_eq, hfVg.image_eq, hmV.bijOn.image_eq]
  obtain ⟨f, hfK, hfc, hf, -, hfB⟩ := exists_glue_pair hs.level_left.polyhedron.isClosed
    hs.level_right.polyhedron.isClosed hfVK hfCK hfVc hfCc hfV hfC hagree himage
  rw [hs.union_eq] at hfK hfc hf
  rw [hs'.union_eq] at hf
  refine ⟨f, hfK.mono ?_, hfc, hf, fun y hy => ?_⟩
  · -- the bound
    have hx0 : 0 < x := by omega
    have lift : ∀ {a k k' : ℕ}, k ≤ k' → a ≤ iteratedExp k x → a ≤ iteratedExp k' x :=
      fun hk ha => ha.trans (iteratedExp_le_iteratedExp hk le_rfl)
    have small : ∀ {a : ℕ} (k : ℕ), a ≤ 10 → a ≤ iteratedExp k x := fun k ha =>
      (ha.trans (by omega : 10 ≤ x)).trans (self_le_iteratedExp k x)
    have h2B : B + B + 10 ≤ iteratedExp (cM + 3) x := by
      rw [← two_mul]
      exact iteratedExp_linear_le hx0 (small cM (by norm_num)) le_rfl (small cM le_rfl)
    have hB₁ : B₁ ≤ iteratedExp (cB + (cM + 3)) x :=
      (iteratedExp_mono_right cB h2B).trans_eq (iteratedExp_add cB _ x).symm
    have hV1 : iteratedExp cS (B + B + 10) ≤ iteratedExp (cB + cS + cM + 12) x :=
      ((iteratedExp_mono_right cS h2B).trans_eq (iteratedExp_add cS _ x).symm).trans
        (iteratedExp_le_iteratedExp (by omega) le_rfl)
    have hsum : B₁ + (B + B₁) + 10 ≤ iteratedExp (cB + cM + 10) x := by
      have h1 : 2 * B₁ + B ≤ iteratedExp (cB + cM + 6) x :=
        lift (by omega) (iteratedExp_linear_le hx0 (small (cB + (cM + 3)) (by norm_num)) hB₁
          (lift (by omega) (le_refl B)))
      have h2 : 1 * (2 * B₁ + B) + 10 ≤ iteratedExp (cB + cM + 9) x :=
        iteratedExp_linear_le hx0 (small _ (by norm_num)) h1 (small _ le_rfl)
      exact le_trans (by omega) (lift (by omega) h2)
    have hC1 : iteratedExp cS (B₁ + (B + B₁) + 10) ≤ iteratedExp (cB + cS + cM + 12) x :=
      ((iteratedExp_mono_right cS hsum).trans_eq (iteratedExp_add cS _ x).symm).trans
        (iteratedExp_le_iteratedExp (by omega) le_rfl)
    have hB₁' : B₁ ≤ iteratedExp (cB + cS + cM + 12) x := lift (by omega) hB₁
    have h3 : 3 * iteratedExp (cB + cS + cM + 12) x + 0 ≤ iteratedExp (cB + cS + cM + 15) x :=
      iteratedExp_linear_le hx0 (small _ (by norm_num)) le_rfl (Nat.zero_le _)
    exact le_trans (by omega) (lift (by omega) h3)
  · rw [hfB (hs.level_right.polyhedron.isClosed.frontier_subset (hXC hy)), hfCg (hXC hy), hCg hy]

end LowDimensionalTopology.Tower
