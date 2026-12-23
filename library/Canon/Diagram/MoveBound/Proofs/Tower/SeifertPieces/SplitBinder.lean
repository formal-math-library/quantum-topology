/-
The split of a level with one torus from a chart of its frontier.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CablingSides
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.FibreChart
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SeparatingTorus
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SidesExchange
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SolidSplitOrders
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitBand
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitMatching
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitOrders
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# The split of a toral level

A chart of the frontier of a toral level with one torus, its first circle of the class of the
fibre, gives a bounded drilled level, a bounded torus that separates the old torus from the tube,
and the two bounded sides of that torus, which are a split with coprime windings.  When two matched
levels have their windings the other way round, the split of one is exchanged.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_cablingSplit`: the bounded sides.
* `LowDimensionalTopology.Tower.IsOrderedSplit`: a split with its two windings.
* `LowDimensionalTopology.Tower.IsSeifertMatched.exists_orderedSplits`: **splits with the same windings**.
* `LowDimensionalTopology.Tower.exists_matched_splits`: matched splits of matched levels.
-/

open Set Topology
open Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A tower above the size of the two sides. -/
theorem cablingSize_le {t x : ℕ} (ht : t ≤ x) (hx : 30 ≤ x) :
    (128 * (t + iteratedExp 40 x + iteratedExp 60 (iteratedExp 40 x + 10)) + 2) ^ 12 ≤
      iteratedExp 120 x := by
  have h40 : iteratedExp 40 x + 10 ≤ iteratedExp 41 x :=
    calc iteratedExp 40 x + 10 ≤ 2 * iteratedExp 40 x := by
          have := self_le_iteratedExp 40 x
          omega
      _ ≤ iteratedExp 41 x := two_mul_iteratedExp_le 40 (x := x) (by omega)
  have hs : iteratedExp 60 (iteratedExp 40 x + 10) ≤ iteratedExp 101 x :=
    (iteratedExp_mono_right 60 h40).trans (by rw [← iteratedExp_add])
  have ht' : t ≤ iteratedExp 101 x := ht.trans (self_le_iteratedExp _ _)
  have hu : iteratedExp 40 x ≤ iteratedExp 101 x :=
    iteratedExp_le_iteratedExp (by norm_num) le_rfl
  have hbig : 386 ≤ iteratedExp 101 x := by
    have h2 : 2 ^ 30 ≤ iteratedExp 1 x := by
      rw [iteratedExp_succ, iteratedExp_zero]
      exact Nat.pow_le_pow_right (by norm_num) hx
    have := iteratedExp_le_iteratedExp (show 1 ≤ 101 by norm_num) (le_refl x)
    omega
  refine (Nat.pow_le_pow_left (?_ : _ ≤ iteratedExp 101 x * iteratedExp 101 x) 12).trans ?_
  · nlinarith
  have h12 : 12 ≤ iteratedExp 105 x := le_trans (by omega) (self_le_iteratedExp _ _)
  refine le_trans (iteratedExp_pow_le (by omega)
    ((iteratedExp_mul_le (by omega) le_rfl le_rfl).trans
    (iteratedExp_le_iteratedExp (show _ ≤ 105 by norm_num) le_rfl)) h12) ?_
  exact iteratedExp_le_iteratedExp (by norm_num) le_rfl

variable {t N : ℕ} {X : Set E3} {h : ∀ x : X, FundamentalGroup X x}

/-- **The sides of a bounded torus of a drilled level**, from a chart with the fibre first. -/
theorem IsSeifertLevel.exists_cablingSplit {χ : ℂ → E3} {d : E3 → ℂ} (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hT : IsToralPiece X) (S : Manifold3.SeifertFibration X)
    (hχ : IsTorusChart N (frontier X) χ d)
    (hfibre : ∀ x : X, (x : E3) = χ 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ ((s : ℝ) : ℂ)) ∧ fromPath (qmk l) = h x) :
    let B := iteratedExp 120 (t + N + 30)
    ∃ c ci τ, IsCollarDrilled X h c ci N χ d τ ∧
      ∃ hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y,
        IsSeifertLevel B (X \ τ.openSet) hY ∧
        (∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
          (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
            h (Set.inclusion sdiff_subset y)) ∧
        ∃ T V C, IsCablingSplit B X τ T V C ∧ Manifold3.IsIrreducible V ∧
          frontier (V \ τ.openSet) = frontier τ.openSet ∪ T ∧
          ∀ S, S = C ∨ S = V \ τ.openSet → IsPolyhedronWith B S ∧ IsConnected S ∧
            TopManifold.IsTopologicalManifold 3 S ∧ Manifold3.IsIrreducible S ∧
            (∀ z ∈ frontier S,
              Nonempty (connectedComponentIn (frontier S) z ≃ₜ Circle × Circle)) ∧
            IsToralPiece S := by
  intro B
  set x := t + N + 30 with hx
  obtain ⟨c, ci, τ, hd, -, -, hu⟩ := exists_isCollarDrilled hX hχ hfibre
  have hu' : IsPolyhedronWith (iteratedExp 40 x) (X \ τ.openSet) :=
    hu.mono (iteratedExp_mono_right 40 (by omega))
  have h120 : iteratedExp 40 x ≤ B :=
    iteratedExp_le_iteratedExp (show (40 : ℕ) ≤ 120 by norm_num) (le_refl x)
  obtain ⟨hY, -, hYl, hincl⟩ := hd.exists_isFibreClass hX
  obtain ⟨T, hTi, hTp, hTt, hTnp, hsep⟩ := hd.exists_separatingTorus hX hconn hT S hu'
  obtain ⟨V, C, hs, hirrV, hfW, -, hside⟩ :=
    hd.exists_isCablingSplit hX hconn hu' hTi hTp hTt hTnp hsep
  have hB : (128 * (t + iteratedExp 40 x + iteratedExp 60 (iteratedExp 40 x + 10)) + 2) ^ 12 ≤ B :=
    cablingSize_le (x := x) (by omega) (by omega)
  clear_value B
  refine ⟨c, ci, τ, hd, hY, hYl (u := B) (hu'.mono h120), hincl, T, V, C,
    { hs with polyhedronV := hs.polyhedronV.mono hB, polyhedronC := hs.polyhedronC.mono hB },
    hirrV, hfW, fun S' hS' => ?_⟩
  exact ⟨(hside S' hS').1.mono hB, (hside S' hS').2⟩

/-- A split whose solid torus has winding `p` and whose outer piece has the one exceptional order
`q`, coprime to it. -/
structure IsOrderedSplit (B : ℕ) (X : Set E3) (h : ∀ x : X, FundamentalGroup X x) (p q : ℕ)
    (V C : Set E3) (hV : ∀ x : V, FundamentalGroup V x)
    (hC : ∀ x : C, FundamentalGroup C x) : Prop where
  split : IsSolidSplit B X h V C hV hC
  two_le_left : 2 ≤ p
  two_le_right : 2 ≤ q
  coprime : p.Coprime q
  not_commute : ∀ x : C, ∃ a b : FundamentalGroup C x, ¬ Commute a b
  orders : ∀ k, k ∈ fibreOrders h ↔ k ∣ p ∨ k ∣ q
  orders_left : ∀ k, k ∈ fibreOrders hV ↔ k ∣ p
  orders_right : ∀ k, k ∈ fibreOrders hC ↔ k ∣ q

/-- A larger size is one as well. -/
theorem IsOrderedSplit.mono {B B' p q : ℕ} {V C : Set E3} {hV : ∀ x : V, FundamentalGroup V x}
    {hC : ∀ x : C, FundamentalGroup C x} (hs : IsOrderedSplit B X h p q V C hV hC)
    (hB : B ≤ B') : IsOrderedSplit B' X h p q V C hV hC :=
  { hs with split := hs.split.mono hB }

/-- The orders have least common multiples. -/
theorem IsOrderedSplit.lcm_mem {B p q : ℕ} {V C : Set E3} {hV : ∀ x : V, FundamentalGroup V x}
    {hC : ∀ x : C, FundamentalGroup C x} (hs : IsOrderedSplit B X h p q V C hV hC) :
    ∀ a ∈ fibreOrders hC, ∀ b ∈ fibreOrders hC, Nat.lcm a b ∈ fibreOrders hC := fun a ha b hb =>
  (hs.orders_right _).2 (Nat.lcm_dvd ((hs.orders_right a).1 ha) ((hs.orders_right b).1 hb))

/-- Two pairs of coprime orders with the same divisors agree, in one of the two orders. -/
theorem eq_or_swap_of_orders {p q p' q' : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hp' : 2 ≤ p')
    (hq' : 2 ≤ q') (hpq : p.Coprime q) (hpq' : p'.Coprime q')
    (h : ∀ k, k ∣ p ∨ k ∣ q ↔ k ∣ p' ∨ k ∣ q') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have key : ∀ {a b c d : ℕ}, 2 ≤ a → a.Coprime c → b.Coprime d → 2 ≤ c → (a ∣ b) →
      (b ∣ a ∨ b ∣ c) → (c ∣ b ∨ c ∣ d) → (d ∣ a ∨ d ∣ c) → 2 ≤ d → a = b ∧ c = d := by
    intro a b c d ha hac hbd hc hab hb hcd hd hd2
    have hab' : a = b := Nat.dvd_antisymm hab (hb.resolve_right fun hbc => by
      have := hac.eq_one_of_dvd (hab.trans hbc)
      omega)
    subst hab'
    refine ⟨rfl, Nat.dvd_antisymm (hcd.resolve_left fun hca => ?_) (hd.resolve_left fun hda => ?_)⟩
    · have := hac.symm.eq_one_of_dvd hca
      omega
    · have := hbd.symm.eq_one_of_dvd hda
      omega
  rcases (h p).1 (.inl dvd_rfl) with hpp | hpp
  · exact .inl (key hp hpq hpq' hq hpp ((h p').2 (.inl dvd_rfl)) ((h q).1 (.inr dvd_rfl))
      ((h q').2 (.inr dvd_rfl)) hq')
  · exact .inr (key hp hpq hpq'.symm hq hpp ((h q').2 (.inr dvd_rfl))
      ((h q).1 (.inr dvd_rfl)).symm ((h p').2 (.inl dvd_rfl)) hp')

/-- A tower above the size of the split. -/
theorem splitSize_le (t : ℕ) :
    iteratedExp 120 (t + iteratedExp 65 (t + 10) + 30) ≤ iteratedExp 190 (t + 10) := by
  set x := t + 10
  have h1 : t + iteratedExp 65 x + 30 ≤ iteratedExp 68 x := by
    have h2 : 4 * iteratedExp 65 x + 0 ≤ iteratedExp 68 x :=
      iteratedExp_linear_le (by omega) (le_trans (by omega : 4 ≤ x) (self_le_iteratedExp _ _))
        le_rfl (Nat.zero_le _)
    have := self_le_iteratedExp 65 x
    omega
  exact ((iteratedExp_mono_right 120 h1).trans_eq (iteratedExp_add 120 68 x).symm).trans
    (iteratedExp_le_iteratedExp (show 120 + 68 ≤ 190 by norm_num) le_rfl)

/-- **The split** of a toral level with one torus. -/
theorem IsSeifertLevel.exists_orderedSplit (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hS : Nonempty (Manifold3.SeifertFibration X)) :
    ∃ (p q : ℕ) (V C : Set E3) (hV : ∀ x : V, FundamentalGroup V x)
      (hC : ∀ x : C, FundamentalGroup C x),
      IsOrderedSplit (iteratedExp 190 (t + 10)) X h p q V C hV hC := by
  obtain ⟨χ, d, hχ, hfibre⟩ := hX.exists_fibreChart_one hconn hT hS
  obtain ⟨S⟩ := hS
  obtain ⟨c, ci, τ, hd, hY, hYl, hincl, T, V, C, hs, hirrV, hfW, hside⟩ :=
    hX.exists_cablingSplit hconn hT S hχ hfibre
  obtain ⟨hV, hC, p, q, hsp, hp, hq, hpq, hnc, ho, hoV, hoC⟩ :=
    hd.exists_solidSplit_orders hX hconn hT hYl hincl hs hirrV hfW hside
  exact ⟨p, q, V, C, hV, hC, ⟨hsp.mono (splitSize_le t), hp, hq, hpq, hnc, ho, hoV, hoC⟩⟩

/-- A map of the level winds along the fibre by the product of the orders. -/
theorem IsOrderedSplit.exists_winding {B p q : ℕ} {V C : Set E3}
    {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x}
    (hs : IsOrderedSplit B X h p q V C hV hC) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) :
    ∃ (f : C(X, Circle)) (x : X),
      Multiplicative.toAdd (circleHom f x (h x)) = (p : ℤ) * q := by
  obtain ⟨x₀⟩ := hs.split.level_right.isConnected.nonempty.to_subtype
  obtain ⟨χ, d, cV, dV, hχ, hcV, hfibX, hfib, hfibV, hfibC⟩ :=
    hs.split.exists_charts hX hconn ⟨x₀, hs.not_commute x₀⟩
  let bV : C(ℂ, frontier V) := ⟨fun z => ⟨cV z, hcV.apply_mem z⟩, hcV.continuous.subtype_mk _⟩
  let bX : C(ℂ, frontier X) := ⟨fun z => ⟨χ z, hχ.apply_mem z⟩, hχ.continuous.subtype_mk _⟩
  obtain ⟨-, -, v, a, K, s, s₂, -, -, -, -, hSX, -, -⟩ := hs.split.exists_periods hX hχ hcV hfibV
    hfibC hfibX (bV := bV) (bX := bX) (fun _ => rfl) (fun _ => rfl) hs.coprime hs.orders_left
    hs.orders_right
  obtain ⟨f, g, hf, hgf, hper⟩ : ((q : ℤ) * p, a) ∈ sidePeriods bX X :=
    hSX.symm ▸ ⟨1, one_smul _ _⟩
  let ψ : C(X, Circle) := ⟨X.domRestrict f, hf.domRestrict⟩
  obtain ⟨G, hG, hGper⟩ := (hχ.isLatticeCover (b := bX) fun _ => rfl).exists_lift_periods g
  rw [hper] at hGper
  let cX : ℂ → X := fun z => ⟨χ z, hX.polyhedron.isClosed.frontier_subset (hχ.apply_mem z)⟩
  have hG' : ∀ z, Circle.exp (2 * Real.pi * G z) = ψ (cX z) := fun z => by
    rw [hG, hgf]
    rfl
  obtain ⟨l, hl, hlh⟩ := hfib (cX 0) rfl
  refine ⟨ψ, cX 0, ?_⟩
  rw [← hlh, circleHom_line ψ hG' hGper 1 0 l fun s => Subtype.ext (by simp [cX, hl])]
  simp

/-- A tower above the size of the exchanged split. -/
theorem swappedSize_le (cB t : ℕ) :
    iteratedExp 40 (t + iteratedExp (cB + 203) (t + 10) + 30) ≤
      iteratedExp (cB + 250) (t + 10) := by
  set x := t + 10
  have h1 : t + iteratedExp (cB + 203) x + 30 ≤ iteratedExp (cB + 206) x := by
    have h2 : 4 * iteratedExp (cB + 203) x + 0 ≤ iteratedExp (cB + 206) x :=
      iteratedExp_linear_le (by omega) (le_trans (by omega : 4 ≤ x) (self_le_iteratedExp _ _))
        le_rfl (Nat.zero_le _)
    have := self_le_iteratedExp (cB + 203) x
    omega
  exact ((iteratedExp_mono_right 40 h1).trans_eq (iteratedExp_add 40 _ x).symm).trans
    (iteratedExp_le_iteratedExp (show 40 + (cB + 206) ≤ cB + 250 by omega) le_rfl)

/-- **The exchanged split.** -/
theorem IsOrderedSplit.exists_swapped {cB : ℕ}
    (hband : ∀ (t N : ℕ) (X : Set E3) (h : ∀ x : X, FundamentalGroup X x) (X' : Set E3)
      (h' : ∀ x : X', FundamentalGroup X' x) (g : E3 → E3),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → ¬ IsConnected (frontier X) →
      let B := iteratedExp cB (t + N + 10)
      ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x)
        (β β' : Circle × ℝ × ℝ → E3) (G : E3 → E3),
        IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
        IsSeifertBand X h₂ β ∧ IsSeifertBand X' h₂' β' ∧
        (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
        (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
        IsPolyhedronWith B (seifertCut X β) ∧ IsPolyhedronWith B (seifertCut X' β') ∧
        HasPiecesOn B G (β '' seifertBandBox 1))
    {p q : ℕ} {V C : Set E3} {hV : ∀ x : V, FundamentalGroup V x}
    {hC : ∀ x : C, FundamentalGroup C x}
    (hs : IsOrderedSplit (iteratedExp 190 (t + 10)) X h p q V C hV hC) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) :
    ∃ (V₂ C₂ : Set E3) (hV₂ : ∀ x : V₂, FundamentalGroup V₂ x)
      (hC₂ : ∀ x : C₂, FundamentalGroup C₂ x),
      IsOrderedSplit (iteratedExp (cB + 250) (t + 10)) X h q p V₂ C₂ hV₂ hC₂ := by
  obtain ⟨x₀⟩ := hs.split.level_right.isConnected.nonempty.to_subtype
  obtain ⟨β, hβ, hP, ⟨e⟩⟩ :=
    hs.split.exists_bandCut hband hconn ⟨x₀, hs.not_commute x₀⟩ hs.lcm_mem
  have h190 : iteratedExp 190 (t + 10) ≤ iteratedExp (cB + 203) (t + 10) :=
    iteratedExp_le_iteratedExp (by omega) le_rfl
  have hB : iteratedExp (cB + 10) (iteratedExp 190 (t + 10) + 10) ≤
      iteratedExp (cB + 203) (t + 10) := by
    refine ((iteratedExp_mono_right (cB + 10) (show _ ≤ iteratedExp 193 (t + 10) from ?_)).trans_eq
      (iteratedExp_add (cB + 10) 193 _).symm).trans (iteratedExp_le_iteratedExp (by omega) le_rfl)
    refine le_trans ?_ (iteratedExp_linear_le (a := 2) (b := iteratedExp 190 (t + 10)) (c := 0)
      (by omega) (le_trans (by omega : 2 ≤ t + 10) (self_le_iteratedExp _ _)) le_rfl
      (Nat.zero_le _))
    have := self_le_iteratedExp 190 (t + 10)
    omega
  obtain ⟨V₂, C₂, hV₂, hC₂, hs₂, ho, hsub⟩ :=
    (hs.split.mono h190).exists_exchanged hX hconn hβ (hP.mono hB) e
  have hoV : ∀ k, k ∈ fibreOrders hV₂ ↔ k ∣ q := fun k => ho ▸ hs.orders_right k
  obtain ⟨f, y, hf⟩ := hs.exists_winding hX hconn
  obtain ⟨hnc, hoC⟩ := hs₂.outer_orders hX hconn hs.two_le_left hoV
    (hsub ((hs.orders_left p).2 dvd_rfl)) hf
  exact ⟨V₂, C₂, hV₂, hC₂, hs₂.mono (swappedSize_le cB t), hs.two_le_right, hs.two_le_left,
    hs.coprime.symm, hnc, fun k => (hs.orders k).trans or_comm, hoV, hoC⟩

/-- **Splits of two matched levels with the same windings.** -/
theorem IsSeifertMatched.exists_orderedSplits {cB t' : ℕ}
    (hband : ∀ (t N : ℕ) (X : Set E3) (h : ∀ x : X, FundamentalGroup X x) (X' : Set E3)
      (h' : ∀ x : X', FundamentalGroup X' x) (g : E3 → E3),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → ¬ IsConnected (frontier X) →
      let B := iteratedExp cB (t + N + 10)
      ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x)
        (β β' : Circle × ℝ × ℝ → E3) (G : E3 → E3),
        IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
        IsSeifertBand X h₂ β ∧ IsSeifertBand X' h₂' β' ∧
        (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
        (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
        IsPolyhedronWith B (seifertCut X β) ∧ IsPolyhedronWith B (seifertCut X' β') ∧
        HasPiecesOn B G (β '' seifertBandBox 1))
    {X' : Set E3} {h' : ∀ x : X', FundamentalGroup X' x} {g : E3 → E3}
    (hm : IsSeifertMatched X h X' h' g) (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t' X' h') (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hT' : IsToralPiece X') (hS : Nonempty (Manifold3.SeifertFibration X))
    (hS' : Nonempty (Manifold3.SeifertFibration X')) :
    ∃ (p q : ℕ) (V C V' C' : Set E3) (hV : ∀ x : V, FundamentalGroup V x)
      (hC : ∀ x : C, FundamentalGroup C x) (hV' : ∀ x : V', FundamentalGroup V' x)
      (hC' : ∀ x : C', FundamentalGroup C' x),
      IsOrderedSplit (iteratedExp 190 (t + 10)) X h p q V C hV hC ∧
        IsOrderedSplit (iteratedExp (cB + 250) (t' + 10)) X' h' p q V' C' hV' hC' := by
  have hconn' := hm.isConnected_frontier hconn
  obtain ⟨p, q, V, C, hV, hC, hs⟩ := hX.exists_orderedSplit hconn hT hS
  obtain ⟨p', q', V', C', hV', hC', hs'⟩ := hX'.exists_orderedSplit hconn' hT' hS'
  rcases eq_or_swap_of_orders hs.two_le_left hs.two_le_right hs'.two_le_left hs'.two_le_right
    hs.coprime hs'.coprime (fun k => by rw [← hs.orders, ← hs'.orders, hm.orders]) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p, q, V, C, V', C', hV, hC, hV', hC', hs, hs'.mono
      (iteratedExp_le_iteratedExp (by omega) le_rfl)⟩
  · obtain ⟨V₂, C₂, hV₂, hC₂, hs₂⟩ := hs'.exists_swapped hband hX' hconn'
    exact ⟨p, q, V, C, V₂, C₂, hV, hC, hV₂, hC₂, hs, hs₂⟩

/-- **Matched splits** of two matched toral levels: the input of `exists_pieces_toral`. -/
theorem exists_matched_splits {cB : ℕ}
    (hband : ∀ (t N : ℕ) (X : Set E3) (h : ∀ x : X, FundamentalGroup X x) (X' : Set E3)
      (h' : ∀ x : X', FundamentalGroup X' x) (g : E3 → E3),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → ¬ IsConnected (frontier X) →
      let B := iteratedExp cB (t + N + 10)
      ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x)
        (β β' : Circle × ℝ × ℝ → E3) (G : E3 → E3),
        IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
        IsSeifertBand X h₂ β ∧ IsSeifertBand X' h₂' β' ∧
        (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
        (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
        IsPolyhedronWith B (seifertCut X β) ∧ IsPolyhedronWith B (seifertCut X' β') ∧
        HasPiecesOn B G (β '' seifertBandBox 1))
    (t N : ℕ) (X X' : Set E3) (h : ∀ x : X, FundamentalGroup X x)
    (h' : ∀ x : X', FundamentalGroup X' x) (g : E3 → E3) (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t X' h') (hg : HasPiecesOn N g (frontier X))
    (hm : IsSeifertMatched X h X' h' g) (hc : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hT' : IsToralPiece X') (hS : Nonempty (Manifold3.SeifertFibration X))
    (hS' : Nonempty (Manifold3.SeifertFibration X')) :
    let B := iteratedExp (cB + 400) (t + N + 10)
    ∃ (V C V' C' : Set E3) (hV : ∀ x : V, FundamentalGroup V x)
      (hC : ∀ x : C, FundamentalGroup C x) (hV' : ∀ x : V', FundamentalGroup V' x)
      (hC' : ∀ x : C', FundamentalGroup C' x) (gV gC : E3 → E3),
      IsSolidSplit B X h V C hV hC ∧ IsSolidSplit B X' h' V' C' hV' hC' ∧
      HasPiecesOn B gV (frontier V) ∧ HasPiecesOn B gC (frontier C) ∧
      IsSeifertMatched V hV V' hV' gV ∧ IsSeifertMatched C hC C' hC' gC ∧
      EqOn gC gV (frontier V) ∧ EqOn gC g (frontier X) ∧ ¬ IsConnected (frontier C) ∧
      (∃ (x : C) (a b : FundamentalGroup C x), ¬ Commute a b) ∧
      ∀ a ∈ fibreOrders hC, ∀ b ∈ fibreOrders hC, Nat.lcm a b ∈ fibreOrders hC := by
  intro B
  obtain ⟨p, q, V, C, V', C', hV, hC, hV', hC', hs, hs'⟩ :=
    hm.exists_orderedSplits hband hX hX' hc hT hT' hS hS'
  set x := t + N + 10 with hx
  set B₀ := iteratedExp (cB + 250) x with hB₀
  have hB190 : iteratedExp 190 (t + 10) ≤ B₀ :=
    iteratedExp_le_iteratedExp (by omega) (by omega)
  have hB250 : iteratedExp (cB + 250) (t + 10) ≤ B₀ := iteratedExp_mono_right _ (by omega)
  have hs₀ := hs.mono hB190
  have hs₀' := hs'.mono hB250
  obtain ⟨y⟩ := hs₀.split.level_right.isConnected.nonempty.to_subtype
  obtain ⟨y'⟩ := hs₀'.split.level_right.isConnected.nonempty.to_subtype
  obtain ⟨gV, gC, hgV, hgC, hmV, hmC, hCV, hCX⟩ := hs₀.split.exists_matched hs₀'.split hm hg hX hX'
    hT hT' hc ⟨y, hs₀.not_commute y⟩ ⟨y', hs₀'.not_commute y'⟩ hs₀.coprime hs₀.orders_left
    hs₀.orders_right hs₀'.orders_left hs₀'.orders_right
  have h383 : iteratedExp 130 (B₀ + 10) ≤ iteratedExp (cB + 390) x := by
    have h2 : 1 * B₀ + 10 ≤ iteratedExp (cB + 250 + 3) x :=
      iteratedExp_linear_le (by omega) (le_trans (by omega : 1 ≤ x) (self_le_iteratedExp _ _))
        le_rfl (le_trans (by omega : 10 ≤ x) (self_le_iteratedExp _ _))
    rw [one_mul, show cB + 250 + 3 = cB + 253 from rfl] at h2
    exact ((iteratedExp_mono_right 130 h2).trans_eq
      (iteratedExp_add 130 _ x).symm).trans (iteratedExp_le_iteratedExp (by omega) le_rfl)
  have hN : N + iteratedExp 130 (B₀ + 10) ≤ B := by
    have h2 : 2 * iteratedExp (cB + 390) x + 0 ≤ iteratedExp (cB + 390 + 3) x :=
      iteratedExp_linear_le (by omega) (le_trans (by omega : 2 ≤ x) (self_le_iteratedExp _ _))
        le_rfl (Nat.zero_le _)
    have h3 : iteratedExp (cB + 390 + 3) x ≤ B := iteratedExp_le_iteratedExp (by omega) le_rfl
    have := self_le_iteratedExp (cB + 390) x
    omega
  have hB₀B : B₀ ≤ B := iteratedExp_le_iteratedExp (by omega) le_rfl
  exact ⟨V, C, V', C', hV, hC, hV', hC', gV, gC, hs₀.split.mono hB₀B, hs₀'.split.mono hB₀B,
    hgV.mono (le_trans (Nat.le_add_left _ _) hN), hgC.mono hN, hmV, hmC, hCV, hCX,
    hs₀.split.not_isConnected_frontier hc, ⟨y, hs₀.not_commute y⟩, hs₀.lcm_mem⟩

end LowDimensionalTopology.Tower

end
