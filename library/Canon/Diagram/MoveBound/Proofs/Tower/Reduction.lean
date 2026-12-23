/-
The tower bound from the rows of the geometric half.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.AmbientHomeomorph
import Canon.Diagram.MoveBound.Proofs.Tower.Assembly
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.LowDimensionalTopology.Tower.Unsplit
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# The geometric half from its rows

The pictures and the bounded homeomorphism of the tower bound are put together from five inputs:
a polygon near each diagram, a homeomorphism of space between the two polygons, the reduction to
unsplit sublinks, the exteriors of an unsplit link, and the bounded homeomorphism of exteriors.

## Main results

* `LowDimensionalTopology.Tower.reidemeisterMoves_le_iteratedExp_of_rows`.
-/

open scoped Manifold
open Set Diagram Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A tower is at least as large as its height. -/
theorem le_iteratedExp_self (k : ℕ) {n : ℕ} (hn : 0 < n) : k ≤ iteratedExp k n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := two_mul_iteratedExp_le k hn
    have := self_le_iteratedExp k n
    omega

/-- The size of the exteriors is singly exponential in the number of crossings. -/
theorem exteriorSize_le {n V : ℕ} (hn : 0 < n) (hV : V ≤ 2 * (20 * (n + 2)) ^ 4) :
    2 * (100 * (V + 2)) ^ 70 + 10 ≤ (10 ^ 800) ^ n := by
  have h₁ : (20 * (n + 2)) ^ 4 ≤ 60 ^ 4 * n ^ 4 :=
    (mul_pow 60 n 4) ▸ Nat.pow_le_pow_left (by omega) 4
  have h₂ : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h₃ : 100 * (V + 2) ≤ 10 ^ 10 * n ^ 4 := by
    have : 100 * (V + 2) ≤ 100 * (2 * (60 ^ 4 * n ^ 4) + 2) := by omega
    omega
  have h₄ : (100 * (V + 2)) ^ 70 ≤ (10 ^ 10) ^ 70 * (n ^ 4) ^ 70 :=
    (mul_pow (10 ^ 10) (n ^ 4) 70) ▸ Nat.pow_le_pow_left h₃ 70
  have h₆ : 2 * (100 * (V + 2)) ^ 70 + 10 ≤ 10 ^ 701 * (n ^ 4) ^ 70 := by
    have e : (10 : ℕ) ^ 701 = 10 * (10 ^ 10) ^ 70 := by rw [← pow_mul, ← pow_succ']
    have hp : 1 ≤ (n ^ 4) ^ 70 := Nat.one_le_pow _ _ h₂
    have hq : 10 ≤ (10 ^ 10) ^ 70 := le_trans (by norm_num) (Nat.le_self_pow (by norm_num) _)
    have hr : 10 ≤ (10 ^ 10) ^ 70 * (n ^ 4) ^ 70 := le_mul_of_le_of_one_le hq hp
    rw [e, mul_assoc]
    omega
  have h₇ : (n ^ 4) ^ 70 ≤ (2 ^ 280) ^ n := by
    calc (n ^ 4) ^ 70 = n ^ 280 := by rw [← pow_mul]
      _ ≤ (2 ^ n) ^ 280 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 280
      _ = (2 ^ 280) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h₈ : 10 ^ 701 * 2 ^ 280 ≤ 10 ^ 800 := by
    have h : (2 : ℕ) ^ 280 ≤ 10 ^ 99 := by
      rw [show (280 : ℕ) = 70 * 4 by norm_num, pow_mul]
      refine (Nat.pow_le_pow_left (show 2 ^ 70 ≤ 10 ^ 22 by norm_num) 4).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
    refine (Nat.mul_le_mul_left _ h).trans (le_of_eq ?_)
    rw [← pow_add]
  calc 2 * (100 * (V + 2)) ^ 70 + 10 ≤ 10 ^ 701 * (2 ^ 280) ^ n :=
        h₆.trans (Nat.mul_le_mul_left _ h₇)
    _ ≤ (10 ^ 701) ^ n * (2 ^ 280) ^ n := Nat.mul_le_mul_right _ (Nat.le_self_pow hn.ne' _)
    _ = (10 ^ 701 * 2 ^ 280) ^ n := (mul_pow _ _ _).symm
    _ ≤ (10 ^ 800) ^ n := Nat.pow_le_pow_left h₈ n

/-- The bounds of the rows compose below a tower of height exponential in the crossings. -/
theorem rowsBudget_le {n V x : ℕ} (hn : 0 < n) (hVx : V + 10 ≤ x) (hx : x ≤ (10 ^ 800) ^ n) :
    iteratedExp ((V + 10) ^ 8) (V + iteratedExp 10 (V + iteratedExp (x ^ 1200) x + 10)) ≤
      iteratedExp (((10 ^ 800) ^ 1201) ^ n) n := by
  have hpos : 0 < x := by omega
  set K := iteratedExp (x ^ 1200) x with hK
  have hxK : x ≤ K := self_le_iteratedExp _ _
  have h₁ : 2 * K ≤ iteratedExp (x ^ 1200 + 1) x := two_mul_iteratedExp_le _ hpos
  have h₂ : iteratedExp 10 (V + K + 10) ≤ iteratedExp (x ^ 1200 + 11) x := by
    rw [show x ^ 1200 + 11 = 10 + (x ^ 1200 + 1) by ring, iteratedExp_add 10]
    exact iteratedExp_mono_right _ (le_trans (by omega) h₁)
  have h₃ : 2 * iteratedExp (x ^ 1200 + 11) x ≤ iteratedExp (x ^ 1200 + 12) x :=
    two_mul_iteratedExp_le _ hpos
  have h₄ : x ≤ iteratedExp (x ^ 1200 + 11) x := self_le_iteratedExp _ _
  have h₅ : iteratedExp ((V + 10) ^ 8) (V + iteratedExp 10 (V + K + 10)) ≤
      iteratedExp ((V + 10) ^ 8 + (x ^ 1200 + 12) + x) n := by
    rw [iteratedExp_add _ x, iteratedExp_add]
    refine iteratedExp_mono_right _ (le_trans (by omega) (h₃.trans ?_))
    exact iteratedExp_mono_right _ (le_iteratedExp_self x hn)
  refine h₅.trans (iteratedExp_le_iteratedExp ?_ le_rfl)
  have h₆ : (V + 10) ^ 8 ≤ x ^ 1200 :=
    (Nat.pow_le_pow_left hVx 8).trans (Nat.pow_le_pow_right hpos (by norm_num))
  have h₇ : x ≤ x ^ 1200 := Nat.le_self_pow (by norm_num) x
  calc (V + 10) ^ 8 + (x ^ 1200 + 12) + x ≤ 4 * x ^ 1200 := by
        have : 12 ≤ x ^ 1200 := le_trans (by norm_num) ((Nat.pow_le_pow_left
          (show 10 ≤ x by omega) 1200).trans' (Nat.pow_le_pow_right (show 0 < 10 by norm_num)
            (show 2 ≤ 1200 by norm_num)))
        omega
    _ ≤ x * x ^ 1200 := Nat.mul_le_mul_right _ (by omega)
    _ = x ^ 1201 := (pow_succ' x 1200).symm
    _ ≤ ((10 ^ 800) ^ n) ^ 1201 := Nat.pow_le_pow_left hx 1201
    _ = ((10 ^ 800) ^ 1201) ^ n := by rw [← pow_mul _ n, ← pow_mul _ 1201, mul_comm n]

/-- The base `(10 ^ 800) ^ 1201` leaves room below the bound of Coward and Lackenby. -/
theorem towerBase_add_le : (10 ^ 800) ^ 1201 + 12 ≤ 10 ^ 1000000 := by
  have key : ∀ b e j : ℕ, 2 ≤ b → 12 ≤ b ^ e → e + 1 ≤ j → b ^ e + 12 ≤ b ^ j :=
    fun b e j hb h12 hej =>
      calc b ^ e + 12 ≤ 2 * b ^ e := by omega
        _ ≤ b * b ^ e := Nat.mul_le_mul_right _ hb
        _ = b ^ (e + 1) := (pow_succ' b e).symm
        _ ≤ b ^ j := Nat.pow_le_pow_right (by omega) hej
  rw [← pow_mul]
  refine key 10 _ _ (by norm_num) ?_ (by norm_num)
  exact le_trans (show 12 ≤ 10 ^ 2 by norm_num) (Nat.pow_le_pow_right (show 0 < 10 by norm_num)
    (show 2 ≤ 800 * 1201 by norm_num))

/-- **The tower bound from the rows.**

`hmoves`: a homeomorphism bounded by `N` gives moves.  `hpolygon`: a polygon near a diagram.
`hambient`: a homeomorphism of space between the polygons, up to numbering the components.
`hsplit`: bounded homeomorphisms of unsplit sublinks give one of the link.  `hexteriors`: bounded
exteriors of an unsplit link.  `hpieces`: a bounded map of exteriors given on the frontier. -/
theorem reidemeisterMoves_le_iteratedExp_of_rows
    (hmoves : ∀ (k m m' N : ℕ) [NeZero m] [NeZero m']
      (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
      (w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3))
      (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (E E' : PlaneDiagram k),
      3 ≤ m → 3 ≤ m' → IsEmbedded (cyclicNext (Fin k) m) v → Regular (cyclicNext (Fin k) m) v →
      IsEmbedded (cyclicNext (Fin k) m') w → Regular (cyclicNext (Fin k) m') w →
      IsPLWithin N h → IsImage h v w → IsRoundingOf E v → IsRoundingOf E' w →
      JoinedWithin (iteratedExp 8 (k * m + k * m' + N)) E E')
    (hpolygon : ∀ (k : ℕ) (A : PlaneDiagram k), A.IsConnected →
      ∃ (m : ℕ) (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (E : PlaneDiagram k), 4 ≤ m ∧
        k * m ≤ (20 * (A.crossingNumber + 2)) ^ 4 ∧ IsEmbedded (cyclicNext (Fin k) m) v ∧
        Regular (cyclicNext (Fin k) m) v ∧ IsRoundingOf E v ∧ JoinedWithin 1 A E)
    (hambient : ∀ (k m m' : ℕ) [NeZero m] [NeZero m']
      (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
      (w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)) (A A' E E' : PlaneDiagram k)
      (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      IsEmbedded (cyclicNext (Fin k) m) v → Regular (cyclicNext (Fin k) m) v →
      IsEmbedded (cyclicNext (Fin k) m') w → Regular (cyclicNext (Fin k) m') w →
      IsRoundingOf E v → IsRoundingOf E' w → JoinedWithin 1 A E → JoinedWithin 1 A' E' →
      A.IsDiagramOf L → A'.IsDiagramOf L' → L.Equivalent L' →
      ∃ (σ : Equiv.Perm (Fin k)) (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
        Bornology.IsBounded {x | H x ≠ x} ∧
        IsImage H (fun a => v (σ a.1, a.2)) w ∧
        Regular (cyclicNext (Fin k) m) (fun a => v (σ a.1, a.2)) ∧
        IsRoundingOf E (fun a => v (σ a.1, a.2)) ∧
        IsRoundedIsotopic (fun a => v (σ a.1, a.2)) w)
    (hsplit : ∀ (k m m' N : ℕ) [NeZero m] [NeZero m']
      (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
      (w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      IsEmbedded (cyclicNext (Fin k) m) v → IsEmbedded (cyclicNext (Fin k) m') w →
      Bornology.IsBounded {x | H x ≠ x} → IsImage H v w →
      (∀ (l : ℕ) (σ : Fin l ↪ Fin k), 0 < l →
        IsUnsplit (fun a : Fin l × ZMod m => v (σ a.1, a.2)) →
        ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), IsPLWithin N h ∧
          IsImage h (fun a : Fin l × ZMod m => v (σ a.1, a.2))
            (fun a : Fin l × ZMod m' => w (σ a.1, a.2))) →
      ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        IsPLWithin (iteratedExp ((k * m + k * m' + 10) ^ 8) (k * m + k * m' + N)) h ∧
          IsImage h v w)
    (hexteriors : ∀ (k m m' : ℕ) [NeZero m] [NeZero m']
      (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
      (w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      0 < k → IsEmbedded (cyclicNext (Fin k) m) v → IsEmbedded (cyclicNext (Fin k) m') w →
      Bornology.IsBounded {x | H x ≠ x} → IsImage H v w → IsRoundedIsotopic v w → IsUnsplit v →
      let B := (100 * (k * m + k * m' + 2)) ^ 70
      ∃ (M : Set (EuclideanSpace ℝ (Fin 3)))
        (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (H₁ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
        IsPolyhedronWith B M ∧ IsPolyhedronWith B (H₁ '' M) ∧ IsConnected M ∧
        Manifold3.IsIrreducible M ∧ TopManifold.IsTopologicalManifold 3 M ∧
        (∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle)) ∧
        HasPiecesOn B g (frontier M) ∧ EqOn g H₁ (frontier M) ∧
        ∀ (N : ℕ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
          HasPiecesOn N f M → ContinuousOn f M → BijOn f M (H₁ '' M) →
          EqOn f g (frontier M) →
          ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
            IsPLWithin (iteratedExp 10 (k * m + k * m' + N + 10)) h ∧ IsImage h v w)
    (hpieces : ∀ (t N : ℕ) (M : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      IsPolyhedronWith t M → IsPolyhedronWith t (H '' M) → IsConnected M →
      Manifold3.IsIrreducible M → TopManifold.IsTopologicalManifold 3 M →
      (∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle)) →
      HasPiecesOn N g (frontier M) → EqOn g H (frontier M) →
      ∃ f, HasPiecesOn (iteratedExp ((t + N + 10) ^ 1200) (t + N + 10)) f M ∧ ContinuousOn f M ∧
        BijOn f M (H '' M) ∧ EqOn f g (frontier M))
    {k : ℕ} (L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D₁ D₂ : PlaneDiagram k) (hD₁ : D₁.IsDiagramOf L₁) (hD₂ : D₂.IsDiagramOf L₂)
    (hc₁ : D₁.IsConnected) (hc₂ : D₂.IsConnected) (n : ℕ)
    (hn : D₁.crossingNumber + D₂.crossingNumber = n) (hpos : 0 < n) :
    (L₁.Equivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).PlaneIsotopic D₂) ∧
    (L₁.UnorientedEquivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).UnorientedPlaneIsotopic D₂) := by
  refine reidemeisterMoves_le_iteratedExp_of_pictures towerBase_add_le
    (fun k A A' L L' hA hA' hc hc' hN hL => ?_) hmoves L₁ L₂ D₁ D₂ hD₁ hD₂ hc₁ hc₂ n hn hpos
  set b := iteratedExp (((10 ^ 800) ^ 1201) ^ (A.crossingNumber + A'.crossingNumber))
    (A.crossingNumber + A'.crossingNumber) with hb
  obtain ⟨m, v₀, E, hm, hv, hemb₀, hreg₀, hE, hAE⟩ := hpolygon k A hc
  obtain ⟨m', w, E', hm', hw, hemb', hreg', hE', hAE'⟩ := hpolygon k A' hc'
  have : NeZero m := ⟨by omega⟩
  have : NeZero m' := ⟨by omega⟩
  obtain ⟨σ, H, hH, hvw, hreg, hE₁, hiso⟩ :=
    hambient k m m' v₀ w A A' E E' L L' hemb₀ hreg₀ hemb' hreg' hE hE' hAE hAE' hA hA' hL
  set v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) := fun a => v₀ (σ a.1, a.2)
  have hemb : IsEmbedded (cyclicNext (Fin k) m) v := isEmbedded_sublink hemb₀ σ.injective
  set V := k * m + k * m' with hV
  have hVn : V ≤ 2 * (20 * (A.crossingNumber + A'.crossingNumber + 2)) ^ 4 := by
    have h₁ : (20 * (A.crossingNumber + 2)) ^ 4 ≤
        (20 * (A.crossingNumber + A'.crossingNumber + 2)) ^ 4 := by gcongr; omega
    have h₂ : (20 * (A'.crossingNumber + 2)) ^ 4 ≤
        (20 * (A.crossingNumber + A'.crossingNumber + 2)) ^ 4 := by gcongr; omega
    omega
  set T := (100 * (V + 2)) ^ 70 with hT
  set x := T + T + 10 with hx
  have hVx : V + 10 ≤ x := by
    have : 100 * (V + 2) ≤ T := Nat.le_self_pow (by norm_num) _
    omega
  have hxn : x ≤ (10 ^ 800) ^ (A.crossingNumber + A'.crossingNumber) :=
    le_trans (by omega) (exteriorSize_le hN hVn)
  obtain ⟨h, hh, himg⟩ := hsplit k m m' (iteratedExp 10 (V + iteratedExp (x ^ 1200) x + 10)) v w H
    hemb hemb' hH hvw fun l ρ hl hu => by
      obtain ⟨M, g, H₁, hM, hM', hcM, hirr, hman, htor, hg, hgH, hext⟩ :=
        hexteriors l m m' (fun a => v (ρ a.1, a.2)) (fun a => w (ρ a.1, a.2)) H hl
          (isEmbedded_sublink hemb ρ.injective) (isEmbedded_sublink hemb' ρ.injective) hH
          (fun i => by
            obtain ⟨φ, hφc, hφm, hφp, hφ⟩ := hvw (ρ i)
            exact ⟨φ, hφc, hφm, hφp, fun t => by
              rw [polyCurve_sublink, polyCurve_sublink]; exact hφ t⟩)
          (hiso.sublink ρ) hu
      have hlk : l * m + l * m' ≤ V := by
        have hlk : l ≤ k := by simpa using Fintype.card_le_of_embedding ρ
        exact add_le_add (Nat.mul_le_mul_right m hlk) (Nat.mul_le_mul_right m' hlk)
      have hlT : (100 * (l * m + l * m' + 2)) ^ 70 ≤ T := Nat.pow_le_pow_left (by omega) 70
      obtain ⟨f, hf, hfc, hfb, hfg⟩ := hpieces T T M g H₁ (hM.mono hlT) (hM'.mono hlT) hcM hirr
        hman htor (hg.mono hlT) hgH
      obtain ⟨h, hh, himg⟩ := hext _ f hf hfc hfb hfg
      rw [← hx] at hh
      exact ⟨h, hh.mono (iteratedExp_mono_right _ (by omega)), himg⟩
  have hb0 : A.crossingNumber + A'.crossingNumber ≤ b := self_le_iteratedExp _ _
  have hb1 : iteratedExp ((V + 10) ^ 8) (V + iteratedExp 10 (V + iteratedExp (x ^ 1200) x + 10))
      ≤ b := rowsBudget_le hN hVx hxn
  have hb2 : V ≤ b := le_trans (le_trans (Nat.le_add_right V _) (self_le_iteratedExp _ _)) hb1
  exact ⟨m, m', inferInstance, inferInstance, v, w, h, E, E', by omega, by omega, by omega,
    by omega, hemb, hreg, hemb', hreg', hh.mono hb1, himg, hE₁, hE', hAE.mono (by omega),
    hAE'.mono (by omega)⟩

end LowDimensionalTopology.Tower
