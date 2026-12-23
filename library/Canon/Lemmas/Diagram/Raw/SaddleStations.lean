/-
A plane diagram with two arcs in a disc is read off a raw code with a crossing at the disc.
-/
import Canon.Lemmas.Diagram.Raw.SaddleMarking
import Canon.Lemmas.Diagram.Raw.Existence
import Canon.Lemmas.Diagram.PlaneMovie

/-!
# The raw code of a plane diagram with a saddle disc

Let the plane diagram `D` consist, in a closed round disc, of two arcs without crossings.  The
crossings of `D`, together with one more crossing `c` whose four darts are the four end points of
the two arcs, are the crossings of a raw code `Q` whose arcs are the pieces of the curves of `D`
outside the disc (`Diagram.PlaneDiagram.exists_rawSaddleMarking`).  Nothing is said here about
planarity: the raw code is planar when the two arcs face each other across the disc
(`Diagram.RawPD.IsSaddleMarking.isPlanar`), and need not be otherwise.

The raw code is built from stations on the curves of `D`: the two passages through every crossing
and the two arcs in the disc.  A curve arrives at a station at one dart and leaves it at
another, and an arc of the code leads from the dart at which a curve leaves a station to the
dart at which it arrives at the next station.
-/

open Metric Set

namespace Diagram

namespace RawPD

/-- The darts of a crossing, as the ends of its two passages: a dart is recorded by its strand
(true for the darts `1`, `3`) and by whether the curve leaves the crossing there (true for the
darts `0`, `1`). -/
private def passageEquiv : ZMod 4 ≃ Bool × Bool where
  toFun j := (dartStrand j, dartLeaves j)
  invFun p := (if p.1 then 1 else 0) + (if p.2 then 0 else 2)
  left_inv := by decide
  right_inv := by decide

/-- The darts of the crossing at a saddle disc, as the ends of the two arcs in the disc: a dart
is recorded by its arc (true for the darts `1`, `2`) and by whether the curve leaves the disc
there (true for the darts `1`, `3`). -/
private def saddleEquiv : ZMod 4 ≃ Bool × Bool where
  toFun j := (decide (j = 1 ∨ j = 2), decide (j = 1 ∨ j = 3))
  invFun p := if p.1 then (if p.2 then 1 else 2) else (if p.2 then 3 else 0)
  left_inv := by decide
  right_inv := by decide

section Stations

variable {n : ℕ} (ε : Fin n → ZMod 4 ≃ Bool × Bool)

/-- The station of a dart: each crossing carries two stations, and `ε` tells which darts are
the ends of which. -/
private def dartStation (d : Fin n × ZMod 4) : Fin n × Bool := (d.1, (ε d.1 d.2).1)

/-- Whether the curve leaves its station at the dart `d`. -/
private def dartOut (d : Fin n × ZMod 4) : Bool := (ε d.1 d.2).2

/-- The dart at which the curve leaves the station `q` (`lv` true) or arrives at it. -/
private def stationDart (q : Fin n × Bool) (lv : Bool) : Fin n × ZMod 4 :=
  (q.1, (ε q.1).symm (q.2, lv))

/-- The dart of a station and a direction lies at that station. -/
private theorem dartStation_stationDart (q : Fin n × Bool) (lv : Bool) :
    dartStation ε (stationDart ε q lv) = q := by
  simp [dartStation, stationDart]

/-- The dart of a station and a direction has that direction. -/
private theorem dartOut_stationDart (q : Fin n × Bool) (lv : Bool) :
    dartOut ε (stationDart ε q lv) = lv := by
  simp [dartOut, stationDart]

/-- A dart is the dart of its station and its direction. -/
private theorem stationDart_dartStation (d : Fin n × ZMod 4) :
    stationDart ε (dartStation ε d) (dartOut ε d) = d := by
  simp [dartStation, dartOut, stationDart]

/-- The raw code with `n` crossings built from a permutation `σ` of the `2 n` stations: an arc
leads from the dart at which the curve leaves a station `q` to the dart at which it arrives at
the station `σ q`.  The strand through the darts `1`, `3` of `c` is the overcrossing when
`ov c` is true. -/
private def ofStations (σ : Equiv.Perm (Fin n × Bool)) (ov : Fin n → Bool) (loops : ℕ) :
    RawPD where
  numCrossings := n
  edge d :=
    if dartOut ε d then stationDart ε (σ (dartStation ε d)) false
    else stationDart ε (σ.symm (dartStation ε d)) true
  edge_edge d := by
    by_cases h : dartOut ε d = true
    · rw [if_pos h, dartOut_stationDart, if_neg Bool.false_ne_true, dartStation_stationDart,
        Equiv.symm_apply_apply, ← h]
      exact stationDart_dartStation ε d
    · rw [if_neg h, dartOut_stationDart, if_pos rfl, dartStation_stationDart,
        Equiv.apply_symm_apply]
      rw [Bool.not_eq_true] at h
      rw [← h]
      exact stationDart_dartStation ε d
  edge_ne d := by
    intro heq
    have h2 := congrArg (dartOut ε) heq
    by_cases h : dartOut ε d = true
    · rw [if_pos h, dartOut_stationDart, h] at h2
      exact Bool.false_ne_true h2
    · rw [if_neg h, dartOut_stationDart] at h2
      exact h h2.symm
  isOver := PD.overOfOdd ov
  isOver_rot := PD.overOfOdd_rot ov
  loops := loops

variable (σ : Equiv.Perm (Fin n × Bool)) (ov : Fin n → Bool) (loops : ℕ)

/-- The arc that leaves a station along an outgoing dart ends at the incoming dart of the next
station. -/
private theorem edge_ofStations (d : Fin n × ZMod 4) (h : dartOut ε d = true) :
    (ofStations ε σ ov loops).edge d = stationDart ε (σ (dartStation ε d)) false :=
  if_pos h

/-- The two ends of an arc of the code of the stations have opposite directions. -/
private theorem dartOut_edge_ofStations (d : Fin n × ZMod 4) :
    dartOut ε ((ofStations ε σ ov loops).edge d) = !dartOut ε d := by
  by_cases h : dartOut ε d = true
  · rw [edge_ofStations ε σ ov loops d h, dartOut_stationDart, h]
    rfl
  · have h' : (ofStations ε σ ov loops).edge d =
        stationDart ε (σ.symm (dartStation ε d)) true := if_neg h
    rw [Bool.not_eq_true] at h
    rw [h', dartOut_stationDart, h]
    rfl

/-- The overcrossings of the code of the stations are the prescribed ones. -/
private theorem oddOver_ofStations (c : Fin n) :
    (ofStations ε σ ov loops).oddOver c = ov c := by
  show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == ov c) = ov c
  cases ov c <;> decide

end Stations

end RawPD

variable {k : ℕ}

/-- **The raw code of a diagram with a saddle disc.**  Let `a 0`, `a 1`, `a 2`, `a 3` be four
different points of the circle of radius `r` about `x`, and let the plane diagram `D` consist, in
the closed disc, of an arc from `a 0` to `a 3` and an arc from `a 2` to `a 1`, without crossings.
Then there are a raw code `Q` with a crossing `c` whose strand through the darts `1`, `3` passes
under, and a placement of the darts of `Q` on `D` off the disc, with the dart `j` at `c` placed
at the point `a j`. -/
theorem PlaneDiagram.exists_rawSaddleMarking (D : PlaneDiagram k)
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {a : ZMod 4 → EuclideanSpace ℝ (Fin 2)}
    (ha : ∀ j, a j ∈ sphere x r) (hinj : Function.Injective a)
    (h : D.HasArcsIn x r ![a 0, a 2] ![a 3, a 1]) :
    ∃ (Q : RawPD) (c : Q.Crossing) (out : Q.Dart → Bool) (comp : Q.Dart → Fin k)
      (par : Q.Dart → ℝ), Q.oddOver c = false ∧ Q.IsSaddleMarking c out D x r comp par ∧
        ∀ j, D (comp (c, j)) (par (c, j)) = a j := by
  classical
  obtain ⟨hfree, i, s, l, hl, hpq, hopen, hcover⟩ := h
  -- the two arcs in the disc, numbered by `false` and `true`
  obtain ⟨iB, hi0, hi1⟩ : ∃ f : Bool → Fin k, f false = i 0 ∧ f true = i 1 :=
    ⟨fun b => if b then i 1 else i 0, rfl, rfl⟩
  obtain ⟨sB, hs0, hs1⟩ : ∃ f : Bool → ℝ, f false = s 0 ∧ f true = s 1 :=
    ⟨fun b => if b then s 1 else s 0, rfl, rfl⟩
  obtain ⟨lB, hl0, hl1⟩ : ∃ f : Bool → ℝ, f false = l 0 ∧ f true = l 1 :=
    ⟨fun b => if b then l 1 else l 0, rfl, rfl⟩
  obtain ⟨eB, he0, he1⟩ : ∃ f : Bool → ZMod 4, f false = 0 ∧ f true = 2 :=
    ⟨fun b => if b then 2 else 0, rfl, rfl⟩
  obtain ⟨xB, hx0, hx1⟩ : ∃ f : Bool → ZMod 4, f false = 3 ∧ f true = 1 :=
    ⟨fun b => if b then 1 else 3, rfl, rfl⟩
  have hlB : ∀ b, 0 < lB b := by
    rintro (_ | _)
    · rw [hl0]
      exact hl 0
    · rw [hl1]
      exact hl 1
  have hentry : ∀ b, D (iB b) (sB b) = a (eB b) := by
    rintro (_ | _)
    · rw [hi0, hs0, he0]
      exact (hpq 0).1
    · rw [hi1, hs1, he1]
      exact (hpq 1).1
  have hexit : ∀ b, D (iB b) (sB b + lB b) = a (xB b) := by
    rintro (_ | _)
    · rw [hi0, hs0, hl0, hx0]
      exact (hpq 0).2
    · rw [hi1, hs1, hl1, hx1]
      exact (hpq 1).2
  have hopenB : ∀ b, ∀ θ ∈ Ioo 0 (lB b), D (iB b) (sB b + θ) ∈ ball x r := by
    rintro (_ | _) θ hθ
    · rw [hi0, hs0]
      rw [hl0] at hθ
      exact hopen 0 θ hθ
    · rw [hi1, hs1]
      rw [hl1] at hθ
      exact hopen 1 θ hθ
  have hcoverB : ∀ j t, D j t ∈ closedBall x r →
      ∃ b, ∃ θ ∈ Icc 0 (lB b), SameParam j (iB b) t (sB b + θ) := by
    intro j t hj
    obtain ⟨κ, θ, hθ, hsp⟩ := hcover j t hj
    fin_cases κ
    · exact ⟨false, θ, by rw [hl0]; exact hθ, by rw [hi0, hs0]; exact hsp⟩
    · exact ⟨true, θ, by rw [hl1]; exact hθ, by rw [hi1, hs1]; exact hsp⟩
  have heinj : ∀ b b', eB b = eB b' → b = b' := by
    rintro (_ | _) (_ | _) <;> simp only [he0, he1] <;> decide
  have hxe : ∀ b b', xB b ≠ eB b' := by
    rintro (_ | _) (_ | _) <;> simp only [hx0, hx1, he0, he1] <;> decide
  have hsph : ∀ z, z ∈ sphere x r → z ∉ ball x r := by
    intro z hz hb
    rw [mem_sphere] at hz
    rw [mem_ball] at hb
    linarith
  have harc : ∀ b, ∀ τ ∈ Icc 0 (lB b), D (iB b) (sB b + τ) ∈ closedBall x r := by
    intro b τ hτ
    rcases hτ.1.eq_or_lt with h0 | h0
    · rw [← h0, add_zero, hentry]
      exact sphere_subset_closedBall (ha _)
    · rcases hτ.2.eq_or_lt with h1 | h1
      · rw [h1, hexit]
        exact sphere_subset_closedBall (ha _)
      · exact ball_subset_closedBall (hopenB b τ ⟨h0, h1⟩)
  -- number the crossings and choose the two branches through each of them
  have : Finite D.crossings := D.finite_crossings.to_subtype
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ D.crossings) :=
    ⟨Nat.card D.crossings, ⟨(Finite.equivFin _).symm⟩⟩
  choose ia ib sa sb hA hB hne hdet using
    fun c : Fin n => RawPD.exists_positive_branches D (e c).2
  -- the stations: the two passages of every crossing and, last, the entries of the two arcs
  obtain ⟨compQ, hcL, hcA, hcB⟩ : ∃ f : Fin (n + 1) × Bool → Fin k,
      (∀ b, f (Fin.last n, b) = iB b) ∧ (∀ c : Fin n, f (c.castSucc, false) = ia c) ∧
        ∀ c : Fin n, f (c.castSucc, true) = ib c :=
    ⟨fun q => Fin.lastCases (motive := fun _ => Fin k) (iB q.2)
      (fun c => if q.2 then ib c else ia c) q.1, fun b => by simp, fun c => by simp,
      fun c => by simp⟩
  obtain ⟨parQ, hpL, hpA, hpB⟩ : ∃ f : Fin (n + 1) × Bool → ℝ,
      (∀ b, f (Fin.last n, b) = sB b) ∧ (∀ c : Fin n, f (c.castSucc, false) = sa c) ∧
        ∀ c : Fin n, f (c.castSucc, true) = sb c :=
    ⟨fun q => Fin.lastCases (motive := fun _ => ℝ) (sB q.2)
      (fun c => if q.2 then sb c else sa c) q.1, fun b => by simp, fun c => by simp,
      fun c => by simp⟩
  -- the length of the arc that starts at a station in the disc
  obtain ⟨ext, hxL, hxC⟩ : ∃ f : Fin (n + 1) × Bool → ℝ,
      (∀ b, f (Fin.last n, b) = lB b) ∧ ∀ (c : Fin n) b, f (c.castSucc, b) = 0 :=
    ⟨fun q => Fin.lastCases (motive := fun _ => ℝ) (lB q.2) (fun _ => 0) q.1,
      fun b => by simp, fun c b => by simp⟩
  have hvalC : ∀ (c : Fin n) b, D (compQ (c.castSucc, b)) (parQ (c.castSucc, b)) = e c := by
    intro c b
    cases b
    · rw [hcA, hpA]
      exact hA c
    · rw [hcB, hpB]
      exact hB c
  have hvalL : ∀ b, D (compQ (Fin.last n, b)) (parQ (Fin.last n, b)) = a (eB b) := by
    intro b
    rw [hcL, hpL]
    exact hentry b
  have hneQ : ∀ c : Fin n, ¬ SameParam (compQ (c.castSucc, false)) (compQ (c.castSucc, true))
      (parQ (c.castSucc, false)) (parQ (c.castSucc, true)) := by
    intro c
    rw [hcA, hcB, hpA, hpB]
    exact hne c
  have hext0 : ∀ q, 0 ≤ ext q := by
    rintro ⟨c, b⟩
    induction c using Fin.lastCases with
    | last =>
      rw [hxL]
      exact (hlB b).le
    | cast c => rw [hxC]
  -- a station on one of the two arcs is the entry of the arc
  have key1 : ∀ (q : Fin (n + 1) × Bool) b, ∀ τ ∈ Icc 0 (lB b),
      SameParam (compQ q) (iB b) (parQ q) (sB b + τ) → q = (Fin.last n, b) ∧ τ = 0 := by
    rintro ⟨c, b'⟩ b τ hτ hsp
    have hv := D.apply_eq_of_sameParam hsp
    have hmem := harc b τ hτ
    induction c using Fin.lastCases with
    | last =>
      rw [hvalL] at hv
      rcases hτ.1.eq_or_lt with h0 | h0
      · rw [← h0, add_zero, hentry] at hv
        rw [heinj _ _ (hinj hv)]
        exact ⟨rfl, h0.symm⟩
      · rcases hτ.2.eq_or_lt with h1 | h1
        · rw [h1, hexit] at hv
          exact absurd (hinj hv).symm (hxe _ _)
        · exact absurd (hopenB b τ ⟨h0, h1⟩) (hv ▸ hsph _ (ha _))
    | cast c =>
      rw [hvalC] at hv
      exact absurd (hv ▸ hmem) (hfree _ (e c).2)
  have hinjQ : ∀ q q', compQ q = compQ q' →
      (∃ m : ℤ, parQ q - parQ q' = m * (2 * Real.pi)) → q = q' := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ hc hm
    have hs : SameParam (compQ (c, b)) (compQ (c', b')) (parQ (c, b)) (parQ (c', b')) :=
      ⟨hc, hm⟩
    induction c' using Fin.lastCases with
    | last =>
      refine (key1 (c, b) b' 0 ⟨le_rfl, (hlB b').le⟩ ?_).1
      rw [add_zero, ← hcL, ← hpL]
      exact hs
    | cast c' =>
      induction c using Fin.lastCases with
      | last =>
        refine ((key1 (c'.castSucc, b') b 0 ⟨le_rfl, (hlB b).le⟩ ?_).1).symm
        rw [add_zero, ← hcL, ← hpL]
        exact hs.symm
      | cast c =>
        have hv := D.apply_eq_of_sameParam hs
        rw [hvalC, hvalC] at hv
        have hcc : c = c' := e.injective (Subtype.ext hv)
        subst hcc
        cases b <;> cases b'
        · rfl
        · exact absurd hs (hneQ c)
        · exact absurd hs.symm (hneQ c)
        · rfl
  have hsurj : ∀ j t, D j t ∈ D.crossings →
      ∃ (c : Fin n) (b : Bool), SameParam j (compQ (c.castSucc, b)) t (parQ (c.castSucc, b)) := by
    intro j t hjt
    obtain ⟨c, hc⟩ := e.surjective ⟨D j t, hjt⟩
    have h1 : D (compQ (c.castSucc, false)) (parQ (c.castSucc, false)) =
        D (compQ (c.castSucc, true)) (parQ (c.castSucc, true)) := by
      rw [hvalC, hvalC]
    have h2 : D j t = D (compQ (c.castSucc, false)) (parQ (c.castSucc, false)) := by
      rw [hvalC, hc]
    rcases D.sameParam_or_sameParam h1 h2 (hneQ c) with hs | hs
    · exact ⟨c, false, hs⟩
    · exact ⟨c, true, hs⟩
  -- the next station along the curves
  obtain ⟨σ, hσ⟩ := RawPD.exists_next_perm Real.two_pi_pos compQ parQ hinjQ
  -- from the end of a station the curve runs to the next station off the disc and the crossings
  have hrun : ∀ q, ∃ δ > 0,
      SameParam (compQ (σ q)) (compQ q) (parQ (σ q)) (parQ q + ext q + δ) ∧
        ∀ θ ∈ Ioo 0 δ, D (compQ q) (parQ q + ext q + θ) ∉ closedBall x r ∧
          D (compQ q) (parQ q + ext q + θ) ∉ D.crossings := by
    intro q
    obtain ⟨hc, δσ, hδσ, ⟨m, hm⟩, hbetween⟩ := hσ q
    have hlt : ext q < δσ := by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨c, b⟩ := q
      induction c using Fin.lastCases with
      | last =>
        rw [hxL] at hle
        have h3 := key1 (σ (Fin.last n, b)) b δσ ⟨hδσ.le, hle⟩
          ⟨by rw [hc, hcL], m, by rw [← hpL]; exact hm⟩
        linarith [h3.2]
      | cast c =>
        rw [hxC] at hle
        linarith
    refine ⟨δσ - ext q, by linarith, ⟨hc, m, by linarith⟩, fun θ hθ => ⟨fun hball => ?_,
      fun hcr => ?_⟩⟩
    · obtain ⟨b', θ', hθ', hcb, m', hm'⟩ := hcoverB _ _ hball
      by_cases hlt' : θ' < ext q + θ
      · refine hbetween (ext q + θ - θ') ⟨by linarith, by linarith [hθ'.1, hθ.2]⟩
          (Fin.last n, b') (by rw [hcL, hcb]) ⟨-m', ?_⟩
        rw [hpL]
        push_cast
        linarith
      · rw [not_lt] at hlt'
        have h3 := key1 q b' (θ' - (ext q + θ))
          ⟨by linarith, by linarith [hθ'.2, hext0 q, hθ.1]⟩ ⟨hcb, m', by linarith⟩
        have h4 := h3.2
        rw [h3.1, hxL] at h4
        linarith [hθ'.2, hθ.1]
    · obtain ⟨c₀, b₀, hcb, m', hm'⟩ := hsurj _ _ hcr
      refine hbetween (ext q + θ) ⟨by linarith [hext0 q, hθ.1], by linarith [hθ.2]⟩
        (c₀.castSucc, b₀) hcb.symm ⟨-m', ?_⟩
      push_cast
      linarith
  -- the darts: the ends of the passages at the crossings and the ends of the arcs at the disc
  obtain ⟨ε, hεL, hεC⟩ : ∃ ε : Fin (n + 1) → ZMod 4 ≃ Bool × Bool,
      ε (Fin.last n) = RawPD.saddleEquiv ∧ ∀ c : Fin n, ε c.castSucc = RawPD.passageEquiv :=
    ⟨fun c => if c = Fin.last n then RawPD.saddleEquiv else RawPD.passageEquiv, if_pos rfl,
      fun c => if_neg (Fin.castSucc_ne_last c)⟩
  obtain ⟨ov, hoL, hoC⟩ : ∃ f : Fin (n + 1) → Bool, f (Fin.last n) = false ∧
      ∀ c : Fin n, f c.castSucc = decide (D.IsOver (ib c) (sb c)) :=
    ⟨Fin.lastCases (motive := fun _ => Bool) false fun c => decide (D.IsOver (ib c) (sb c)),
      by simp, fun c => by simp⟩
  have hstL : ∀ j, RawPD.dartStation ε (Fin.last n, j) = (Fin.last n, decide (j = 1 ∨ j = 2)) := by
    intro j
    simp only [RawPD.dartStation, hεL]
    rfl
  have houtL : ∀ j, RawPD.dartOut ε (Fin.last n, j) = decide (j = 1 ∨ j = 3) := by
    intro j
    simp only [RawPD.dartOut, hεL]
    rfl
  have hstC : ∀ (c : Fin n) j,
      RawPD.dartStation ε (c.castSucc, j) = (c.castSucc, RawPD.dartStrand j) := by
    intro c j
    simp only [RawPD.dartStation, hεC]
    rfl
  have houtC : ∀ (c : Fin n) j, RawPD.dartOut ε (c.castSucc, j) = RawPD.dartLeaves j := by
    intro c j
    simp only [RawPD.dartOut, hεC]
    rfl
  -- the places of the darts
  obtain ⟨comp, hcomp⟩ : ∃ f : Fin (n + 1) × ZMod 4 → Fin k,
      ∀ d, f d = compQ (RawPD.dartStation ε d) := ⟨_, fun _ => rfl⟩
  obtain ⟨par, hpar⟩ : ∃ f : Fin (n + 1) × ZMod 4 → ℝ, ∀ d, f d =
      parQ (RawPD.dartStation ε d) +
        if RawPD.dartOut ε d = true then ext (RawPD.dartStation ε d) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hcompC : ∀ (c : Fin n) j, comp (c.castSucc, j) = compQ (c.castSucc, RawPD.dartStrand j) := by
    intro c j
    rw [hcomp, hstC]
  have hparC : ∀ (c : Fin n) j, par (c.castSucc, j) = parQ (c.castSucc, RawPD.dartStrand j) := by
    intro c j
    rw [hpar, hstC, hxC]
    simp
  have hlast : ∀ j, D (comp (Fin.last n, j)) (par (Fin.last n, j)) = a j := by
    intro j
    rw [hcomp, hpar, hstL, houtL, hcL, hpL, hxL]
    rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
    · have h1 : decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2) = false := by decide
      have h2 : decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) = false := by decide
      rw [h1, h2, if_neg Bool.false_ne_true, add_zero, hentry, he0]
    · have h1 : decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 2) = true := by decide
      have h2 : decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) = true := by decide
      rw [h1, h2, if_pos rfl, hexit, hx1]
    · have h1 : decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 2) = true := by decide
      have h2 : decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) = false := by decide
      rw [h1, h2, if_neg Bool.false_ne_true, add_zero, hentry, he1]
    · have h1 : decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 2) = false := by decide
      have h2 : decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) = true := by decide
      rw [h1, h2, if_pos rfl, hexit, hx0]
  have e0 : RawPD.dartStrand 0 = false := by decide
  have e1 : RawPD.dartStrand 1 = true := by decide
  refine ⟨RawPD.ofStations ε σ ov
      (Nat.card {i : Fin k // (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r}),
    Fin.last n, RawPD.dartOut ε, comp, par, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfree, ?_, ?_, ?_,
      rfl⟩, hlast⟩
  · rw [RawPD.oddOver_ofStations]
    exact hoL
  · exact fun d => RawPD.dartOut_edge_ofStations ε σ ov _ d
  · rintro ⟨c, j⟩ hd
    induction c using Fin.lastCases with
    | last => exact absurd rfl hd
    | cast c =>
      show RawPD.dartOut ε (c.castSucc, j + 2) = !RawPD.dartOut ε (c.castSucc, j)
      rw [houtC, houtC]
      exact RawPD.dartLeaves_add_two j
  · exact houtL
  · rintro ⟨c, j⟩ hd
    induction c using Fin.lastCases with
    | last => exact absurd rfl hd
    | cast c =>
      show comp (c.castSucc, j + 2) = comp (c.castSucc, j) ∧
        par (c.castSucc, j + 2) = par (c.castSucc, j)
      rw [hcompC, hcompC, hparC, hparC, RawPD.dartStrand_add_two]
      exact ⟨rfl, rfl⟩
  · intro c hc
    induction c using Fin.lastCases with
    | last => exact absurd rfl hc
    | cast c =>
      show D (comp (c.castSucc, 0)) (par (c.castSucc, 0)) =
          D (comp (c.castSucc, 1)) (par (c.castSucc, 1)) ∧
        ¬ SameParam (comp (c.castSucc, 0)) (comp (c.castSucc, 1)) (par (c.castSucc, 0))
          (par (c.castSucc, 1))
      rw [hcompC, hcompC, hparC, hparC, e0, e1]
      exact ⟨by rw [hvalC, hvalC], hneQ c⟩
  · intro c hc
    induction c using Fin.lastCases with
    | last => exact absurd rfl hc
    | cast c =>
      rw [RawPD.oddOver_ofStations, hoC]
      show decide (D.IsOver (ib c) (sb c)) = true ↔
        D.IsOver (comp (c.castSucc, 1)) (par (c.castSucc, 1))
      rw [hcompC, hparC, e1, hcB, hpB, decide_eq_true_iff]
  · intro c hc
    induction c using Fin.lastCases with
    | last => exact absurd rfl hc
    | cast c =>
      show RawPD.dartOut ε (c.castSucc, 0) = RawPD.dartOut ε (c.castSucc, 1) ↔
        0 < planeDet (deriv (D (comp (c.castSucc, 0))) (par (c.castSucc, 0)))
          (deriv (D (comp (c.castSucc, 1))) (par (c.castSucc, 1)))
      rw [houtC, houtC, hcompC, hcompC, hparC, hparC, e0, e1, hcA, hcB, hpA, hpB]
      exact ⟨fun _ => hdet c, fun _ => by decide⟩
  · refine ⟨fun c hc => ?_, fun c hc c' hc' heq => ?_, fun p hp => ?_⟩
    · induction c using Fin.lastCases with
      | last => exact absurd rfl hc
      | cast c =>
        show D (comp (c.castSucc, 0)) (par (c.castSucc, 0)) ∈ D.crossings
        rw [hcompC, hparC, hvalC]
        exact (e c).2
    · induction c using Fin.lastCases with
      | last => exact absurd rfl hc
      | cast c =>
        induction c' using Fin.lastCases with
        | last => exact absurd rfl hc'
        | cast c' =>
          have heq' : D (comp (c.castSucc, 0)) (par (c.castSucc, 0)) =
              D (comp (c'.castSucc, 0)) (par (c'.castSucc, 0)) := heq
          rw [hcompC, hparC, hvalC, hcompC, hparC, hvalC] at heq'
          rw [e.injective (Subtype.ext heq')]
    · obtain ⟨c, hc⟩ := e.surjective ⟨p, hp⟩
      refine ⟨c.castSucc, Fin.castSucc_ne_last c, ?_⟩
      show D (comp (c.castSucc, 0)) (par (c.castSucc, 0)) = p
      rw [hcompC, hparC, hvalC, hc]
  · intro j
    exact (hlast j).symm ▸ ha j
  · intro j j' hjj
    have hjj' : D (comp (Fin.last n, j)) (par (Fin.last n, j)) =
        D (comp (Fin.last n, j')) (par (Fin.last n, j')) := hjj
    rw [hlast, hlast] at hjj'
    exact hinj hjj'
  · intro (d : Fin (n + 1) × ZMod 4) hd
    have hd' : RawPD.dartOut ε d = true := hd
    obtain ⟨δ, hδ, hsp, hfar⟩ := hrun (RawPD.dartStation ε d)
    refine ⟨δ, hδ, ?_, fun θ hθ => ?_⟩
    · rw [RawPD.edge_ofStations ε σ ov _ d hd', hcomp, hcomp, hpar, hpar,
        RawPD.dartStation_stationDart, RawPD.dartOut_stationDart, hd', if_neg Bool.false_ne_true,
        if_pos rfl, add_zero]
      exact hsp
    · rw [hcomp, hpar, hd', if_pos rfl]
      exact hfar θ hθ

end Diagram
