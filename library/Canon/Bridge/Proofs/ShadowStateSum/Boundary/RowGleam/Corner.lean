/-
The turns of the pair of a corner along the third of the rim round it.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.CornerBands
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.EdgePath
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.Segments

/-!
# The turns at a corner

Along the bands at a corner the pair of the corner turns by minus their halves.  Where the pictures
are turned at the edge ahead or behind, it turns moreover against the pair moved by the isotopy of
that edge.

Route: per band `turnsAlong_band`; at an edge `turnsAlong_add_undo`, since the isotopy undoes the
turn of the slot.

## Main results

* `Canon.ShadowRow.IsCornerRim.turnsAlong_pair`: the turns of the pair of the corner.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)
open scoped Real

noncomputable section

namespace Canon.ShadowRow

theorem continuous_heightTime : Continuous heightTime :=
  continuous_unitClamp.comp (by fun_prop)

/-- Angles whose numbers of turns differ by a whole number are one. -/
theorem exp_turns_eq_of_eq_add {x y : ℝ} (k : ℤ) (h : x = y + k) :
    Circle.exp (2 * π * x) = Circle.exp (2 * π * y) := by
  rw [h, mul_add, Circle.exp_add, exp_turns_intCast, mul_one]

/-- A curve that stands still does not turn. -/
theorem turnsAlong_const (z : Circle) (a b : ℝ) : turnsAlong (fun _ => z) a b = 0 := by
  obtain ⟨x, hx⟩ := exists_exp_turns z
  rw [turnsAlong_eq (L := fun _ => x) continuousOn_const fun _ _ => hx, sub_self]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}
  {A : E → Bool → Set E} {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ} {rim : RowBlock ε F → Fin 10 → Set E}
  {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  {φ : Triangle (restrict K X) → Circle → E} {chart : Triangle (restrict K X) → ℂ × Circle → E}
  {lo hi : RowBlock ε F → Fin 10 → ℝ} {place turn : RowBlock ε F → Fin 10 → ℝ → ℝ}
  {base : RowBlock ε F → Fin 10 → E → Circle}
  {H H' : RowBlock ε F → Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ}
  {Ang : Triangle (restrict K X) → Circle × Circle → Circle}
  {Δ : Triangle (restrict K X)} {a v c : E} {τ : ℝ}

namespace IsCornerRim

variable (hr : IsCornerRim chart φ Δ a v c τ) (hK : IsSpineComplex (restrict K X))
  (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
  (hC : IsRowCharts P A φ chart lo hi place turn base)
  (hφ' : BijOn (φ Δ) univ (levelFibre K X Δ.1))
  (hiso : ∀ ξ k, IsFaceIsotopy (blockPattern ε F ξ).arcs (blockArcSet ε F ξ) k (H ξ k) (H' ξ k))
  (hsym : ∀ ξ k t, IsSlotSymmetry (trueSlots K X ε F ξ k) (H ξ k t) (H' ξ k t))
  (hid : ∀ ξ k, (∀ v y, k ∈ blockFingers ε F ξ → fingerKey ε F ξ k = .inr (v, y) →
    ¬WellOrderingRel v y) → H ξ k = fun _ => id)
  (hAng : ∀ ξ, ∀ j ∈ blockArcSet ε F ξ, ∀ t ∈ Icc (lo ξ j) (hi ξ j), ∀ w : Circle,
    (Ang (arcStrand ε F ξ j).1 (Circle.exp (2 * π * t), w) : ℂ) =
      blockTurn (blockPattern ε F ξ).arcs (H ξ) j (place ξ j t)
        ((Circle.exp (2 * π * turn ξ j t) * base ξ j (φ (arcStrand ε F ξ j).1 w) : Circle) : ℂ))
  (hfull : ∀ b, ∀ x ∈ levelPiece K X Δ.1, fibrePoint K Δ.1 x ∈ A v b ↔ x ∈ A v b)
  {u₀ u₁ : Circle} (hu : u₀ ≠ u₁)
  (hpair : ∀ w, φ Δ w ∈ A v true ∩ A v false ↔ w = u₀ ∨ w = u₁)
include hr hK h hC hφ' hiso hsym hid hAng hfull hu hpair

omit hid in
/-- **At the finger of an edge** the turns of the pair by the isotopy are undone by those of the
pair moved along the edge. -/
theorem turnsAlong_end {ξ : RowBlock ε F} (hv : blockVertex ε F ξ = v) {j : Fin 10}
    (hj : j ∈ blockArcSet ε F ξ) (hΔ : (arcStrand ε F ξ j).1 = Δ) {k : ℤ} (up : Bool)
    (ht : cond up (hi ξ j) (lo ξ j) - τ - k = cond up (1 / 2) (1 / 6))
    {ν : E → Circle} (hν : ∀ w, ν (φ Δ w) =
      Ang Δ (Circle.exp (2 * π * cond up (hi ξ j) (lo ξ j)), w)) :
    turnsAlong (fun σ =>
        circleTurn (H ξ ((blockPattern ε F ξ).endAt j up).1 σ) ((blockPattern ε F ξ).endAt j up).2
            up (Circle.exp (2 * π * turn ξ j (cond up (hi ξ j) (lo ξ j))) * base ξ j (φ Δ u₀)) *
          circleTurn (H ξ ((blockPattern ε F ξ).endAt j up).1 σ) ((blockPattern ε F ξ).endAt j up).2
            up (Circle.exp (2 * π * turn ξ j (cond up (hi ξ j) (lo ξ j))) * base ξ j (φ Δ u₁)))
        0 1 =
      -sideTurns K X A ν (edgePath coord H' v (cond up c a)) v (cond up c a) Δ.1 := by
  obtain ⟨hl, e, hplace⟩ := hr.exists_edge_end hK.card_le hφ' hC h hK hv hj hΔ up ht
  set l := ((blockPattern ε F ξ).endAt j up).1 with hldef
  set m := ((blockPattern ε F ξ).endAt j up).2 with hmdef
  set t := cond up (hi ξ j) (lo ξ j) with htdef
  set y := cond up c a with hy
  obtain ⟨hle, -, -, -, -⟩ := hC.segment ξ j hj
  have htI : t ∈ Icc (lo ξ j) (hi ξ j) := by cases up <;> simp [t, hle]
  have hsI : cond up (1 / 2) (1 / 6) ∈ Icc (1 / 6 : ℝ) (1 / 2) := by cases up <;> norm_num
  have hexp : Circle.exp (2 * π * (cond up (1 / 2) (1 / 6) + τ)) = Circle.exp (2 * π * t) :=
    exp_turns_eq_of_eq_add (-k) (by push_cast; linarith)
  obtain ⟨hA, hB, -, hun⟩ := pair_mem_facesAt hr.mem_facesAt
  have hpl : ∀ z ∈ cornerPiece K X v ∩ levelPiece K X {v, a, c},
      (z ∈ levelFibre K X {v, y} ↔
        pathPlace K {v, a, c} {v, a} {v, c} z = cond up 1 0) := fun z hz => by
    cases up
    · exact mem_levelFibre_iff_pathPlace hK.card_le hr.mem_facesAt hA hB hun hz
    · rw [hy]
      simp only [cond_true]
      rw [mem_levelFibre_iff_pathPlace hK.card_le hr.mem_facesAt hB hA
        (by rw [Finset.union_comm, hun]) hz, pathPlace_swap, sub_eq_zero]
      exact eq_comm
  -- the points over the side
  have hpt : ∀ w, chart Δ (Circle.exp (2 * π * t), w) ∈
        levelFibre K X {v, y} ∩ (cornerPiece K X v ∩ levelPiece K X {v, a, c}) ∧
      fibrePoint K Δ.1 (chart Δ (Circle.exp (2 * π * t), w)) = φ Δ w := fun w => by
    obtain ⟨h1, h2, h3⟩ := hr.point_spec hK.card_le hφ' hsI w
    rw [hexp] at h1 h2 h3
    refine ⟨⟨(hpl _ h1).2 ?_, h1⟩, by rwa [hr.eq] at h3⟩
    rw [h2]; cases up <;> norm_num
  have hmem : ∀ z ∈ levelFibre K X {v, y}, z ∈ levelPiece K X Δ.1 → z ∈ cornerPiece K X v →
      ∃ w, z = chart Δ (Circle.exp (2 * π * t), w) := fun z hz hzΔ hzc => by
    have hz' : z ∈ cornerPiece K X v ∩ levelPiece K X {v, a, c} := ⟨hzc, by rw [hr.eq]; exact hzΔ⟩
    obtain ⟨w, -, hw⟩ := hφ'.surjOn
      (show fibrePoint K Δ.1 z ∈ levelFibre K X Δ.1 from
        (fibrePoint_spec Δ.2.1.2 (by rw [← hr.eq]; simp) hzΔ).1)
    refine ⟨w, (bijOn_pathPlace hK.card_le hr.mem_facesAt hA hB hun).injOn hz' (hpt w).1.2
      (Prod.ext ?_ ?_)⟩
    · exact ((hpl z hz').1 hz).trans ((hpl _ (hpt w).1.2).1 (hpt w).1.1).symm
    · show fibrePoint K {v, a, c} z = fibrePoint K {v, a, c} _
      rw [hr.eq, (hpt w).2, hw]
  have hplane : planePair K X A v y Δ.1 =
      {chart Δ (Circle.exp (2 * π * t), u₀), chart Δ (Circle.exp (2 * π * t), u₁)} := by
    ext z
    constructor
    · rintro ⟨⟨hz, hzΔ⟩, hzA⟩
      have hzc : z ∈ cornerPiece K X v :=
        h.reg_subset ξ (h.face_subset ξ l hl (h.face_eq_levelFibre hl e ▸ hz)) |> (hv ▸ ·)
      obtain ⟨w, rfl⟩ := hmem z hz hzΔ hzc
      rcases (hpair w).1 ⟨(hpt w).2 ▸ (hfull true _ hzΔ).2 hzA.1,
        (hpt w).2 ▸ (hfull false _ hzΔ).2 hzA.2⟩ with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · have key : ∀ w, (w = u₀ ∨ w = u₁) →
          chart Δ (Circle.exp (2 * π * t), w) ∈ planePair K X A v y Δ.1 := fun w hw => by
        obtain ⟨⟨h1, -, h2⟩, h3⟩ := hpt w
        rw [hr.eq] at h2
        obtain ⟨p, q⟩ := (hpair w).2 hw
        exact ⟨⟨h1, h2⟩, (hfull true _ h2).1 (h3.symm ▸ p), (hfull false _ h2).1 (h3.symm ▸ q)⟩
      rintro (rfl | rfl)
      exacts [key _ (.inl rfl), key _ (.inr rfl)]
  have hne : chart Δ (Circle.exp (2 * π * t), u₀) ≠ chart Δ (Circle.exp (2 * π * t), u₁) :=
    fun he => hu (hφ'.injOn (mem_univ u₀) (mem_univ u₁) ((hpt u₀).2.symm.trans
      ((congrArg (fibrePoint K Δ.1) he).trans (hpt u₁).2)))
  subst hΔ
  set T : ℝ → Circle → Circle := fun σ => circleTurn (H ξ l σ) m up with hTdef
  set T' : ℝ → Circle → Circle := fun σ => circleTurn (H' ξ l σ) m up with hT'def
  set α : Circle → Circle := fun w =>
    Circle.exp (2 * π * turn ξ j t) * base ξ j (φ (arcStrand ε F ξ j).1 w) with hα
  have hkeep := fun σ => (hiso ξ l).keeps j hj up hldef.symm σ
  have hangle : ∀ w, angle ξ j (chart (arcStrand ε F ξ j).1 (Circle.exp (2 * π * t), w)) = α w :=
    fun w => hC.angle_eq ξ j hj t htI w
  -- seen in the turned angle at the end a moved point is turned to the end and back
  have hmove : ∀ w σ, ν (fibrePoint K (arcStrand ε F ξ j).1.1 (edgePath coord H' v y σ
      (chart (arcStrand ε F ξ j).1 (Circle.exp (2 * π * t), w)))) = T 1 (T' σ (α w)) := by
    intro w σ
    obtain ⟨hreg, hrim, -⟩ := hC.mem_rim ξ j hj t htI w _ rfl
    obtain ⟨h1, h2⟩ := h.edgeMove_rim hl e (hsym ξ l σ) hj hldef.symm (hpt w).1.1 hrim
    rw [edgePath_eq hK hl e]
    set q := edgeMove (coord ξ l) (levelFibre K X {v, y}) (H' ξ l) σ
      (chart (arcStrand ε F ξ j).1 (Circle.exp (2 * π * t), w))
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, hiff, -⟩ := h.segment ξ
      ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩ ⟨(arcStrand ε F ξ j).1.1, (arcStrand ε F ξ j).1.2.1,
        hv ▸ hr.eq ▸ by simp, (arcStrand ε F ξ j).1.2.2⟩ rfl
    obtain ⟨⟨hqc, hqΔ⟩, -⟩ := (hiff q).1 h1
    obtain ⟨w', hw'⟩ := hmem q (h.coord_edgeMove hl e (hsym ξ l σ) (hpt w).1.1).1 hqΔ
      (hv ▸ hqc)
    rw [hw'] at h2
    rw [hw', (hpt w').2, hν]
    refine (eq_circleTurn_of_blockTurn (hiso ξ) hj (hAng ξ j hj t htI w')).trans ?_
    rw [← hC.angle_eq ξ j hj t htI w', h2, hangle]
    have hone := heightTime_uprightParam up
    have hzero := heightTime_eq_zero (y := cond (!up) (43 / 2 + uprightParam up faceHeight)
      (45 / 2 - uprightParam up faceHeight)) (by cases up <;> norm_num [uprightParam])
    cases up
    · simp only [cond_false, Bool.not_false, cond_true] at hone hzero
      simp only [hplace, hone, hzero, circleTurn_zero (hiso ξ _).zero, BlockPattern.arcs_endAt,
        hTdef, hT'def, hldef, hmdef]
    · simp only [cond_true, Bool.not_true, cond_false] at hone hzero
      simp only [hplace, hone, hzero, circleTurn_zero (hiso ξ _).zero, BlockPattern.arcs_endAt,
        hTdef, hT'def, hldef, hmdef]
  rw [sideTurns_eq_turnsAlong, show pairAngle K X A ν (edgePath coord H' v y) v y
      (arcStrand ε F ξ j).1.1 = fun σ => T 1 (T' σ (α u₀)) * T 1 (T' σ (α u₁)) from
    funext fun σ => by rw [pairAngle, hplane, finprod_mem_pair hne, hmove, hmove]]
  have := turnsAlong_add_undo (T := T) (T' := T')
    (continuous_circleTurn (hiso ξ l).continuousOn (fun σ => (hkeep σ).1) up)
    (continuous_circleTurn (hiso ξ l).continuousOn_inv (fun σ => (hkeep σ).2) up)
    (fun w => circleTurn_zero (hiso ξ l).zero m up w)
    (fun w => by
      have := circleTurn_circleTurn (hkeep 0).1 (hkeep 0).2 ((hiso ξ l).leftInvOn 0) up w
      rwa [circleTurn_zero (hiso ξ l).zero] at this)
    (fun σ w => circleTurn_circleTurn (hkeep σ).2 (hkeep σ).1 ((hiso ξ l).rightInvOn σ) up w)
    (α u₀) (α u₁)
  linarith

omit hr hK h hφ' hsym hid hfull hu hpair in
/-- **Along one band at the corner** the pair turns by minus the halves and by the turns of the
slots at its two ends. -/
theorem turnsAlong_bandPair {ξ : RowBlock ε F} {j : Fin 10} (hj : j ∈ blockArcSet ε F ξ)
    (hΔ : (arcStrand ε F ξ j).1 = Δ) :
    turnsAlong (fun s => Ang Δ (Circle.exp (2 * π * s), u₀) * Ang Δ (Circle.exp (2 * π * s), u₁))
        (lo ξ j) (hi ξ j) =
      turnsAlong (fun σ => circleTurn (H ξ ((blockPattern ε F ξ).endAt j true).1 σ)
            ((blockPattern ε F ξ).endAt j true).2 true
              (Circle.exp (2 * π * turn ξ j (hi ξ j)) * base ξ j (φ Δ u₀)) *
          circleTurn (H ξ ((blockPattern ε F ξ).endAt j true).1 σ)
            ((blockPattern ε F ξ).endAt j true).2 true
              (Circle.exp (2 * π * turn ξ j (hi ξ j)) * base ξ j (φ Δ u₁)))
          0 (heightTime (43 / 2 + place ξ j (hi ξ j))) -
        ((blockShape ε F ξ).halves j : ℝ) -
        turnsAlong (fun σ => circleTurn (H ξ ((blockPattern ε F ξ).endAt j false).1 σ)
            ((blockPattern ε F ξ).endAt j false).2 false
              (Circle.exp (2 * π * turn ξ j (lo ξ j)) * base ξ j (φ Δ u₀)) *
          circleTurn (H ξ ((blockPattern ε F ξ).endAt j false).1 σ)
            ((blockPattern ε F ξ).endAt j false).2 false
              (Circle.exp (2 * π * turn ξ j (lo ξ j)) * base ξ j (φ Δ u₁)))
          0 (heightTime (45 / 2 - place ξ j (lo ξ j))) := by
  obtain ⟨hle, -, hpc, hp₀, hp₁⟩ := hC.segment ξ j hj
  set T : Bool → ℝ → Circle → Circle := fun up σ =>
    circleTurn (H ξ ((blockPattern ε F ξ).endAt j up).1 σ)
      ((blockPattern ε F ξ).endAt j up).2 up with hT
  have hTc : ∀ up, Continuous (uncurry (T up)) := fun up => continuous_circleTurn
    (hiso ξ _).continuousOn (fun σ => ((hiso ξ _).keeps j hj up rfl σ).1) up
  have hturn := turnsAlong_band (hTc false) (hTc true)
    (fun w => circleTurn_zero (hiso ξ _).zero _ _ w)
    (fun w => circleTurn_zero (hiso ξ _).zero _ _ w) (a := lo ξ j) (b := hi ξ j)
    (t₀ := fun t => heightTime (45 / 2 - place ξ j t))
    (t₁ := fun t => heightTime (43 / 2 + place ξ j t)) (θ := turn ξ j)
    (by rw [uIcc_of_le hle]
        exact continuous_heightTime.comp_continuousOn (continuousOn_const.sub hpc))
    (by rw [uIcc_of_le hle]
        exact continuous_heightTime.comp_continuousOn (continuousOn_const.add hpc))
    (hC.continuous_turn ξ j hj).continuousOn (heightTime_far (by linarith))
    (heightTime_near (by linarith)) (base ξ j (φ Δ u₀)) (base ξ j (φ Δ u₁))
  refine (turnsAlong_congr fun t ht => ?_).trans (hturn.trans ?_)
  · rw [uIcc_of_le hle] at ht
    have key : ∀ w, Ang Δ (Circle.exp (2 * π * t), w) =
        T true (heightTime (43 / 2 + place ξ j t)) (T false (heightTime (45 / 2 - place ξ j t))
          (Circle.exp (2 * π * turn ξ j t) * base ξ j (φ Δ w))) := fun w => by
      have := hAng ξ j hj t ht w
      rw [hΔ] at this
      exact eq_circleTurn_of_blockTurn (hiso ξ) hj this
    simp only [key]
  · rw [hC.turn_sub ξ j hj]
    ring

open Classical in
/-- **An end of a band at the corner**: its pair turns only at the finger of an edge whose first end
is the corner, against the pair moved along that edge. -/
theorem turnsAlong_bandEnd {ξ : RowBlock ε F} (hv : blockVertex ε F ξ = v) {j : Fin 10}
    (hj : j ∈ blockArcSet ε F ξ) (hΔ : (arcStrand ε F ξ j).1 = Δ) {k : ℤ}
    (hlo : lo ξ j - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2))
    (hhi : hi ξ j - τ - k ∈ Icc (1 / 6 : ℝ) (1 / 2)) (up : Bool) {ν : E → Circle}
    (hν : ∀ w, ν (φ Δ w) = Ang Δ (Circle.exp (2 * π * (cond up (1 / 2) (1 / 6) + τ)), w)) :
    turnsAlong (fun σ =>
        circleTurn (H ξ ((blockPattern ε F ξ).endAt j up).1 σ) ((blockPattern ε F ξ).endAt j up).2
            up (Circle.exp (2 * π * turn ξ j (cond up (hi ξ j) (lo ξ j))) * base ξ j (φ Δ u₀)) *
          circleTurn (H ξ ((blockPattern ε F ξ).endAt j up).1 σ) ((blockPattern ε F ξ).endAt j up).2
            up (Circle.exp (2 * π * turn ξ j (cond up (hi ξ j) (lo ξ j))) * base ξ j (φ Δ u₁)))
        0 (heightTime (cond up (43 / 2 + place ξ j (hi ξ j)) (45 / 2 - place ξ j (lo ξ j)))) =
      if cond up (hi ξ j) (lo ξ j) - τ - k = cond up (1 / 2) (1 / 6) then
        -(if WellOrderingRel v (cond up c a) then
            sideTurns K X A ν (edgePath coord H' v (cond up c a)) v (cond up c a) Δ.1 else 0)
      else 0 := by
  -- where the third ends the angle at the corner is that at the band
  have hat' : ∀ up', up' = up → cond up (hi ξ j) (lo ξ j) - τ - k = cond up (1 / 2) (1 / 6) →
      ∀ w, ν (φ Δ w) = Ang Δ (Circle.exp (2 * π * cond up' (hi ξ j) (lo ξ j)), w) := by
    intro up' e hat w
    rw [e, hν, exp_turns_eq_of_eq_add (x := cond up (hi ξ j) (lo ξ j))
      (y := cond up (1 / 2) (1 / 6) + τ) k (by linarith)]
  by_cases hno : ∀ v' y, ((blockPattern ε F ξ).endAt j up).1 ∈ blockFingers ε F ξ →
      fingerKey ε F ξ ((blockPattern ε F ξ).endAt j up).1 = .inr (v', y) → ¬WellOrderingRel v' y
  · -- this end is not turned
    simp only [hid ξ _ hno, circleTurn_id, turnsAlong_const]
    split_ifs with hat hlt
    · obtain ⟨hl, e, -⟩ := hr.exists_edge_end hK.card_le hφ' hC h hK hv hj hΔ up hat
      exact absurd hlt (hno _ _ hl e)
    · simp
    · rfl
  · push Not at hno
    obtain ⟨v', y, hl, e, hlt⟩ := hno
    obtain rfl : v' = v := (fst_eq_blockVertex ε F hl e).trans hv
    have hat : cond up (hi ξ j) (lo ξ j) - τ - k = cond up (1 / 2) (1 / 6) ∧ y = cond up c a := by
      rcases hr.edge_end hK.card_le hφ' hC h hK hv hj hΔ hl e hlo hhi with
        ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> exact ⟨h2, h1⟩
    rw [if_pos hat.1, if_pos (hat.2 ▸ hlt)]
    have hplace := (hr.exists_edge_end hK.card_le hφ' hC h hK hv hj hΔ up hat.1).2.2
    have hone := heightTime_uprightParam up
    rw [show heightTime (cond up (43 / 2 + place ξ j (hi ξ j)) (45 / 2 - place ξ j (lo ξ j))) = 1 by
      cases up <;> simp only [cond_true, cond_false] at hplace hone ⊢ <;> rw [hplace, hone]]
    exact hr.turnsAlong_end hK h hC hφ' hiso hsym hAng hfull hu hpair hv hj hΔ up hat.1
      (hat' up rfl hat.1)

open Classical in
/-- **The turns of the pair of a corner** along its third. -/
theorem turnsAlong_pair [Fintype (RowBlock ε F)] (hcont : Continuous (Ang Δ))
    {νa νc : E → Circle}
    (hνa : ∀ w, νa (φ Δ w) = Ang Δ (Circle.exp (2 * π * (1 / 6 + τ)), w))
    (hνc : ∀ w, νc (φ Δ w) = Ang Δ (Circle.exp (2 * π * (1 / 2 + τ)), w)) :
    turnsAlong (fun s => Ang Δ (Circle.exp (2 * π * s), u₀) * Ang Δ (Circle.exp (2 * π * s), u₁))
        (1 / 6 + τ) (1 / 2 + τ) =
      -(∑ ξ with blockVertex ε F ξ = v, ∑ j : BlockBand ε F ξ,
          if bandTriangle ε F ξ j = Δ then ((blockShape ε F ξ).halves j : ℝ) else 0) -
        (if WellOrderingRel v c then sideTurns K X A νc (edgePath coord H' v c) v c Δ.1 else 0) +
        (if WellOrderingRel v a then sideTurns K X A νa (edgePath coord H' v a) v a Δ.1 else 0) := by
  set f := fun s : ℝ => Ang Δ (Circle.exp (2 * π * s), u₀) * Ang Δ (Circle.exp (2 * π * s), u₁)
    with hf
  have hexp : Continuous fun s : ℝ => Circle.exp (2 * π * s) := by fun_prop
  have hfc : Continuous f := (hcont.comp (hexp.prodMk continuous_const)).mul
    (hcont.comp (hexp.prodMk continuous_const))
  obtain ⟨L, hL, hLe⟩ := exists_turns hfc
  have hdiff : ∀ x y, turnsAlong f x y = L y - L x := fun x y =>
    turnsAlong_eq hL.continuousOn fun s _ => hLe s
  have hshift : ∀ (m : ℤ) (x y : ℝ), turnsAlong f x y = L (y - m) - L (x - m) := fun m x y => by
    rw [← hdiff, ← turnsAlong_comp hfc (g := fun s => s - m) (by fun_prop)]
    refine turnsAlong_congr fun s _ => ?_
    simp only [hf]
    rw [exp_turns_eq_of_eq_add (x := s) (y := s - m) m (by ring)]
  let ι := {p : Σ ξ : RowBlock ε F, BlockBand ε F ξ //
    blockVertex ε F p.1 = v ∧ bandTriangle ε F p.1 p.2 = Δ}
  have harc : ∀ p : ι, (p.1.2 : Fin 10) ∈ blockArcSet ε F p.1.1 := fun p =>
    (mem_blockArcSet ε F _).2 p.1.2.2
  choose k hlt hlo hhi using fun p : ι =>
    hr.exists_shift hK.card_le hφ' hC h p.2.1 (harc p) p.2.2
  set l' : ι → ℝ := fun p => lo p.1.1 p.1.2 - k p with hl'
  set r' : ι → ℝ := fun p => hi p.1.1 p.1.2 - k p with hr'
  have hIcc : ∀ p, 1 / 6 + τ ≤ l' p ∧ l' p < r' p ∧ r' p ≤ 1 / 2 + τ := fun p => by
    simp only [hl', hr']
    exact ⟨by linarith [(hlo p).1], by linarith [hlt p], by linarith [(hhi p).2]⟩
  have hdisj : Pairwise fun p q => Disjoint (Ioo (l' p) (r' p)) (Ioo (l' q) (r' q)) := by
    intro p q hpq
    refine disjoint_left.2 fun x hx hx' => disjoint_left.1
      (hC.segment_disjoint _ _ (harc p) _ _ (harc q) (p.2.2.trans q.2.2.symm) fun e => hpq ?_)
      ⟨x + k p, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
      ⟨x + k q, ⟨by linarith [hx'.1], by linarith [hx'.2]⟩,
        exp_turns_eq_of_eq_add (k q - k p) (by push_cast; ring)⟩
    obtain ⟨⟨⟨ξ, j⟩, hp⟩, ⟨⟨η, i⟩, hq⟩⟩ := p, q
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    obtain rfl : j = i := Subtype.ext e'
    rfl
  have hcover : Icc (1 / 6 + τ) (1 / 2 + τ) ⊆ ⋃ p, Icc (l' p) (r' p) := fun s hs => by
    obtain ⟨ξ, hv, j, hj, hΔ, m, hm₀, hm₁, hsm⟩ := hr.exists_band hK.card_le hφ' hC h
      (s := s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let p : ι := ⟨⟨ξ, ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩⟩, hv, hΔ⟩
    obtain rfl : m = k p := by
      have a₁ := (hlo p).1
      have a₂ := (hlo p).2
      have e1 : ((m : ℝ) < k p + 1) := by linarith [hm₀.1]
      have e2 : ((k p : ℝ) < m + 1) := by linarith [hm₀.2]
      norm_cast at e1 e2
      omega
    exact mem_iUnion.2
      ⟨p, by simp only [hl']; linarith [hsm.1], by simp only [hr']; linarith [hsm.2]⟩
  have hsum := sum_sub_eq_sub (a := 1 / 6 + τ) (b := 1 / 2 + τ) (lo := l') (hi := r')
    (by linarith) (fun p => (hIcc p).2.1.le) (fun p => (hIcc p).1) (fun p => (hIcc p).2.2) hdisj
    hcover hL.continuousOn
  -- one band only reaches each end of the third
  have hright : ∃! p, r' p = 1 / 2 + τ := by
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hcover (right_mem_Icc.2 (by linarith)))
    refine ⟨p, le_antisymm (hIcc p).2.2 hp.2, fun q hq => by_contra fun hne => ?_⟩
    have hp' : r' p = 1 / 2 + τ := le_antisymm (hIcc p).2.2 hp.2
    have := max_lt ((hIcc p).2.1.trans_eq hp') ((hIcc q).2.1.trans_eq hq)
    exact disjoint_left.1 (hdisj hne)
      (show (1 / 2 + τ + max (l' q) (l' p)) / 2 ∈ Ioo (l' q) (r' q) from
        ⟨by linarith [le_max_left (l' q) (l' p), max_comm (l' q) (l' p)],
          by linarith [max_comm (l' q) (l' p)]⟩)
      ⟨by linarith [le_max_right (l' q) (l' p), max_comm (l' q) (l' p)],
        by linarith [max_comm (l' q) (l' p)]⟩
  have hleft : ∃! p, l' p = 1 / 6 + τ := by
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hcover (left_mem_Icc.2 (by linarith)))
    refine ⟨p, le_antisymm hp.1 (hIcc p).1, fun q hq => by_contra fun hne => ?_⟩
    have hp' : l' p = 1 / 6 + τ := le_antisymm hp.1 (hIcc p).1
    have := lt_min (hp'.symm.trans_lt (hIcc p).2.1) (hq.symm.trans_lt (hIcc q).2.1)
    exact disjoint_left.1 (hdisj hne)
      (show (1 / 6 + τ + min (r' q) (r' p)) / 2 ∈ Ioo (l' q) (r' q) from
        ⟨by linarith [min_comm (r' q) (r' p)],
          by linarith [min_le_left (r' q) (r' p), min_comm (r' q) (r' p)]⟩)
      ⟨by linarith [min_comm (r' q) (r' p)],
        by linarith [min_le_right (r' q) (r' p), min_comm (r' q) (r' p)]⟩
  set Mc : ℝ := if WellOrderingRel v c then
    sideTurns K X A νc (edgePath coord H' v c) v c Δ.1 else 0
  set Ma : ℝ := if WellOrderingRel v a then
    sideTurns K X A νa (edgePath coord H' v a) v a Δ.1 else 0
  have hband : ∀ p : ι, L (r' p) - L (l' p) = -((blockShape ε F p.1.1).halves p.1.2 : ℝ) -
      (if r' p = 1 / 2 + τ then Mc else 0) + (if l' p = 1 / 6 + τ then Ma else 0) := fun p => by
    have e1 := hr.turnsAlong_bandEnd hK h hC hφ' hiso hsym hid hAng hfull hu hpair p.2.1 (harc p)
      p.2.2 (hlo p) (hhi p) true (ν := νc) hνc
    have e0 := hr.turnsAlong_bandEnd hK h hC hφ' hiso hsym hid hAng hfull hu hpair p.2.1 (harc p)
      p.2.2 (hlo p) (hhi p) false (ν := νa) hνa
    simp only [cond_true, cond_false] at e1 e0
    have c : ∀ x y : ℝ, x - τ - (k p : ℝ) = y ↔ x - k p = y + τ := fun x y =>
      ⟨fun e => by linarith, fun e => by linarith⟩
    simp only [c] at e1 e0
    simp only [hl', hr', ← hshift, hf]
    rw [turnsAlong_bandPair hC hiso hAng (harc p) p.2.2, e1, e0]
    simp only [Mc, Ma]
    split_ifs <;> linarith
  rw [hdiff, ← hsum, Finset.sum_congr rfl fun p _ => hband p, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  obtain ⟨p, hp, hp'⟩ := hright
  obtain ⟨q, hq, hq'⟩ := hleft
  rw [Finset.sum_eq_single p (fun b _ hb => if_neg fun e => hb (hp' b e))
      (fun hn => absurd (Finset.mem_univ p) hn), if_pos hp,
    Finset.sum_eq_single q (fun b _ hb => if_neg fun e => hb (hq' b e))
      (fun hn => absurd (Finset.mem_univ q) hn), if_pos hq]
  congr 3
  rw [Finset.sum_sigma', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => p.1) (fun p _ => by simp [p.2.1, p.2.2])
    (fun p _ q _ => Subtype.ext) (fun s hs => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_sigma] at hs
  exact ⟨⟨s, hs.1.1.2, hs.2⟩, Finset.mem_univ _, rfl⟩

end IsCornerRim

end Canon.ShadowRow

end
