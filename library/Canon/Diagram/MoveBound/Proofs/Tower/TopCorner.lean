/-
The crossing at the top of a drawing gives an outer dart of the rounded polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Drawing.TopDart
import Canon.Diagram.MoveBound.Proofs.Tower.LinkPolygon
import Canon.Diagram.MoveBound.Proofs.Tower.RoundedShadow

/-!
# The top corner of a drawing

If only the ends of two neighbouring darts of a crossing lie on the top level of a drawing, the
first westwards and the second eastwards of it, then the highest point of a small rounding of
polygons along the drawing is at one of them, and the first dart has the unbounded region to its
right.

## Main results

* `LowDimensionalTopology.Tower.exists_isOuterDart_of_top`: the marking with this outer dart.
-/

open Set Diagram Diagram.PlaneDiagram Diagram.PD Reidemeister
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k M : ℕ}

/-- The end of the dart `d` lies on the level `H`, the path and the other end of its strand below
it and, for `τ = 1`, west and east of it; for `τ = -1` the other way round. -/
def IsTopEnd {P : PD} (path : P.Dart → List (ℝ × ℝ)) (H τ : ℝ) (d : P.Dart) : Prop :=
  (path d).headI.2 = H ∧ (path d).tail.headI.2 < H ∧ (path (P.opp d)).headI.2 < H ∧
    τ * ((path d).tail.headI.1 - (path d).headI.1) < 0 ∧
    τ * ((path d).headI.1 - (path (P.opp d)).headI.1) < 0

/-- The vertex at the end of a top dart and its two neighbours. -/
private theorem exists_corner {P : PD} {o : P.Orientation} {path : P.Dart → List (ℝ × ℝ)}
    {v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3)} {e : P.Dart → Fin k × ZMod (M + 1)}
    (h : IsDrawnAlong P o path v e) {H τ : ℝ} {d : P.Dart} (hd : IsTopEnd path H τ d) :
    ∃ (K : ℤ) (X A B : EuclideanSpace ℝ (Fin 3)), X = v ((e d).1, (K : ZMod (M + 1))) ∧
      A = v ((e d).1, (K : ZMod (M + 1)) - 1) ∧ B = v ((e d).1, (K : ZMod (M + 1)) + 1) ∧
      (K : ℝ) = ((e d).2.val : ℝ) + 1 / 2 + o.sgn d / 2 ∧
      polygonShadow X = (path d).headI ∧ A 1 < H ∧ B 1 < H ∧
      τ * o.sgn d * (X 0 - A 0) < 0 ∧ τ * o.sgn d * (B 0 - X 0) < 0 := by
  obtain ⟨hH, ht2, ho2, ht1, ho1⟩ := hd
  have hval : (((e d).2.val : ℤ) : ZMod (M + 1)) = (e d).2 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  cases hout : o.out d
  · obtain ⟨hX, t, ht, hA⟩ := h.arriving d hout
    obtain ⟨hB, -⟩ := h.leaving (P.opp d) (by rw [o.out_opp, hout]; rfl)
    rw [h.passage_opp] at hB
    rw [o.sgn_of_not_out (by simp [hout])]
    have hA0 := congrArg Prod.fst hA
    have hA1 := congrArg Prod.snd hA
    have hX0 := congrArg Prod.fst hX
    have hB0 := congrArg Prod.fst hB
    have hB1 := congrArg Prod.snd hB
    simp only [polygonShadow, segPoint, cyclicNext] at hA0 hA1 hX0 hB0 hB1
    refine ⟨(e d).2.val, _, _, _, rfl, rfl, rfl, by push_cast; ring, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hval]
    · exact hX
    · rw [hA1, hH]; nlinarith [ht.1]
    · rw [hB1]; exact ho2
    · rw [hA0, hX0]; nlinarith [ht.1]
    · rw [hB0, hX0]; linarith
  · obtain ⟨hX, t, ht, hB⟩ := h.leaving d hout
    obtain ⟨hA, -⟩ := h.arriving (P.opp d) (by rw [o.out_opp, hout]; rfl)
    rw [h.passage_opp] at hA
    rw [o.sgn_of_out hout]
    have hB0 := congrArg Prod.fst hB
    have hB1 := congrArg Prod.snd hB
    have hX0 := congrArg Prod.fst hX
    have hA0 := congrArg Prod.fst hA
    have hA1 := congrArg Prod.snd hA
    simp only [polygonShadow, segPoint, cyclicNext] at hA0 hA1 hX0 hB0 hB1
    refine ⟨(e d).2.val + 1, _, _, _, rfl, rfl, rfl, by push_cast; ring, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Int.cast_add, Int.cast_one, hval, add_sub_cancel_right]
    · exact hX
    · rw [hA1]; exact ho2
    · rw [hB1, hH]; nlinarith [ht.1]
    · rw [hA0, hX0]; linarith
    · rw [hB0, hX0]; nlinarith [ht.1]

/-- No vertex lies above the top level; one on it is at the end of a top dart. -/
private theorem vertex_top {P : PD} {o : P.Orientation} {path : P.Dart → List (ℝ × ℝ)}
    {v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3)} {e : P.Dart → Fin k × ZMod (M + 1)}
    (h : IsDrawnAlong P o path v e) {H : ℝ} {a b : ℝ × ℝ}
    (hle : ∀ d, ∀ Q ∈ path d, Q.2 ≤ H ∧ (Q.2 = H → Q = a ∨ Q = b))
    (hseg : ∀ d r (hr : r + 1 < (path d).length), (path d)[r].2 < H ∨ (path d)[r + 1].2 < H)
    (x : Fin k × ZMod (M + 1)) :
    v x 1 ≤ H ∧ (v x 1 = H → polygonShadow (v x) = a ∨ polygonShadow (v x) = b) := by
  rcases h.vertex x with ⟨d, hd⟩ | ⟨d, r, hr, t, ht, he⟩
  · exact hle d _ hd
  · have hlt : v x 1 < H := by
      have := congrArg Prod.snd he
      simp only [polygonShadow, segPoint] at this
      rw [this]
      have h₁ := (hle d _ (List.getElem_mem (by omega : r < (path d).length))).1
      have h₂ := (hle d _ (List.getElem_mem hr)).1
      rcases hseg d r hr with g | g
      · nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 g),
          mul_nonneg ht.1.le (sub_nonneg.2 h₂)]
      · nlinarith [mul_pos ht.1 (sub_pos.2 g), mul_nonneg (sub_pos.2 ht.2).le (sub_nonneg.2 h₁)]
    exact ⟨hlt.le, fun g => absurd g hlt.ne⟩

/-- The velocity at a rounded corner, both edges of which run against `u`. -/
private theorem mul_deriv_corner_neg {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {X E F : EuclideanSpace ℝ (Fin 3)} {ε μ κ t u : ℝ} (hμ : 0 < μ)
    (hev : g =ᶠ[nhds t] fun θ => vertProj (cornerArc ε X E F (θ * μ - κ))) (hE : u * E 0 < 0)
    (hF : u * F 0 < 0) : u * deriv g t 0 < 0 := by
  have h1 : HasDerivAt (fun θ => θ * μ - κ) μ t := by
    simpa using ((hasDerivAt_id t).mul_const μ).sub_const κ
  have h2 : HasDerivAt (cornerArc ε X E F)
      ((1 - (1 + HandleCalculus.softSign ε (t * μ - κ)) / 2) • E +
        ((1 + HandleCalculus.softSign ε (t * μ - κ)) / 2) • F) (t * μ - κ) :=
    hasDerivAt_cornerArc ε X E F (t * μ - κ)
  have h3 := h2.scomp t h1
  have hder : HasDerivAt (fun θ => vertProjL (cornerArc ε X E F (θ * μ - κ)))
      (vertProjL (μ • ((1 - (1 + HandleCalculus.softSign ε (t * μ - κ)) / 2) • E +
        ((1 + HandleCalculus.softSign ε (t * μ - κ)) / 2) • F))) t :=
    vertProjL.hasFDerivAt.comp_hasDerivAt t h3
  rw [hev.deriv_eq]
  refine lt_of_eq_of_lt (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => u * w 0) hder.deriv) ?_
  obtain ⟨g0, g1⟩ := cornerRamp_slope_mem ε (t * μ - κ)
  generalize (1 + HandleCalculus.softSign ε (t * μ - κ)) / 2 = σ at g0 g1 ⊢
  simp only [vertProjL_apply, vertProj_apply_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have hP : (1 - σ) * (u * E 0) + σ * (u * F 0) < 0 := by
    rcases g1.lt_or_eq with g | g
    · nlinarith
    · rw [g]; linarith
  calc u * (μ * ((1 - σ) * E 0 + σ * F 0)) = μ * ((1 - σ) * (u * E 0) + σ * (u * F 0)) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hμ hP

/-- A point of the polygons near the top level is near the vertex at the end of a top dart. -/
private theorem exists_near_top {P : PD} {o : P.Orientation} {path : P.Dart → List (ℝ × ℝ)}
    {v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3)} {e : P.Dart → Fin k × ZMod (M + 1)}
    (h : IsDrawnAlong P o path v e) {H η δ : ℝ} {d₁ d₂ : P.Dart} (h₁ : IsTopEnd path H 1 d₁)
    (h₂ : IsTopEnd path H (-1) d₂)
    (hle : ∀ d, ∀ Q ∈ path d, Q.2 ≤ H ∧
      (Q.2 = H → Q = (path d₁).headI ∨ Q = (path d₂).headI))
    (hseg : ∀ d r (hr : r + 1 < (path d).length), (path d)[r].2 < H ∨ (path d)[r + 1].2 < H)
    (hη : ∀ a, v a 1 < H → v a 1 ≤ H - η) (hδ : 0 ≤ δ) (hδη : 8 * δ < η) {j : Fin k} {s : ℝ}
    (hhigh : H - δ ≤ polyCurve v j s 1) :
    ∃ d τ, IsTopEnd path H τ d ∧ (τ = 1 ∧ d = d₁ ∨ τ = -1 ∧ d = d₂) ∧ j = (e d).1 ∧
      ∃ (q : ℤ) (x : ℝ), |x| < 1 / 4 ∧
        s = (e d).2.val + 1 / 2 + o.sgn d / 2 + x + q * ((M : ℝ) + 1) := by
  set K := round s
  set x := s - K
  have hx : |x| ≤ 1 / 2 := abs_sub_round s
  have hpoly := polyCurve_eq_of_round v j K (y := x) (by linarith)
  rw [show (K : ℝ) + x = s by simp [x]] at hpoly
  have hvt := vertex_top h hle hseg
  obtain ⟨W, hW, hWle⟩ : ∃ W, polyCurve v j s 1 =
      (1 - |x|) * v (j, (K : ZMod (M + 1))) 1 + |x| * W ∧ W ≤ H := by
    rw [hpoly]
    split_ifs with g
    · refine ⟨v (j, ((K + 1 : ℤ) : ZMod (M + 1))) 1, ?_, (hvt _).1⟩
      rw [abs_of_nonneg g]; simp; ring
    · refine ⟨v (j, ((K - 1 : ℤ) : ZMod (M + 1))) 1, ?_, (hvt _).1⟩
      rw [abs_of_neg (not_le.1 g)]; simp; ring
  have htopK : v (j, (K : ZMod (M + 1))) 1 = H := by
    refine (hvt _).1.eq_or_lt.resolve_right fun g => ?_
    have := hη _ g
    nlinarith [mul_le_mul_of_nonneg_left hWle (abs_nonneg x)]
  obtain ⟨d, τ, hd, hτd, hds⟩ : ∃ d τ, IsTopEnd path H τ d ∧
      (τ = 1 ∧ d = d₁ ∨ τ = -1 ∧ d = d₂) ∧
      polygonShadow (v (j, (K : ZMod (M + 1)))) = (path d).headI := by
    rcases (hvt _).2 htopK with g | g
    exacts [⟨_, _, h₁, Or.inl ⟨rfl, rfl⟩, g⟩, ⟨_, _, h₂, Or.inr ⟨rfl, rfl⟩, g⟩]
  obtain ⟨K', X, A, B, hX, hA, hB, hK', hXs, hA1, hB1, -⟩ := exists_corner h hd
  -- it is the vertex of that end
  obtain ⟨rfl, hKz⟩ : j = (e d).1 ∧ (K : ZMod (M + 1)) = (K' : ZMod (M + 1)) := by
    have e₂ := hds.trans hXs.symm
    rw [hX] at e₂
    rcases h.regular.pair (j, (K : ZMod (M + 1))) ((e d).1, (K' : ZMod (M + 1))) 0
      ⟨le_rfl, one_pos⟩ 0 ⟨le_rfl, one_pos⟩
      ⟨by simpa [edgePoint, polygonShadow] using congrArg Prod.fst e₂,
        by simpa [edgePoint, polygonShadow] using congrArg Prod.snd e₂⟩ with ⟨g, -⟩ | ⟨g, -⟩
    · exact ⟨congrArg Prod.fst g, congrArg Prod.snd g⟩
    · exact absurd g (lt_irrefl _)
  have hxsmall : |x| < 1 / 4 := by
    have hAle : A 1 ≤ H - η := by rw [hA] at hA1 ⊢; exact hη _ hA1
    have hBle : B 1 ≤ H - η := by rw [hB] at hB1 ⊢; exact hη _ hB1
    have key : polyCurve v (e d).1 s 1 ≤ H - |x| * η := by
      rw [hpoly]
      split_ifs with g
      · rw [abs_of_nonneg g, Int.cast_add, Int.cast_one, hKz, ← hB]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hKz ▸ htopK]
        nlinarith
      · rw [abs_of_neg (not_le.1 g), Int.cast_sub, Int.cast_one, hKz, ← hA]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hKz ▸ htopK]
        nlinarith [not_le.1 g]
    by_contra! g
    nlinarith
  obtain ⟨q, hq⟩ : ((M + 1 : ℕ) : ℤ) ∣ K - K' := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hKz, sub_self]
  refine ⟨d, τ, hd, hτd, rfl, q, x, hxsmall, ?_⟩
  have hq' := congrArg (Int.cast (R := ℝ)) hq
  push_cast at hq'
  simp only [x]
  linarith

private theorem sgn_cases {P : PD} (o : P.Orientation) (d : P.Dart) :
    o.sgn d = 1 ∨ o.sgn d = -1 := by
  unfold Orientation.sgn
  split_ifs <;> simp

private theorem sgn_edge {P : PD} (o : P.Orientation) (d : P.Dart) :
    o.sgn (P.edge d) = -o.sgn d := by
  simp only [Orientation.sgn, o.out_edge]
  cases o.out d <;> simp

/-- **The top corner gives an outer dart.** -/
theorem exists_isOuterDart_of_top {P : PD} {o : P.Orientation} {path : P.Dart → List (ℝ × ℝ)}
    {v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3)} {e : P.Dart → Fin k × ZMod (M + 1)}
    (hM : 0 < M) (h : IsDrawnAlong P o path v e) (hloops : P.loops = 0) {c : P.Crossing}
    {i : ZMod 4} {H : ℝ} (hwest : IsTopEnd path H 1 (c, i))
    (heast : IsTopEnd path H (-1) (c, i + 3))
    (hle : ∀ d, ∀ Q ∈ path d, Q.2 ≤ H ∧
      (Q.2 = H → Q = (path (c, i)).headI ∨ Q = (path (c, i + 3)).headI))
    (hseg : ∀ d r (hr : r + 1 < (path d).length), (path d)[r].2 < H ∨ (path d)[r + 1].2 < H)
    {D : PlaneDiagram k} (hD : IsRoundingOf D v) :
    ∃ (D' : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      D.PlaneIsotopic D' ∧ P.IsMarking o D' comp par ∧ IsOuterDart o D' comp par (c, i) := by
  classical
  obtain ⟨ε₁, hε₁, hD⟩ := hD
  obtain ⟨ε₂, hε₂, hround⟩ := exists_isRounding hM h.regular
  obtain ⟨C, hC, -, hnear⟩ := exists_norm_roundedCurve_sub_le v
  obtain ⟨η, hη, hηv⟩ := Knot.exists_pos_forall_le_of_finite
    (fun a : {a : Fin k × ZMod (M + 1) // v a 1 < H} => H - v a.1 1) fun a => sub_pos.2 a.2
  obtain ⟨ε, hε, hεlt⟩ := exists_between
    (lt_min (lt_min hε₁ hε₂) (lt_min (show (0 : ℝ) < 1 / 8 by norm_num)
      (show (0 : ℝ) < η / (64 * C) by positivity)))
  simp only [lt_min_iff] at hεlt
  obtain ⟨⟨hεa, hεb⟩, hεc, hεd⟩ := hεlt
  rw [lt_div_iff₀ (by positivity)] at hεd
  obtain ⟨L, D', hL, hproj, hiso⟩ := hD ε ⟨hε, hεa⟩
  have hR := hround ε ⟨hε, hεb⟩ D' L hL hproj
  obtain ⟨hinj, hc, hsh, hedge, hor, hpass⟩ := h.diagram
  set m : Fin k → ℕ := fun _ => M
  set a : P.Crossing → (Σ j : Fin k, Fin (m j + 1)) × ℝ := fun c =>
    (⟨(e (c, 0)).1, (e (c, 0)).2⟩, 1 / 2)
  set b : P.Crossing → (Σ j : Fin k, Fin (m j + 1)) × ℝ := fun c =>
    (⟨(e (c, 1)).1, (e (c, 1)).2⟩, 1 / 2)
  have hnoloop : P.loops = (Finset.univ.filter fun j : Fin k =>
      ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j).card := by
    rw [hloops, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    obtain ⟨c', g | g⟩ := h.meets j
    exacts [(hj c').1 g, (hj c').2 g]
  have hm := hR.isMarking hinj hc hsh hedge hnoloop
    (fun c => ⟨⟨by simp only [a]; linarith, by simp only [a]; linarith⟩,
      ⟨by simp only [b]; linarith, by simp only [b]; linarith⟩⟩) hproj hor
  refine ⟨D', _, _, hiso, hm, ?_⟩
  -- the diagram in the time of the polygons
  set N : ℝ := (M : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  have hcurve : ∀ j s, D' j (polygonAngle M s) = vertProj (roundedCurve ε v j s) := fun j s => by
    rw [hproj.1, hL, show ((M + 1 : ℕ) : ℝ) = N by push_cast; ring, ← mul_div_assoc,
      polygonAngle_mul_div']
  have hclose : ∀ j s, |roundedCurve ε v j s 1 - polyCurve v j s 1| ≤ 4 * C * ε := fun j s => by
    refine le_trans ?_ (hnear ε hε j s)
    simpa using PiLp.norm_apply_le (roundedCurve ε v j s - polyCurve v j s) 1
  -- the top ends
  obtain ⟨K₁, X₁, A₁, B₁, hX₁, -, -, -, hXs₁, -⟩ := exists_corner h hwest
  have hK₁ : polyCurve v (e (c, i)).1 K₁ 1 = H := by
    have hp := polyCurve_eq_of_round v (e (c, i)).1 K₁ (y := 0) (by norm_num)
    rw [add_zero, zero_smul, add_zero, ← hX₁] at hp
    rw [hp]
    exact (congrArg Prod.snd hXs₁).trans hwest.1
  -- a highest point
  obtain ⟨_, ⟨j, θ, rfl⟩, hmax'⟩ := (isCompact_traceSet D').exists_isMaxOn
    ⟨_, ⟨(e (c, i)).1, 0, rfl⟩⟩
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn
  have hmax : ∀ j' t, D' j' t 1 ≤ D' j θ 1 := fun j' t => hmax' ⟨j', t, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s, polygonAngle M s = θ := ⟨_, polygonAngle_mul_div M θ⟩
  have hhigh : H - 8 * C * ε ≤ polyCurve v j s 1 := by
    have h1 := hmax (e (c, i)).1 (polygonAngle M K₁)
    rw [hcurve, hcurve] at h1
    simp only [vertProj_apply_one] at h1
    have := abs_le.1 (hclose j s)
    have := abs_le.1 (hclose (e (c, i)).1 K₁)
    linarith
  obtain ⟨d, τ, hd, hτd, rfl, q, x, hxsmall, hs⟩ := exists_near_top h hwest heast hle hseg
    (η := η) (δ := 8 * C * ε) (fun a ha => le_sub_comm.1 (hηv ⟨a, ha⟩)) (by positivity)
    (by linarith) hhigh
  obtain ⟨K', X, A, B, hX, hA, hB, hK', -, -, -, hsA, hsB⟩ := exists_corner h hd
  have hsgn' := sgn_cases o d
  have hsgn : o.sgn d * o.sgn d = 1 := by rcases hsgn' with g | g <;> simp [g]
  set w := 1 / 2 + o.sgn d * x
  have hw : w ∈ Ioo (0 : ℝ) 1 := by
    rw [abs_lt] at hxsmall
    rcases hsgn' with g | g <;> simp only [w, g] <;> constructor <;> linarith
  set r := 2 * Real.pi / N with hrdef
  have hr : 0 < r := by positivity
  set par := polygonAngle M ((e d).2.val + 1 / 2)
  have hpar :
      polygonAngle (m (dartPassage a b d).1.1) (polygonPlace (dartPassage a b d)) = par := by
    rw [hpass d]
    rfl
  have hang : ∀ u, par + o.sgn d * (r * u) = polygonAngle M ((e d).2.val + 1 / 2 + o.sgn d * u) :=
    fun u => by simp only [par, polygonAngle, r, N]; ring
  have hfree : ∀ θ ∈ Ioo 0 (r * w), D' (e d).1 (par + o.sgn d * θ) ∉ D'.crossings := by
    intro θ hθ hcr
    obtain ⟨u, rfl⟩ : ∃ u, r * u = θ := ⟨θ / r, mul_div_cancel₀ θ hr.ne'⟩
    have hu : 0 < u ∧ u < 1 := ⟨(pos_iff_pos_of_mul_pos hθ.1).1 hr,
      (lt_of_mul_lt_mul_left hθ.2 hr.le).trans hw.2⟩
    rw [hang] at hcr
    obtain ⟨c', hc'⟩ := hR.exists_passage_of_mem_crossings hsh hproj.1 (i := (e d).1) hcr
    have hf : Int.fract (((e d).2.val : ℝ) + 1 / 2 + o.sgn d * u) = 1 / 2 := by
      rcases hc' with g | g <;> exact congrArg Prod.snd g
    obtain ⟨z, hz⟩ : ∃ z : ℤ, o.sgn d * u = z := by
      refine ⟨⌊((e d).2.val : ℝ) + 1 / 2 + o.sgn d * u⌋ - (e d).2.val, ?_⟩
      have := Int.floor_add_fract (((e d).2.val : ℝ) + 1 / 2 + o.sgn d * u)
      push_cast
      linarith
    rcases hsgn' with g | g <;> rw [g] at hz
    · have h₁ : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < z by linarith)
      have h₂ : z < (1 : ℤ) := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
      omega
    · have h₁ : (-1 : ℤ) < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith)
      have h₂ : z < (0 : ℤ) := by exact_mod_cast (show (z : ℝ) < 0 by linarith)
      omega
  -- the highest point on this stretch and its velocity
  set t := par + o.sgn d * (r * w)
  have ht : t = polygonAngle M ((K' : ℝ) + x) := by
    simp only [t, hang, w, hK']
    congr 1
    rw [mul_add, ← mul_assoc, hsgn, one_mul]
    ring
  have hsame : D' (e d).1 t = D' (e d).1 (polygonAngle M s) := by
    rw [ht, hs, ← hK', show (K' : ℝ) + x + q * N = K' + x + q * ((M : ℝ) + 1) by rw [hN],
      polygonAngle_add_int_mul, (D'.periodic _).int_mul q]
  have hmax₀ : ∀ j' t', D' j' t' 1 ≤ D' (e d).1 t 1 := fun j' t' => hsame ▸ hmax j' t'
  have hvel : τ * o.sgn d * deriv (D' (e d).1) t 0 < 0 := by
    refine mul_deriv_corner_neg (X := X) (E := X - A) (F := B - X) (ε := ε) (κ := K')
      (μ := N / (2 * Real.pi)) (by positivity) ?_ (by simpa using hsA) (by simpa using hsB)
    have hft : t * (N / (2 * Real.pi)) - K' = x := by
      rw [ht, ← mul_div_assoc, polygonAngle_mul_div', add_sub_cancel_left]
    have hopen : IsOpen {θ : ℝ | |θ * (N / (2 * Real.pi)) - K'| < 1 / 4} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds
      (show |t * (N / (2 * Real.pi)) - K'| < 1 / 4 by rw [hft]; exact hxsmall)]
      with θ hθ
    have hr' : round (θ * (N / (2 * Real.pi))) = K' := by
      rw [round_eq, Int.floor_eq_iff]
      rw [abs_lt] at hθ
      constructor <;> linarith
    conv_lhs => rw [← polygonAngle_mul_div M θ]
    rw [hcurve, mul_div_assoc, roundedCurve, hr', hX, hA, hB]
    push_cast
    rfl
  -- the outer dart
  rcases hτd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine isOuterDart_of_mem hm (θ₀ := r * w) (mul_pos hr hw.1) (fun θ hθ => ?_) ?_
    · rw [hpar, hpass]; exact hfree θ hθ
    · rw [hpar, hpass]
      exact isOuterSide_of_forall_le hmax₀ (by simpa using hvel)
  · obtain ⟨len, hlen, hlene, harc, hlfree, -⟩ := hm.exists_arc_lengths
    set d := ((c, i + 3) : P.Dart)
    have hlt : r * w < len d := by
      by_contra! hle'
      have hend : D' (e d).1 (par + o.sgn d * len d) ∈ D'.crossings := by
        obtain ⟨hcomp, l, hl⟩ := harc d (len d)
        rw [sub_self, mul_zero, add_zero, hpar] at hl
        rw [hpass] at hcomp
        dsimp only at hcomp hl
        rw [show par + o.sgn d * len d = polygonAngle (m (dartPassage a b (P.edge d)).1.1)
            (polygonPlace (dartPassage a b (P.edge d))) + l * (2 * Real.pi) by linarith, hcomp,
          (D'.periodic _).int_mul l]
        exact hm.mem_crossings (P.edge d)
      rcases hle'.eq_or_lt with g | g
      · exact notMem_crossings_of_forall_le hmax₀ (by simp only [t]; rwa [← g])
      · exact hfree _ ⟨hlen d, g⟩ hend
    obtain ⟨hcomp, l, hl⟩ := harc d (r * w)
    rw [hpar] at hl
    rw [hpass] at hcomp
    dsimp only at hcomp hl
    have hsgne := sgn_edge o d
    refine (isOuterDart_of_mem hm (d := P.edge d) (θ₀ := len d - r * w) (sub_pos.2 hlt)
      (fun θ hθ => hlfree _ θ ⟨hθ.1, by rw [hlene]; linarith [hθ.2, mul_pos hr hw.1]⟩) ?_)
      |>.of_sameCycle hm ⟨1, ?_⟩
    · have hper : ∀ y, D' (e d).1 (y + l * (2 * Real.pi)) = D' (e d).1 y :=
        (D'.periodic _).int_mul l
      rw [← hcomp, show polygonAngle (m (dartPassage a b (P.edge d)).1.1)
          (polygonPlace (dartPassage a b (P.edge d))) + o.sgn (P.edge d) * (len d - r * w) =
            t + (-l : ℤ) * (2 * Real.pi) by push_cast; simp only [t]; linarith]
      refine isOuterSide_of_forall_le (fun j' t' => ?_) ?_
      · rw [(D'.periodic _).int_mul (-l)]; exact hmax₀ j' t'
      · rw [hsgne, show deriv (D' (e d).1) (t + ((-l : ℤ) : ℝ) * (2 * Real.pi)) =
            deriv (D' (e d).1) t by
          rw [← deriv_comp_add_const (D' (e d).1) (((-l : ℤ) : ℝ) * (2 * Real.pi)) t]
          exact congrArg (fun g => deriv g t) (funext ((D'.periodic _).int_mul (-l)))]
        linarith
    · rw [zpow_one, Equiv.Perm.mul_apply]
      show P.rot (P.edge (P.edge d)) = _
      rw [P.edge_edge]
      simp [d, PD.rot, add_assoc, show (3 : ZMod 4) + 1 = 0 from rfl]

end LowDimensionalTopology.Tower
