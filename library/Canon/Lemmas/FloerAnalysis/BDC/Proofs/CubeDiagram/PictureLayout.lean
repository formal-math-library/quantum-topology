/-
Bridge data in strips from a picture of a code.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CutSystem
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.PictureStrip

/-!
# A layout from a picture

A picture of a code with a crossing gives bridge data laid out in strips: the arcs together are
what the picture draws with no crossing smoothed, an upper and a lower arc meet only in ends and
middles of crossings, and near the crossing the coordinates of a strip are those of the frame
with the two axes scaled.

## Main results

* `FloerAnalysis.BDC.exists_picture_layout`.
-/

open Set Filter Topology Diagram Diagram.PD

noncomputable section

namespace FloerAnalysis.BDC

open StripModel

variable {D : PD} {path : D.Dart → List (ℝ × ℝ)}

/-- All but finitely many slopes are generic. -/
theorem exists_genericSlope : ∃ slope, IsGenericSlope D path slope := by
  let v : (Σ d : D.Dart, Fin (routeLen D path d + 1)) × D.Crossing → ℝ × ℝ := fun p =>
    routePoint D path p.1.1 (p.1.2 : ℕ) - D.centre path p.2
  obtain ⟨slope, hslope⟩ :=
    (Set.finite_range fun p => -(v p).1 / (v p).2).exists_notMem
  refine ⟨slope, fun c d k hk he => ?_⟩
  set w := v (⟨d, ⟨k, by omega⟩⟩, c) with hw
  have hsum : w.1 + slope * w.2 = 0 := by
    simp only [hw, v, shearCoord, Prod.fst_sub, Prod.snd_sub] at he ⊢
    linarith
  by_cases h2 : w.2 = 0
  · rw [h2, mul_zero, add_zero] at hsum
    exact sub_eq_zero.1 (show w = 0 from Prod.ext hsum h2)
  · refine absurd ⟨(⟨d, ⟨k, by omega⟩⟩, c), ?_⟩ hslope
    change -w.1 / w.2 = slope
    rw [div_eq_iff h2]
    linarith

/-- The dart on a leg of a crossing. -/
def legDart (D : PD) : D.Crossing × Fin 4 ≃ D.Dart where
  toFun p := (p.1, D.overIndex p.1 + (ZMod.finEquiv 4 p.2 + 2))
  invFun d := (d.1, (ZMod.finEquiv 4).symm (d.2 - D.overIndex d.1 - 2))
  left_inv p := by simp
  right_inv d := by simp

/-- The scale of the axis of a leg. -/
def legScale (q : ℝ × ℝ) (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 2 then q.1 else q.2

theorem legScale_cornerCoord (q : ℝ × ℝ) (i : Fin 4) (s : ℝ) :
    (legScale q i * s) • PD.cornerCoord (ZMod.finEquiv 4 i + 2) =
      (q.1 * ((s : ℂ) * Complex.I ^ (i : ℕ)).re, q.2 * ((s : ℂ) * Complex.I ^ (i : ℕ)).im) := by
  have key : PD.cornerCoord (ZMod.finEquiv 4 i + 2) =
      (![((1, 0) : ℝ × ℝ), (0, 1), (-1, 0), (0, -1)] : Fin 4 → ℝ × ℝ) i := by
    fin_cases i <;> rfl
  rw [key]
  fin_cases i <;> simp [legScale, pow_succ]

/-- A picture gives bridge data laid out in strips. -/
theorem exists_picture_layout (h : D.IsPicture path []) [Nonempty D.Crossing] :
    ∃ (g : ℕ) (L : StripLayout g D.Crossing),
      (⋃ i, L.data.upper i) ∪ (⋃ i, L.data.lower i) =
        toPlane '' D.stateShadow path [] (fun _ => none) ∧
      (⋃ i, L.data.upper i) ∩ (⋃ i, L.data.lower i) =
        (range fun p : Fin (g + 1) × Bool => L.data.upperEnd p.1 p.2) ∪
          range (fun c => toPlane (D.centre path c)) ∧
      ∀ c, ∃ q : ℝ × ℝ, (0 < q.1 ∧ 0 < q.2 ∧ 10 * q.1 < 1 ∧ 10 * q.2 < 1) ∧
        ∀ z, along (L.turn c) z ≤ 20 →
        L.place c z = toPlane (D.frame path c (q.1 * z.re, q.2 * z.im)) := by
  obtain ⟨slope, hgen⟩ := exists_genericSlope (D := D) (path := path)
  set x : D.Crossing → ℝ := fun c => shearCoord slope (D.centre path c)
  have hx : ∀ c c', c ≠ c' → x c' ≠ x c := fun c c' hne e => by
    rcases routePoint_eq_centre h (Nat.zero_le _) (hgen c (c', 0) 0 (Nat.zero_le _) e) with
      ⟨-, e'⟩ | ⟨e', -⟩
    · exact hne e'.symm
    · simp [routeLen] at e'
  have hsep : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p : D.Crossing × D.Crossing,
      p.1 ≠ p.2 → ρ * 20 < |x p.2 - x p.1| := eventually_all.2 fun p => by
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun _ h' => absurd hp h'
    · exact (eventually_mul_lt 20 (abs_pos.2 (sub_ne_zero.2 (hx _ _ hp)))).mono fun _ h' _ => h'
  obtain ⟨ρ, hρ, hchart, hsep⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((eventually_all.2 fun c => eventually_exists_chart h hgen c).and hsep)).exists
  choose turn num place q hq hplace hacross hlevel hdrawn using hchart
  have hq' : ∀ c i, 0 < legScale (q c) i ∧ 10 * legScale (q c) i < 1 := fun c i => by
    unfold legScale
    split_ifs
    exacts [⟨(hq c).1, (hq c).2.2.1⟩, ⟨(hq c).2.1, (hq c).2.2.2⟩]
  let S : CutSystem D.Crossing D.Dart :=
    { flip := D.edge
      flip_flip := D.edge_edge
      flip_ne := D.edge_ne
      dart := legDart D
      turn := turn
      num := num
      place := place
      disjoint_strip := fun c c' hne => by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
        have h1 := hacross c z
        have h2 := hacross c' z'
        rw [he] at h2
        have h3 : |x c' - x c| ≤ ρ * 20 := by
          calc |x c' - x c| = |(shearCoord slope (toPlane.symm (place c z)) - x c) -
                (shearCoord slope (toPlane.symm (place c z)) - x c')| := by ring_nf
            _ ≤ ρ * |across (turn c) z| + ρ * |across (turn c') z'| :=
                (abs_sub _ _).trans (add_le_add h1.le h2.le)
            _ ≤ ρ * 10 + ρ * 10 := add_le_add (mul_le_mul_of_nonneg_left hz.1 (le_of_lt hρ))
                (mul_le_mul_of_nonneg_left hz'.1 (le_of_lt hρ))
            _ = ρ * 20 := by ring
        exact absurd h3 (not_le.2 (hsep (c, c') hne))
      len := fun d => routeLen D path d
      len_flip := fun d => by simp [routeLen_edge h]
      path := fun d τ => toPlane (routePath D path d τ)
      continuous_path := fun d => toPlane.continuous.comp (continuous_routePath d)
      path_flip := fun d τ hτ => congrArg toPlane (routePath_edge h d hτ)
      path_eq := fun d d' τ hτ τ' hτ' he => routePath_eq h d d' hτ hτ' (toPlane.injective he)
      rate := fun d => legScale (q d.1) ((legDart D).symm d).2
      rate_pos := fun d => (hq' _ _).1
      rate_le := fun d => by
        have h3 := h.three_le d
        have h4 : (3 : ℝ) ≤ (path d).length := by exact_mod_cast h3
        simp only [routeLen]
        push_cast
        linarith [(hq' d.1 ((legDart D).symm d).2).2]
      place_leg := fun c i s hs => by
        have hl : ∀ e : ℤˣ, along e ((s : ℂ) * Complex.I ^ (i : ℕ)) ≤ 20 := fun e => by
          fin_cases i <;> rcases Int.units_eq_one_or e with rfl | rfl <;>
            simp [along, pow_succ] <;> linarith [hs.1, hs.2]
        have hr : legScale (q c) i * s ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg (hq' c i).1.le hs.1,
            le_trans (mul_le_mul_of_nonneg_left hs.2 (hq' c i).1.le) (by linarith [(hq' c i).2])⟩
        rw [hplace c _ (hl _), Equiv.symm_apply_apply]
        refine congrArg toPlane ?_
        change _ = routePath D path (c, D.overIndex c + (ZMod.finEquiv 4 i + 2))
          (legScale (q c) i * s)
        rw [routePath_first h c _ hr, add_sub_cancel_left, legScale_cornerCoord]
      exists_level := fun c j => hlevel c j
      strip_drawn := fun c => hdrawn c }
  obtain ⟨g, L, hturn, -, hLplace, hunion, hinter⟩ := S.exists_stripLayout
  refine ⟨g, L, ?_, ?_, fun c => ⟨q c, hq c, fun z hz => ?_⟩⟩
  · rw [hunion, ← iUnion_routePath h, image_iUnion]
    simp only [image_image]
    rfl
  · rw [hinter]
    congr 1
    refine congrArg range (funext fun c => ?_)
    change place c 0 = _
    rw [hplace c 0 (by simp [along]), Complex.zero_re, Complex.zero_im, mul_zero, mul_zero,
      PD.frame_zero]
  · rw [hturn] at hz
    rw [hLplace]
    exact hplace c z hz

end FloerAnalysis.BDC
