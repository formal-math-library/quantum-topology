/-
Diagrams read along levels in the plane of the last two coordinates.
-/
import Canon.DefectTQFT.Gray.BendPictures
import Canon.Lemmas.DefectTQFT.Gray.Engine.Pictured
import Canon.Lemmas.DefectTQFT.Gray.Frame.Orientation
import Mathlib.Topology.Separation.Connected

/-!
# Diagrams read along levels

Bent cubes show a diagram read at a level function of the middle and last coordinates in place of
its middle coordinate, upright on part of the plane and with the lines reversed elsewhere. A
homeomorphism of this plane that carries straight levels to the levels of such a picture keeps its
marks, provided along every level the last coordinate runs against itself exactly where the
picture changes between upright and reversed.

## Main definitions and results

* `DefectTQFT.levelMark`, `DefectTQFT.planePrism`.
* `DefectTQFT.keepsMarks_levels_of_det`, `DefectTQFT.keepsMarks_levels`.
-/

noncomputable section

open Set Filter Topology

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u}

/-- Reversing a line keeps the stratum. -/
theorem Mark.stratum_reverseLine (m : Mark L) : m.reverseLine.stratum = m.stratum := by
  cases m <;> rfl

open Classical in
/-- The diagram `draw` read at the level `r` of the middle and last coordinates, upright on `up`
and with the lines reversed elsewhere. -/
def levelMark (draw : ℝ → ℝ → Mark L) (r : ℝ × ℝ → ℝ) (up : Set (ℝ × ℝ)) (q : Fin 3 → ℝ) :
    Mark L :=
  if (q 1, q 2) ∈ up then draw (q 0) (r (q 1, q 2))
  else (draw (q 0) (r (q 1, q 2))).reverseLine

/-- The stratum of a level picture is that of its diagram. -/
theorem stratum_levelMark (draw : ℝ → ℝ → Mark L) (r : ℝ × ℝ → ℝ) (up : Set (ℝ × ℝ))
    (q : Fin 3 → ℝ) :
    (levelMark draw r up q).stratum = (draw (q 0) (r (q 1, q 2))).stratum := by
  rw [levelMark]
  split_ifs
  exacts [rfl, Mark.stratum_reverseLine _]

/-- The prism along the first axis over a homeomorphism of the plane of the last two
coordinates. -/
def planePrism (Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun q := ![q 0, (Q (q 1, q 2)).1, (Q (q 1, q 2)).2]
  invFun q := ![q 0, (Q.symm (q 1, q 2)).1, (Q.symm (q 1, q 2)).2]
  left_inv q := by funext i; fin_cases i <;> simp
  right_inv q := by funext i; fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  continuous_invFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

/-- A prism over a piecewise affine map is piecewise affine. -/
theorem isPiecewiseAffine_planePrism {Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hQ : IsPiecewiseAffine Q) :
    IsPiecewiseAffine (planePrism Q) := by
  have h : IsPiecewiseAffine fun q : Fin 3 → ℝ => Q (q 1, q 2) :=
    hQ.comp ((IsPiecewiseAffine.id.apply 1).prodMk (IsPiecewiseAffine.id.apply 2))
  refine IsPiecewiseAffine.pi fun i => ?_
  fin_cases i
  · exact IsPiecewiseAffine.id.apply 0
  · exact IsPiecewiseAffine.fst.comp h
  · exact IsPiecewiseAffine.snd.comp h

/-- A prism that does not move a half plane far out follows maps of positive determinant. -/
theorem det_planePrism_pos {Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hQ : IsPiecewiseAffine Q) {M : ℝ}
    (hfar : ∀ p : ℝ × ℝ, M ≤ p.1 → Q p = p) {A : (Fin 3 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (hA : EqOn (planePrism Q) A U) :
    0 < LinearMap.det A.linear := by
  have hid : EqOn (planePrism Q) (AffineMap.id ℝ (Fin 3 → ℝ)) {q | M < q 1} := fun q hq => by
    show ![q 0, _, _] = q
    rw [hfar (q 1, q 2) (le_of_lt hq)]
    funext i; fin_cases i <;> rfl
  have h := det_mul_det_pos (isPiecewiseAffine_planePrism hQ) (planePrism Q).injective hU hne hA
    (isOpen_lt continuous_const (continuous_apply 1)) ⟨fun _ => M + 1, by simp⟩ hid
  simpa using h

/-- A prism that follows maps of positive determinant keeps the orientation of a triangle in the
plane on which it is affine. -/
theorem det_planePrism_triangle {Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hQ : IsPiecewiseAffine Q)
    (hdet : ∀ (A : (Fin 3 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ) (U : Set (Fin 3 → ℝ)), IsOpen U → U.Nonempty →
      EqOn (planePrism Q) A U → 0 < LinearMap.det A.linear) (p : Fin 3 → ℝ × ℝ)
    (haff : ∀ w ∈ stdSimplex ℝ (Fin 3), Q (∑ a, w a • p a) = ∑ a, w a • Q (p a))
    (h : ((p 1).2 - (p 0).2) * ((p 2).1 - (p 0).1) -
      ((p 1).1 - (p 0).1) * ((p 2).2 - (p 0).2) ≠ 0) :
    0 < (((p 1).2 - (p 0).2) * ((p 2).1 - (p 0).1) -
        ((p 1).1 - (p 0).1) * ((p 2).2 - (p 0).2)) *
      (((Q (p 1)).2 - (Q (p 0)).2) * ((Q (p 2)).1 - (Q (p 0)).1) -
        ((Q (p 1)).1 - (Q (p 0)).1) * ((Q (p 2)).2 - (Q (p 0)).2)) := by
  set t : Fin 4 → Fin 3 → ℝ :=
    ![![0, (p 0).1, (p 0).2], ![0, (p 1).1, (p 1).2], ![0, (p 2).1, (p 2).2],
      ![1, (p 0).1, (p 0).2]] with ht
  have idx : (∀ a b c : ℝ, ![a, b, c] 0 = a ∧ ![a, b, c] 1 = b ∧ ![a, b, c] 2 = c) ∧
      (∀ a b c d : Fin 3 → ℝ, ![a, b, c, d] 0 = a ∧ ![a, b, c, d] (Fin.succ 0) = b ∧
        ![a, b, c, d] (Fin.succ 1) = c ∧ ![a, b, c, d] (Fin.succ 2) = d) ∧
      ∀ r : ℝ × ℝ, ∀ x : ℝ, planePrism Q ![x, r.1, r.2] = ![x, (Q r).1, (Q r).2] :=
    ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  have key := det_edges_pos (isPiecewiseAffine_planePrism hQ) hdet t (fun w hw => ?_) ?_
  · simp only [Matrix.det_fin_three, Matrix.of_apply, Pi.sub_apply, ht, idx] at key
    linarith [key]
  · obtain ⟨h0, h1⟩ := hw
    rw [Fin.sum_univ_four] at h1
    have e := haff ![w 0 + w 3, w 1, w 2] ⟨fun a => by
      fin_cases a <;> simp <;> linarith [h0 0, h0 1, h0 2, h0 3], by
        simp [Fin.sum_univ_three]; linarith⟩
    simp only [Fin.sum_univ_three, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at e
    have hproj : ((∑ a, w a • t a) 1, (∑ a, w a • t a) 2) =
        ![w 0 + w 3, w 1, w 2] 0 • p 0 + ![w 0 + w 3, w 1, w 2] 1 • p 1 +
          ![w 0 + w 3, w 1, w 2] 2 • p 2 := by
      refine Prod.ext ?_ ?_ <;> simp [Fin.sum_univ_four, ht] <;> ring
    funext i
    show ![_, (Q _).1, (Q _).2] i = _
    rw [hproj]
    simp at e
    fin_cases i <;> simp [Fin.sum_univ_four, ht, planePrism, e] <;> ring
  · simp only [Matrix.det_fin_three, Matrix.of_apply, Pi.sub_apply, ht, idx]
    exact fun e => h (by linarith [e])

variable {draw : ℝ → ℝ → Mark L} {δ : ℝ}

/-- A homeomorphism of the plane of positive determinant that carries straight levels to the
levels of a picture and, along a level, runs against the last coordinate exactly where upright
turns into reversed keeps the marks of level pictures. -/
theorem keepsMarks_levels_of_det (hclamp : ∀ x v, draw x (max δ (min (1 - δ) v)) = draw x v)
    (hfin : {p : ℝ × ℝ | (draw p.1 p.2).stratum.1 = 1 ∧ p.2 ∈ Icc δ (1 - δ)}.Finite)
    (hedge : ∀ x, (draw x δ).stratum.1 ≠ 1 ∧ (draw x (1 - δ)).stratum.1 ≠ 1) (hδ : δ ≤ 1 / 2)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : InjOn φ {y | φ y ∈ Ioo δ (1 - δ)})
    {r' : ℝ × ℝ → ℝ} {up up' : Set (ℝ × ℝ)} {Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hQ : IsPiecewiseAffine Q) (hQ' : IsPiecewiseAffine Q.symm) 
    (hdet : ∀ (A : (Fin 3 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ) (U : Set (Fin 3 → ℝ)), IsOpen U → U.Nonempty →
      EqOn (planePrism Q) A U → 0 < LinearMap.det A.linear) {R : Set (ℝ × ℝ)}
    (hlev : ∀ p ∈ R, max δ (min (1 - δ) (r' (Q p))) = max δ (min (1 - δ) (φ p.1)))
    (hdir : ∀ y, φ y ∈ Ioo δ (1 - δ) → ∀ z z' : ℝ, z < z' → (∀ s ∈ Icc z z', (y, s) ∈ R) →
      (∀ t ∈ Icc (0 : ℝ) 1, (Q (y, (1 - t) * z + t * z')).2 =
        (1 - t) * (Q (y, z)).2 + t * (Q (y, z')).2) →
      (Q (y, z)).2 ≠ (Q (y, z')).2 ∧
        ((Q (y, z)).2 < (Q (y, z')).2 ↔ ((y, (z + z') / 2) ∈ up ↔ Q (y, (z + z') / 2) ∈ up'))) :
    KeepsMarks (planePrism Q) {q | (q 1, q 2) ∈ R} (levelMark draw (fun p => φ p.1) up)
      (levelMark draw r' up') := by
  have hplane : ∀ q : Fin 3 → ℝ, ((planePrism Q q) 1, (planePrism Q q) 2) = Q (q 1, q 2) :=
    fun q => rfl
  have same : ∀ q : Fin 3 → ℝ, (q 1, q 2) ∈ R →
      draw (planePrism Q q 0) (r' ((planePrism Q q) 1, (planePrism Q q) 2)) =
        draw (q 0) (φ (q 1)) := fun q hq => by
    rw [hplane, show planePrism Q q 0 = q 0 from rfl, ← hclamp _ (r' _), hlev _ hq, hclamp]
  refine ⟨isPiecewiseAffine_planePrism hQ, isPiecewiseAffine_planePrism hQ', fun q hq => ?_, ?_⟩
  · rw [stratum_levelMark, stratum_levelMark, same q hq]
  intro σ k q hq h0
  rcases k with _ | k
  · simp [markVolume] at h0
  have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
    ⟨fun _ => by positivity, by simp; field_simp⟩
  simp only [markVolume, List.append_nil] at h0 ⊢
  rw [← (hq _ he).2.2]
  set b := ∑ a, ((k : ℝ) + 1)⁻¹ • q a with hb
  have hbR : (b 1, b 2) ∈ R := (hq _ he).1
  have hm : ∀ {m : Mark L}, m = draw (b 0) (φ (b 1)) → ∀ (vs : List (Fin 3 → ℝ)), vs.length ≠ 1 →
      (levelMark draw (fun p => φ p.1) up b).orientValue vs = m.orientValue vs ∧
      (levelMark draw r' up' (planePrism Q b)).orientValue vs = m.orientValue vs := by
    rintro m rfl vs hvs
    have rev : ∀ m : Mark L, m.reverseLine.orientValue vs = m.orientValue vs := fun m => by
      rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
      · cases m <;> rfl
      · exact absurd rfl hvs
      · cases m <;> rfl
    simp only [levelMark, same b hbR]
    constructor <;> split_ifs <;> simp [rev]
  set T := planePrism Q
  set d := draw (b 0) (φ (b 1)) with hd
  rcases k with _ | _ | _ | _ | k
  · obtain ⟨m, hm'⟩ : ∃ m, m = d := ⟨_, rfl⟩
    simp only [List.ofFn_zero] at h0 ⊢
    rw [(hm hm' [] (by simp)).1] at h0 ⊢
    rw [(hm hm' [] (by simp)).2]
    exact mul_self_pos.2 h0
  · -- lines
    simp only [List.ofFn_succ, List.ofFn_zero] at h0 ⊢
    obtain ⟨X, τ, hline⟩ : ∃ X τ, d = .line X τ := by
      revert h0
      simp only [levelMark, ← hd]
      cases d with
      | line X τ => exact fun _ => ⟨X, τ, rfl⟩
      | _ => simp [Mark.orientValue, Mark.reverseLine]
    have hρ : max δ (min (1 - δ) (φ (b 1))) = φ (b 1) := by
      rcases lt_or_ge δ (φ (b 1)) with h1 | h1
      · rcases lt_or_ge (φ (b 1)) (1 - δ) with h2 | h2
        · rw [min_eq_right h2.le, max_eq_right h1.le]
        · exfalso
          have := (hedge (b 0)).2
          rw [← hclamp, min_eq_left h2, max_eq_right (by linarith)] at hd
          rw [← hd, hline] at this
          exact this rfl
      · exfalso
        have := (hedge (b 0)).1
        rw [← hclamp, max_eq_left ((min_le_right _ _).trans h1)] at hd
        rw [← hd, hline] at this
        exact this rfl
    have hρI : φ (b 1) ∈ Ioo δ (1 - δ) := by
      have h1 : δ ≤ φ (b 1) := hρ ▸ le_max_left _ _
      have h2 : φ (b 1) ≤ 1 - δ := hρ ▸ max_le (by linarith) (min_le_left _ _)
      refine ⟨h1.lt_of_ne fun e => (hedge (b 0)).1 ?_, h2.lt_of_ne fun e => (hedge (b 0)).2 ?_⟩
      · rw [e, ← hd, hline]; rfl
      · rw [← e, ← hd, hline]; rfl
    -- the segment is upright
    have hseg : ∀ w ∈ stdSimplex ℝ (Fin 2), (∑ a, w a • q a) 1 = b 1 := by
      set g : stdSimplex ℝ (Fin 2) → ℝ × ℝ := fun w =>
        ((∑ a, w.1 a • q a) 0, max δ (min (1 - δ) (φ ((∑ a, w.1 a • q a) 1)))) with hg
      have hs : Continuous fun w : stdSimplex ℝ (Fin 2) => ∑ a, w.1 a • q a :=
        continuous_finsetSum _ fun a _ =>
          ((continuous_apply a).comp continuous_subtype_val).smul continuous_const
      have gc : Continuous g := ((continuous_apply 0).comp hs).prodMk (continuous_const.max
        (continuous_const.min (hφc.comp ((continuous_apply 1).comp hs))))
      have gmem : ∀ w, g w ∈ {p : ℝ × ℝ | (draw p.1 p.2).stratum.1 = 1 ∧ p.2 ∈ Icc δ (1 - δ)} := by
        intro w
        refine ⟨?_, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        simp only [hg, hclamp]
        have h := (hq w.1 w.2).2.1
        have hb' := (hq _ he).2.1
        rw [stratum_levelMark] at h hb'
        rw [h, ← hb', ← hb, ← hd, hline]
        rfl
      have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
        Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
      have hsub : (range g).Subsingleton := not_nontrivial_iff.1 fun h =>
        IsPreconnected.infinite_of_nontrivial (isPreconnected_range gc) h
          (hfin.subset (range_subset_iff.2 gmem))
      intro w hw
      have e := congrArg Prod.snd (hsub ⟨⟨w, hw⟩, rfl⟩ ⟨⟨_, he⟩, rfl⟩)
      simp only [hg, ← hb, hρ] at e
      have hI : φ ((∑ a, w a • q a) 1) = φ (b 1) := by
        rcases le_total (φ ((∑ a, w a • q a) 1)) (1 - δ) with h | h
        · rw [min_eq_right h] at e
          rcases le_total δ (φ ((∑ a, w a • q a) 1)) with h' | h'
          · rwa [max_eq_right h'] at e
          · rw [max_eq_left h'] at e; exact absurd e hρI.1.ne
        · rw [min_eq_left h, max_eq_right (by linarith)] at e; exact absurd e hρI.2.ne'
      exact hφ (by rw [mem_ofPred_eq, hI]; exact hρI) hρI hI
    have hy : ∀ a, q a 1 = b 1 := fun a => by
      have := hseg _ (single_mem_stdSimplex ℝ a)
      rwa [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
        Pi.single_eq_same, one_smul] at this
    have hb2 : b 2 = (q 0 2 + q 1 2) / 2 := by
      simp [hb, Fin.sum_univ_two]; ring
    have hT : ∀ a, T (q a) 2 = (Q (b 1, q a 2)).2 := fun a => by
      rw [← hy a]; rfl
    have on : ∀ w : Fin 2 → ℝ, w ∈ stdSimplex ℝ (Fin 2) →
        (b 1, w 0 * q 0 2 + w 1 * q 1 2) ∈ R ∧
          (Q (b 1, w 0 * q 0 2 + w 1 * q 1 2)).2 =
            w 0 * (Q (b 1, q 0 2)).2 + w 1 * (Q (b 1, q 1 2)).2 := fun w hw => by
      obtain ⟨hR, -, ha⟩ := hq w hw
      have e2 := congrFun ha 2
      have eR : ((∑ a, w a • q a) 1, (∑ a, w a • q a) 2) =
          (b 1, w 0 * q 0 2 + w 1 * q 1 2) := by
        rw [hseg w hw]
        simp [Fin.sum_univ_two]
      refine ⟨eR ▸ hR, ?_⟩
      rw [← eR]
      exact e2.trans (by simp [Fin.sum_univ_two, hT])
    have main : ∀ i j : Fin 2, i ≠ j → q i 2 < q j 2 → T (q i) 2 ≠ T (q j) 2 ∧
        (T (q i) 2 < T (q j) 2 ↔ ((b 1, b 2) ∈ up ↔ Q (b 1, b 2) ∈ up')) := fun i j hij hlt => by
      have hsum : ∀ t : ℝ, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := fun _ => by
        revert hij
        fin_cases i <;> fin_cases j <;> simp
      have pair : ∀ t ∈ Icc (0 : ℝ) 1, (b 1, (1 - t) * q i 2 + t * q j 2) ∈ R ∧
          (Q (b 1, (1 - t) * q i 2 + t * q j 2)).2 =
            (1 - t) * (Q (b 1, q i 2)).2 + t * (Q (b 1, q j 2)).2 := fun t ht => by
        rcases hsum t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using on ![1 - t, t] ⟨fun a => by fin_cases a <;> simp <;> linarith [ht.1, ht.2],
            by simp [Fin.sum_univ_two]⟩
        · have := on ![t, 1 - t] ⟨fun a => by fin_cases a <;> simp <;> linarith [ht.1, ht.2],
            by simp [Fin.sum_univ_two]⟩
          simpa [add_comm] using this
      obtain ⟨hne, hiff⟩ := hdir (b 1) hρI (q i 2) (q j 2) hlt (fun s hs => by
        have hpos : 0 < q j 2 - q i 2 := sub_pos.2 hlt
        have := (pair ((s - q i 2) / (q j 2 - q i 2))
          ⟨div_nonneg (sub_nonneg.2 hs.1) hpos.le,
            (div_le_one hpos).2 (by linarith [hs.2])⟩).1
        convert this using 3
        field_simp
        ring) (fun t ht => (pair t ht).2)
      rw [hT i, hT j]
      refine ⟨hne, hiff.trans ?_⟩
      rcases hsum 0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hb2]
      · rw [hb2, add_comm]
    have hv : ∀ c : Prop, ∀ _ : Decidable c, ∀ u : ℝ,
        (if c then d else d.reverseLine).orientValue [Pi.single 2 u] =
          (if c then 1 else -1) * (((τ : ℤ) : ℝ) * u) := fun c _ u => by
      split_ifs <;> simp [hline, Mark.orientValue]
    have hval : ∀ c : Prop, ∀ _ : Decidable c, ∀ v : Fin 3 → ℝ,
        (if c then d else d.reverseLine).orientValue [v] =
          (if c then 1 else -1) * (((τ : ℤ) : ℝ) * v 2) := fun c hc v => by
      rw [← hv c hc (v 2)]
      split_ifs <;> simp [hline, Mark.orientValue]
    classical
    rw [show levelMark draw (fun p => φ p.1) up b =
        if (b 1, b 2) ∈ up then d else d.reverseLine from rfl] at h0 ⊢
    rw [show levelMark draw r' up' (T b) =
        if Q (b 1, b 2) ∈ up' then d else d.reverseLine by
      simp only [levelMark, same b hbR]; rfl]
    rw [hval] at h0
    rw [hval, hval]
    simp only [Fin.succ_zero_eq_one, Pi.sub_apply] at h0 ⊢
    have hτ : ((τ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero _)
    have hτ2 := mul_self_pos.2 hτ
    rcases lt_or_gt_of_ne (sub_ne_zero.1 (right_ne_zero_of_mul (right_ne_zero_of_mul h0))) with
      h | h
    · obtain ⟨hne, hiff⟩ := main 1 0 (by decide) h
      rcases lt_or_gt_of_ne hne with h' | h'
      · have := hiff.1 h'
        split_ifs <;> first | tauto | nlinarith [mul_pos (mul_pos hτ2 (sub_pos.2 h)) (sub_pos.2 h')]
      · have := mt hiff.2 h'.not_gt
        split_ifs <;> first | tauto | nlinarith [mul_pos (mul_pos hτ2 (sub_pos.2 h)) (sub_pos.2 h')]
    · obtain ⟨hne, hiff⟩ := main 0 1 (by decide) h
      rcases lt_or_gt_of_ne hne with h' | h'
      · have := hiff.1 h'
        split_ifs <;> first | tauto | nlinarith [mul_pos (mul_pos hτ2 (sub_pos.2 h)) (sub_pos.2 h')]
      · have := mt hiff.2 h'.not_gt
        split_ifs <;> first | tauto | nlinarith [mul_pos (mul_pos hτ2 (sub_pos.2 h)) (sub_pos.2 h')]
  · -- surfaces
    have hl : (List.ofFn fun i : Fin 2 => q i.succ - q 0).length ≠ 1 := by simp
    have hl' : (List.ofFn fun i : Fin 2 => T (q i.succ) - T (q 0)).length ≠ 1 := by simp
    obtain ⟨m, hm'⟩ : ∃ m, m = d := ⟨_, rfl⟩
    rw [(hm hm' _ hl).1] at h0 ⊢
    rw [(hm hm' _ hl').2]
    cases m with
    | surface x =>
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Mark.orientValue,
        Pi.sub_apply] at h0 ⊢
      have key := det_planePrism_triangle hQ hdet (fun a => (q a 1, q a 2)) (fun w hw => by
        have ha := (hq w hw).2.2
        have e1 := congrFun ha 1
        have e2 := congrFun ha 2
        refine Prod.ext ?_ ?_
        · simpa [Fin.sum_univ_three, T, planePrism] using e1
        · simpa [Fin.sum_univ_three, T, planePrism] using e2) (right_ne_zero_of_mul h0)
      rw [mul_mul_mul_comm]
      exact mul_pos (mul_self_pos.2 (left_ne_zero_of_mul h0)) key
    | _ => simp [Mark.orientValue, List.ofFn_succ] at h0
  · -- bulks
    have hl : (List.ofFn fun i : Fin 3 => q i.succ - q 0).length ≠ 1 := by simp
    have hl' : (List.ofFn fun i : Fin 3 => T (q i.succ) - T (q 0)).length ≠ 1 := by simp
    obtain ⟨m, hm'⟩ : ∃ m, m = d := ⟨_, rfl⟩
    rw [(hm hm' _ hl).1] at h0 ⊢
    rw [(hm hm' _ hl').2]
    cases m with
    | bulk u =>
      have hv : ∀ p : Fin 4 → Fin 3 → ℝ,
          (Mark.bulk (L := L) u).orientValue (List.ofFn fun i : Fin 3 => p i.succ - p 0) =
            (Matrix.of fun i : Fin 3 => p i.succ - p 0).det := fun p => by
        simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue]
        congr 1
        ext i j
        fin_cases i <;> rfl
      rw [hv q] at h0 ⊢
      rw [hv fun a => T (q a)]
      exact det_edges_pos (isPiecewiseAffine_planePrism hQ) hdet q (fun w hw => (hq w hw).2.2) h0
    | _ => simp [Mark.orientValue, List.ofFn_succ] at h0
  · obtain ⟨m, hm'⟩ : ∃ m, m = d := ⟨_, rfl⟩
    rw [(hm hm' _ (by simp)).1] at h0
    cases m <;> simp [Mark.orientValue, List.ofFn_succ] at h0

/-- A homeomorphism of the plane fixed far out that carries straight levels to the levels of a
picture and, along a level, runs against the last coordinate exactly where upright turns into
reversed keeps the marks of level pictures. -/
theorem keepsMarks_levels (hclamp : ∀ x v, draw x (max δ (min (1 - δ) v)) = draw x v)
    (hfin : {p : ℝ × ℝ | (draw p.1 p.2).stratum.1 = 1 ∧ p.2 ∈ Icc δ (1 - δ)}.Finite)
    (hedge : ∀ x, (draw x δ).stratum.1 ≠ 1 ∧ (draw x (1 - δ)).stratum.1 ≠ 1) (hδ : δ ≤ 1 / 2)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : InjOn φ {y | φ y ∈ Ioo δ (1 - δ)})
    {r' : ℝ × ℝ → ℝ} {up up' : Set (ℝ × ℝ)} {Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hQ : IsPiecewiseAffine Q) (hQ' : IsPiecewiseAffine Q.symm) {M : ℝ}
    (hfar : ∀ p : ℝ × ℝ, M ≤ p.1 → Q p = p) {R : Set (ℝ × ℝ)}
    (hlev : ∀ p ∈ R, max δ (min (1 - δ) (r' (Q p))) = max δ (min (1 - δ) (φ p.1)))
    (hdir : ∀ y, φ y ∈ Ioo δ (1 - δ) → ∀ z z' : ℝ, z < z' → (∀ s ∈ Icc z z', (y, s) ∈ R) →
      (∀ t ∈ Icc (0 : ℝ) 1, (Q (y, (1 - t) * z + t * z')).2 =
        (1 - t) * (Q (y, z)).2 + t * (Q (y, z')).2) →
      (Q (y, z)).2 ≠ (Q (y, z')).2 ∧
        ((Q (y, z)).2 < (Q (y, z')).2 ↔ ((y, (z + z') / 2) ∈ up ↔ Q (y, (z + z') / 2) ∈ up'))) :
    KeepsMarks (planePrism Q) {q | (q 1, q 2) ∈ R} (levelMark draw (fun p => φ p.1) up)
      (levelMark draw r' up') :=
  keepsMarks_levels_of_det hclamp hfin hedge hδ hφc hφ hQ hQ'
    (fun _ _ hU hne hA => det_planePrism_pos hQ hfar hU hne hA) hlev hdir

end DefectTQFT

end
