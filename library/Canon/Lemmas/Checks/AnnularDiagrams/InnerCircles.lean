/-
The sign of an essential circle counts the essential circles on the side of the puncture.
-/
import Canon.Lemmas.Checks.AnnularDiagrams.EssentialCircles
import Canon.Lemmas.Diagram.PlaneArcCrossings

/-!
# The essential circles on the side of the puncture

The sign of an essential circle of a state is `(-1) ^ X`, where `X` is the number of the essential
circles on its side of the puncture.  The code reads this number along a ray from the puncture.
Here the circles are drawn as disjoint closed curves in the plane, and the number is that of the
essential ones in the component of the puncture in the complement of the given one.

## Main definitions and results

* `Checks.AnnularDiagrams.IsCircleCurve`: the closed curves along the circles of a state.
* `Checks.AnnularDiagrams.exists_circleSign_eq`: the sign counts the essential circles on the side
  of the puncture.
-/

open Set Diagram ComplexCurve Metric Topology

noncomputable section

namespace Checks.AnnularDiagrams

/-- A closed curve bounds a disc if a point at least as far from the origin as the curve lies in the
component of the origin in its complement. -/
theorem boundsDisc_of_mem_connectedComponentIn {δ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hT : 0 < T) (hδ : Continuous δ) (hper : Function.Periodic δ T) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ connectedComponentIn (range δ)ᶜ 0) (hle : ∀ t, ‖δ t‖ ≤ ‖x‖) : BoundsDisc δ T := by
  have hopen : IsOpen (range δ)ᶜ := (hper.compact_of_continuous hT.ne' hδ).isClosed.isOpen_compl
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (range δ)ᶜ :=
    connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩
  have hxδ : x ∈ (range δ)ᶜ := connectedComponentIn_subset _ _ hx
  obtain ⟨p, hp⟩ := ((hopen.connectedComponentIn.isConnected_iff_isPathConnected).1
    (isConnected_connectedComponentIn_iff.2 h0)).joinedIn _ (mem_connectedComponentIn h0) _ hx
  have hpδ : ∀ a, p.extend a ∈ (range δ)ᶜ := fun a => connectedComponentIn_subset _ _ (hp _)
  obtain ⟨L, hL, hexp⟩ := exists_log (f := fun a : ℝ × ℝ => planeToComplex (δ a.1 - p.extend a.2))
    (by fun_prop) fun a h => hpδ a.2 ⟨a.1, sub_eq_zero.1 (planeToComplex_injective
      (h.trans (map_zero _).symm))⟩
  have hiff (a : ℝ) : BoundsDisc (fun t => δ t - p.extend a) T ↔ L (T, a) - L (0, a) = 0 := by
    rw [← boundsDisc_planeToComplex_iff, boundsDisc_iff hT (fun t => by simp only [hper t])
      (L := fun t => L (t, a)) (by fun_prop) fun t => hexp (t, a), sub_eq_zero]
  have hconst : L (T, 0) - L (0, 0) = L (T, 1) - L (0, 1) :=
    sub_eq_sub_of_exp_eq (L := fun a => L (T, a)) (M := fun a => L (0, a)) (by fun_prop)
      (by fun_prop) (fun a => by
        have h := hper 0
        rw [zero_add] at h
        simp only [hexp, h]) 0 1
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h0 ⟨0, norm_le_zero_iff.1 ((hle 0).trans_eq norm_zero)⟩
  have h1 : BoundsDisc (fun t => δ t - x) T := by
    rw [← boundsDisc_planeToComplex_iff]
    refine (boundsDisc_iff_of_segment hT (γ := fun _ => planeToComplex (-x)) continuous_const
      (by fun_prop) (fun _ => rfl) (fun t => by simp only [hper t]) fun t => ?_).1
        ⟨fun _ => planeToComplex (-x), continuousOn_const, fun _ _ h => ?_, fun _ => rfl⟩
    · rintro ⟨a, b, ha, hb, hab, hz⟩
      have hbx : b • δ t = x := by
        rw [← map_smul, ← map_smul, ← map_add] at hz
        have h := planeToComplex_injective (hz.trans (map_zero _).symm)
        rw [smul_neg, smul_sub, neg_add_eq_sub, sub_sub, ← add_smul, add_comm, hab, one_smul] at h
        exact sub_eq_zero.1 h
      have h := congrArg norm hbx
      rw [norm_smul, Real.norm_of_nonneg hb] at h
      have hb1 : b = 1 := by
        refine le_antisymm (by linarith) (le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hx0))
        rw [one_mul]
        exact h.symm.le.trans (mul_le_mul_of_nonneg_left (hle t) hb)
      exact hxδ ⟨t, by rwa [hb1, one_smul] at hbx⟩
    · exact hx0 (neg_eq_zero.1 (planeToComplex_injective (h.trans (map_zero _).symm)))
  have h2 := hiff 0
  have h3 := hiff 1
  rw [p.extend_zero] at h2
  rw [p.extend_one] at h3
  simpa using h2.2 (hconst.trans (h3.1 h1))

variable {k : ℕ} {A : AnnularPD} {o : A.toPD.Orientation} {P : PlaneDiagram k}

/-- The closed curve `γ` of period `T` runs along the circle `C` of the state `s`: along its arcs,
as `Checks.AnnularDiagrams.circleCurve` does, or along a curve without crossings. -/
def IsCircleCurve (o : A.toPD.Orientation) (P : PlaneDiagram k) (comp : A.toPD.Dart → Fin k)
    (par : A.toPD.Dart → ℝ) (loop : Fin A.toPD.loops → Fin k) {s : A.toPD.State}
    (C : A.toPD.Circle s) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : Prop :=
  (∃ d, A.toPD.dartCircle s d = C ∧ γ = circleCurve o P comp par s d ∧
    T = Function.minimalPeriod (A.toPD.smoothPerm s * A.toPD.edgePerm) d) ∨
  ∃ l, A.toPD.loopCircle s l = C ∧ γ = P (loop l) ∧ T = 2 * Real.pi

section Meetings

variable {W : A.toPD.toRaw.ComplexDrawing o.toRaw k} {u : ℂ} {r : Fin A.gamma.length → ℝ}
  {loop : Fin A.toPD.loops → Fin k} {s : A.toPD.State} {C : A.toPD.Circle s}
  {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}

/-- The closed curve along a circle passes through the meetings with the circle. -/
theorem IsCircleCurve.exists_eq (hm : A.toPD.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) (hray : IsRay W u r A.gamma.get)
    (hfree : ∀ m l b, A.gamma.get m = .inr (l, b) → ∃ t, W.curve (loop l) t = r m * u ∧
      (if b = true then 1 else -1) * cross (W.velocity (loop l) t) u < 0)
    (h : IsCircleCurve o P W.comp W.par loop C γ T) {m : Fin A.gamma.length}
    (hmC : A.meetingCircle s m = C) : ∃ t, planeToComplex (γ t) = r m * u := by
  have hcirc : A.toPD.circleOf s (A.toPD.sideEdge (A.gamma.get m)) = C := hmC
  rcases h with ⟨d, rfl, rfl, -⟩ | ⟨l, rfl, rfl, -⟩
  · have key (e : A.toPD.Dart) (hd : (A.toPD.smoothPerm s * A.toPD.edgePerm).SameCycle d e)
        (he : A.gamma.get m = .inl e ∨ A.gamma.get m = .inl (A.toPD.edge e)) :
        ∃ t, planeToComplex (circleCurve o P W.comp W.par s d t) = r m * u := by
      obtain ⟨i, rfl⟩ := hd
      obtain ⟨θ, hθ, hp, -⟩ := hray.exists_time _ he
      set e := ((A.toPD.smoothPerm s * A.toPD.edgePerm) ^ i) d
      have hlen := W.len_pos e
      have hq : θ / W.len e ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg hθ.1.le hlen.le, (div_lt_one hlen).2 hθ.2⟩
      refine ⟨i + θ / W.len e, ?_⟩
      refine (congrFun (planeToComplex_circleCurve hm hW s d) _).trans ?_
      unfold chainCurve
      rw [Int.floor_intCast_add, Int.fract_intCast_add, Int.floor_eq_zero_iff.2 hq, add_zero,
        Int.fract_eq_self.2 hq]
      exact (congrArg (W.arcPoint e) (div_mul_cancel₀ _ hlen.ne')).trans hp
    rcases hg : A.gamma.get m with e | ⟨l', b⟩
    · rw [hg] at hcirc
      rcases (A.toPD.dartCircle_eq_iff s d e).1 hcirc.symm with h | h
      · exact key e h (.inl hg)
      · exact key _ h (.inr (hg.trans (congrArg Sum.inl (A.toPD.edge_edge e).symm)))
    · rw [hg] at hcirc
      exact absurd hcirc.symm (A.toPD.dartCircle_ne_loopCircle s d l')
  · rcases hg : A.gamma.get m with e | ⟨l', b⟩
    · rw [hg] at hcirc
      exact absurd hcirc (A.toPD.dartCircle_ne_loopCircle s e l)
    · rw [hg] at hcirc
      obtain rfl : l' = l := A.toPD.loopCircle_injective s hcirc
      obtain ⟨t, ht, -⟩ := hfree m l' b hg
      exact ⟨t, (hW _ _).symm.trans ht⟩

/-- Where the closed curve along a circle is on the half-line there is a meeting with the circle. -/
theorem IsCircleCurve.exists_meeting (hm : A.toPD.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) (hray : IsRay W u r A.gamma.get)
    (hexh : ∀ l t, ∀ ρ : ℝ, 0 < ρ → W.curve (loop l) t = ρ * u →
      ∃ m b, r m = ρ ∧ A.gamma.get m = .inr (l, b))
    (h : IsCircleCurve o P W.comp W.par loop C γ T) {t ρ : ℝ} (hρ : 0 < ρ)
    (ht : planeToComplex (γ t) = ρ * u) : ∃ m, r m = ρ ∧ A.meetingCircle s m = C := by
  rcases h with ⟨d, rfl, rfl, -⟩ | ⟨l, rfl, rfl, -⟩
  · replace ht := (congrFun (planeToComplex_circleCurve hm hW s d) t).symm.trans ht
    unfold chainCurve at ht
    set e := ((A.toPD.smoothPerm s * A.toPD.edgePerm) ^ ⌊t⌋) d with he
    have hd : (A.toPD.smoothPerm s * A.toPD.edgePerm).SameCycle d e := ⟨⌊t⌋, rfl⟩
    have hlen := W.len_pos e
    obtain ⟨-, m, hm', hg⟩ := hray.exhaust e (Int.fract t * W.len e)
      ⟨mul_nonneg (Int.fract_nonneg t) hlen.le,
        (mul_le_iff_le_one_left hlen).2 (Int.fract_lt_one t).le⟩ ρ hρ ht
    refine ⟨m, hm', ?_⟩
    change A.toPD.circleOf s (A.toPD.sideEdge (A.gamma.get m)) = _
    rcases hg with hg | hg <;> rw [hg]
    · exact ((A.toPD.dartCircle_eq_iff s d e).2 (.inl hd)).symm
    · exact (A.toPD.dartCircle_edge s e).trans ((A.toPD.dartCircle_eq_iff s d e).2 (.inl hd)).symm
  · obtain ⟨m, b, hm', hg⟩ := hexh l t ρ hρ ((hW _ _).trans ht)
    refine ⟨m, hm', ?_⟩
    change A.toPD.circleOf s (A.toPD.sideEdge (A.gamma.get m)) = _
    rw [hg]
    rfl

/-- The closed curve along a circle is continuous. -/
theorem IsCircleCurve.continuous (hm : A.toPD.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t))
    (h : IsCircleCurve o P W.comp W.par loop C γ T) : Continuous γ := by
  rcases h with ⟨d, -, rfl, -⟩ | ⟨l, -, rfl, -⟩
  · exact (AddMonoidHomClass.isometry_of_norm planeToComplex norm_planeToComplex).isEmbedding
      |>.continuous_iff.2 (continuous_circleCurve hm hW s d)
  · exact (P.contDiff (loop l)).continuous

/-- The closed curve along a circle is closed. -/
theorem IsCircleCurve.periodic (hm : A.toPD.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t))
    (h : IsCircleCurve o P W.comp W.par loop C γ T) : 0 < T ∧ Function.Periodic γ T := by
  rcases h with ⟨d, -, rfl, rfl⟩ | ⟨l, -, rfl, rfl⟩
  · refine ⟨?_, fun t => planeToComplex_injective (periodic_circleCurve hm hW s d t)⟩
    exact_mod_cast Function.minimalPeriod_pos_of_mem_periodicPts
      ((A.toPD.smoothPerm s * A.toPD.edgePerm).injective.mem_periodicPts d)
  · exact ⟨Real.two_pi_pos, P.periodic (loop l)⟩

omit W in
/-- The closed curve along a circle avoids the origin if the diagram does. -/
theorem IsCircleCurve.ne_zero {comp : A.toPD.Dart → Fin k} {par : A.toPD.Dart → ℝ}
    (hP : ∀ i t, P i t ≠ 0) (h : IsCircleCurve o P comp par loop C γ T) (t : ℝ) : γ t ≠ 0 := by
  rcases h with ⟨d, -, rfl, -⟩ | ⟨l, -, rfl, -⟩
  exacts [hP _ _, hP _ _]

/-- A state has finitely many closed curves along its circles. -/
theorem finite_isCircleCurve (comp : A.toPD.Dart → Fin k) (par : A.toPD.Dart → ℝ)
    (s : A.toPD.State) : {γ | ∃ (C : A.toPD.Circle s) (T : ℝ),
      IsCircleCurve o P comp par loop C γ T}.Finite := by
  refine ((finite_range (circleCurve o P comp par s)).union
    (finite_range fun l t => P (loop l) t)).subset ?_
  rintro γ ⟨C, T, ⟨d, -, rfl, -⟩ | ⟨l, -, rfl, -⟩⟩
  exacts [.inl ⟨d, rfl⟩, .inr ⟨l, rfl⟩]

/-- A circle is essential exactly if the closed curve along it bounds no disc. -/
theorem IsCircleCurve.isEssential_iff (hP : ∀ i t, P i t ≠ 0)
    (hm : A.toPD.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) (hray : IsRay W u r A.gamma.get)
    (hloop : ∀ l t, P (loop l) t ∉ P.crossings)
    (hfree : ∀ m l b, A.gamma.get m = .inr (l, b) → ∃ t, W.curve (loop l) t = r m * u ∧
      (if b = true then 1 else -1) * cross (W.velocity (loop l) t) u < 0)
    (hexh : ∀ l t, ∀ ρ : ℝ, 0 < ρ → W.curve (loop l) t = ρ * u →
      ∃ m b, r m = ρ ∧ A.gamma.get m = .inr (l, b))
    (h : IsCircleCurve o P W.comp W.par loop C γ T) : A.IsEssential s C ↔ ¬ BoundsDisc γ T := by
  rcases h with ⟨d, rfl, rfl, rfl⟩ | ⟨l, rfl, rfl, rfl⟩
  · rw [isEssential_dartCircle_iff hP hm hW hray, boundsDisc_planeToComplex_iff]
  · exact isEssential_loopCircle_iff hP hW hloop hray hfree hexh s l

end Meetings

/-- **The sign of an essential circle counts the essential circles on the side of the puncture.**
The circles of a state are drawn as disjoint closed curves `δ C` near to the arcs through which they
run.  The exponent of the sign of `C` is the number of the other essential circles in the component
of the puncture in the complement of `C`. -/
theorem exists_circleSign_eq (h : A.Presents o P) :
    ∃ (comp : A.toPD.Dart → Fin k) (par : A.toPD.Dart → ℝ) (loop : Fin A.toPD.loops → Fin k),
      A.toPD.IsMarking o P comp par ∧
      (Function.Injective loop ∧ ∀ l t, P (loop l) t ∉ P.crossings) ∧
      ∀ s : A.toPD.State, ∃ ε > 0, ∀ (γ δ : A.toPD.Circle s → ℝ → EuclideanSpace ℝ (Fin 2))
        (T : A.toPD.Circle s → ℝ), (∀ C, IsCircleCurve o P comp par loop C (γ C) (T C)) →
        (∀ C, Continuous (δ C) ∧ Function.Periodic (δ C) (T C) ∧ ∀ t, dist (γ C t) (δ C t) < ε) →
        (Pairwise fun C C' => Disjoint (range (δ C)) (range (δ C'))) →
        ∀ C, A.IsEssential s C → A.circleSign s C =
          (-1) ^ {C' | A.IsEssential s C' ∧ C' ≠ C ∧
            range (δ C') ⊆ connectedComponentIn (range (δ C))ᶜ 0}.ncard := by
  obtain ⟨W, loop, u, r, hW, hm, hr, hloop, hray, hfree, hexh⟩ := exists_isRay h
  refine ⟨W.comp, W.par, loop, hm, hloop, fun s => ?_⟩
  set q : Fin A.gamma.length → EuclideanSpace ℝ (Fin 2) :=
    fun m => !₂[(r m * u : ℂ).re, (r m * u : ℂ).im] with hq
  have hqu (m) : planeToComplex (q m) = r m * u :=
    Complex.ext (by simp [hq, planeToComplex_re]) (by simp [hq, planeToComplex_im])
  set K : Option (Fin A.gamma.length) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i => i.elim {0} fun m => segment ℝ 0 (q m) with hK
  obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, (∀ γ ∈ {γ | ∃ (C : A.toPD.Circle s) (T : ℝ),
      IsCircleCurve o P W.comp W.par loop C γ T}, ∀ i, Disjoint (K i) (range γ) →
        Disjoint (thickening ε (K i)) (thickening ε (range γ))) ∧ 0 < ε := by
    refine (((Filter.eventually_all_finite (finite_isCircleCurve W.comp W.par s)).2 fun γ hγ =>
      Filter.eventually_all.2 fun i => ?_).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    obtain ⟨C, T, hγ⟩ := hγ
    by_cases hd : Disjoint (K i) (range γ)
    · have hcpt : IsCompact (K i) := by
        rcases i with _ | m
        · exact isCompact_singleton
        · change IsCompact (segment ℝ 0 (q m))
          rw [segment_eq_image_lineMap]
          exact isCompact_Icc.image AffineMap.lineMap_continuous
      obtain ⟨δ, hδ, hd'⟩ := hd.exists_thickenings hcpt
        ((hγ.periodic hm hW).2.compact_of_continuous (hγ.periodic hm hW).1.ne'
          (hγ.continuous hm hW)).isClosed
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε _
      exact hd'.mono (thickening_mono hε.2.le _) (thickening_mono hε.2.le _)
    · exact .of_forall fun _ h => absurd h hd
  refine ⟨ε, hpos, fun γ δ T hγ hδ hdisj => ?_⟩
  have hsub (C : A.toPD.Circle s) : range (δ C) ⊆ thickening ε (range (γ C)) := by
    rintro _ ⟨t, rfl⟩
    exact mem_thickening_iff.2 ⟨_, mem_range_self t, (dist_comm _ _).trans_lt ((hδ C).2.2 t)⟩
  -- an essential circle bounds no disc
  have hess (C : A.toPD.Circle s) (hC : A.IsEssential s C) : ¬ BoundsDisc (δ C) (T C) := by
    rw [(hγ C).isEssential_iff h.1 hm hW hray hloop.2 hfree hexh,
      ← boundsDisc_planeToComplex_iff] at hC
    rw [← boundsDisc_planeToComplex_iff]
    refine (boundsDisc_iff_of_segment ((hγ C).periodic hm hW).1
      (planeToComplex.continuous.comp ((hγ C).continuous hm hW))
      (planeToComplex.continuous.comp (hδ C).1)
      (fun t => congrArg planeToComplex (((hγ C).periodic hm hW).2 t))
      (fun t => congrArg planeToComplex ((hδ C).2.1 t)) fun t => ?_).not.1 hC
    rintro ⟨a, b, ha, hb, hab, hz⟩
    have hz' : a • γ C t + b • δ C t = 0 := planeToComplex_injective (by
      rw [map_add, map_smul, map_smul, map_zero]
      exact hz)
    refine (hε (γ C) ⟨C, T C, hγ C⟩ none (by simpa [hK] using (hγ C).ne_zero h.1)).le_bot
      ⟨self_subset_thickening hpos _ rfl, mem_thickening_iff.2 ⟨_, mem_range_self t, ?_⟩⟩
    rw [← hz']
    exact (convex_ball (γ C t) ε) (mem_ball_self hpos)
      ((dist_comm _ _).trans_lt ((hδ C).2.2 t)) ha hb hab
  -- a circle that is met first lies on the side of the puncture
  have hin {C C' : A.toPD.Circle s} (hne : C ≠ C') {m : Fin A.gamma.length}
      (hm' : A.meetingCircle s m = C') (hlt : ∀ i, A.meetingCircle s i = C → m < i) :
      range (δ C') ⊆ connectedComponentIn (range (δ C))ᶜ 0 := by
    have hd : Disjoint (K (some m)) (range (γ C)) := by
      rw [disjoint_left]
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩ ⟨t, ht⟩
      rw [smul_zero, zero_add] at ht
      have hb0 : 0 < b := hb.lt_of_ne' fun h0 => (hγ C).ne_zero h.1 t (by rw [ht, h0, zero_smul])
      obtain ⟨i, hi, hiC⟩ := (hγ C).exists_meeting hm hW hray hexh
        (mul_pos hb0 (hray.pos m)) (t := t) (by
          rw [ht, map_smul, hqu, Complex.real_smul]
          push_cast
          ring)
      have h1 := hr (hlt i hiC)
      rw [hi] at h1
      nlinarith [hray.pos m]
    have hd' := hε (γ C) ⟨C, T C, hγ C⟩ (some m) hd
    obtain ⟨t, ht⟩ := (hγ C').exists_eq hm hW hray hfree hm'
    have htq : γ C' t = q m := planeToComplex_injective (ht.trans (hqu m).symm)
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ thickening ε (segment ℝ 0 (q m)) :=
      self_subset_thickening hpos _ (left_mem_segment ℝ _ _)
    refine subset_union_right.trans (IsPreconnected.subset_connectedComponentIn
      (IsPreconnected.union (δ C' t) (mem_thickening_iff.2 ⟨q m, right_mem_segment ℝ _ _, ?_⟩)
        (mem_range_self t) ((convex_segment _ _).thickening ε).isPreconnected
        (isPreconnected_range (hδ C').1)) (.inl h0) (union_subset ?_ ?_))
    · rw [← htq, dist_comm]
      exact (hδ C').2.2 t
    · exact disjoint_left.1 (hd'.mono_right (hsub C))
    · exact disjoint_left.1 (hdisj hne.symm)
  -- two essential circles do not both lie on the side of the puncture of the other
  have hnot {C C' : A.toPD.Circle s} (hne : C ≠ C') (hC : A.IsEssential s C)
      (hC' : A.IsEssential s C') (h1 : range (δ C') ⊆ connectedComponentIn (range (δ C))ᶜ 0)
      (h2 : range (δ C) ⊆ connectedComponentIn (range (δ C'))ᶜ 0) : False := by
    have hcpt (C) : IsCompact (range (δ C)) :=
      (hδ C).2.1.compact_of_continuous ((hγ C).periodic hm hW).1.ne' (hδ C).1
    obtain ⟨x, hx, hmax⟩ := ((hcpt C).union (hcpt C')).exists_isMaxOn
      ⟨_, .inl (mem_range_self 0)⟩ continuous_norm.continuousOn
    rcases hx with hx | hx
    · exact hess C' hC' (boundsDisc_of_mem_connectedComponentIn ((hγ C').periodic hm hW).1 (hδ C').1
        (hδ C').2.1 (h2 hx) fun t => hmax (.inr (mem_range_self t)))
    · exact hess C hC (boundsDisc_of_mem_connectedComponentIn ((hγ C).periodic hm hW).1 (hδ C).1
        (hδ C).2.1 (h1 hx) fun t => hmax (.inl (mem_range_self t)))
  intro C hC
  unfold AnnularPD.circleSign
  rw [← ncard_coe_finset]
  congr 2
  ext C'
  simp only [AnnularPD.innerEssentialCircles, Finset.coe_filter, Finset.mem_univ, true_and,
    mem_ofPred_eq]
  refine and_congr_right fun hC' => and_congr_right fun hne =>
    ⟨fun ⟨i, hi, hlt⟩ => hin hne.symm hi hlt, fun hsub => ?_⟩
  by_contra! hcon
  obtain ⟨m, hm', hmin⟩ := Finset.exists_min_image _ id (Finset.card_pos.1 hC'.pos)
  obtain ⟨j, hj, hjm⟩ := hcon m (Finset.mem_filter.1 hm').2
  refine hnot hne.symm hC hC' hsub (hin hne hj fun i hi => lt_of_le_of_ne
    (hjm.trans (hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))) ?_)
  rintro rfl
  exact hne (hi.symm.trans hj)

end Checks.AnnularDiagrams
