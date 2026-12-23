import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.DefectTQFT.AGS.Ends
import Canon.Lemmas.FurtherTheory.AGS.MarkedPattern
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.FundamentalGroup.PathClassCancel

/-!
# Loops near the ends of the surface of a gluing pattern

In the surface of the standard graph with marked points the loops around the marked points and the
element around the cilium can be moved off every compact set, the latter along the cilium.

## Main definitions

* `DefectTQFT.AGS.IsEndPath ε a b w`: a path near the ends that closes in the strip to the element
  `w` of the free group on the loops.

## Main results

* `DefectTQFT.AGS.exists_loop_puncture`: the loops around the marked points.
* `DefectTQFT.AGS.exists_loop_cilium`: the element around the cilium.
-/

open Set FundamentalGroup
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

variable {n : ℕ} {P : Surface.GluingPattern n}

/-- Paths in one sheet with the same ends are homotopic if the segments between them stay in it. -/
theorem homotopic_of_segment {l : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : ∀ q ∈ C, (q, l * min (q 1) 0) ∈ GluingPattern.points P)
    {a b : GluingPattern.Carrier.{0} P} {p q : Path a b}
    (hp : ∀ t, (p t).down.1.2 = l * min ((p t).down.1.1 1) 0)
    (hq : ∀ t, (q t).down.1.2 = l * min ((q t).down.1.1 1) 0)
    (h : ∀ t, segment ℝ (p t).down.1.1 (q t).down.1.1 ⊆ C) : p.Homotopic q := by
  have hpr : Continuous fun t : GluingPattern.Carrier.{0} P => t.down.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)
  have hmem : ∀ x : I × I, (1 - (x.1 : ℝ)) • (p x.2).down.1.1 + (x.1 : ℝ) • (q x.2).down.1.1 ∈ C :=
    fun x => h x.2 ⟨_, _, sub_nonneg.2 x.1.2.2, x.1.2.1, sub_add_cancel _ _, rfl⟩
  have hend : ∀ {t : GluingPattern.Carrier.{0} P} (y : C), y.1 = t.down.1.1 →
      t.down.1.2 = l * min (t.down.1.1 1) 0 → plateMap hC y = t := fun {t} y h h' =>
    ULift.ext _ _ (Subtype.ext (Prod.ext h (by
      rw [h']
      exact congrArg (fun q => l * min (q 1) 0) h)))
  refine ⟨{ toFun := fun x => plateMap hC ⟨_, hmem x⟩
            continuous_toFun := (plateMap hC).continuous.comp (Continuous.subtype_mk
              (((by fun_prop : Continuous fun x : I × I => 1 - (x.1 : ℝ)).smul
                (hpr.comp (p.continuous.comp continuous_snd))).add
                  ((by fun_prop : Continuous fun x : I × I => (x.1 : ℝ)).smul
                    (hpr.comp (q.continuous.comp continuous_snd)))) _)
            map_zero_left := fun t => hend _ (by simp) (hp t)
            map_one_left := fun t => hend _ (by simp) (hq t)
            prop' := fun s t ht => hend _ ?_ (hp t) }⟩
  rcases ht with rfl | rfl <;> simp [← add_smul]

/-- A point of the surface above the lower edge of the strip is in the strip. -/
theorem mem_plate_strip {t : GluingPattern.Carrier.{0} P} (ht : 0 < t.down.1.1 1) (l : ℝ) :
    t ∈ plate P l {q | 0 < q 1 ∧ q 1 < 1} := by
  rcases mem_points_iff.1 t.down.2 with ⟨-, h1, hz⟩ | ⟨i, h0, -⟩
  · exact ⟨⟨ht, h1⟩, by rw [hz, min_eq_right ht.le, mul_zero]⟩
  · exact absurd ht h0.not_gt

theorem convex_strip : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1 ∧ q 1 < 1} :=
  have h : IsLinearMap ℝ fun q : EuclideanSpace ℝ (Fin 2) => q 1 :=
    IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl
  (convex_halfSpace_gt h 0).inter (convex_halfSpace_lt h 1)

/-- Paths in the strip with the same ends are homotopic. -/
theorem homotopic_of_strip {a b : GluingPattern.Carrier.{0} P} {p q : Path a b}
    (hp : ∀ t, 0 < (p t).down.1.1 1) (hq : ∀ t, 0 < (q t).down.1.1 1) : p.Homotopic q :=
  homotopic_of_segment (l := 0) (C := {q | 0 < q 1 ∧ q 1 < 1})
    (fun _ h => Or.inl ⟨h.1, h.2, zero_mul _⟩) (fun t => (mem_plate_strip (hp t) 0).2)
      (fun t => (mem_plate_strip (hq t) 0).2) fun t =>
        convex_strip.segment_subset (mem_plate_strip (hp t) 0).1 (mem_plate_strip (hq t) 0).1

/-- The segment between two points of one sheet. -/
theorem exists_segment {l : ℝ} {a b : GluingPattern.Carrier.{0} P}
    (ha : a.down.1.2 = l * min (a.down.1.1 1) 0) (hb : b.down.1.2 = l * min (b.down.1.1 1) 0)
    (h : ∀ q ∈ segment ℝ a.down.1.1 b.down.1.1, (q, l * min (q 1) 0) ∈ GluingPattern.points P) :
    ∃ p : Path a b, ∀ t, p t ∈ plate P l (segment ℝ a.down.1.1 b.down.1.1) := by
  have hm : ∀ t, Path.segment a.down.1.1 b.down.1.1 t ∈ segment ℝ a.down.1.1 b.down.1.1 := fun t =>
    Path.range_segment a.down.1.1 b.down.1.1 ▸ mem_range_self t
  refine ⟨{ toFun := fun t => plateMap h ⟨_, hm t⟩
            continuous_toFun := (plateMap h).continuous.comp
              ((Path.segment a.down.1.1 b.down.1.1).continuous.subtype_mk _)
            source' := ULift.ext _ _ (Subtype.ext (Prod.ext (Path.source _) ?_))
            target' := ULift.ext _ _ (Subtype.ext (Prod.ext (Path.target _) ?_)) }, fun t =>
              ⟨hm t, rfl⟩⟩
  · rw [ha]
    exact congrArg (fun q : EuclideanSpace ℝ (Fin 2) => l * min (q 1) 0) (Path.source _)
  · rw [hb]
    exact congrArg (fun q : EuclideanSpace ℝ (Fin 2) => l * min (q 1) 0) (Path.target _)

/-- The segment between two points of the strip. -/
theorem exists_segment_strip {a b : GluingPattern.Carrier.{0} P} (ha : 0 < a.down.1.1 1)
    (hb : 0 < b.down.1.1 1) :
    ∃ p : Path a b, ∀ t, p t ∈ plate P 0 (segment ℝ a.down.1.1 b.down.1.1) :=
  exists_segment (mem_plate_strip ha 0).2 (mem_plate_strip hb 0).2 fun q hq => by
    have h := convex_strip.segment_subset (mem_plate_strip ha 0).1 (mem_plate_strip hb 0).1 hq
    exact Or.inl ⟨h.1, h.2, zero_mul _⟩

/-- The part of the plane under the foot `e`, above the bottom of the bands. -/
def leg (P : Surface.GluingPattern n) (e : Fin n ⊕ Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | (-2 < q 1 ∧ q 1 < 1) ∧ ((P.toEquiv e : ℕ) : ℝ) + 1 / 4 < q 0 ∧
    q 0 < ((P.toEquiv e : ℕ) : ℝ) + 3 / 4}

/-- The part of the plane under the bar of the band `i`. -/
def bar (P : Surface.GluingPattern n) (i : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | (-2 < q 1 ∧ q 1 < -1) ∧ ((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 4 < q 0 ∧
    q 0 < ((P.toEquiv (.inr i) : ℕ) : ℝ) + 3 / 4}

theorem convex_rectangle (a b c d : ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | (a < q 1 ∧ q 1 < b) ∧ c < q 0 ∧ q 0 < d} :=
  have h : ∀ j : Fin 2, IsLinearMap ℝ fun q : EuclideanSpace ℝ (Fin 2) => q j := fun _ =>
    IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl
  ((convex_halfSpace_gt (h 1) a).inter (convex_halfSpace_lt (h 1) b)).inter
    ((convex_halfSpace_gt (h 0) c).inter (convex_halfSpace_lt (h 0) d))

theorem leg_subset (i : Fin n) {e : Fin n ⊕ Fin n} (he : e = .inl i ∨ e = .inr i) :
    leg P e ⊆ GluingPattern.markedInterval.band P i := fun q hq =>
  ⟨hq.1.1, Or.inl ⟨hq.1.2, by rcases he with rfl | rfl; exacts [Or.inl hq.2, Or.inr hq.2]⟩⟩

theorem bar_subset (i : Fin n) : bar P i ⊆ GluingPattern.markedInterval.band P i := fun _ hq =>
  ⟨hq.1.1, Or.inr ⟨hq.1.2, hq.2⟩⟩

theorem mem_trans {X : Type*} [TopologicalSpace X] {S : Set X} {a b c : X} {p : Path a b}
    {q : Path b c} (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) (t : I) : p.trans q t ∈ S := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- Segments between the points of two paths that are put together. -/
theorem segment_trans {X : Type*} [TopologicalSpace X] {f : X → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {a b c : X} {p : Path a b} {q : Path b c}
    {a' b' c' : EuclideanSpace ℝ (Fin 2)} {p' : Path a' b'} {q' : Path b' c'}
    (h : ∀ t, segment ℝ (f (p t)) (p' t) ⊆ C) (h' : ∀ t, segment ℝ (f (q t)) (q' t) ⊆ C) (t : I) :
    segment ℝ (f (p.trans q t)) (p'.trans q' t) ⊆ C := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

/-- A loop through the strip, down the first foot of a band, along its bar, up the second foot and
back through the strip is the loop of the band. -/
theorem mk_eq_mk_handleLoop (i : Fin n) {a b c d : GluingPattern.Carrier.{0} P}
    {p₁ : Path (basePoint P) a} {p₂ : Path a b} {p₃ : Path b c} {p₄ : Path c d}
    {p₅ : Path d (basePoint P)} (h₁ : ∀ t, 0 < (p₁ t).down.1.1 1)
    (h₂ : ∀ t, p₂ t ∈ plate P ((i : ℕ) + 1) (leg P (.inl i)))
    (h₃ : ∀ t, p₃ t ∈ plate P ((i : ℕ) + 1) (bar P i))
    (h₄ : ∀ t, p₄ t ∈ plate P ((i : ℕ) + 1) (leg P (.inr i)))
    (h₅ : ∀ t, 0 < (p₅ t).down.1.1 1) :
    Concat.mk ((((p₁.trans p₂).trans p₃).trans p₄).trans p₅) = Concat.mk (handleLoop P i) := by
  have hm : ∀ {x y : EuclideanSpace ℝ (Fin 2)} {C : Set (EuclideanSpace ℝ (Fin 2))}, Convex ℝ C →
      C ⊆ sheetSet P i → x ∈ C → y ∈ C → ∀ {q : EuclideanSpace ℝ (Fin 2)} (t : I), q ∈ C →
        segment ℝ q (Path.segment x y t) ⊆ sheetSet P i := fun {x y C} hC hCi hx hy {q} t hq =>
    (hC.segment_subset hq (hC.segment_subset hx hy
      (Path.range_segment x y ▸ mem_range_self t))).trans hCi
  have s₀ : {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1 ∧ q 1 < 1} ⊆ sheetSet P i := fun _ => Or.inl
  have f₀ : ∀ k : Fin (2 * n),
      footVec k (1 / 2) ∈ {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1 ∧ q 1 < 1} := fun k =>
    ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  have f₁ : ∀ (e : Fin n ⊕ Fin n) (y : ℝ), -2 < y → y < 1 → footVec (P.toEquiv e) y ∈ leg P e :=
    fun e y h h' => ⟨⟨h, h'⟩, show _ < ((P.toEquiv e : ℕ) : ℝ) + 1 / 2 by linarith,
      show ((P.toEquiv e : ℕ) : ℝ) + 1 / 2 < _ by linarith⟩
  have hlt := succ_le_foot (P := P) i
  have f₂ : ∀ e, e = .inl i ∨ e = .inr i → footVec (P.toEquiv e) (-3 / 2) ∈ bar P i := fun e he =>
    ⟨⟨show (-2 : ℝ) < -3 / 2 by norm_num, show (-3 / 2 : ℝ) < -1 by norm_num⟩,
      show _ < ((P.toEquiv e : ℕ) : ℝ) + 1 / 2 by rcases he with rfl | rfl <;> linarith,
      show ((P.toEquiv e : ℕ) : ℝ) + 1 / 2 < _ by rcases he with rfl | rfl <;> linarith⟩
  have f₃ : baseVec ∈ {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1 ∧ q 1 < 1} :=
    ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  have c₁ : ∀ e, e = .inl i ∨ e = .inr i → leg P e ⊆ sheetSet P i := fun e he q hq =>
    Or.inr (leg_subset i he hq)
  have k₁ := fun t => hm convex_strip s₀ f₃ (f₀ (P.toEquiv (.inl i))) t (mem_plate_strip (h₁ t) 0).1
  have k₂ := fun t => hm (convex_rectangle _ _ _ _) (c₁ (.inl i) (Or.inl rfl))
    (f₁ _ (1 / 2) (by norm_num) (by norm_num)) (f₁ _ (-3 / 2) (by norm_num) (by norm_num)) t
      (h₂ t).1
  have k₃ := fun t => hm (convex_rectangle _ _ _ _) (fun q hq => Or.inr (bar_subset i hq))
    (f₂ _ (Or.inl rfl)) (f₂ _ (Or.inr rfl)) t (h₃ t).1
  have k₄ := fun t => hm (convex_rectangle _ _ _ _) (c₁ (.inr i) (Or.inr rfl))
    (f₁ _ (-3 / 2) (by norm_num) (by norm_num)) (f₁ _ (1 / 2) (by norm_num) (by norm_num)) t
      (h₄ t).1
  have k₅ := fun t => hm convex_strip s₀ (f₀ (P.toEquiv (.inr i))) f₃ t (mem_plate_strip (h₅ t) 0).1
  have k := segment_trans (f := fun t : GluingPattern.Carrier.{0} P => t.down.1.1)
    (segment_trans (f := fun t : GluingPattern.Carrier.{0} P => t.down.1.1)
      (segment_trans (f := fun t : GluingPattern.Carrier.{0} P => t.down.1.1)
        (segment_trans (f := fun t : GluingPattern.Carrier.{0} P => t.down.1.1) k₁ k₂) k₃) k₄) k₅
  refine Homeomorph.concatMk_eq_concatMk (Path.Homotopic.Quotient.eq.2 ?_)
  refine homotopic_of_segment (l := (i : ℕ) + 1) (C := sheetSet P i)
    (fun q hq => sheet_mem P i ⟨q, hq⟩) (fun t => ?_) (fun t => rfl) k
  have hu : ∀ {l : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))}, plate P l C ⊆ plate P l univ :=
    fun {l C} t ht => ⟨mem_univ _, ht.2⟩
  exact (mem_trans (mem_trans (mem_trans (mem_trans (fun t => hu (mem_plate_strip (h₁ t) _))
    fun t => hu (h₂ t)) fun t => hu (h₃ t)) fun t => hu (h₄ t))
      (fun t => hu (mem_plate_strip (h₅ t) _)) t).2

theorem depth_inl {i : Fin n} {q : EuclideanSpace ℝ (Fin 2)}
    (h : q 0 ≤ ((P.toEquiv (.inl i) : ℕ) : ℝ) + 1) :
    depth P i q = max (2 * (P.toEquiv (.inl i) : ℕ) + 3 / 2 - 2 * q 0) (-1 - q 1) := by
  have hlt := succ_le_foot (P := P) i
  rw [depth, abs_of_nonpos (by linarith)]
  ring_nf

theorem depth_inr {i : Fin n} {q : EuclideanSpace ℝ (Fin 2)}
    (h : ((P.toEquiv (.inr i) : ℕ) : ℝ) ≤ q 0) :
    depth P i q = max (2 * q 0 - 2 * (P.toEquiv (.inr i) : ℕ) - 1 / 2) (-1 - q 1) := by
  have hlt := succ_le_foot (P := P) i
  rw [depth, abs_of_nonneg (by linarith)]
  ring_nf

/-- A low point of the strip about a foot, but not over its middle, is near the ends. -/
theorem mem_thin_of_foot {ε : ℝ} {t : GluingPattern.Carrier.{0} P} (h0 : 0 < t.down.1.1 1)
    (h1 : t.down.1.1 1 ≤ ε) (e : Fin n ⊕ Fin n) (h2 : ((P.toEquiv e : ℕ) : ℝ) ≤ t.down.1.1 0)
    (h3 : t.down.1.1 0 ≤ (P.toEquiv e : ℕ) + 1)
    (h4 : t.down.1.1 0 ≤ (P.toEquiv e : ℕ) + 1 / 4 + ε / 2 ∨
      (P.toEquiv e : ℕ) + 3 / 4 - ε / 2 ≤ t.down.1.1 0) : t ∈ thin P ε := by
  by_cases h5 : t.down.1.1 0 ≤ (P.toEquiv e : ℕ) + 1 / 4 ∨
    ((P.toEquiv e : ℕ) : ℝ) + 3 / 4 ≤ t.down.1.1 0
  · refine Or.inr (Or.inr (Or.inl ⟨h0.le, h1, fun k => ?_⟩))
    rcases lt_trichotomy (k : ℕ) (P.toEquiv e) with h | h | h
    · have : ((k : ℕ) : ℝ) + 1 ≤ (P.toEquiv e : ℕ) := by exact_mod_cast h
      exact Or.inr (by linarith)
    · rwa [h]
    · have : ((P.toEquiv e : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
      exact Or.inl (by linarith)
  · rw [not_or, not_le, not_le] at h5
    rcases e with i | i
    · refine Or.inr (Or.inr (Or.inr ⟨i, (mem_plate_strip h0 _).2, h1, ?_⟩))
      rw [depth_inl h3, max_eq_left (by linarith [h5.2])]
      exact ⟨by linarith [h5.2], by linarith [h5.1], by
        rcases h4 with h4 | h4
        exacts [Or.inr (by linarith), Or.inl (by linarith)]⟩
    · refine Or.inr (Or.inr (Or.inr ⟨i, (mem_plate_strip h0 _).2, h1, ?_⟩))
      rw [depth_inr h2, max_eq_left (by linarith [h5.1])]
      exact ⟨by linarith [h5.1], by linarith [h5.2], by
        rcases h4 with h4 | h4
        exacts [Or.inl (by linarith), Or.inr (by linarith)]⟩

/-- From the point `a` of the strip to the point `b` goes a path near the ends that is closed to the
element `w` of the free group on the loops by paths in the strip. -/
def IsEndPath (ε : ℝ) (a b : GluingPattern.Carrier.{0} P) (w : FreeGroup (Fin n)) : Prop :=
  ∃ p : Path a b, (∀ t, p t ∈ thin P ε) ∧ ∀ (s : Path (basePoint P) a) (s' : Path b (basePoint P)),
    (∀ t, 0 < (s t).down.1.1 1) → (∀ t, 0 < (s' t).down.1.1 1) →
      graphClassHom P w = Concat.mk ((s.trans p).trans s')

theorem exists_path_strip {a b : GluingPattern.Carrier.{0} P} (ha : 0 < a.down.1.1 1)
    (hb : 0 < b.down.1.1 1) : ∃ p : Path a b, ∀ t, 0 < (p t).down.1.1 1 := by
  obtain ⟨p, hp⟩ := exists_segment_strip ha hb
  exact ⟨p, fun t => (convex_strip.segment_subset (mem_plate_strip ha 0).1 (mem_plate_strip hb 0).1
    (hp t).1).1⟩

theorem basePoint_pos : 0 < (basePoint P).down.1.1 1 :=
  show (0 : ℝ) < 1 / 2 by norm_num

namespace IsEndPath

variable {ε : ℝ} {a b c : GluingPattern.Carrier.{0} P} {w w' : FreeGroup (Fin n)}

theorem trans (h : IsEndPath ε a b w) (h' : IsEndPath ε b c w') (hb : 0 < b.down.1.1 1) :
    IsEndPath ε a c (w * w') := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨p', hp', hw'⟩ := h'
  obtain ⟨r, hr⟩ := exists_path_strip hb (basePoint_pos (P := P))
  refine ⟨p.trans p', mem_trans hp hp', fun s s' hs hs' => ?_⟩
  rw [map_mul, hw s r hs hr, hw' r.symm s' (fun t => hr _) hs', Concat.mk_mul_mk]
  refine Homeomorph.concatMk_eq_concatMk ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm_trans]

theorem symm (h : IsEndPath ε a b w) : IsEndPath ε b a w⁻¹ := by
  obtain ⟨p, hp, hw⟩ := h
  refine ⟨p.symm, fun t => hp _, fun s s' hs hs' => ?_⟩
  rw [map_inv, hw s'.symm s.symm (fun t => hs' _) fun t => hs _, Concat.inv_mk]
  refine Homeomorph.concatMk_eq_concatMk ?_
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- A segment of the strip near the ends. -/
theorem of_segment (ha : 0 < a.down.1.1 1) (hb : 0 < b.down.1.1 1)
    (h : plate P 0 (segment ℝ a.down.1.1 b.down.1.1) ⊆ thin P ε) : IsEndPath ε a b 1 := by
  obtain ⟨p, hp⟩ := exists_segment_strip ha hb
  refine ⟨p, fun t => h (hp t), fun s s' hs hs' => ?_⟩
  have hp' : ∀ t, 0 < (p t).down.1.1 1 := fun t => (convex_strip.segment_subset
    (mem_plate_strip ha 0).1 (mem_plate_strip hb 0).1 (hp t).1).1
  rw [map_one, Concat.one_eq_mk_refl]
  exact Homeomorph.concatMk_eq_concatMk (Path.Homotopic.Quotient.eq.2 (homotopic_of_strip
    (fun t => basePoint_pos) (mem_trans
      (S := {t : GluingPattern.Carrier.{0} P | 0 < t.down.1.1 1}) (mem_trans hs hp') hs')))

end IsEndPath

theorem coord_mem_uIcc {p q x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ p q) (j : Fin 2) :
    x j ∈ uIcc (p j) (q j) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  exact segment_eq_uIcc (p j) (q j) ▸ ⟨a, b, ha, hb, hab, rfl⟩

/-- A path of the class of the loop of a band goes along its outer side, from the gap before its
first foot to the gap after its second, and another along its inner side, from the gap after its
first foot to the gap before its second. -/
theorem IsEndPath.of_band (i : Fin n) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    {a b : GluingPattern.Carrier.{0} P} (ha : 0 < a.down.1.1 1) (haε : a.down.1.1 1 ≤ ε)
    (hb : b.down.1.1 1 = a.down.1.1 1)
    (h : a.down.1.1 0 = (P.toEquiv (.inl i) : ℕ) ∧ b.down.1.1 0 = (P.toEquiv (.inr i) : ℕ) + 1 ∨
      a.down.1.1 0 = (P.toEquiv (.inl i) : ℕ) + 1 ∧ b.down.1.1 0 = (P.toEquiv (.inr i) : ℕ)) :
    IsEndPath ε a b (FreeGroup.of i) := by
  have hlt := succ_le_foot (P := P) i
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = (P.toEquiv (.inl i) : ℕ) := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ, f' = (P.toEquiv (.inr i) : ℕ) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = a.down.1.1 1 := ⟨_, rfl⟩
  -- the distance across the band
  obtain ⟨s, hs0, hs1, hs, hsa, hsb⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (s ≤ ε ∨ 1 - ε ≤ s) ∧
      (∀ x ∈ uIcc (a.down.1.1 0) (f + 3 / 4 - s / 2), f ≤ x ∧ x ≤ f + 1 ∧
        (x ≤ f + 1 / 4 + ε / 2 ∨ f + 3 / 4 - ε / 2 ≤ x)) ∧
      ∀ x ∈ uIcc (f' + 1 / 4 + s / 2) (b.down.1.1 0), f' ≤ x ∧ x ≤ f' + 1 ∧
        (x ≤ f' + 1 / 4 + ε / 2 ∨ f' + 3 / 4 - ε / 2 ≤ x) := by
    rw [← hf, ← hf'] at h
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine ⟨1 - ε, by linarith, by linarith, Or.inr le_rfl, fun x hx => ?_, fun x hx => ?_⟩
      · rw [h2, uIcc_of_le (by linarith)] at hx
        exact ⟨hx.1, by linarith [hx.2], Or.inl (by linarith [hx.2])⟩
      · rw [h3, uIcc_of_le (by linarith)] at hx
        exact ⟨by linarith [hx.1], hx.2, Or.inr (by linarith [hx.1])⟩
    · refine ⟨ε, h0, by linarith, Or.inl le_rfl, fun x hx => ?_, fun x hx => ?_⟩
      · rw [h2, uIcc_of_ge (by linarith)] at hx
        exact ⟨by linarith [hx.1], hx.2, Or.inr hx.1⟩
      · rw [h3, uIcc_of_ge (by linarith)] at hx
        exact ⟨hx.1, by linarith [hx.2], Or.inl hx.2⟩
  obtain ⟨x, hx⟩ : ∃ x, x = f + 3 / 4 - s / 2 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = f' + 1 / 4 + s / 2 := ⟨_, rfl⟩
  have d₁ : ∀ q : EuclideanSpace ℝ (Fin 2), q 0 = x → -1 - s ≤ q 1 → depth P i q = s := by
    intro q h2 h3
    rw [depth_inl (by linarith), ← hf, h2, hx, max_eq_left (by linarith)]
    ring
  have d₂ : ∀ q : EuclideanSpace ℝ (Fin 2), q 0 = x' → -1 - s ≤ q 1 → depth P i q = s := by
    intro q h2 h3
    rw [depth_inr (by linarith), ← hf', h2, hx', max_eq_left (by linarith)]
    ring
  have d₃ : ∀ q : EuclideanSpace ℝ (Fin 2), q 0 ∈ Icc x x' → q 1 = -1 - s → depth P i q = s := by
    intro q h2 h3
    rw [depth, ← hf, ← hf', h3, sub_sub_cancel, max_eq_right]
    rw [sub_le_iff_le_add, abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have hpt : ∀ q : EuclideanSpace ℝ (Fin 2), depth P i q = s → q 1 < 1 →
      (q, ((i : ℕ) + 1 : ℝ) * min (q 1) 0) ∈ GluingPattern.points P := fun q hq h' =>
    Or.inr ⟨i, (mem_band_iff_depth h').2 (by rw [hq]; exact ⟨hs0, hs1⟩), rfl⟩
  have hδ1 : δ < 1 := by linarith
  let A₁ : GluingPattern.Carrier.{0} P := ULift.up ⟨(!₂[x, δ], _), hpt _ (d₁ _ rfl
    (show -1 - s ≤ δ by linarith)) hδ1⟩
  let A₂ : GluingPattern.Carrier.{0} P := ULift.up ⟨(!₂[x, -1 - s], _), hpt _ (d₁ _ rfl le_rfl)
    (show -1 - s < 1 by linarith)⟩
  let A₃ : GluingPattern.Carrier.{0} P := ULift.up ⟨(!₂[x', -1 - s], _), hpt _ (d₂ _ rfl le_rfl)
    (show -1 - s < 1 by linarith)⟩
  let A₄ : GluingPattern.Carrier.{0} P := ULift.up ⟨(!₂[x', δ], _), hpt _ (d₂ _ rfl
    (show -1 - s ≤ δ by linarith)) hδ1⟩
  have hA₁ : 0 < A₁.down.1.1 1 := show 0 < δ by linarith
  have hA₄ : 0 < A₄.down.1.1 1 := show 0 < δ by linarith
  have hxx : x ≤ x' := by linarith
  -- the segments down and up the legs and along the bar
  have g₂ : ∀ q ∈ segment ℝ A₁.down.1.1 A₂.down.1.1, q 0 = x ∧ -1 - s ≤ q 1 ∧ q 1 ≤ δ := by
    intro q hq
    have e0 : q 0 ∈ uIcc x x := coord_mem_uIcc hq 0
    have e1 : q 1 ∈ uIcc δ (-1 - s) := coord_mem_uIcc hq 1
    rw [uIcc_self, mem_singleton_iff] at e0
    rw [uIcc_of_ge (by linarith)] at e1
    exact ⟨e0, e1⟩
  have g₃ : ∀ q ∈ segment ℝ A₂.down.1.1 A₃.down.1.1, q 0 ∈ Icc x x' ∧ q 1 = -1 - s := by
    intro q hq
    have e0 : q 0 ∈ uIcc x x' := coord_mem_uIcc hq 0
    have e1 : q 1 ∈ uIcc (-1 - s) (-1 - s) := coord_mem_uIcc hq 1
    rw [uIcc_self, mem_singleton_iff] at e1
    rw [uIcc_of_le hxx] at e0
    exact ⟨e0, e1⟩
  have g₄ : ∀ q ∈ segment ℝ A₃.down.1.1 A₄.down.1.1, q 0 = x' ∧ -1 - s ≤ q 1 ∧ q 1 ≤ δ := by
    intro q hq
    have e0 : q 0 ∈ uIcc x' x' := coord_mem_uIcc hq 0
    have e1 : q 1 ∈ uIcc (-1 - s) δ := coord_mem_uIcc hq 1
    rw [uIcc_self, mem_singleton_iff] at e0
    rw [uIcc_of_le (by linarith)] at e1
    exact ⟨e0, e1⟩
  obtain ⟨r₁, h₁⟩ := exists_segment_strip (a := a) (b := A₁) ha hA₁
  obtain ⟨r₂, h₂⟩ := exists_segment (l := (i : ℕ) + 1) (a := A₁) (b := A₂) rfl rfl fun q hq =>
    hpt q (d₁ q (g₂ q hq).1 (g₂ q hq).2.1) (by linarith [(g₂ q hq).2.2])
  obtain ⟨r₃, h₃⟩ := exists_segment (l := (i : ℕ) + 1) (a := A₂) (b := A₃) rfl rfl fun q hq =>
    hpt q (d₃ q (g₃ q hq).1 (g₃ q hq).2) (by linarith [(g₃ q hq).2])
  obtain ⟨r₄, h₄⟩ := exists_segment (l := (i : ℕ) + 1) (a := A₃) (b := A₄) rfl rfl fun q hq =>
    hpt q (d₂ q (g₄ q hq).1 (g₄ q hq).2.1) (by linarith [(g₄ q hq).2.2])
  obtain ⟨r₅, h₅⟩ := exists_segment_strip (a := A₄) (b := b) hA₄ (hb ▸ ha)
  -- the points of the band are near its side
  have hband : ∀ t : GluingPattern.Carrier.{0} P, t.down.1.2 = ((i : ℕ) + 1 : ℝ) *
      min (t.down.1.1 1) 0 → t.down.1.1 1 ≤ δ → depth P i t.down.1.1 = s → t ∈ thin P ε :=
    fun t h2 h3 h4 => Or.inr (Or.inr (Or.inr ⟨i, h2, by linarith, by rw [h4]; exact hs0.le, by
      rw [h4]; exact hs1.le, by rwa [h4]⟩))
  have y₁ : ∀ t, (r₁ t).down.1.1 1 = δ := fun t => by
    have e1 : (r₁ t).down.1.1 1 ∈ uIcc (a.down.1.1 1) δ := coord_mem_uIcc (h₁ t).1 1
    rwa [← hδ, uIcc_self, mem_singleton_iff] at e1
  have y₅ : ∀ t, (r₅ t).down.1.1 1 = δ := fun t => by
    have e1 : (r₅ t).down.1.1 1 ∈ uIcc δ (b.down.1.1 1) := coord_mem_uIcc (h₅ t).1 1
    rwa [hb, ← hδ, uIcc_self, mem_singleton_iff] at e1
  have hδ0 : 0 < δ := hδ ▸ ha
  rw [← hx] at hsa
  rw [← hx'] at hsb
  refine ⟨(((r₁.trans r₂).trans r₃).trans r₄).trans r₅, mem_trans (mem_trans (mem_trans (mem_trans
    (fun t => ?_) fun t => hband _ (h₂ t).2 (g₂ _ (h₂ t).1).2.2 (d₁ _ (g₂ _ (h₂ t).1).1
      (g₂ _ (h₂ t).1).2.1)) fun t => hband _ (h₃ t).2 (by linarith [(g₃ _ (h₃ t).1).2])
        (d₃ _ (g₃ _ (h₃ t).1).1 (g₃ _ (h₃ t).1).2)) fun t => hband _ (h₄ t).2 (g₄ _ (h₄ t).1).2.2
          (d₂ _ (g₄ _ (h₄ t).1).1 (g₄ _ (h₄ t).1).2.1)) fun t => ?_, fun s₁ s₂ hs₁ hs₂ => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hsa _ (coord_mem_uIcc (h₁ t).1 0)
    rw [hf] at e1 e2 e3
    exact mem_thin_of_foot (by rw [y₁]; exact hδ0) (by rw [y₁]; linarith) (.inl i) e1 e2 e3
  · obtain ⟨e1, e2, e3⟩ := hsb _ (coord_mem_uIcc (h₅ t).1 0)
    rw [hf'] at e1 e2 e3
    exact mem_thin_of_foot (by rw [y₅]; exact hδ0) (by rw [y₅]; linarith) (.inr i) e1 e2 e3
  · rw [graphClassHom, FreeGroup.lift_apply_of, ← mk_eq_mk_handleLoop i (p₁ := s₁.trans r₁)
      (p₂ := r₂) (p₃ := r₃) (p₄ := r₄) (p₅ := r₅.trans s₂)]
    · refine Homeomorph.concatMk_eq_concatMk ?_
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    · exact mem_trans (S := {t : GluingPattern.Carrier.{0} P | 0 < t.down.1.1 1}) hs₁ fun t => by
        show 0 < (r₁ t).down.1.1 1
        rw [y₁]
        exact hδ0
    · refine fun t => ⟨?_, (h₂ t).2⟩
      obtain ⟨e1, e2, e3⟩ := g₂ _ (h₂ t).1
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · refine fun t => ⟨?_, (h₃ t).2⟩
      obtain ⟨⟨e1, e2⟩, e3⟩ := g₃ _ (h₃ t).1
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · refine fun t => ⟨?_, (h₄ t).2⟩
      obtain ⟨e1, e2, e3⟩ := g₄ _ (h₄ t).1
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact mem_trans (S := {t : GluingPattern.Carrier.{0} P | 0 < t.down.1.1 1}) (fun t => by
        show 0 < (r₅ t).down.1.1 1
        rw [y₅]
        exact hδ0) hs₂

theorem IsEndPath.prod {ε : ℝ} {G : ℕ → GluingPattern.Carrier.{0} P}
    (hG : ∀ k, 0 < (G k).down.1.1 1) (h₀ : IsEndPath ε (G 0) (G 0) 1) :
    ∀ {N : ℕ} {F : Fin N → FreeGroup (Fin n)}, (∀ i : Fin N, IsEndPath ε (G i) (G (i + 1)) (F i)) →
      IsEndPath ε (G 0) (G N) ((List.finRange N).map F).prod
  | 0, _, _ => by simpa using h₀
  | N + 1, F, h => by
    rw [← List.ofFn_eq_map, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton, List.ofFn_eq_map]
    exact (IsEndPath.prod hG h₀ fun i => h i.castSucc).trans (h (Fin.last N)) (hG _)

/-- The point of the strip with the coordinates `x` and `y`. -/
def stripPoint (P : Surface.GluingPattern n) (y : Ioo (0 : ℝ) 1) (x : ℝ) :
    GluingPattern.Carrier.{0} P :=
  ULift.up ⟨(!₂[x, y], 0), Or.inl ⟨y.2.1, y.2.2, rfl⟩⟩

/-- Below all gaps between the feet goes a path of the class of the element around the cilium. -/
theorem isEndPath_markedBoundaryWord {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (y : Ioo (0 : ℝ) 1)
    (hy : (y : ℝ) ≤ ε) (g : ℕ) : ∀ (m : ℕ) (κ : Fin (2 * g + m) → Fin n),
    (∀ i, (P.toEquiv (.inl (κ i)) : ℕ) = (if i.val < 2 * g then 4 * (i.val / 2) + i.val % 2 else
        2 * i.val) ∧
      (P.toEquiv (.inr (κ i)) : ℕ) = if i.val < 2 * g then 4 * (i.val / 2) + i.val % 2 + 2 else
        2 * i.val + 1) →
    IsEndPath ε (stripPoint P y 0) (stripPoint P y (2 * (2 * g + m) : ℕ))
      (FreeGroup.map κ (markedBoundaryWord g m))
  | 0, κ, hκ => by
    have ho : ∀ (i : Fin n) {x x' : ℝ}, x = (P.toEquiv (.inl i) : ℕ) →
        x' = (P.toEquiv (.inr i) : ℕ) + 1 →
        IsEndPath ε (stripPoint P y x) (stripPoint P y x') (FreeGroup.of i) := fun i x x' h h' =>
      IsEndPath.of_band i h0 h1 y.2.1 hy rfl (Or.inl ⟨h, h'⟩)
    have hi : ∀ (i : Fin n) {x x' : ℝ}, x = (P.toEquiv (.inl i) : ℕ) + 1 →
        x' = (P.toEquiv (.inr i) : ℕ) →
        IsEndPath ε (stripPoint P y x) (stripPoint P y x') (FreeGroup.of i) := fun i x x' h h' =>
      IsEndPath.of_band i h0 h1 y.2.1 hy rfl (Or.inr ⟨h, h'⟩)
    have hs : IsEndPath ε (stripPoint P y (4 * 0 : ℕ)) (stripPoint P y (4 * 0 : ℕ)) 1 := by
      refine IsEndPath.of_segment y.2.1 y.2.1 fun t ht => ?_
      rw [segment_same] at ht
      have e : t.down.1.1 = !₂[((4 * 0 : ℕ) : ℝ), (y : ℝ)] := ht.1
      refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, fun k => Or.inl ?_⟩)) <;> rw [e]
      · exact y.2.1.le
      · exact hy
      · show ((4 * 0 : ℕ) : ℝ) ≤ (k : ℕ) + 1 / 4
        rw [mul_zero, Nat.cast_zero]
        positivity
    let a : Fin g → Fin n := fun i => κ ⟨2 * i, by omega⟩
    let b : Fin g → Fin n := fun i => κ ⟨2 * i + 1, by omega⟩
    have h := IsEndPath.prod (G := fun k => stripPoint P y (4 * k : ℕ)) (fun _ => y.2.1) hs (N := g)
      (F := fun i => FreeGroup.of (a i) * (FreeGroup.of (b i))⁻¹ * (FreeGroup.of (a i))⁻¹ *
        FreeGroup.of (b i)) fun i => ?_
    · have e : FreeGroup.map κ (markedBoundaryWord g 0) = ((List.finRange g).map fun i : Fin g =>
          FreeGroup.of (a i) * (FreeGroup.of (b i))⁻¹ * (FreeGroup.of (a i))⁻¹ *
            FreeGroup.of (b i)).prod := by
        show FreeGroup.map κ (boundaryWord g) = _
        rw [boundaryWord, map_list_prod, List.map_map]
        rfl
      rw [e]
      convert h using 2
      · norm_num
      · norm_num
        ring
    · have ha : (P.toEquiv (.inl (a i)) : ℕ) = 4 * i ∧
          (P.toEquiv (.inr (a i)) : ℕ) = 4 * i + 2 := by
        have h := hκ ⟨2 * i, by omega⟩
        simp only at h
        rw [if_pos (by omega), if_pos (by omega)] at h
        exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
      have hb : (P.toEquiv (.inl (b i)) : ℕ) = 4 * i + 1 ∧
          (P.toEquiv (.inr (b i)) : ℕ) = 4 * i + 3 := by
        have h := hκ ⟨2 * i + 1, by omega⟩
        simp only at h
        rw [if_pos (by omega), if_pos (by omega)] at h
        exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
      have u : ∀ k l : ℕ, k = l → (k : ℝ) = l := fun k l h => by rw [h]
      have p₁ := ho (a i) (x := (4 * i : ℕ)) (x' := (4 * i + 3 : ℕ)) (u _ _ (by omega))
        (by exact_mod_cast u _ (_ + 1) (by omega))
      have p₂ := (hi (b i) (x := (4 * i + 2 : ℕ)) (x' := (4 * i + 3 : ℕ))
        (by exact_mod_cast u _ (_ + 1) (by omega)) (u _ _ (by omega))).symm
      have p₃ := (hi (a i) (x := (4 * i + 1 : ℕ)) (x' := (4 * i + 2 : ℕ))
        (by exact_mod_cast u _ (_ + 1) (by omega)) (u _ _ (by omega))).symm
      have p₄ := ho (b i) (x := (4 * i + 1 : ℕ)) (x' := (4 * (i + 1) : ℕ)) (u _ _ (by omega))
        (by exact_mod_cast u _ (_ + 1) (by omega))
      exact ((p₁.trans p₂ y.2.1).trans p₃ y.2.1).trans p₄ y.2.1
  | m + 1, κ, hκ => by
    have ih := isEndPath_markedBoundaryWord h0 h1 y hy g m (κ ∘ Fin.castSucc) fun i => hκ i.castSucc
    have h := hκ (Fin.last (2 * g + m))
    rw [if_neg (by simp), if_neg (by simp)] at h
    rw [markedBoundaryWord, map_mul, FreeGroup.map.comp, FreeGroup.map.of]
    refine ih.trans (IsEndPath.of_band _ h0 h1 y.2.1 hy rfl (Or.inl ⟨?_, ?_⟩)) y.2.1
    · rw [h.1]
      rfl
    · rw [h.2]
      show ((2 * (2 * g + (m + 1)) : ℕ) : ℝ) = ((2 * (2 * g + m) + 1 : ℕ) : ℝ) + 1
      push_cast
      ring

/-- **The loop around a marked point can be moved off every compact set.** -/
theorem exists_loop_puncture (g m : ℕ) (j : Fin m)
    {Q : Set (GluingPattern.Carrier.{0} (_root_.AGS.graphPattern g m))} (hQ : IsCompact Q) :
    ∃ (x : _) (γ : Path (basePoint (_root_.AGS.graphPattern g m)) x) (β : Path x x),
      (∀ t, β t ∉ Q) ∧ graphClassHom _ (FreeGroup.of (Fin.natAdd (2 * g) j)) =
        Concat.mk ((γ.trans β).trans γ.symm) := by
  obtain ⟨ε', hε', hQ'⟩ := exists_disjoint_thin hQ
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min hε' (show (0 : ℝ) < 1 / 2 by norm_num))
  rw [lt_min_iff] at hlt
  have h := FurtherTheory.AGS.foot_graphPattern g m (Fin.natAdd (2 * g) j)
  rw [if_neg (by simp), if_neg (by simp)] at h
  have h' : (((_root_.AGS.graphPattern g m).foot (.inl (Fin.natAdd (2 * g) j)) : ℕ) : ℝ) + 1 =
      ((_root_.AGS.graphPattern g m).foot (.inr (Fin.natAdd (2 * g) j)) : ℕ) := by
    rw [h.1, h.2, Nat.cast_add, Nat.cast_one]
  let y : Ioo (0 : ℝ) 1 := ⟨ε, hε, by linarith⟩
  let x := stripPoint (_root_.AGS.graphPattern g m) y
    (((_root_.AGS.graphPattern g m).foot (.inl (Fin.natAdd (2 * g) j)) : ℕ) + 1)
  obtain ⟨β, hβ, hw⟩ := IsEndPath.of_band (P := _root_.AGS.graphPattern g m)
    (Fin.natAdd (2 * g) j) hε hlt.2 (a := x) (b := x) y.2.1 le_rfl rfl (Or.inr ⟨rfl, h'⟩)
  obtain ⟨γ, hγ⟩ := exists_path_strip basePoint_pos (show 0 < x.down.1.1 1 from y.2.1)
  exact ⟨x, γ, β, fun t => hQ'.notMem_of_mem_left (thin_mono hlt.1.le (hβ t)),
    hw γ γ.symm hγ fun t => hγ _⟩

/-- **The element around the cilium can be moved off every compact set along the cilium.** -/
theorem exists_loop_cilium (g m : ℕ)
    {Q : Set (GluingPattern.Carrier.{0} (_root_.AGS.graphPattern g m))} (hQ : IsCompact Q) :
    ∃ (x : _) (γ : Path (basePoint (_root_.AGS.graphPattern g m)) x) (β : Path x x),
      x ∈ cilium _ ∧ (∀ y ∈ cilium _, x.down.1.1 1 ≤ y.down.1.1 1 → y ∉ Q) ∧
      (∀ t, γ t ∈ cilium _) ∧ (∀ t, β t ∉ Q) ∧
      graphClassHom _ (markedBoundaryWord g m) = Concat.mk ((γ.trans β).trans γ.symm) := by
  obtain ⟨ε', hε', hQ'⟩ := exists_disjoint_thin hQ
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min hε' (show (0 : ℝ) < 1 / 2 by norm_num))
  rw [lt_min_iff] at hlt
  let P := _root_.AGS.graphPattern g m
  let y : Ioo (0 : ℝ) 1 := ⟨ε, hε, by linarith⟩
  let y' : Ioo (0 : ℝ) 1 := ⟨1 - ε, by linarith, by linarith⟩
  obtain ⟨R, hR, hRn⟩ : ∃ R : ℝ, 1 / ε ≤ R ∧ (2 * (2 * g + m) : ℕ) ≤ R :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hR' : 1 ≤ ε * R := (div_le_iff₀' hε).1 hR
  have hR0 : 0 ≤ R := (Nat.cast_nonneg _).trans hRn
  have hword : IsEndPath ε (stripPoint P y 0) (stripPoint P y (2 * (2 * g + m) : ℕ))
      (markedBoundaryWord g m) := by
    have := isEndPath_markedBoundaryWord (P := P) hε hlt.2 y le_rfl g m id
      (FurtherTheory.AGS.foot_graphPattern g m)
    rwa [show (FreeGroup.map id : FreeGroup (Fin (2 * g + m)) →* _) = MonoidHom.id _ from
      FreeGroup.ext_hom _ _ fun i => by simp] at this
  -- the segments around the strip
  have top : ∀ x x' : ℝ, IsEndPath ε (stripPoint P y' x) (stripPoint P y' x') 1 := fun x x' =>
    .of_segment y'.2.1 y'.2.1 fun t ht => by
      have e : t.down.1.1 1 ∈ uIcc (1 - ε) (1 - ε) := coord_mem_uIcc ht.1 1
      rw [uIcc_self, mem_singleton_iff] at e
      exact Or.inl e.ge
  have side : ∀ x : ℝ, |x| = R → ∀ z z' : Ioo (0 : ℝ) 1,
      IsEndPath ε (stripPoint P z x) (stripPoint P z' x) 1 := fun x hx z z' =>
    .of_segment z.2.1 z'.2.1 fun t ht => by
      have e : t.down.1.1 0 ∈ uIcc x x := coord_mem_uIcc ht.1 0
      rw [uIcc_self, mem_singleton_iff] at e
      exact Or.inr (Or.inl (by rwa [e, hx]))
  have low : ∀ x x' : ℝ, x ≤ x' → (x' ≤ 0 ∨ (2 * (2 * g + m) : ℕ) ≤ x) →
      IsEndPath ε (stripPoint P y x) (stripPoint P y x') 1 := fun x x' hx h =>
    .of_segment y.2.1 y.2.1 fun t ht => by
      have e : t.down.1.1 0 ∈ uIcc x x' := coord_mem_uIcc ht.1 0
      have e' : t.down.1.1 1 ∈ uIcc ε ε := coord_mem_uIcc ht.1 1
      rw [uIcc_self, mem_singleton_iff] at e'
      rw [uIcc_of_le hx] at e
      refine Or.inr (Or.inr (Or.inl ⟨by rw [e']; exact hε.le, e'.le, fun k => ?_⟩))
      have h1 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      have h2 : ((k : ℕ) : ℝ) + 1 ≤ (2 * (2 * g + m) : ℕ) := by exact_mod_cast k.2
      rcases h with h | h
      exacts [Or.inl (by linarith [e.2]), Or.inr (by linarith [e.1])]
  have hR1 : |-R| = R := by rw [abs_neg, abs_of_nonneg hR0]
  have key := (((((top 0 (-R)).trans (side _ hR1 y' y) y'.2.1).trans
    (low (-R) 0 (by linarith) (Or.inl le_rfl)) y.2.1).trans hword y.2.1).trans
      (low _ R hRn (Or.inr le_rfl)) y.2.1).trans
        ((side R (abs_of_nonneg hR0) y y').trans (top R 0) y'.2.1) y.2.1
  rw [one_mul, one_mul, one_mul, mul_one, mul_one] at key
  obtain ⟨β, hβ, hw⟩ := key
  obtain ⟨γ, hγ⟩ := exists_segment_strip (a := basePoint P) (b := stripPoint P y' 0) basePoint_pos
    y'.2.1
  have hγ' : ∀ t, (γ t).down.1.1 0 = 0 ∧ 1 / 2 ≤ (γ t).down.1.1 1 := fun t => by
    have e : (γ t).down.1.1 0 ∈ uIcc (0 : ℝ) 0 := coord_mem_uIcc (hγ t).1 0
    have e' : (γ t).down.1.1 1 ∈ uIcc (1 / 2) (1 - ε) := coord_mem_uIcc (hγ t).1 1
    rw [uIcc_self, mem_singleton_iff] at e
    rw [uIcc_of_le (by linarith)] at e'
    exact ⟨e, e'.1⟩
  have hγ0 : ∀ t, 0 < (γ t).down.1.1 1 := fun t => by linarith [(hγ' t).2]
  have hthin : ∀ {t}, t ∈ thin P ε → t ∉ Q := fun ht =>
    hQ'.notMem_of_mem_left (thin_mono hlt.1.le ht)
  exact ⟨stripPoint P y' 0, γ, β, ⟨show (1 / 2 : ℝ) ≤ 1 - ε by linarith, rfl⟩,
    fun t _ ht => hthin (Or.inl ht), fun t => ⟨(hγ' t).2, (hγ' t).1⟩, fun t => hthin (hβ t),
      hw γ γ.symm hγ0 fun t => hγ0 _⟩

end DefectTQFT.AGS
