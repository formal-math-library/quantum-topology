/-
Sets which are products of a star-shaped set and a circle.
-/
import Canon.Lemmas.CassonGordon.StarFilling.Loops
import Mathlib.Analysis.Complex.Circle

/-!
# Sets which are products of a star-shaped set and a circle

An embedded star-shaped set has no cohomology of positive degree.  So an open set which is the
product of a star-shaped set and the circle has none in degree two, being covered by two arcs of
slices which meet in two pieces, and its first cohomology is read by the circle through the centre
of the star.

## Main definitions

* `CassonGordon.circleLoop Φ q`: the circle over a point.

## Main results

* `CassonGordon.mem_coboundariesOn_range_of_starConvex`: star-shaped sets.
* `CassonGordon.mem_coboundariesOn_of_circleLoop`, `CassonGordon.cocyclesOn_range_circle_le`.
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X] {Y : Type} [AddCommGroup Y] [Module ℝ Y]
  [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y] {T : Set Y}

/-- The segment from the centre of a star to its points. -/
def starSegment {q : Y} (hT : StarConvex ℝ q T) : C(unitInterval × T, T) :=
  ⟨fun p => ⟨(1 - (p.1 : ℝ)) • q + (p.1 : ℝ) • (p.2 : Y),
    hT p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)⟩, by fun_prop⟩

/-- A star-shaped set retracts to its centre. -/
theorem homotopic_const_of_starConvex {q : Y} (hT : StarConvex ℝ q T) (hq : q ∈ T) :
    (ContinuousMap.const T (⟨q, hq⟩ : T)).Homotopic (ContinuousMap.id T) :=
  ⟨{ toContinuousMap := starSegment hT
     map_zero_left := fun x => Subtype.ext (by simp [starSegment])
     map_one_left := fun x => Subtype.ext (by simp [starSegment]) }⟩

/-- **An embedded star-shaped set** has no cohomology of positive degree. -/
theorem mem_coboundariesOn_range_of_starConvex (Ψ : C(T, X)) (hΨ : IsEmbedding Ψ) {q : Y}
    (hT : StarConvex ℝ q T) (hq : q ∈ T) {k : ℕ} {η : singularCochain X ℚ (k + 1)}
    (hη : η ∈ cocyclesOn (range Ψ) (k + 1)) : η ∈ coboundariesOn (range Ψ) (k + 1) := by
  let e := hΨ.toHomeomorph
  have h := (homotopic_const_of_starConvex hT hq).comp
    (ContinuousMap.Homotopic.refl (e.symm : C(range Ψ, T)))
  have h' := (ContinuousMap.Homotopic.refl (e : C(T, range Ψ))).comp h
  refine mem_coboundariesOn_of_homotopic_id (x := e ⟨q, hq⟩) ?_ hη
  convert h' using 1
  · exact ContinuousMap.ext fun _ => rfl
  · exact ContinuousMap.ext fun y => (e.apply_symm_apply y).symm

/-- The circle over a point. -/
def circleLoop (Φ : C(T × Circle, X)) (q : T) : C(Circle, X) :=
  Φ.comp ((ContinuousMap.const Circle q).prodMk (ContinuousMap.id Circle))

omit [AddCommGroup Y] [Module ℝ Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y] in
/-- The circle over a point lies in the product. -/
theorem circleLoop_mem (Φ : C(T × Circle, X)) (q : T) (z : Circle) :
    circleLoop Φ q z ∈ range Φ := mem_range_self _

/-- **The first cohomology of the product is read by the circle.** -/
theorem mem_coboundariesOn_of_circleLoop (Φ : C(T × Circle, X)) (hΦ : IsEmbedding Φ) {q : T}
    (hT : StarConvex ℝ (q : Y) T) {η : singularCochain X ℚ 1}
    (hη : η ∈ cocyclesOn (range Φ) 1) (h0 : loopValue (circleLoop Φ q) η = 0) :
    η ∈ coboundariesOn (range Φ) 1 := by
  let e := hΦ.toHomeomorph
  refine mem_coboundariesOn_of_loopValue_eq_zero (circleLoop Φ q) (circleLoop_mem Φ q)
    ((⟨Prod.snd, continuous_snd⟩ : C(T × Circle, Circle)).comp (e.symm : C(range Φ, T × Circle)))
    ?_ hη h0
  refine ⟨{
    toFun := fun p => e (starSegment hT (p.1, (e.symm p.2).1), (e.symm p.2).2)
    continuous_toFun := by fun_prop
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }⟩
  · refine Subtype.ext (congrArg Φ (Prod.ext (Subtype.ext ?_) rfl))
    show (1 - ((0 : unitInterval) : ℝ)) • (q : Y) + ((0 : unitInterval) : ℝ) • _ = (q : Y)
    simp
  · have h1 : ∀ x : T, starSegment hT (1, x) = x := fun x => Subtype.ext (by simp [starSegment])
    show e (starSegment hT (1, (e.symm y).1), (e.symm y).2) = y
    rw [h1]
    exact e.apply_symm_apply y

omit [AddCommGroup Y] [Module ℝ Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y] in
/-- Circles over points in one path component have the same values. -/
theorem loopValue_circleLoop_eq (Φ : C(T × Circle, X)) {q q' : T} (h : Joined q q')
    {η : singularCochain X ℚ 1} (hη : η ∈ cocyclesOn (range Φ) 1) :
    loopValue (circleLoop Φ q) η = loopValue (circleLoop Φ q') η :=
  loopValue_eq_of_homotopic (circleLoop_mem Φ q) (circleLoop_mem Φ q')
    ⟨{ toFun := fun p => ⟨Φ (h.somePath p.1, p.2), mem_range_self _⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun z => Subtype.ext (by simp [circleLoop, mapInto])
       map_one_left := fun z => Subtype.ext (by simp [circleLoop, mapInto]) }⟩ hη

/-- A loop at one height has value zero. -/
theorem loopValue_const_height (Φ : C(T × Circle, X)) {q : T} (hT : StarConvex ℝ (q : Y) T)
    (f : C(Circle, T)) (a : Circle) {η : singularCochain X ℚ 1}
    (hη : η ∈ cocyclesOn (range Φ) 1) :
    loopValue (Φ.comp (f.prodMk (ContinuousMap.const Circle a))) η = 0 := by
  have hc : ∀ z, (Φ.comp (ContinuousMap.const Circle (q, a))) z ∈ range Φ := fun z =>
    mem_range_self _
  rw [← loopValue_eq_of_homotopic hc (fun z => mem_range_self _)
    ⟨{ toFun := fun p => ⟨Φ (starSegment hT (p.1, f p.2), a), mem_range_self _⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun z => Subtype.ext (congrArg Φ (Prod.ext (Subtype.ext
         (by simp [starSegment])) rfl))
       map_one_left := fun z => by
         have h1 : starSegment hT (1, f z) = f z := Subtype.ext (by simp [starSegment])
         refine Subtype.ext ?_
         show Φ (starSegment hT (1, f z), a) = Φ (f z, a)
         rw [h1] }⟩ hη]
  have h := loopValue_zpow _ hc 0 hη
  rw [Int.cast_zero, zero_mul, show (Φ.comp (ContinuousMap.const Circle (q, a))).comp
    (Circle.zpowMap 0) = Φ.comp (ContinuousMap.const Circle (q, a)) from rfl] at h
  exact h

/-- The slice of the product over an arc of the circle. -/
def arcSlice (Φ : C(T × Circle, X)) (a b : ℝ) : C(↥(T ×ˢ Ioo a b : Set (Y × ℝ)), X) :=
  Φ.comp ⟨fun p => (⟨p.1.1, p.2.1⟩, Circle.exp p.1.2), by fun_prop⟩

omit [AddCommGroup Y] [Module ℝ Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y] in
/-- A slice over an arc of length at most one turn is openly embedded. -/
theorem isOpenEmbedding_arcSlice {Φ : C(T × Circle, X)} (hΦ : IsOpenEmbedding Φ) {a b : ℝ}
    (hab : b - a ≤ 2 * Real.pi) : IsOpenEmbedding (arcSlice Φ a b) := by
  refine hΦ.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop)
    (fun p p' e => ?_) ?_)
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd e)
    obtain ⟨h1, h2⟩ := p.2.2
    obtain ⟨h3, h4⟩ := p'.2.2
    have hm0 : m = 0 := by
      by_contra h
      rcases Int.ne_iff_lt_or_gt.1 h with h | h
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 h
        nlinarith [Real.two_pi_pos]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith [Real.two_pi_pos]
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact Subtype.ext (Prod.ext (congrArg (fun x : T × Circle => (x.1 : Y)) e) hm)
  · have hincl : IsOpenMap fun p : ↥(T ×ˢ Ioo a b : Set (Y × ℝ)) =>
        ((⟨p.1.1, p.2.1⟩ : T), p.1.2) :=
      (Homeomorph.Set.prod T (Ioo a b)).isOpenMap |> fun h =>
        ((IsOpenMap.id).prodMap isOpen_Ioo.isOpenMap_subtype_val).comp h
    exact (IsOpenMap.id.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp hincl

omit [AddCommGroup Y] [Module ℝ Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y] in
/-- The range of a slice. -/
theorem mem_range_arcSlice {Φ : C(T × Circle, X)} {a b : ℝ} {y : X} :
    y ∈ range (arcSlice Φ a b) ↔ ∃ x : T, ∃ θ ∈ Ioo a b, Φ (x, Circle.exp θ) = y :=
  ⟨fun ⟨p, e⟩ => ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2, e⟩,
    fun ⟨x, θ, hθ, e⟩ => ⟨⟨(x.1, θ), x.2, hθ⟩, e⟩⟩

/-- A slice has no cohomology of positive degree. -/
theorem mem_coboundariesOn_range_arcSlice {Φ : C(T × Circle, X)} (hΦ : IsOpenEmbedding Φ) {q : T}
    (hT : StarConvex ℝ (q : Y) T) {a b : ℝ} (hlt : a < b) (hab : b - a ≤ 2 * Real.pi) {k : ℕ}
    {η : singularCochain X ℚ (k + 1)} (hη : η ∈ cocyclesOn (range (arcSlice Φ a b)) (k + 1)) :
    η ∈ coboundariesOn (range (arcSlice Φ a b)) (k + 1) :=
  mem_coboundariesOn_range_of_starConvex _ (isOpenEmbedding_arcSlice hΦ hab).isEmbedding
    (hT.prod ((convex_Ioo a b).starConvex (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Ioo a b)))
    ⟨q.2, by linarith, by linarith⟩ hη

/-- Every point of the circle is an angle in a half open turn. -/
theorem exists_exp_eq_of_mem_Ico (a : ℝ) (z : Circle) :
    ∃ θ ∈ Ico a (a + 2 * Real.pi), Circle.exp θ = z := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  exact ⟨_, toIcoMod_mem_Ico Real.two_pi_pos a s, by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.exp_sub, Circle.exp_int_mul_two_pi,
      div_one]⟩

/-- **The product has no second cohomology.** -/
theorem cocyclesOn_range_circle_le {Φ : C(T × Circle, X)} (hΦ : IsOpenEmbedding Φ) {q : T}
    (hT : StarConvex ℝ (q : Y) T) : cocyclesOn (range Φ) 2 ≤ coboundariesOn (range Φ) 2 := by
  have hπ := Real.pi_pos
  have hopen : ∀ a b : ℝ, b - a ≤ 2 * Real.pi → IsOpen (range (arcSlice Φ a b)) := fun a b h =>
    (isOpenEmbedding_arcSlice hΦ h).isOpen_range
  have hcover : range (arcSlice Φ (-Real.pi) Real.pi) ∪ range (arcSlice Φ 0 (2 * Real.pi)) =
      range Φ := by
    refine subset_antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨p, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨p, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨⟨x, z⟩, rfl⟩
      obtain ⟨θ, ⟨h1, h2⟩, rfl⟩ := exists_exp_eq_of_mem_Ico 0 z
      rcases h1.eq_or_lt with rfl | h1
      · exact Or.inl (mem_range_arcSlice.2 ⟨x, 0, ⟨by linarith, hπ⟩, rfl⟩)
      · exact Or.inr (mem_range_arcSlice.2 ⟨x, θ, ⟨h1, by linarith⟩, rfl⟩)
  rw [← hcover]
  refine cocyclesOn_union_le (hopen _ _ (by linarith)) (hopen _ _ (by linarith))
    (fun η hη => mem_coboundariesOn_range_arcSlice hΦ hT (by linarith) (by linarith) hη)
    (fun η hη => mem_coboundariesOn_range_arcSlice hΦ hT (by linarith) (by linarith) hη)
    fun η hη => ?_
  have hinter : range (arcSlice Φ (-Real.pi) Real.pi) ∩ range (arcSlice Φ 0 (2 * Real.pi)) ⊆
      range (arcSlice Φ 0 Real.pi) ∪ range (arcSlice Φ Real.pi (2 * Real.pi)) := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨x, θ, hθ, rfl⟩ := mem_range_arcSlice.1 hy
    obtain ⟨x', θ', hθ', e⟩ := mem_range_arcSlice.1 hy'
    rcases lt_trichotomy θ' Real.pi with h | h | h
    · exact Or.inl (mem_range_arcSlice.2 ⟨x', θ', ⟨hθ'.1, h⟩, e⟩)
    · exfalso
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd (hΦ.injective e))
      have h1 : (0 : ℝ) < (m : ℝ) := by nlinarith [hθ.2, h]
      have h2 : (m : ℝ) < 1 := by nlinarith [hθ.1, h]
      have h1' : (0 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
    · exact Or.inr (mem_range_arcSlice.2 ⟨x', θ', ⟨h, hθ'.2⟩, e⟩)
  have hsub : range (arcSlice Φ 0 Real.pi) ∪ range (arcSlice Φ Real.pi (2 * Real.pi)) ⊆
      range (arcSlice Φ (-Real.pi) Real.pi) ∩ range (arcSlice Φ 0 (2 * Real.pi)) := by
    rintro y (hy | hy) <;> obtain ⟨x, θ, hθ, rfl⟩ := mem_range_arcSlice.1 hy
    · exact ⟨mem_range_arcSlice.2 ⟨x, θ, ⟨by linarith [hθ.1], hθ.2⟩, rfl⟩,
        mem_range_arcSlice.2 ⟨x, θ, ⟨hθ.1, by linarith [hθ.2]⟩, rfl⟩⟩
    · refine ⟨mem_range_arcSlice.2 ⟨x, θ - 2 * Real.pi, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
        by rw [Circle.exp_sub, Circle.exp_two_pi, div_one]⟩,
        mem_range_arcSlice.2 ⟨x, θ, ⟨by linarith [hθ.1], hθ.2⟩, rfl⟩⟩
  rw [hinter.antisymm hsub] at hη ⊢
  obtain ⟨a, ha⟩ := mem_coboundariesOn_succ.1 (mem_coboundariesOn_range_arcSlice hΦ hT hπ
    (by linarith) (cocyclesOn_anti subset_union_left 1 hη))
  obtain ⟨b, hb⟩ := mem_coboundariesOn_succ.1 (mem_coboundariesOn_range_arcSlice hΦ hT
    (by linarith) (by linarith) (cocyclesOn_anti subset_union_right 1 hη))
  obtain ⟨c, hc, -, -⟩ := exists_primitive_union (hopen _ _ (by linarith)) (hopen _ _ (by linarith))
    hη ha hb fun σ hσ => by
      exfalso
      obtain ⟨h1, h2⟩ := hσ (stdSimplex.vertex 0)
      obtain ⟨x, θ, hθ, e1⟩ := mem_range_arcSlice.1 h1
      obtain ⟨x', θ', hθ', e2⟩ := mem_range_arcSlice.1 h2
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd (hΦ.injective (e1.trans e2.symm)))
      have h1 : (-1 : ℝ) < (m : ℝ) := by nlinarith [hθ.1, hθ'.2]
      have h2 : (m : ℝ) < 0 := by nlinarith [hθ.2, hθ'.1]
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (0 : ℤ) := by exact_mod_cast h2
      omega
  exact mem_coboundariesOn_succ.2 ⟨c, hc⟩

end CassonGordon
