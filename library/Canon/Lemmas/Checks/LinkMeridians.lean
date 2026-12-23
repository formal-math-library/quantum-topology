import Canon.Lemmas.BranchedCover.FlatChartShrink
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.BranchedCover.TubeMeridian

/-!
# The disc of a meridian does not matter

A meridian is the boundary of a disc which a flat chart of the branch set puts across it, carried
to the base point. The boundaries of two such discs about the same point of the branch set are
freely homotopic in the complement, up to sense. Hence the meridians of a link with a tubular
neighbourhood are, up to sense, the boundaries of the discs of the tube.
-/

open Set Topology unitInterval
open scoped Manifold

noncomputable section

namespace Checks.LinkMeridians

/-- The complement of the axis of `ℂ × ℝ`. -/
abbrev OffAxis : Type := {q : ℂ × ℝ // q.1 ≠ 0}

/-- The unit circle about the axis. -/
def around : C(Circle, OffAxis) :=
  ⟨fun z => ⟨(z, 0), z.coe_ne_zero⟩, by fun_prop⟩

/-- The direction in which a point is seen from the axis. -/
def direction : C(OffAxis, Circle) :=
  Circle.ofNonzero.comp ⟨fun q => ⟨q.1.1, q.2⟩, by fun_prop⟩

/-- Every family of points off the axis can be pushed onto the unit circle about it. -/
theorem homotopic_around {Y : Type*} [TopologicalSpace Y] (f : C(Y, OffAxis)) :
    f.Homotopic (around.comp (direction.comp f)) := by
  have hn (y : Y) : ‖(f y).1.1‖ ≠ 0 := norm_ne_zero_iff.2 (f y).2
  refine ⟨⟨⟨fun p => ⟨(((1 - p.1 + p.1 / ‖(f p.2).1.1‖ : ℝ) : ℂ) * (f p.2).1.1,
    (1 - p.1) * (f p.2).1.2), ?_⟩, ?_⟩, fun y => ?_, fun y => ?_⟩⟩
  · refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) (f p.2).2
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have h2 := norm_pos_iff.2 (f p.2).2
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1) (div_pos h h2)
  · have : Continuous fun p : I × Y => (p.1 : ℝ) / ‖(f p.2).1.1‖ :=
      .div (by fun_prop) (by fun_prop) fun p => hn p.2
    fun_prop
  · simp
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((1 - 1 + 1 / ‖(f y).1.1‖ : ℝ) : ℂ) * (f y).1.1 = (f y).1.1 / ‖(f y).1.1‖
      simp [div_eq_inv_mul]
    · simp [around]

/-- An open embedding of `ℂ × ℝ` in itself which keeps the axis carries the unit circle about the
axis to itself, up to sense and homotopy off the axis. -/
theorem homotopic_or_of_isOpenEmbedding {φ : ℂ × ℝ → ℂ × ℝ} (hφ : IsOpenEmbedding φ)
    (h : ∀ q, (φ q).1 = 0 ↔ q.1 = 0) {c : C(Circle, OffAxis)}
    (hc : ∀ z : Circle, (c z).1 = φ (z, 0)) :
    c.Homotopic around ∨ c.Homotopic (around.comp Circle.invMap) := by
  let Φ : C(OffAxis, OffAxis) := ⟨fun q => ⟨φ q.1, fun h' => q.2 ((h q.1).1 h')⟩,
    (hφ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcΦ : c = Φ.comp around := by
    ext1 z
    exact Subtype.ext (hc z)
  -- a small circle about the axis in the image
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hφ.isOpen_range (φ (0, 0)) (mem_range_self _)
  have h0 : (φ (0, 0)).1 = 0 := (h (0, 0)).2 rfl
  let s : C(Circle, ℂ × ℝ) := ⟨fun z => ((r / 2 : ℝ) * z, (φ (0, 0)).2), by fun_prop⟩
  have hs (z : Circle) : s z ∈ range φ := hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, h0]
    simp [s, abs_of_pos hr, hr, Circle.norm_coe]
  let e := hφ.isEmbedding.toHomeomorph
  have he (z : Circle) : φ (e.symm ⟨s z, hs z⟩) = s z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨s z, hs z⟩)
  have hs0 (z : Circle) : (s z).1 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) z.coe_ne_zero
  let d : C(Circle, OffAxis) := ⟨fun z => ⟨e.symm ⟨s z, hs z⟩, fun h' => hs0 z <| by
      rw [← he, h]
      exact h'⟩,
    (e.symm.continuous.comp (s.continuous.subtype_mk hs)).subtype_mk _⟩
  have hd : (direction.comp Φ).comp d = .id Circle := by
    ext1 z
    refine Circle.ext ?_
    show ((φ (e.symm ⟨s z, hs z⟩)).1 : ℂ) / ‖(φ (e.symm ⟨s z, hs z⟩)).1‖ = z
    rw [he]
    have hr' : (r : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') two_ne_zero
    simp [s, abs_of_pos hr, Circle.norm_coe, mul_div_cancel_left₀ _ hr']
  have hdeg : Circle.degree (direction.comp c) * Circle.degree (direction.comp d) = 1 := by
    rw [← Circle.degree_comp, ← Circle.degree_id, ← hd]
    refine Circle.degree_eq_of_homotopic ?_
    rw [hcΦ]
    exact (ContinuousMap.Homotopic.refl (direction.comp Φ)).comp (homotopic_around d).symm
  have key := homotopic_around c
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdeg with h1 | h1
  · refine .inl (key.trans ?_)
    exact (ContinuousMap.Homotopic.refl around).comp
      (Circle.homotopic_of_degree_eq (g := .id Circle) (by rw [h1, Circle.degree_id]))
  · refine .inr (key.trans ((ContinuousMap.Homotopic.refl around).comp
      (Circle.homotopic_of_degree_eq ?_)))
    rw [h1, ← Circle.degree_zpow (-1)]
    congr 1
    ext1 z
    simp

variable {X : Type*} [TopologicalSpace X] {B : Set X} {e e' : OpenPartialHomeomorph X (ℂ × ℝ)}

/-- The complement of the axis, read in a chart which straightens `B`. -/
def ofChart (ht : e.target = univ) (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0) :
    C(OffAxis, ↥Bᶜ) where
  toFun q := ⟨e.symm q.1, fun h => q.2 <| by
    rwa [hB _ (e.map_target (ht ▸ mem_univ q.1)), e.right_inv (ht ▸ mem_univ q.1)] at h⟩
  continuous_toFun :=
    ((continuousOn_univ.1 (ht ▸ e.continuousOn_symm)).comp continuous_subtype_val).subtype_mk _

/-- If the chart `g` lies within the chart `e`, then the unit circles about `B` in the two charts
are freely homotopic off `B`, up to sense. -/
theorem homotopic_or_of_subset (ht : e.target = univ) (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0)
    {g : OpenPartialHomeomorph (ℂ × ℝ) X} (hg : g.source = univ) (hge : ∀ q, g q ∈ e.source)
    (hgB : ∀ q, g q ∈ B ↔ q.1 = 0) {d : C(Circle, ↥Bᶜ)} (hd : ∀ z : Circle, (d z : X) = g (z, 0)) :
    d.Homotopic ((ofChart ht hB).comp around) ∨
      d.Homotopic (((ofChart ht hB).comp around).comp Circle.invMap) := by
  have hφ : IsOpenEmbedding (g.trans e) := (g.trans e).isOpenEmbedding <| by
    rw [g.trans_source, hg, univ_inter]
    exact eq_univ_of_forall hge
  have h (q : ℂ × ℝ) : (g.trans e q).1 = 0 ↔ q.1 = 0 := (hB _ (hge q)).symm.trans (hgB q)
  let u : C(Circle, OffAxis) := ⟨fun z => ⟨g.trans e (z, 0), fun h' => z.coe_ne_zero ((h _).1 h')⟩,
    (hφ.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hu : (ofChart ht hB).comp u = d := by
    ext1 z
    exact Subtype.ext ((e.left_inv (hge _)).trans (hd z).symm)
  have key {v : C(Circle, OffAxis)} (hv : u.Homotopic v) : d.Homotopic ((ofChart ht hB).comp v) :=
    hu ▸ (ContinuousMap.Homotopic.refl _).comp hv
  exact (homotopic_or_of_isOpenEmbedding hφ h fun z => rfl).imp key key

/-- **The disc does not matter.** The boundaries of two discs which flat charts about the same point
of `B` put across `B` are freely homotopic off `B`, up to sense. -/
theorem homotopic_or (ht : e.target = univ) (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0)
    (ht' : e'.target = univ) (hB' : ∀ z ∈ e'.source, z ∈ B ↔ (e' z).1 = 0) {b : X} (hb : b ∈ B)
    (he : b ∈ e.source) (he' : b ∈ e'.source) :
    ((ofChart ht hB).comp around).Homotopic ((ofChart ht' hB').comp around) ∨
      ((ofChart ht hB).comp around).Homotopic
        (((ofChart ht' hB').comp around).comp Circle.invMap) := by
  let W : TopologicalSpace.Opens X := ⟨_, e.open_source.inter e'.open_source⟩
  let j := W.openPartialHomeomorphSubtypeCoe ⟨⟨b, he, he'⟩⟩
  obtain ⟨a, -, hat, haB⟩ := (j.trans e).exists_univ_of_straighten (B := j ⁻¹' B)
    (fun z hz => hB _ z.2.1) (b := ⟨b, he, he'⟩) (by simp [j, he]) hb
  let g := a.symm.trans j
  have hg : g.source = univ := by simp [g, j, hat]
  have hgB (q : ℂ × ℝ) : g q ∈ B ↔ q.1 = 0 :=
    (haB _ (a.map_target (hat ▸ mem_univ q))).trans (by rw [a.right_inv (hat ▸ mem_univ q)])
  let d : C(Circle, ↥Bᶜ) := ⟨fun z => ⟨g (z, 0), fun h => z.coe_ne_zero ((hgB _).1 h)⟩,
    ((continuousOn_univ.1 (hg ▸ g.continuousOn)).comp (by fun_prop)).subtype_mk _⟩
  have h2 := homotopic_or_of_subset ht' hB' hg (fun q => (a.symm q).2.2) hgB (d := d) fun z => rfl
  have inv {f f' : C(Circle, ↥Bᶜ)} (h : f.Homotopic (f'.comp Circle.invMap)) :
      (f.comp Circle.invMap).Homotopic f' := by
    convert h.comp (.refl Circle.invMap) using 1
    ext1 z
    simp
  rcases homotopic_or_of_subset ht hB hg (fun q => (a.symm q).2.1) hgB (d := d) fun z => rfl
    with h1 | h1
  · exact h2.imp h1.symm.trans h1.symm.trans
  · have h3 := (inv h1).symm
    rcases h2 with h2 | h2
    · exact .inr (h3.trans (h2.comp (.refl _)))
    · exact .inl (h3.trans (inv h2))

section Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- A tube of a link gives charts onto `ℂ × ℝ` which straighten the link and put the discs of the
tube across it. -/
theorem exists_chart (T : Knot.Tube L) (i : Fin n) (t : ℝ) :
    ∃ e : OpenPartialHomeomorph M (ℂ × ℝ), e.target = univ ∧
      (∀ z ∈ e.source, z ∈ L.carrier ↔ (e z).1 = 0) ∧ ∀ w : ℂ, e.symm (w, 0) = T i (t, w) := by
  let f : ℂ × ℝ → M := fun q => T i (t + 2 * Real.arctan q.2, q.1)
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap ?_ (fun a b h => ?_) ?_
    · exact (T.contMDiff i).continuous.comp (by fun_prop)
    · obtain ⟨-, hw, k, hk⟩ := T.injective h
      have ha := Real.arctan_mem_Ioo a.2
      have hb := Real.arctan_mem_Ioo b.2
      have hk' : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [Real.pi_pos, ha.1, ha.2, hb.1, hb.2]
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk')
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact Prod.ext hw (Real.arctan_injective (by linarith))
    · exact (T.isOpenMap i).comp (((isOpenMap_add_two_mul_arctan t).prodMap .id).comp
        (Homeomorph.prodComm ℂ ℝ).isOpenMap)
  refine ⟨(hf.toOpenPartialHomeomorph f).symm, rfl, ?_, fun w => ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    rw [show (hf.toOpenPartialHomeomorph f).symm (f q) = q from
      (hf.toOpenPartialHomeomorph f).left_inv (mem_univ q)]
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, t + 2 * Real.arctan q.2, ?_⟩⟩
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      exact (T.injective ((T.core j s).trans hs)).2.1.symm
    · rw [← T.core, ← h]
  · show f (w, 0) = _
    simp [f]

open FundamentalGroup in
/-- **The meridians of a link.** In the complement of a link with the tube `T`, an element of the
fundamental group is a meridian exactly if it or its inverse is the class of the boundary of a disc
of the tube, carried to the base point along a path. -/
theorem isMeridianAt_iff (T : Knot.Tube L) {x : ↥L.carrierᶜ} {g : FundamentalGroup ↥L.carrierᶜ x} :
    IsMeridianAt L.carrier g ↔ ∃ (i : Fin n) (t : ℝ) (c : C(Circle, ↥L.carrierᶜ)),
      (∀ z : Circle, (c z : M) = T i (t, z)) ∧ (RepresentsLoop g c ∨ RepresentsLoop g⁻¹ c) := by
  constructor
  · rintro ⟨e, y, m, γ, ht, hB, hm, rfl⟩
    have hc := (representsLoop_mulEquivOfPath_iff γ).2 <|
      representsLoop_fromPath m ((ofChart ht hB).comp around) fun t => Subtype.ext <| by
        rw [hm]
        show e.symm (Circle.exp (2 * Real.pi * t), 0) = _
        simp
    have hs : e.symm (0, 0) ∈ e.source := e.map_target (ht ▸ mem_univ _)
    have hb : e.symm (0, 0) ∈ L.carrier := (hB _ hs).2 (by rw [e.right_inv (ht ▸ mem_univ _)])
    obtain ⟨i, t, hi⟩ := mem_iUnion.1 hb
    obtain ⟨e', ht', hB', he'⟩ := exists_chart T i t
    have hs' : e.symm (0, 0) ∈ e'.source := by
      rw [← hi, ← T.core, ← he']
      exact e'.map_target (ht' ▸ mem_univ _)
    refine ⟨i, t, (ofChart ht' hB').comp around, fun z => he' z,
      (homotopic_or ht hB ht' hB' hb hs hs').imp hc.of_homotopic fun h => ?_⟩
    exact (hc.of_homotopic h).inv fun z => by simp
  · rintro ⟨i, t, c, hc, h⟩
    have key {g : FundamentalGroup ↥L.carrierᶜ x} (h : RepresentsLoop g c) :
        IsMeridianAt L.carrier g := by
      obtain ⟨q, hq⟩ := h
      obtain ⟨e, ht, hB, he⟩ := exists_chart T i t
      have hm : IsMeridianAt L.carrier (fundamentalGroupMulEquivOfPath q g) := by
        rw [hq]
        refine ⟨e, _, circleLoop c, .refl _, ht, hB, fun s => ?_,
          fundamentalGroupMulEquivOfPath_refl _⟩
        rw [he]
        show (c (Circle.exp (2 * Real.pi * s)) : M) = _
        simp [hc]
      simpa [fundamentalGroupMulEquivOfPath_symm_apply] using hm.map_path q.symm
    exact h.elim key fun h => inv_inv g ▸ (key h).inv

end Link

end Checks.LinkMeridians
