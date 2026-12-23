/-
Parallel circles on a torus do not split a simply connected space.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Lemmas.Topology.BruschlinskySurgery
import Canon.Lemmas.Topology.BruschlinskyUnion
import Mathlib.Topology.TietzeExtension

/-!
# Parallel circles of the Heegaard torus

A map of the torus of two angles to the circle with degree zero on a meridian and on a longitude
has a logarithm.  Hence a splitting of genus one of a simply connected space has no two discs, one
in each solid torus, whose boundaries are parallel circles of the torus: the angle across the
circles would extend over both solid tori to a map of the whole space without logarithm.

## Main results

* `FloerAnalysis.ParallelCircles.isNull_of_isNull_axes`: maps of the torus to the circle.
* `FloerAnalysis.ParallelCircles.false_of_discs`: no parallel circles bound on both sides.
-/

open Set Topology Bruschlinsky HeegaardFloer
open scoped Real

namespace FloerAnalysis.ParallelCircles

/-- The meridian through the origin. -/
noncomputable def meridian : C(Circle, AngleTorus) :=
  ⟨fun u => AngleTorus.mk u 1, AngleTorus.continuous_mk continuous_id continuous_const⟩

/-- The longitude at the angle of `c`. -/
noncomputable def longitude (c : Circle) : C(Circle, AngleTorus) :=
  ⟨fun v => AngleTorus.mk c v, AngleTorus.continuous_mk continuous_const continuous_id⟩

/-- All longitudes are homotopic. -/
theorem homotopic_longitude (c : Circle) : (longitude 1).Homotopic (longitude c) :=
  ⟨{ toFun := fun p => AngleTorus.mk (Circle.exp ((p.1 : ℝ) * (c : ℂ).arg)) p.2
     continuous_toFun := AngleTorus.continuous_mk
       (Circle.exp.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul_const _))
       continuous_snd
     map_zero_left := fun v => by simp [longitude]
     map_one_left := fun v => by simp [longitude, Circle.exp_arg] }⟩

/-- A map of the torus to the circle with logarithms on a meridian and on a longitude has a
logarithm. -/
theorem isNull_of_isNull_axes (u : C(AngleTorus, Circle)) (hm : IsNull (u.comp meridian))
    (hl : IsNull (u.comp (longitude 1))) : IsNull u := by
  obtain ⟨A, hA⟩ := hm
  obtain ⟨B, hB⟩ := hl
  simp only [ContinuousMap.comp_apply] at hA hB
  let π₂ : C(ℝ × ℝ, AngleTorus) :=
    ⟨fun x => AngleTorus.mk (Circle.exp x.1) (Circle.exp x.2), AngleTorus.continuous_mk
      (Circle.exp.continuous.comp continuous_fst) (Circle.exp.continuous.comp continuous_snd)⟩
  obtain ⟨F, hF⟩ := isNull_of_contractibleSpace (u.comp π₂)
  have hF' : ∀ x, u (π₂ x) = Circle.exp (F x) := hF
  have shift : ∀ (a b : ℝ), Circle.exp a = 1 → Circle.exp b = 1 →
      ∀ x y, F (x.1 + a, x.2 + b) - F x = F (y.1 + a, y.2 + b) - F y := fun a b ha hb x y => by
    obtain ⟨k, -, hk⟩ := exists_sub_eq_of_isPreconnected isPreconnected_univ
      (F := fun x : ℝ × ℝ => F (x.1 + a, x.2 + b)) (G := fun x => F x) (by fun_prop)
      (by fun_prop) fun z _ => by
        rw [← hF', ← hF']
        simp [π₂, Circle.exp_add, ha, hb]
    exact (hk x (mem_univ _)).trans (hk y (mem_univ _)).symm
  obtain ⟨a₀, -, ha₀⟩ := exists_sub_eq_of_isPreconnected isPreconnected_univ
    (F := fun t : ℝ => F (t, 0)) (G := fun t => A (Circle.exp t)) (by fun_prop) (by fun_prop)
    fun t _ => by rw [← hF', ← hA]; simp [π₂, meridian]
  obtain ⟨b₀, -, hb₀⟩ := exists_sub_eq_of_isPreconnected isPreconnected_univ
    (F := fun t : ℝ => F (0, t)) (G := fun t => B (Circle.exp t)) (by fun_prop) (by fun_prop)
    fun t _ => by rw [← hF', ← hB]; simp [π₂, longitude]
  have per1 : ∀ (a : ℝ), Circle.exp a = 1 → ∀ x : ℝ × ℝ, F (x.1 + a, x.2) = F x := fun a ha x => by
    have h := shift a 0 ha Circle.exp_zero x (0, 0)
    have h1 := ha₀ a (mem_univ _)
    have h2 := ha₀ 0 (mem_univ _)
    simp only [add_zero, zero_add, ha, Circle.exp_zero] at h h1 h2
    linarith
  have per2 : ∀ (b : ℝ), Circle.exp b = 1 → ∀ x : ℝ × ℝ, F (x.1, x.2 + b) = F x := fun b hb x => by
    have h := shift 0 b Circle.exp_zero hb x (0, 0)
    have h1 := hb₀ b (mem_univ _)
    have h2 := hb₀ 0 (mem_univ _)
    simp only [add_zero, zero_add, hb, Circle.exp_zero] at h h1 h2
    linarith
  let G : AngleTorus → ℝ := fun q => F ((q.1 : ℂ).arg, (q.2 : ℂ).arg)
  have hGπ : G ∘ π₂ = F := funext fun x => by
    have ha : Circle.exp ((π₂ x).1 : ℂ).arg = Circle.exp x.1 := Circle.exp_arg _
    have hb : Circle.exp ((π₂ x).2 : ℂ).arg = Circle.exp x.2 := Circle.exp_arg _
    have h1 := per1 (((π₂ x).1 : ℂ).arg - x.1) (by rw [Circle.exp_sub, ha, div_self']) x
    have h2 := per2 (((π₂ x).2 : ℂ).arg - x.2) (by rw [Circle.exp_sub, hb, div_self'])
      (((π₂ x).1 : ℂ).arg, x.2)
    simp only [add_sub_cancel] at h1 h2
    exact h2.trans h1
  have hq : IsQuotientMap π₂ := by
    refine IsOpenMap.isQuotientMap ?_ π₂.continuous fun q =>
      ⟨((q.1 : ℂ).arg, (q.2 : ℂ).arg), Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩
    exact (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap :)
  refine ⟨⟨G, hq.continuous_iff.2 (hGπ ▸ F.continuous)⟩, fun q => ?_⟩
  have h := hF' ((q.1 : ℂ).arg, (q.2 : ℂ).arg)
  rwa [show π₂ ((q.1 : ℂ).arg, (q.2 : ℂ).arg) = q from
    Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)] at h

variable {M : Type*} [TopologicalSpace M] [T2Space M] {H K : Set M} {ι : AngleTorus → M}

/-- If a longitude of a Heegaard torus bounds a disc in a solid torus, some map of this solid
torus to the circle has degree zero on the longitudes and another degree on the meridians. -/
theorem exists_circleMap (h : Manifold3.IsHeegaardSplitting 1 H K) (hι : IsEmbedding ι)
    (hr : range ι = H ∩ K) {c : Circle} {D : Metric.closedBall (0 : ℂ) 1 → M}
    (hD : Continuous D) (hDH : range D ⊆ H)
    (hDc : ∀ (z : Metric.closedBall (0 : ℂ) 1) (v : Circle), (z : ℂ) = v →
      D z = ι (AngleTorus.mk c v)) :
    ∃ (j : C(AngleTorus, ↥H)) (q : C(↥H, Circle)), (∀ x, (j x : M) = ι x) ∧
      IsNull ((q.comp j).comp (longitude 1)) ∧ ¬ IsNull ((q.comp j).comp meridian) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  obtain ⟨f, hf⟩ := Manifold3.exists_homeomorph_handlebody_one
  let E := e.trans f
  have hsub : ∀ x, ι x ∈ H := fun x => (hr ▸ mem_range_self x : ι x ∈ H ∩ K).1
  let j : C(AngleTorus, ↥H) := ⟨fun x => ⟨ι x, hsub x⟩, hι.continuous.subtype_mk _⟩
  let q : C(↥H, Circle) := ⟨fun x => (E x).2, continuous_snd.comp E.continuous⟩
  have hlong : IsNull ((q.comp j).comp (longitude 1)) := by
    rw [isNull_iff_of_homotopic
      ((ContinuousMap.Homotopic.refl (q.comp j)).comp (homotopic_longitude c))]
    let d : C(Metric.closedBall (0 : ℂ) 1, ↥H) :=
      ⟨fun z => ⟨D z, hDH (mem_range_self z)⟩, hD.subtype_mk _⟩
    let b : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
      ⟨fun v => ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩,
        continuous_subtype_val.subtype_mk _⟩
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    have hcomp : (q.comp j).comp (longitude c) = (q.comp d).comp b :=
      ContinuousMap.ext fun v => congrArg q (Subtype.ext (hDc (b v) v rfl).symm)
    rw [hcomp]
    exact (isNull_of_contractibleSpace (q.comp d)).comp b
  refine ⟨j, q, fun _ => rfl, hlong, fun hmer => ?_⟩
  have hnull := isNull_of_isNull_axes _ hmer hlong
  let γ : C(Circle, ↥H) :=
    ⟨fun v => E.symm (⟨1, by simp⟩, v), E.symm.continuous.comp (by fun_prop)⟩
  have hγ : ∀ v, (γ v : M) ∈ range ι := fun v => hr ▸ ⟨(γ v).2, by
    rw [he, hf]
    have : f (e (γ v)) = (⟨1, by simp⟩, v) := E.apply_symm_apply _
    simp [this]⟩
  let δ : C(Circle, AngleTorus) := ⟨fun v => hι.toHomeomorph.symm ⟨γ v, hγ v⟩,
    hι.toHomeomorph.symm.continuous.comp ((continuous_subtype_val.comp γ.continuous).subtype_mk _)⟩
  have hδ : (q.comp j).comp δ = ContinuousMap.id Circle := ContinuousMap.ext fun v => by
    have h1 : j (δ v) = γ v := Subtype.ext (show ι (δ v) = γ v from
      congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨γ v, hγ v⟩))
    show q (j (δ v)) = v
    rw [h1]
    exact congrArg Prod.snd (E.apply_symm_apply _)
  have hid := hnull.comp δ
  rw [hδ, isNull_iff_degree_eq_zero,
    show ContinuousMap.id Circle = ⟨fun z : Circle => z ^ (1 : ℤ), continuous_zpow 1⟩ from
      ContinuousMap.ext fun z => (zpow_one z).symm, Circle.degree_zpow] at hid
  exact one_ne_zero hid

/-- No splitting of genus one of a simply connected space has a disc in each solid torus with
parallel boundary circles. -/
theorem false_of_discs [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (h : Manifold3.IsHeegaardSplitting 1 H K) (hι : IsEmbedding ι) (hr : range ι = H ∩ K)
    {c c' : Circle} {D D' : Metric.closedBall (0 : ℂ) 1 → M} (hD : Continuous D)
    (hDH : range D ⊆ H) (hDc : ∀ (z : Metric.closedBall (0 : ℂ) 1) (v : Circle),
      (z : ℂ) = v → D z = ι (AngleTorus.mk c v))
    (hD' : Continuous D') (hDK : range D' ⊆ K)
    (hDc' : ∀ (z : Metric.closedBall (0 : ℂ) 1) (v : Circle),
      (z : ℂ) = v → D' z = ι (AngleTorus.mk c' v)) : False := by
  obtain ⟨j₁, q₁, hj₁, hl₁, hm₁⟩ := exists_circleMap h hι hr hD hDH hDc
  obtain ⟨j₂, q₂, hj₂, hl₂, hm₂⟩ :=
    exists_circleMap h.symm hι (hr.trans (inter_comm _ _)) hD' hDK hDc'
  set r₁ := cls (q₁.comp j₁)
  set r₂ := cls (q₂.comp j₂)
  set p₁ := degree meridian r₁ with hp₁
  set p₂ := degree meridian r₂ with hp₂
  have hdeg : ∀ (v : C(AngleTorus, Circle)) (γ : C(Circle, AngleTorus)),
      IsNull (v.comp γ) ↔ degree γ (cls v) = 0 := fun v γ => by
    rw [degree_cls, isNull_iff_degree_eq_zero]
  have hnull : IsNull ((q₁.comp j₁) ^ p₂ / (q₂.comp j₂) ^ p₁) := by
    refine isNull_of_isNull_axes _ ((hdeg _ _).2 ?_) ((hdeg _ _).2 ?_) <;>
      simp only [cls_div, cls_zsmul, map_sub, map_smul, smul_eq_mul]
    · exact sub_eq_zero.2 (mul_comm _ _)
    · rw [show degree (longitude 1) r₁ = 0 from (hdeg _ _).1 hl₁,
        show degree (longitude 1) r₂ = 0 from (hdeg _ _).1 hl₂]
      simp
  obtain ⟨L, hL⟩ := hnull
  have : CompactSpace ↥H := isCompact_iff_compactSpace.1 h.isCompact_fst
  have hjemb : IsClosedEmbedding j₁ := Continuous.isClosedEmbedding j₁.continuous fun x y e =>
    hι.injective (by rw [← hj₁ x, ← hj₁ y, e])
  obtain ⟨L', hL'⟩ := L.exists_extension hjemb
  obtain ⟨w, hw₁, hw₂⟩ := exists_continuousMap_union h.isClosed_fst h.isClosed_snd
    (⟨fun x => (q₁ x) ^ p₂ / Circle.exp (L' x), ((continuous_zpow p₂).comp q₁.continuous).div'
      (Circle.exp.continuous.comp L'.continuous)⟩ : C(↥H, Circle))
    (q₂ ^ p₁) fun x ha hb => by
      obtain ⟨t, rfl⟩ : x ∈ range ι := hr ▸ ⟨ha, hb⟩
      have e₁ : (⟨ι t, ha⟩ : ↥H) = j₁ t := Subtype.ext (hj₁ t).symm
      have e₂ : (⟨ι t, hb⟩ : ↥K) = j₂ t := Subtype.ext (hj₂ t).symm
      have h₁ := hL t
      have h₂ : L' (j₁ t) = L t := ContinuousMap.congr_fun hL' t
      simp only [ContinuousMap.div_apply, ContinuousMap.coe_zpow, Pi.pow_apply,
        ContinuousMap.comp_apply] at h₁ ⊢
      simp only [ContinuousMap.coe_mk, e₁, e₂, h₂, ← h₁, div_div_cancel]
  let incl : C(M, ↥(H ∪ K)) := ⟨fun x => ⟨x, h.union_eq_univ ▸ mem_univ x⟩,
    continuous_id.subtype_mk _⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hw : IsNull (w.comp incl) := isNull_of_loopDegree_eq_one x₀ (MonoidHom.ext fun γ => by
    rw [Subsingleton.elim γ 1, map_one, map_one])
  have hiota : IsNull ((q₂.comp j₂) ^ p₁) := by
    have := hw.comp ⟨ι, hι.continuous⟩
    convert this using 1
    ext t
    have e : incl (ι t) = Set.inclusion Set.subset_union_right (j₂ t) := Subtype.ext (hj₂ t).symm
    simp [e, hw₂]
  have hz := (hdeg _ meridian).1 (hiota.comp meridian)
  rw [cls_zsmul, map_smul, smul_eq_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact hm₁ ((hdeg _ _).2 hz)
  · exact hm₂ ((hdeg _ _).2 hz)

end FloerAnalysis.ParallelCircles
