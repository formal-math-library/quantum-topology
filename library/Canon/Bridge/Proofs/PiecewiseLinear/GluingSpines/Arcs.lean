/-
Arcs made of edges of a complex.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue

/-!
# Arcs made of edges

A segment is an arc, two arcs with one common end and nothing else in common make an arc, so
a connected graph of edges of a complex with an end and no branch point is an arc between its
ends.

## Main results

* `Canon.GluingSpines.isPLCell_segment`, `Canon.GluingSpines.isPLCell_union_arcs`
* `Canon.GluingSpines.isPLCell_of_path`: a path of edges is an arc.
-/

noncomputable section

open Set Geometry
open Canon.Ends Canon.TriangleSurface

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B R R' : Set E} {a b : E}

/-- The ends of the interval. -/
theorem plSphere_zero : plSphere 0 = {(fun _ ↦ -1), fun _ ↦ 1} := by
  ext x
  refine ⟨fun ⟨_, i, hi⟩ ↦ ?_, ?_⟩
  · rcases (abs_eq zero_le_one).1 hi with h | h
    · exact .inr (funext fun k ↦ by rw [show k = i from Fin.ext (by omega), h])
    · exact .inl (funext fun k ↦ by rw [show k = i from Fin.ext (by omega), h])
  · rintro (rfl | rfl) <;> exact ⟨fun _ ↦ by simp, 0, by simp⟩

/-- The interval is turned round. -/
theorem isPiecewiseAffineBijOn_neg : IsPiecewiseAffineBijOn
    (fun x : Fin 1 → ℝ ↦ -x) (plBall 1) (plBall 1) :=
  ⟨(isPiecewiseAffineOn_continuousAffineMap
      (-ContinuousAffineMap.id ℝ (Fin 1 → ℝ)) _).congr fun _ _ ↦ rfl,
    ⟨fun x hx ↦ by simpa [plBall] using hx, fun x _ y _ h ↦ neg_injective h,
      fun x hx ↦ ⟨-x, by simpa [plBall] using hx, neg_neg x⟩⟩⟩

/-- An arc run from one of its ends to the other. -/
theorem exists_arc_parametrisation (h : IsPLCell 0 A R) (hb : b ∈ R) :
    ∃ j : (Fin 1 → ℝ) → E, IsPiecewiseAffineBijOn j (plBall 1) A ∧ j (fun _ ↦ 1) = b ∧
      R = {j (fun _ ↦ -1), b} := by
  obtain ⟨j, hj, rfl⟩ := h
  rw [plSphere_zero, image_pair] at hb ⊢
  rcases hb with hb | hb
  · refine ⟨j ∘ fun x ↦ -x, hj.comp isPiecewiseAffineBijOn_neg, ?_, ?_⟩
    · rw [hb]
      exact congrArg j (funext fun _ ↦ rfl)
    · rw [hb, pair_comm]
      simp only [Function.comp_apply]
      rw [show (-fun _ ↦ (-1 : ℝ) : Fin 1 → ℝ) = fun _ ↦ 1 from funext fun _ ↦ neg_neg 1]
  · exact ⟨j, hj, (mem_singleton_iff.1 hb).symm, by rw [mem_singleton_iff.1 hb]⟩

/-- A segment is an arc. -/
theorem isPLCell_segment (hab : a ≠ b) : IsPLCell 0 (segment ℝ a b) {a, b} := by
  let e : (Fin 1 → ℝ) →ᴬ[ℝ] E :=
    ((1 / 2 : ℝ) • (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).smulRight
      (b - a)).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ ((1 / 2 : ℝ) • (a + b))
  have he : ∀ x, e x = a + ((x 0 + 1) / 2) • (b - a) := fun x ↦ by
    simp [e]
    module
  refine ⟨e, ⟨isPiecewiseAffineOn_continuousAffineMap e _, ⟨fun x hx ↦ ?_, fun x _ y _ h ↦ ?_,
    fun z hz ↦ ?_⟩⟩, ?_⟩
  · rw [segment_eq_image']
    have := abs_le.1 (hx 0)
    exact ⟨(x 0 + 1) / 2, ⟨by linarith, by linarith⟩, (he x).symm⟩
  · rw [he, he, add_right_inj] at h
    have := smul_left_injective ℝ (sub_ne_zero.2 hab.symm) h
    funext i
    rw [Fin.fin_one_eq_zero i]
    linarith
  · rw [segment_eq_image'] at hz
    obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hz
    refine ⟨fun _ ↦ 2 * r - 1, fun i ↦ abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [he]
    ring_nf
  · rw [plSphere_zero, image_pair, he, he]
    norm_num

/-- Two arcs meeting in a common end make an arc. -/
theorem isPLCell_union_arcs (hA : IsPLCell 0 A {a, b}) (hB : IsPLCell 0 B R) (hab : a ≠ b)
    (hb : b ∈ R) (hAB : A ∩ B ⊆ {b}) : IsPLCell 0 (A ∪ B) (insert a (R \ {b})) := by
  classical
  obtain ⟨f, hf, hf1, hfR⟩ := exists_arc_parametrisation hA (b := b) (by simp)
  obtain ⟨g', hg', hg'1, hgR⟩ := exists_arc_parametrisation hB hb
  set g := g' ∘ fun x : Fin 1 → ℝ ↦ -x with hgdef
  have hg : IsPiecewiseAffineBijOn g (plBall 1) B := hg'.comp isPiecewiseAffineBijOn_neg
  have hg1 : g (fun _ ↦ -1) = b := by
    rw [← hg'1]
    exact congrArg g' (funext fun _ ↦ neg_neg 1)
  have hfa : f (fun _ ↦ -1) = a := by
    have : a ∈ ({f (fun _ ↦ -1), b} : Set E) := hfR ▸ mem_insert a {b}
    simpa [hab, eq_comm] using this
  let l : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (2 : ℝ) • ContinuousAffineMap.id ℝ _ + ContinuousAffineMap.const ℝ _ 1
  let r : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (2 : ℝ) • ContinuousAffineMap.id ℝ _ + ContinuousAffineMap.const ℝ _ (-1)
  have hl : ∀ x i, l x i = 2 * x i + 1 := fun x i ↦ by simp [l]
  have hr : ∀ x i, r x i = 2 * x i + -1 := fun x i ↦ by simp [r]
  set j : (Fin 1 → ℝ) → E := fun x ↦ if x 0 ≤ 0 then f (l x) else g (r x)
  have hlmap : MapsTo l (plBall 1 ∩ {x | x 0 ≤ 0}) (plBall 1) := fun x hx i ↦ by
    rw [hl, Fin.fin_one_eq_zero i]
    have := abs_le.1 (hx.1 0)
    exact abs_le.2 ⟨by linarith, by linarith [show x 0 ≤ 0 from hx.2]⟩
  have hrmap : MapsTo r (plBall 1 ∩ {x | 0 ≤ x 0}) (plBall 1) := fun x hx i ↦ by
    rw [hr, Fin.fin_one_eq_zero i]
    have := abs_le.1 (hx.1 0)
    exact abs_le.2 ⟨by linarith [show 0 ≤ x 0 from hx.2], by linarith⟩
  have hjl : EqOn j (f ∘ l) {x | x 0 ≤ 0} := fun x hx ↦ if_pos hx
  have hjr : EqOn j (g ∘ r) {x | 0 ≤ x 0} := fun x hx ↦ by
    rcases lt_or_eq_of_le (show 0 ≤ x 0 from hx) with h | h
    · exact if_neg h.not_ge
    · rw [Function.comp_apply, hjl h.ge, Function.comp_apply,
        show r x = fun _ ↦ -1 from funext fun i ↦ by rw [hr, Fin.fin_one_eq_zero i, ← h]; ring,
        show l x = fun _ ↦ 1 from funext fun i ↦ by rw [hl, Fin.fin_one_eq_zero i, ← h]; ring,
        hf1, hg1]
  have hinjl : ∀ x y : Fin 1 → ℝ, l x = l y → x = y := fun x y h ↦ funext fun i ↦ by
    have := congrFun h i
    rw [hl, hl] at this
    linarith
  have hinjr : ∀ x y : Fin 1 → ℝ, r x = r y → x = y := fun x y h ↦ funext fun i ↦ by
    have := congrFun h i
    rw [hr, hr] at this
    linarith
  -- the two halves meet only in the middle
  have hmid : ∀ x ∈ plBall 1, ∀ y ∈ plBall 1, x 0 ≤ 0 → 0 ≤ y 0 → f (l x) = g (r y) → x = y := by
    intro x hx y hy hx0 hy0 h
    have h1 : f (l x) = b := hAB ⟨hf.bijOn.mapsTo (hlmap ⟨hx, hx0⟩),
      h ▸ hg.bijOn.mapsTo (hrmap ⟨hy, hy0⟩)⟩
    have h2 : l x = fun _ ↦ 1 := hf.bijOn.injOn (hlmap ⟨hx, hx0⟩) (by simp [plBall])
      (h1.trans hf1.symm)
    have h3 : r y = fun _ ↦ -1 := hg.bijOn.injOn (hrmap ⟨hy, hy0⟩) (by simp [plBall])
      ((h.symm.trans h1).trans hg1.symm)
    funext i
    have e2 := congrFun h2 i
    have e3 := congrFun h3 i
    rw [hl] at e2
    rw [hr] at e3
    linarith
  refine ⟨j, ⟨?_, ⟨fun x hx ↦ ?_, fun x hx y hy h ↦ ?_, ?_⟩⟩, ?_⟩
  · refine isPiecewiseAffineOn_of_finite_cover
      (s := fun i : Bool ↦ cond i {x : Fin 1 → ℝ | x 0 ≤ 0} {x | 0 ≤ x 0}) (fun i ↦ ?_)
      (fun x _ ↦ (le_total (x 0) 0).elim (fun h ↦ mem_iUnion.2 ⟨true, h⟩)
        fun h ↦ mem_iUnion.2 ⟨false, h⟩) fun i ↦ ?_
    · cases i <;> [exact isClosed_le continuous_const (continuous_apply 0);
        exact isClosed_le (continuous_apply 0) continuous_const]
    · cases i
      · exact (hg.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap r _)
          hrmap).congr fun x hx ↦ hjr hx.2
      · exact (hf.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap l _)
          hlmap).congr fun x hx ↦ hjl hx.2
  · rcases le_total (x 0) 0 with h | h
    · exact .inl (hjl h ▸ hf.bijOn.mapsTo (hlmap ⟨hx, h⟩))
    · exact .inr (hjr h ▸ hg.bijOn.mapsTo (hrmap ⟨hx, h⟩))
  · rcases le_total (x 0) 0 with h1 | h1 <;> rcases le_total (y 0) 0 with h2 | h2
    · rw [hjl h1, hjl h2] at h
      exact hinjl x y (hf.bijOn.injOn (hlmap ⟨hx, h1⟩) (hlmap ⟨hy, h2⟩) h)
    · rw [hjl h1, hjr h2] at h
      exact hmid x hx y hy h1 h2 h
    · rw [hjr h1, hjl h2] at h
      exact (hmid y hy x hx h2 h1 h.symm).symm
    · rw [hjr h1, hjr h2] at h
      exact hinjr x y (hg.bijOn.injOn (hrmap ⟨hx, h1⟩) (hrmap ⟨hy, h2⟩) h)
  · rintro z (hz | hz)
    · obtain ⟨w, hw, rfl⟩ := hf.bijOn.surjOn hz
      have hw0 := abs_le.1 (hw 0)
      refine ⟨fun _ ↦ (w 0 - 1) / 2, fun i ↦ abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      rw [@hjl (fun _ ↦ (w 0 - 1) / 2) (show (w 0 - 1) / 2 ≤ 0 by linarith)]
      exact congrArg f (funext fun i ↦ by rw [hl, Fin.fin_one_eq_zero i]; ring)
    · obtain ⟨w, hw, rfl⟩ := hg.bijOn.surjOn hz
      have hw0 := abs_le.1 (hw 0)
      refine ⟨fun _ ↦ (w 0 + 1) / 2, fun i ↦ abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      rw [@hjr (fun _ ↦ (w 0 + 1) / 2) (show 0 ≤ (w 0 + 1) / 2 by linarith)]
      exact congrArg g (funext fun i ↦ by rw [hr, Fin.fin_one_eq_zero i]; ring)
  · have hne : g' (fun _ ↦ -1) ≠ b := fun h ↦ by
      have := congrFun (hg'.bijOn.injOn (by simp [plBall]) (by simp [plBall]) (h.trans hg'1.symm)) 0
      norm_num at this
    rw [plSphere_zero, image_pair, hgR, @hjl (fun _ ↦ -1) (show (-1 : ℝ) ≤ 0 by norm_num),
      @hjr (fun _ ↦ 1) (show (0 : ℝ) ≤ 1 by norm_num)]
    simp only [Function.comp_apply, hgdef]
    rw [show l (fun _ ↦ -1) = fun _ ↦ -1 from funext fun i ↦ by rw [hl]; ring,
      show (-r (fun _ ↦ 1)) = fun _ ↦ -1 from funext fun i ↦ by simp [hr]; norm_num,
      hfa, insert_sdiff_of_notMem _ (show g' (fun _ ↦ -1) ∉ ({b} : Set E) from hne),
      sdiff_self, insert_empty_eq]

variable [DecidableEq E] {K : SimplicialComplex ℝ E}

/-- A connected graph of edges with an end and no branch point is an arc between its ends. -/
theorem isPLCell_of_path {Z : Finset (Finset E)} (hZ : ∀ e ∈ Z, e ∈ K.faces ∧ e.card = 2)
    (hdeg : ∀ w, (Z.filter (w ∈ ·)).card ≤ 2) (ha : (Z.filter (a ∈ ·)).card = 1)
    (hconn : ∀ e ∈ Z, ∀ w ∈ e, Relation.ReflTransGen (EdgeLinked Z) a w) :
    IsPLCell 0 (⋃ e ∈ Z, convexHull ℝ (e : Set E)) {w | (Z.filter (w ∈ ·)).card = 1} := by
  induction Z using Finset.strongInduction generalizing a with
  | _ Z ih =>
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 ha
  obtain ⟨hdZ, had⟩ := Finset.mem_filter.1 (hd ▸ Finset.mem_singleton_self d)
  obtain ⟨hdK, hd2⟩ := hZ d hdZ
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show (d.erase a).card = 1 by
    rw [Finset.card_erase_of_mem had, hd2])
  have hdab : d = {a, b} := by rw [← Finset.insert_erase had, hb]
  have hab : a ≠ b := fun h ↦ by simp [hdab, h] at hd2
  subst hdab
  have honly : ∀ e ∈ Z, a ∈ e → e = {a, b} := fun e he hae ↦
    Finset.mem_singleton.1 (hd ▸ Finset.mem_filter.2 ⟨he, hae⟩)
  set Z' := Z.erase {a, b}
  have hfil : ∀ w, Z'.filter (w ∈ ·) = (Z.filter (w ∈ ·)).erase {a, b} := fun w ↦
    Finset.filter_erase _ _ _
  have hseg : convexHull ℝ ((({a, b} : Finset E)) : Set E) = segment ℝ a b := by
    rw [Finset.coe_pair, convexHull_pair]
  have hreach : ∀ w, Relation.ReflTransGen (EdgeLinked Z) a w →
      w = a ∨ Relation.ReflTransGen (EdgeLinked Z') b w := by
    intro w hw
    induction hw with
    | refl => exact .inl rfl
    | @tail p q _ hpq ih' =>
      obtain ⟨e, he, hpe, hqe⟩ := hpq
      by_cases hne : e = {a, b}
      · subst hne
        rcases Finset.mem_insert.1 hqe with h | h
        · exact .inl h
        · exact .inr (Finset.mem_singleton.1 h ▸ .refl)
      rcases ih' with rfl | ih'
      · exact absurd (honly e he hpe) hne
      · exact .inr (ih'.tail ⟨e, Finset.mem_erase.2 ⟨hne, he⟩, hpe, hqe⟩)
  by_cases hb1 : (Z.filter (b ∈ ·)).card = 1
  · have hZ1 : Z = {{a, b}} := by
      obtain ⟨d', hd'⟩ := Finset.card_eq_one.1 hb1
      obtain rfl : ({a, b} : Finset E) = d' :=
        Finset.mem_singleton.1 (hd' ▸ Finset.mem_filter.2 ⟨hdZ, by simp⟩)
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hdZ, fun e he ↦ ?_⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < e.card by rw [(hZ e he).2]; norm_num)
      rcases hreach w (hconn e he w hw) with rfl | hbw
      · exact honly e he hw
      rcases Relation.ReflTransGen.cases_head hbw with rfl | ⟨q, ⟨e', he', hbe', -⟩, -⟩
      · exact Finset.mem_singleton.1 (hd' ▸ Finset.mem_filter.2 ⟨he, hw⟩)
      · exact absurd (Finset.mem_singleton.1 (hd' ▸ Finset.mem_filter.2
          ⟨Finset.mem_of_mem_erase he', hbe'⟩)) (Finset.ne_of_mem_erase he')
    rw [hZ1, Finset.set_biUnion_singleton, hseg, show {w | (({{a, b}} : Finset (Finset E)).filter
      (w ∈ ·)).card = 1} = ({a, b} : Set E) from Set.ext fun w ↦ by
        by_cases hw : w ∈ ({a, b} : Finset E)
        · rw [Set.mem_ofPred_eq, Finset.filter_singleton, if_pos hw]
          simpa using hw
        · rw [Set.mem_ofPred_eq, Finset.filter_singleton, if_neg hw]
          simpa using hw]
    exact isPLCell_segment hab
  have hb2 : (Z'.filter (b ∈ ·)).card = 1 := by
    have hmem : ({a, b} : Finset E) ∈ Z.filter (b ∈ ·) := Finset.mem_filter.2 ⟨hdZ, by simp⟩
    have := Finset.card_pos.2 ⟨_, hmem⟩
    have := hdeg b
    rw [hfil, Finset.card_erase_of_mem hmem]
    omega
  have hcell := ih Z' (Finset.erase_ssubset hdZ) (fun e he ↦ hZ e (Finset.mem_of_mem_erase he))
    (fun w ↦ (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
      (hdeg w)) hb2 fun e he w hw ↦ (hreach w (hconn e
          (Finset.mem_of_mem_erase he) w hw)).resolve_left
        fun hwa ↦ Finset.ne_of_mem_erase he (honly e (Finset.mem_of_mem_erase he) (hwa ▸ hw))
  have hU : (⋃ e ∈ Z, convexHull ℝ (e : Set E)) =
      segment ℝ a b ∪ ⋃ e ∈ Z', convexHull ℝ (e : Set E) := by
    conv_lhs => rw [← Finset.insert_erase hdZ, Finset.set_biUnion_insert, hseg]
  have hR : {w | (Z.filter (w ∈ ·)).card = 1} =
      insert a ({w | (Z'.filter (w ∈ ·)).card = 1} \ {b}) := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_insert_iff, Set.mem_sdiff, mem_singleton_iff, hfil]
    by_cases hwa : w = a
    · exact iff_of_true (hwa ▸ ha) (.inl hwa)
    by_cases hwb : w = b
    · subst hwb
      simp [hwa, hb1]
    rw [Finset.erase_eq_of_notMem fun h ↦ by simp [hwa, hwb] at h]
    simp [hwa, hwb]
  rw [hU, hR]
  refine isPLCell_union_arcs (isPLCell_segment hab) hcell hab hb2 ?_
  rintro z ⟨hz, hz'⟩
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz'
  obtain ⟨hne, heZ⟩ := Finset.mem_erase.1 he
  have := K.inter_subset_convexHull hdK (hZ e heZ).1 ⟨hseg.symm ▸ hz, hze⟩
  refine convexHull_min ?_ (convex_singleton b) this
  rintro y ⟨hy, hye⟩
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | h
  · exact absurd (honly e heZ (Finset.mem_coe.1 hye)) hne
  · exact Finset.mem_singleton.1 h

end Canon.GluingSpines
