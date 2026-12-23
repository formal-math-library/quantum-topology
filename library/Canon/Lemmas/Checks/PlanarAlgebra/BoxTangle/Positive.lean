import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Homeomorphic
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Image
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Shading

/-!
# Boxes of size zero in positive regions

The regions of a planar tangle have an orientation for which the region at the corner of the
standard box is positive. Homeomorphisms of tangles keep the positive regions.

## Main definitions

* `Checks.BoxTangle.HasPositiveBoxes`: the boxes without marked points lie in positive regions.

## Main results

* `Checks.BoxTangle.mem_iff_apply_mem`: positive regions are carried to positive regions.
* `Checks.BoxTangle.HasPositiveBoxes.of_isHomeomorphic`: the property is kept.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (Slice Valid)

noncomputable section

/-- A coherent orientation near a point of a curve: on one side are positive points, on the other
side negative ones. -/
theorem PlanarAlgebra.CurveSystem.IsCoherent.exists_sides {C : CurveSystem} {B P U : Set ℂ}
    (hP : C.IsCoherent B P) (hU : IsOpen U) (hUB : Disjoint U B) {s : Fin C.m ⊕ Fin C.l} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hne : C.curve s t ∉ range C.endpoint) (hz : C.curve s t ∈ U) :
    ∃ V ⊆ (U \ C.support) ∩ P, ∃ W ⊆ (U \ C.support) \ P, IsPreconnected V ∧ IsPreconnected W ∧
      C.curve s t ∈ closure V ∧ C.curve s t ∈ closure W ∧ V ∪ W ∪ C.support ∈ 𝓝 (C.curve s t) := by
  obtain ⟨V, W, hV, hW, hVC, hWC, hVW, hn⟩ := C.exists_sides hU.isClosed_compl s ht hne
    (not_not.2 hz)
  have h0 : (C.support ∪ Uᶜ)ᶜ = U \ C.support := by
    rw [compl_union, compl_compl, inter_comm]
    rfl
  have h1 : U \ C.support ⊆ (C.support ∪ B)ᶜ := fun x hx h =>
    h.elim hx.2 (disjoint_left.1 hUB hx.1)
  rw [h0] at hVC hWC
  obtain ⟨r, ⟨h2, h3⟩, h4, h5⟩ := (hVW.and (hP.2.2 s t ht hne)).exists
  have h6 : ∀ a : ℂ, Tendsto (fun r : ℝ => C.curve s t + r * a) (𝓝[>] 0) (𝓝 (C.curve s t)) :=
    fun a => tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine ⟨V, fun x hx => ⟨hVC hx, hP.2.1 _ h4
    (hV.subset_connectedComponentIn h2 (hVC.trans h1) hx)⟩, W, fun x hx => ⟨hWC hx, fun h =>
      h5.2 (hP.2.1 x h (hW.subset_connectedComponentIn hx (hWC.trans h1) h3))⟩, hV, hW, ?_, ?_, ?_⟩
  · refine mem_closure_of_tendsto (h6 (Complex.I * deriv (C.curve s) t)) (hVW.mono fun r hr => ?_)
    rw [← mul_assoc]
    exact hr.1
  · refine mem_closure_of_tendsto (h6 (-(Complex.I * deriv (C.curve s) t)))
      (hVW.mono fun r hr => ?_)
    rw [mul_neg, ← sub_eq_add_neg, ← mul_assoc]
    exact hr.2
  filter_upwards [hn, hU.mem_nhds hz] with x hx hxU
  exact hx.imp id fun h => h.resolve_right (not_not.2 hxU)

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {k : ℕ} {T T' : LabelledBoxTangle L k} {P P' : Set ℂ}

/-- **Homeomorphisms of tangles keep the positive regions.** -/
theorem mem_iff_apply_mem {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z ∈ frontier (standardBox k), φ z = z)
    (hT : ConsistsOf T' T.boxLabel (fun i => (T.chart i.1).trans φ) (φ '' T.strings))
    (hP : T.curves.IsCoherent (boxUnion T.size T.chart) P) (hP0 : 0 ∈ P)
    (hP' : T'.curves.IsCoherent (boxUnion T'.size T'.chart) P') (hP0' : 0 ∈ P') {z : ℂ}
    (hz : z ∈ interior (standardBox k)) (hz' : z ∈ (T.curves.support ∪ boxUnion T.size T.chart)ᶜ) :
    z ∈ P ↔ φ z ∈ P' := by
  have hbox := image_standardBox hφ
  have hB := isClosed_boxUnion T.size T.chart
  have hB' := isClosed_boxUnion T'.size T'.chart
  -- the strings and boxes of the two tangles
  have hs : ∀ z ∈ standardBox k, φ z ∈ T'.curves.support ↔ z ∈ T.curves.support := fun z hz => by
    have h1 : φ z ∈ T'.strings ↔ φ z ∈ φ '' T.strings := by rw [hT.1]
    rw [φ.injective.mem_set_image] at h1
    have h2 : φ z ∈ standardBox k := hbox ▸ mem_image_of_mem φ hz
    exact ((and_iff_left h2).symm.trans h1).trans (and_iff_left hz)
  have hb : ∀ z ∈ standardBox k, φ z ∈ boxUnion T'.size T'.chart ↔ z ∈ boxUnion T.size T.chart :=
    fun z hz => by
      rw [hT.mem_boxUnion_iff (hbox ▸ mem_image_of_mem φ hz),
        (ConsistsOf.self T).mem_boxUnion_iff hz]
      refine exists_congr fun i => ?_
      rw [← φ.injective.mem_set_image (s := T.chart i.1 '' _), image_image]
      rfl
  obtain ⟨U, hU⟩ : ∃ U, U = interior (standardBox k) \ boxUnion T.size T.chart := ⟨_, rfl⟩
  have hUo : IsOpen U := hU ▸ isOpen_interior.sdiff hB
  have hUk : U ⊆ standardBox k := hU ▸ sdiff_subset.trans interior_subset
  have hUB : Disjoint U (boxUnion T.size T.chart) := hU ▸ disjoint_sdiff_left
  have hUB' : Disjoint (φ '' U) (boxUnion T'.size T'.chart) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h
    exact disjoint_left.1 hUB hx ((hb x (hUk hx)).1 h)
  have hO : U \ T.curves.support ⊆ (T.curves.support ∪ boxUnion T.size T.chart)ᶜ := fun x hx h =>
    h.elim hx.2 (disjoint_left.1 hUB hx.1)
  have hO' : φ '' (U \ T.curves.support) ⊆ (T'.curves.support ∪ boxUnion T'.size T'.chart)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact h.elim (fun h => hx.2 ((hs x (hUk hx.1)).1 h))
      (disjoint_left.1 hUB' (mem_image_of_mem φ hx.1))
  have key : ∀ A ⊆ U \ T.curves.support, IsPreconnected A → ∀ a ∈ A, ∀ b ∈ A, φ a ∈ P' → φ b ∈ P' :=
    fun A hA hAc a ha b hb h => hP'.2.1 _ h ((hAc.image φ φ.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem φ ha) ((image_mono hA).trans hO')
        (mem_image_of_mem φ hb))
  have hend : ∀ N : PlanarNetwork, range N.curves.endpoint ⊆ boxUnion N.size N.chart := by
    rintro N _ ⟨x, rfl⟩
    obtain ⟨i, j, hj⟩ := N.ends.mapsTo (mem_univ x)
    exact hj ▸ mem_iUnion_of_mem i (mem_image_of_mem _ (standardBoxMark_mem _))
  -- the two sides of a string
  have hside : ∀ p ∈ U ∩ T.curves.support, ∃ V ⊆ (U \ T.curves.support) ∩ P,
      ∃ W ⊆ (U \ T.curves.support) \ P, IsPreconnected V ∧ IsPreconnected W ∧
        p ∈ closure V ∧ p ∈ closure W ∧ V ∪ W ∪ T.curves.support ∈ 𝓝 p := by
    rintro p ⟨hp, hpT⟩
    obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.1 hpT
    exact hP.exists_sides hUo hUB ht (fun h => disjoint_left.1 hUB hp (hend _ h)) hp
  have hside' : ∀ p ∈ U ∩ T.curves.support, ∃ V ⊆ (φ '' U \ T'.curves.support) ∩ P',
      ∃ W ⊆ (φ '' U \ T'.curves.support) \ P', φ p ∈ closure V ∧ φ p ∈ closure W := by
    rintro p ⟨hp, hpT⟩
    have hp' := mem_image_of_mem φ hp
    obtain ⟨s, t, ht, hst⟩ := mem_iUnion.1 ((hs p (hUk hp)).2 hpT)
    rw [← hst] at hp' ⊢
    obtain ⟨V, hV, W, hW, -, -, h1, h2, -⟩ := hP'.exists_sides (φ.isOpenMap _ hUo) hUB' ht
      (fun h => disjoint_left.1 hUB' hp' (hend _ h)) hp'
    exact ⟨V, hV, W, hW, h1, h2⟩
  have h0 : φ 0 ∈ P' := (hφ 0 (zero_mem_frontier k)).symm ▸ hP0'
  obtain ⟨a, ⟨ha, ha'⟩, hak⟩ := mem_closure_iff_nhds.1 (zero_mem_closure k) _
    (inter_mem (eventually_mem_iff hP hB (hP.1 hP0)) (φ.continuous.continuousAt.eventually
      (eventually_mem_iff hP' hB' (hP'.1 h0))))
  have haP := ha.2 hP0
  have haU : a ∈ U := hU ▸ ⟨hak, fun h => hP.1 haP (Or.inr h)⟩
  have hzU : z ∈ U := hU ▸ ⟨hz, fun h => hz' (Or.inr h)⟩
  refine forall_of_locally (D := fun z => z ∈ P ↔ φ z ∈ P') (hU ▸ isPreconnected_sdiff_boxUnion T)
    (O := U \ T.curves.support) (fun p hp => ?_) (fun p hp => ?_) haU
    ⟨haU, fun h => hP.1 haP (Or.inl h)⟩ hzU ⟨hzU, fun h => hz' (Or.inl h)⟩
    (iff_of_true haP (ha'.2 h0))
  · by_cases hpT : p ∈ T.curves.support
    · obtain ⟨V, hV, W, hW, -, -, h1, -⟩ := hside p ⟨hp, hpT⟩
      exact closure_mono (fun x hx => (hV hx).1) h1
    · exact subset_closure ⟨hp, hpT⟩
  by_cases hpT : p ∈ T.curves.support
  · obtain ⟨V, hV, W, hW, hVc, hWc, h1, h2, h3⟩ := hside p ⟨hp, hpT⟩
    obtain ⟨V', hV', W', hW', h1', h2'⟩ := hside' p ⟨hp, hpT⟩
    have hVO : V ⊆ U \ T.curves.support := fun x hx => (hV hx).1
    have hWO : W ⊆ U \ T.curves.support := fun x hx => (hW hx).1
    -- the images of the two sides lie on different sides
    have h4 : ∀ Y ⊆ φ '' U \ T'.curves.support, φ p ∈ closure Y → ∃ x ∈ V ∪ W, φ x ∈ Y := by
      intro Y hY hp'
      obtain ⟨_, ⟨x, hx, rfl⟩, hxY⟩ := mem_closure_iff_nhds.1 hp' _ (φ.isOpenMap.image_mem_nhds h3)
      have hxU := φ.injective.mem_set_image.1 (hY hxY).1
      exact ⟨x, hx.resolve_right fun h => (hY hxY).2 ((hs x (hUk hxU)).2 h), hxY⟩
    have h5 : ∀ a ∈ V, ∀ b ∈ W, ¬(φ a ∈ P' ↔ φ b ∈ P') := fun a ha b hb h => by
      obtain ⟨x, hx, hxP⟩ := h4 V' (fun x hx => (hV' hx).1) h1'
      obtain ⟨y, hy, hyP⟩ := h4 W' (fun x hx => (hW' hx).1) h2'
      have h6 : φ a ∈ P' := hx.elim (fun hx => key V hVO hVc x hx a ha (hV' hxP).2)
        fun hx => h.2 (key W hWO hWc x hx b hb (hV' hxP).2)
      exact (hW' hyP).2 (hy.elim (fun hy => key V hVO hVc a ha y hy h6)
        fun hy => key W hWO hWc b hb y hy (h.1 h6))
    refine ⟨_, h3, fun a ha b hb haO hbO hab => ?_⟩
    rcases ha.resolve_right haO.2 with ha | ha <;> rcases hb.resolve_right hbO.2 with hb | hb
    · exact iff_of_true (hV hb).2 (key V hVO hVc a ha b hb (hab.1 (hV ha).2))
    · exact iff_of_false (hW hb).2 fun h => h5 a ha b hb (iff_of_true (hab.1 (hV ha).2) h)
    · exact iff_of_true (hV hb).2 (by_contra fun h => h5 b hb a ha
        (iff_of_false h fun h => (hW ha).2 (hab.2 h)))
    · exact iff_of_false (hW hb).2 fun h => (hW ha).2 (hab.2 (key W hWO hWc b hb a ha h))
  · refine ⟨_, inter_mem (eventually_mem_iff hP hB (hO ⟨hp, hpT⟩))
      (φ.continuous.continuousAt.eventually (eventually_mem_iff hP' hB'
        (hO' (mem_image_of_mem φ ⟨hp, hpT⟩)))), ?_⟩
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ - - hab
    exact hb.trans (ha.symm.trans (hab.trans (ha'.trans hb'.symm)))

/-- The boxes of size `0` of the tangle `T` lie in positive regions. Next to the left side of any
other box there is always a positive region. -/
def HasPositiveBoxes (T : LabelledBoxTangle L k) : Prop :=
  ∃ P, T.curves.IsCoherent (boxUnion T.size T.chart) P ∧ (0 : ℂ) ∈ P ∧
    ∀ i : T.Boxes, T.size i.1 = 0 → (closure P ∩ T.box i).Nonempty

/-- Without labels for the boxes of size `0` there are no such boxes. -/
theorem hasPositiveBoxes_of_isEmpty [IsEmpty (L 0)] (T : LabelledBoxTangle L k) :
    HasPositiveBoxes T := by
  obtain ⟨-, -, -, -, P, hP, hP0⟩ := T.isPlanarTangle
  exact ⟨P, hP, hP0, fun i hi => isEmptyElim (hi ▸ (T.boxLabel i).2 : L 0)⟩

/-- Homeomorphisms keep the boxes of size `0` in positive regions. -/
theorem HasPositiveBoxes.of_isHomeomorphic (h : HasPositiveBoxes T) (hT : IsHomeomorphic T T') :
    HasPositiveBoxes T' := by
  obtain ⟨P, hP, hP0, hi⟩ := h
  obtain ⟨φ, hφ, -, hT⟩ := hT
  obtain ⟨-, -, -, -, P', hP', hP0'⟩ := T'.isPlanarTangle
  obtain ⟨-, τ, hτ⟩ := id hT
  refine ⟨P', hP', hP0', fun i h0 => ?_⟩
  obtain ⟨i, rfl⟩ := τ.surjective i
  obtain ⟨z, hz, hzi⟩ := hi i ((congrArg Sigma.fst (hτ i).1).symm.trans h0)
  refine ⟨φ z, ?_, ?_⟩
  · have h1 := isOpen_interior.inter_closure
      ⟨box_subset_interior T.isPlanarTangle ⟨z, hzi, i.2 hzi⟩ hzi, hz⟩
    refine closure_mono ?_ (image_closure_subset_closure_image φ.continuous (mem_image_of_mem φ h1))
    rintro _ ⟨w, hw, rfl⟩
    exact (mem_iff_apply_mem hφ hT hP hP0 hP' hP0' hw.1 (hP.1 hw.2)).1 hw.2
  · obtain ⟨w, hw, rfl⟩ := hzi
    exact (hτ i).2.1 ▸ ⟨w, hw, rfl⟩

/-- A drawing from which such a tangle is cut out is a drawing of a valid list. -/
theorem HasPositiveBoxes.valid (h : HasPositiveBoxes T) {ι : Type} {f : ι → Sigma L}
    {u : List (Slice ι)} {v : ι → ℂ} {ρ : ι → ℝ} {S : Set ℂ} {J : ℕ → ℂ ≃ₜ ℂ} {c : ι → ℂ ≃ₜ ℂ}
    (hS : IsBoxDrawing (fun i => (false, (f i).1)) k u v ρ S)
    (hc : IsPlaced J (fun i => (f i).1) v ρ c)
    (hT : ConsistsOf T f c
      {z ∈ S ∩ standardBox k | ∀ i, z ∉ c i '' interior (standardBox (f i).1)}) :
    Valid (fun i => (false, (f i).1)) false k u k := by
  obtain ⟨P, hP, hP0, hi⟩ := h
  obtain ⟨-, τ, hτ⟩ := id hT
  refine valid_of_consistsOf hS hc hT hP hP0 fun i h0 => ?_
  rw [← (hτ i).2.1]
  exact hi (τ i) ((congrArg Sigma.fst (hτ i).1).trans h0)

end Checks.BoxTangle
