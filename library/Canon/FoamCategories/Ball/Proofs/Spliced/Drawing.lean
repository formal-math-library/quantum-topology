/-
The drawing of a spliced link by the inside of one drawing and the outside of another.
-/
import Canon.FoamCategories.Ball.Proofs.Spliced.Splice
import Canon.FoamCategories.Ball.Proofs.WindowHeld
import Canon.Lemmas.FloerLinks.Adapted.Proofs.Fitted
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RunsAlongMap

/-!
# Drawings of spliced links

Let a diagram have the inside of a drawing of one link and the outside of one of a second, the
charts matching the ends on the rim as a motion carries them.  It draws the link that is the
second outside and the carried first inside: the chart is that of the second drawing outside, and
inside that of the first, carried along by the motion of the plane and corrected along the rim
away from the segments.  The link at the start of a splice of a window is a case.

## Main results

* `FloerLinks.LocalMaps.exists_drawn_spliced`: the drawing, from a carrying motion;
* `FloerLinks.LocalMaps.exists_drawn_splice`: **the drawing at a splice.**
-/

noncomputable section

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.Adapted
open FloerLinks.MorseFlat (discFun mem_frontier_iff_discFun mem_interior_iff_discFun
  mem_roundDisc_iff_discFun)
open Canon (circlePlanePoint)
open scoped Manifold

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {o c : ℝ × ℝ} {ρ r : ℝ}

/-- The squared distance of a point of a link, read with period `2π`, changes at twice the radial
speed, scaled. -/
theorem deriv_sqDist_ofPeriodOne (L : Canon.Link) (i : Fin L.numComponents) (θ : ℝ) :
    deriv (fun t => (Knot.Link.ofPeriodOne L (Equiv.refl _) i t 0 - c.1) ^ 2 +
      (Knot.Link.ofPeriodOne L (Equiv.refl _) i t 1 - c.2) ^ 2) θ =
      2 * L.radialSpeed c i ((2 * Real.pi)⁻¹ * θ) * (2 * Real.pi)⁻¹ := by
  simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply]
  exact ((L.hasDerivAt_sqDist_self c i ((2 * Real.pi)⁻¹ * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)⁻¹)).deriv

/-- A link that agrees outside an open disc with one that crosses its rim crosses it. -/
theorem crossesRim_of_agreesOn {L L' : Canon.Link}
    (hag : L.AgreesOn L' (Canon.openRoundDisc c r)ᶜ)
    (hL' : CrossesRim (Knot.Link.ofPeriodOne L' (Equiv.refl _)) c r) :
    CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r where
  radius_pos := hL'.radius_pos
  transverse i θ h0 := by
    set s := (2 * Real.pi)⁻¹ * θ with hs
    have h0' : ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 := h0
    have hΩ : L.shadow i s ∈ (Canon.openRoundDisc c r)ᶜ := fun h =>
      (show _ < r ^ 2 from h).ne h0'
    obtain ⟨j, t, a, ha, heq, hd⟩ := hag.exists_deriv_shadow hΩ
    have hsh : L'.shadow j t = L.shadow i s := congrArg (fun x => (x 0, x 1)) heq
    have hspeed : L.radialSpeed c i s = a * L'.radialSpeed c j t := by
      simp only [Canon.Link.radialSpeed, hd, hsh, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have e : (2 * Real.pi)⁻¹ * (2 * Real.pi * t) = t :=
      inv_mul_cancel_left₀ (by positivity) t
    have hne := hL'.transverse j (2 * Real.pi * t) (by
      simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply, e, heq]
      exact h0')
    rw [deriv_sqDist_ofPeriodOne, e] at hne
    rw [deriv_sqDist_ofPeriodOne, ← hs, hspeed]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero ha.ne'
      (right_ne_zero_of_mul (left_ne_zero_of_mul hne)))) (by positivity)
  injective i j s t hst hrim := by
    have h0 : discFun c r (planeProj (Knot.Link.ofPeriodOne L (Equiv.refl _) i s)) = 0 :=
      (mem_frontier_iff_discFun hL'.radius_pos.ne').1 hrim
    have key : ∀ i s, discFun c r (planeProj (Knot.Link.ofPeriodOne L (Equiv.refl _) i s)) = 0 →
        ∃ i' s', Knot.Link.ofPeriodOne L' (Equiv.refl _) i' s' =
          Knot.Link.ofPeriodOne L (Equiv.refl _) i s := fun i s h => by
      obtain ⟨i', s', he⟩ := mem_iUnion.1 ((hag.mem_iff (Knot.Link.ofPeriodOne L (Equiv.refl _) i s)
        fun hlt => (show _ < r ^ 2 from hlt).ne (sub_eq_zero.1 h)).2
          (mem_iUnion.2 ⟨_, _, rfl⟩))
      refine ⟨i', 2 * Real.pi * s', ?_⟩
      rw [Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ (by positivity)]
      exact he
    obtain ⟨i', s', hi⟩ := key i s h0
    obtain ⟨j', t', hj⟩ := key j t (hst ▸ h0)
    rw [← hi, ← hj] at hst ⊢
    rw [← hi] at hrim
    exact hL'.injective i' j' s' t' hst hrim

/-- Segments of a second diagram with the ends of those that run along a link run along it, when
its crossings of two of them come from crossings of the first. -/
theorem exists_runsAlong_transfer {n : ℕ} [Nonempty (Fin n)]
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : ℝ × ℝ → ℝ × ℝ} {R : Set (ℝ × ℝ)} {D E : DrawnDiagram} {S : Fin D.numEdges → Prop}
    {S' : Fin E.numEdges → Prop} {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
    (hrun : RunsAlong D S L h R comp u)
    (hset : {x | ∃ e, S e ∧ x = (D.tail e, D.head e)} =
      {x | ∃ e, S' e ∧ x = (E.tail e, E.head e)})
    (hcross : ∀ x, S' (E.overEdge x) → S' (E.underEdge x) → ∃ y,
      D.tail (D.overEdge y) = E.tail (E.overEdge x) ∧
      D.tail (D.underEdge y) = E.tail (E.underEdge x)) :
    ∃ comp' u', RunsAlong E S' L h R comp' u' := by
  obtain ⟨hu, hnext, hcov, hover⟩ := hrun
  have key : ∀ e, ∃ (j : Fin n) (v : ℝ → ℝ), S' e →
      ∃ f, S f ∧ D.tail f = E.tail e ∧ D.head f = E.head e ∧ j = comp f ∧ v = u f := fun e => by
    by_cases he : S' e
    · obtain ⟨f, hf, hfe⟩ := hset.superset ⟨e, he, rfl⟩
      exact ⟨comp f, u f, fun _ => ⟨f, hf, (congrArg Prod.fst hfe).symm,
        (congrArg Prod.snd hfe).symm, rfl, rfl⟩⟩
    · exact ⟨Classical.arbitrary _, id, fun h => absurd h he⟩
  choose comp' u' hf using key
  have hfst : ∀ e, S' e → ∀ f, D.tail f = E.tail e →
      S f ∧ D.head f = E.head e ∧ comp' e = comp f ∧ u' e = u f := fun e he f hfe => by
    obtain ⟨f', h1, h2, h3, h4, h5⟩ := hf e he
    obtain rfl := D.tail_injective (hfe.trans h2.symm)
    exact ⟨h1, h3, h4, h5⟩
  refine ⟨comp', u', fun e he => ?_, fun e e' he he' het => ?_, fun i θ hi => ?_,
    fun x hxo hxu s hs s' hs' heq => ?_⟩
  · obtain ⟨f, h1, h2, h3, h4, h5⟩ := hf e he
    rw [h4, h5, ← h2, ← h3]
    exact hu f h1
  · obtain ⟨f, h1, h2, h3, h4, h5⟩ := hf e he
    obtain ⟨f', h1', h2', h3', h4', h5'⟩ := hf e' he'
    rw [h4, h5, h4', h5']
    exact hnext f f' h1 h1' (h2'.trans (het.trans h3.symm))
  · obtain ⟨f, hfS, s, hs, hfs⟩ := hcov i θ hi
    obtain ⟨e, he, hef⟩ := hset.subset ⟨f, hfS, rfl⟩
    obtain ⟨-, -, h4, h5⟩ := hfst e he f (congrArg Prod.fst hef)
    exact ⟨e, he, s, hs, by rw [h4, h5]; exact hfs⟩
  · obtain ⟨y, ho, hu'⟩ := hcross x hxo hxu
    obtain ⟨ho1, ho2, ho3, ho4⟩ := hfst _ hxo _ ho
    obtain ⟨hu1, hu2, hu3, hu4⟩ := hfst _ hxu _ hu'
    rw [ho3, ho4, hu3, hu4]
    refine hover y ho1 hu1 s hs s' hs' ?_
    rw [ho, ho2, hu', hu2]
    exact heq

/-- Two charts of one disc onto another that agree at the ends on the rim of some segments in it
agree on the whole rim after a change of the one away from the segments. -/
theorem exists_rimFitted {κ : Type*} [Finite κ] (hρ : 0 < ρ) (hr : 0 < r) {H g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (hg : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x)
    (hHU : H '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r)
    (hgU : g '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r) (p q : κ → ℝ × ℝ)
    (hp : ∀ f, p f ∈ FoamCat.roundDisc o ρ) (hq : ∀ f, q f ∈ FoamCat.roundDisc o ρ)
    (hne : ∀ f, p f ≠ q f)
    (hfix : ∀ f, ∀ w ∈ ({p f, q f} : Set (ℝ × ℝ)), discFun o ρ w = 0 → g w = H w) :
    ∃ g' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), g' '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r ∧
      EqOn g' H (frontier (FoamCat.roundDisc o ρ)) ∧ ∀ f, EqOn g' g (segment ℝ (p f) (q f)) := by
  classical
  obtain ⟨φ, hφc, hφm, hφt, hHφ⟩ := exists_rimLift hH hρ hr hHU
  obtain ⟨χ, hχc, hχm, hχt, hgχ⟩ := exists_rimLift hg hρ hr hgU
  obtain ⟨ψ, hψm, hψt, hχψ⟩ := exists_angleInverse hχc hχm hχt
  -- the angles of the ends on the rim
  let en : κ × Bool → ℝ × ℝ := fun x => cond x.2 (q x.1) (p x.1)
  let ι := {x : κ × Bool // discFun o ρ (en x) = 0}
  choose θ hθ using fun x : ι => exists_angle hρ x.2
  have hmark : ∀ x : ι, H (circlePlanePoint o ρ (θ x)) = g (circlePlanePoint o ρ (θ x)) :=
    fun x => by
      rw [hθ]
      refine (hfix x.1.1 _ ?_ x.2).symm
      rcases hb : x.1.2 with _ | _ <;> simp [en, hb]
  -- one number of turns serves at all the ends
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ x : ι, φ (θ x) = χ (θ x) + k * (2 * Real.pi) := by
    have hturns : ∀ x : ι, ∃ k : ℤ, φ (θ x) = χ (θ x) + k * (2 * Real.pi) := fun x =>
      exists_turns hr.ne' (by rw [← hHφ, hmark, hgχ])
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨x₀⟩⟩
    · exact ⟨0, isEmptyElim⟩
    obtain ⟨k, hk⟩ := hturns x₀
    refine ⟨k, fun x => ?_⟩
    obtain ⟨k', hk'⟩ := hturns x
    suffices k' = k by rw [← this]; exact hk'
    have hπ := Real.two_pi_pos
    have hper : Function.Periodic (fun y => φ y - χ y) (2 * Real.pi) := fun y => by
      show φ (y + 2 * Real.pi) - χ (y + 2 * Real.pi) = φ y - χ y
      linarith [hφt y, hχt y]
    have hd : φ (toIcoMod hπ (θ x₀) (θ x)) - χ (toIcoMod hπ (θ x₀) (θ x)) =
        k' * (2 * Real.pi) := by
      have := hper.sub_zsmul_eq (x := θ x) (toIcoDiv hπ (θ x₀) (θ x))
      rw [self_sub_toIcoDiv_zsmul] at this
      linarith
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico hπ (θ x₀) (θ x)
    set y := toIcoMod hπ (θ x₀) (θ x)
    have a1 := hφm.monotone h1
    have a2 := hφm h2
    have b1 := hχm.monotone h1
    have b2 := hχm h2
    rw [hφt] at a2
    rw [hχt] at b2
    have c1 : ((k' : ℝ) - k) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
    have c2 : (-1 : ℝ) * (2 * Real.pi) < ((k' : ℝ) - k) * (2 * Real.pi) := by linarith
    have d1 : ((k' - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      exact lt_of_mul_lt_mul_right c1 hπ.le
    have d2 : ((-1 : ℤ) : ℝ) < ((k' - k : ℤ) : ℝ) := by
      push_cast
      exact lt_of_mul_lt_mul_right c2 hπ.le
    have e1 := Int.cast_lt.1 d1
    have e2 := Int.cast_lt.1 d2
    omega
  let η : ℝ → ℝ := fun x => ψ (φ x - k * (2 * Real.pi))
  have hψχ : ∀ x, ψ (χ x) = x := fun x => hχm.injective (hχψ _)
  have hψc : Continuous ψ :=
    hψm.monotone.continuous_of_surjective fun x => ⟨χ x, hψχ x⟩
  obtain ⟨ε, hε, hbound⟩ := exists_rimBound hρ p q hne fun f t ht h0 =>
    ((mem_interior_iff_discFun hρ.ne').1 ((strictConvex_roundDisc o ρ).openSegment_subset (hp f)
      (hq f) (hne f) (lineMap_mem_openSegment ℝ _ _ ht))).ne h0
  obtain ⟨K, hKrim, hKS, -, hKU⟩ := exists_rimCorrection hρ θ (η := η)
    (hψc.comp (hφc.sub continuous_const))
    (fun x y h => hψm (sub_lt_sub_right (hφm h) _))
    (fun x => by simp only [η, hφt, ← hψt]; congr 1; ring)
    (fun x => by simp only [η, hk, add_sub_cancel_right, hψχ])
    (S := ⋃ f, segment ℝ (p f) (q f)) (κ := ρ ^ 2 - 1) (by linarith) hε fun z hz => by
      obtain ⟨f, hf⟩ := mem_iUnion.1 hz
      rcases hbound f z hf with h' | ⟨w, hw, h0, h'⟩
      · exact .inl h'
      · rcases hw with rfl | rfl
        · exact .inr ⟨⟨(f, false), h0⟩, by rw [hθ]; exact h'⟩
        · exact .inr ⟨⟨(f, true), h0⟩, by rw [hθ]; exact h'⟩
  refine ⟨K.trans g, ?_, fun z hz => ?_, fun f z hz => ?_⟩
  · rw [show ⇑(K.trans g) = ⇑g ∘ ⇑K from rfl, image_comp, hKU, hgU]
  · obtain ⟨x, rfl⟩ := exists_angle hρ ((mem_frontier_iff_discFun hρ.ne').1 hz)
    rw [Homeomorph.trans_apply, hKrim, hgχ, hHφ, hχψ]
    refine Prod.ext ?_ ?_ <;>
      simp [circlePlanePoint, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  · rw [Homeomorph.trans_apply, hKS z (mem_iUnion.2 ⟨f, hz⟩)]

/-- A crossing of a diagram that fits a disc is numbered below when a segment at it is outside. -/
theorem lt_of_not_inDisc {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} (hD : FitsDisc D U m)
    {x : Fin D.numCrossings} (h : ¬InDisc D U (D.overEdge x) ∨ ¬InDisc D U (D.underEdge x)) :
    (x : ℕ) < m := by
  by_contra hm
  obtain ⟨ho, hu⟩ := hD.2.2.2 x (not_lt.1 hm)
  exact h.elim (· ho) (· hu)

/-- A crossing numbered below has no segment in the disc. -/
theorem not_inDisc_of_lt {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} (hD : FitsDisc D U m)
    (hU : StrictConvex ℝ U) {x : Fin D.numCrossings} (hx : (x : ℕ) < m) :
    ¬InDisc D U (D.overEdge x) ∧ ¬InDisc D U (D.underEdge x) := by
  have key : ∀ e, D.tail e ∈ corners D x → D.head e ∈ corners D x → ¬InDisc D U e :=
    fun e ht hh hin => by
      obtain ⟨y, hy⟩ : (openSegment ℝ (D.tail e) (D.head e)).Nonempty :=
        ⟨_, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
      exact eq_empty_iff_forall_notMem.1 (hD.2.2.1 x hx) y
        ⟨segment_subset_convexHull ht hh (openSegment_subset_segment ℝ _ _ hy),
          hU.openSegment_subset hin.1 hin.2 (D.tail_ne_head e) hy⟩
  exact ⟨key _ (by simp [corners]) (by simp [corners]),
    key _ (by simp [corners]) (by simp [corners])⟩

/-- With the inside of one diagram, whose crossings there keep off the rim, and the outside of
another the crossings stay apart. -/
theorem crossingsApart_of_parts {D₀ D E : DrawnDiagram} {U : Set (ℝ × ℝ)} {m₀ m : ℕ}
    (h₀ : CrossingsApart D₀) (h : CrossingsApart D)
    (hplain : ∀ x : Fin D₀.numCrossings, m₀ ≤ (x : ℕ) → corners D₀ x ⊆ interior U)
    (hag : AgreeOutside E D U m) (hin : SameInside D₀ E U m₀ m) : CrossingsApart E := by
  obtain ⟨hU, -, -, -, -, hE, hD, hout, hox⟩ := hag
  obtain ⟨hins, hn, hix⟩ := hin
  -- the ends of a segment at a crossing inside are those of one there in the first diagram
  have hinner : ∀ (x : Fin E.numCrossings), m ≤ (x : ℕ) → ∃ y : Fin D₀.numCrossings,
      m₀ ≤ (y : ℕ) ∧ D₀.tail (D₀.overEdge y) = E.tail (E.overEdge x) ∧
      D₀.head (D₀.overEdge y) = E.head (E.overEdge x) ∧
      D₀.tail (D₀.underEdge y) = E.tail (E.underEdge x) ∧
      D₀.head (D₀.underEdge y) = E.head (E.underEdge x) := fun x hx =>
    ⟨⟨x + m₀ - m, by omega⟩, by simp only; omega, hix _ x (by simp only; omega)
      (by simp only; omega)⟩
  have plain_in : ∀ e, InDisc E U e → ∀ f, D₀.tail f = E.tail e → D₀.IsPlain f → E.IsPlain e := by
    intro e he f hf hp x
    constructor <;> intro hxe
    all_goals
      have hx : m ≤ (x : ℕ) := not_lt.1 fun hlt => by
        obtain ⟨h1, h2⟩ := not_inDisc_of_lt hE hU hlt
        subst hxe
        first | exact h1 he | exact h2 he
      obtain ⟨y, -, ho, -, hu, -⟩ := hinner x hx
      subst hxe
      first
        | exact (hp y).1 (D₀.tail_injective (ho.trans hf.symm))
        | exact (hp y).2 (D₀.tail_injective (hu.trans hf.symm))
  have plain_out : ∀ e, ¬InDisc E U e → ∀ f, D.tail f = E.tail e → D.IsPlain f → E.IsPlain e := by
    intro e he f hf hp x
    constructor <;> intro hxe
    all_goals
      subst hxe
      have hlt := lt_of_not_inDisc hE (x := x) (by first | exact .inl he | exact .inr he)
      obtain ⟨ho, -, hu, -⟩ := hox x ⟨x, hlt.trans_le hD.1⟩ rfl hlt
      first
        | exact (hp _).1 (D.tail_injective (ho.symm.trans hf.symm))
        | exact (hp _).2 (D.tail_injective (hu.symm.trans hf.symm))
  -- a segment inside that ends on the rim is plain
  have plain_rim : ∀ e, InDisc E U e → (E.tail e ∉ interior U ∨ E.head e ∉ interior U) →
      E.IsPlain e := by
    intro e he hrim x
    constructor <;> intro hxe
    all_goals
      have hx : m ≤ (x : ℕ) := not_lt.1 fun hlt => by
        obtain ⟨h1, h2⟩ := not_inDisc_of_lt hE hU hlt
        subst hxe
        first | exact h1 he | exact h2 he
      obtain ⟨y, hy, ho, ho', hu, hu'⟩ := hinner x hx
      subst hxe
      have hc := hplain y hy
      simp only [corners, insert_subset_iff, singleton_subset_iff, ho, ho', hu, hu'] at hc
      rcases hrim with h | h <;> exact h (by simp only [hc])
  intro e e' het
  by_cases he : InDisc E U e <;> by_cases he' : InDisc E U e'
  · obtain ⟨f, -, hf⟩ := hins.superset ⟨e, he, rfl⟩
    obtain ⟨f', -, hf'⟩ := hins.superset ⟨e', he', rfl⟩
    exact (h₀ f f' ((congrArg Prod.fst hf').symm.trans (het.trans (congrArg Prod.snd hf)))).imp
      (plain_in e he f (congrArg Prod.fst hf).symm)
      (plain_in e' he' f' (congrArg Prod.fst hf').symm)
  · exact .inl (plain_rim e he (.inr (het ▸
      notMem_interior_of_not_inDisc hE he' (left_mem_segment ℝ _ _))))
  · exact .inr (plain_rim e' he' (.inl (het ▸
      notMem_interior_of_not_inDisc hE he (right_mem_segment ℝ _ _))))
  · obtain ⟨f, -, hf⟩ := hout.subset ⟨e, he, rfl⟩
    obtain ⟨f', -, hf'⟩ := hout.subset ⟨e', he', rfl⟩
    exact (h f f' ((congrArg Prod.fst hf').symm.trans (het.trans (congrArg Prod.snd hf)))).imp
      (plain_out e he f (congrArg Prod.fst hf).symm)
      (plain_out e' he' f' (congrArg Prod.fst hf').symm)

variable {L L' M : Canon.Link} {m₀ m : ℕ}

/-- **Splicing drawings.**  Let a link agree with a second one outside a disc, and let a motion of
space over one of the plane carry a first one over the disc onto it, taking the ends on the rim to
where two charts put them alike.  A diagram with the inside of a drawing of the first and the
outside of one of the second draws the link, by a chart that is the second one outside. -/
theorem exists_drawn_spliced (hcrU : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (hcrV : CrossesRim (Knot.Link.ofPeriodOne L' (Equiv.refl _)) c r) (hgen : M.IsGeneric)
    (hagree : M.AgreesOn L' (Canon.openRoundDisc c r)ᶜ)
    {ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)} {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hiso' : ∃ χ : PlaneIsotopy, ∀ P, χ.toFun 1 P = φ P)
    (hproj' : ∀ x, planeProj (ψ x) = φ (planeProj x))
    (hφU : φ '' Canon.roundDisc c r = Canon.roundDisc c r)
    (hup : ∀ x y, planeProj x = planeProj y → x 2 < y 2 → ψ x 2 < ψ y 2)
    (hmem : ∀ x, planeProj x ∈ Canon.roundDisc c r → (ψ x ∈ M.image ↔ x ∈ L.image))
    (hfwd : ∀ i s, L.shadow i s ∈ Canon.roundDisc c r → ∀ j t,
      M.curve j t = ψ (L.curve i s) → ∃ k : ℝ, 0 < k ∧
        HasDerivAt (fun v => ψ (L.curve i v)) (k • deriv (M.curve j) t) s)
    {A₀ : Drawn L} {A : Drawn L'} {n : ℕ} {e e' : Fin n → Canon.PictureEnd}
    (he' : ∀ k v, ((L'.shadow k v).1 - c.1) ^ 2 + ((L'.shadow k v).2 - c.2) ^ 2 = r ^ 2 →
      ∃ j, (e' j).1 = L'.curve k v)
    (hends : ∀ j, ψ (e j).1 = (e' j).1)
    (hchart : ∀ j, A.chart (A₀.chart.symm (planeProj (e j).1)) = planeProj (e' j).1)
    {E : GlFoam.DrawnDiagram} (hρ : 0 < ρ)
    (hdisc₀ : A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hdisc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀)
    (hplain : ∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
      FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ))
    (hag : AgreeOutside E A.diagram (Canon.roundDisc o ρ) m)
    (hin : SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m) :
    ∃ B : Drawn M, B.diagram = E ∧
      B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r ∧
      EqOn B.chart A.chart (Canon.openRoundDisc o ρ)ᶜ := by
  classical
  replace hdisc₀ : A₀.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r := hdisc₀
  replace hdisc : A.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r := hdisc
  set D := FoamCat.roundDisc o ρ with hDdef
  have hr := hcrU.radius_pos
  have hsc : StrictConvex ℝ D := strictConvex_roundDisc o ρ
  have hcr := crossesRim_of_agreesOn hagree hcrV
  have hintU : interior (FoamCat.roundDisc c r) = Canon.openRoundDisc c r :=
    Set.ext fun _ => (mem_interior_iff_discFun hr.ne').trans sub_neg
  obtain ⟨-, -, -, huE, -, hfitE, hfitA, hout, hox⟩ := id hag
  obtain ⟨hins, hn, hix⟩ := id hin
  have hproj : ∃ P : Diagram.PlaneDiagram M.numComponents,
      P.IsProjectionOf (Knot.Link.ofPeriodOne M (Equiv.refl _)) :=
    Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
      (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact hgen)
  -- the chart inside before the correction
  set g := A₀.chart.trans φ with hgdef
  have hgiso : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x :=
    exists_planeIsotopy_trans A₀.draws.1 hiso'
  have hgU : g '' D = FoamCat.roundDisc c r := by
    rw [show ⇑g = ⇑φ ∘ ⇑A₀.chart from rfl, image_comp, hdisc₀]
    exact hφU
  -- the marks
  have hmark : ∀ z, (∃ i t, planeProj (Knot.Link.ofPeriodOne M (Equiv.refl _) i t) = g z ∧
      discFun c r (g z) = 0) → A.chart z = g z := by
    rintro z ⟨i, t, hit, h0⟩
    set y := Knot.Link.ofPeriodOne M (Equiv.refl _) i t with hy
    have hyrim : ((y 0 - c.1) ^ 2 + (y 1 - c.2) ^ 2 = r ^ 2) := by
      have := sub_eq_zero.1 (hit ▸ h0 : discFun c r (planeProj y) = 0)
      exact this
    have hyV : y ∈ L'.image := (hagree.mem_iff y fun hlt =>
      (show _ < r ^ 2 from hlt).ne hyrim).2 (mem_iUnion.2 ⟨_, _, rfl⟩)
    obtain ⟨k, v, hkv⟩ := mem_iUnion.1 hyV
    obtain ⟨j, hj⟩ := he' k v (by
      show (L'.curve k v 0 - c.1) ^ 2 + (L'.curve k v 1 - c.2) ^ 2 = r ^ 2
      rw [hkv]
      exact hyrim)
    rw [hkv] at hj
    have hcy : ψ (e j).1 = y := (hends j).trans hj
    have hgz : g (A₀.chart.symm (planeProj (e j).1)) = planeProj y := by
      rw [hgdef, Homeomorph.trans_apply, Homeomorph.apply_symm_apply, ← hproj', hcy]
    obtain rfl : z = A₀.chart.symm (planeProj (e j).1) := g.injective (hit.symm.trans hgz.symm)
    rw [hchart, hj, hgz]
  -- the parts
  rcases isEmpty_or_nonempty (Fin M.numComponents) with hnc | hnc
  · have : IsEmpty (Fin E.numEdges) := ⟨fun e => by
      by_cases he : InDisc E D e
      · obtain ⟨f, hfD, -⟩ := hins.superset ⟨e, he, rfl⟩
        obtain ⟨co, uo, hrun⟩ := exists_runsAlong_inDisc A₀.draws hcrU hdisc₀ hfit.2.1
        have hx : A₀.chart (lineMap (A₀.diagram.tail f) (A₀.diagram.head f) (0 : ℝ)) ∈
            FoamCat.roundDisc c r := by
          rw [AffineMap.lineMap_apply_zero]
          exact hdisc₀.subset (mem_image_of_mem _ hfD.1)
        rw [← (hrun.1 f hfD).2.2 0 (left_mem_Icc.2 zero_le_one)] at hx
        obtain ⟨i, -⟩ := mem_iUnion.1 ((hmem _ hx).2 (mem_iUnion.2 ⟨_, _, rfl⟩))
        exact hnc.elim i
      · obtain ⟨f, hfD, -⟩ := hout.subset ⟨e, he, rfl⟩
        obtain ⟨co, uo, hrun⟩ := exists_runsAlong_not_inDisc A.draws hcrV hdisc
        have hx : A.chart (lineMap (A.diagram.tail f) (A.diagram.head f) (0 : ℝ)) ∉
            Canon.openRoundDisc c r := fun hlt => ((discFun_map hr.ne' hdisc _).2 (by
          rw [AffineMap.lineMap_apply_zero]
          exact notMem_interior_of_not_inDisc hfitA hfD (left_mem_segment ℝ _ _))).not_gt
            (sub_neg.2 hlt)
        rw [← (hrun.1 f hfD).2.2 0 (left_mem_Icc.2 zero_le_one)] at hx
        obtain ⟨i, -⟩ := mem_iUnion.1 ((hagree.mem_iff _ hx).1 (mem_iUnion.2 ⟨_, _, rfl⟩))
        exact hnc.elim i⟩
    have : IsEmpty (Fin E.numCrossings) := E.overEdge.isEmpty
    exact ⟨⟨E, huE, crossingsApart_of_parts A₀.apart A.apart hplain hag hin, A.chart,
      A.draws.1, hproj, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      fun i => isEmptyElim i, isEmptyElim⟩, rfl, hdisc, eqOn_refl _ _⟩
  -- inside
  obtain ⟨c₀, u₀, hrun₀⟩ := exists_runsAlong_inDisc A₀.draws hcrU hdisc₀ hfit.2.1
  have hΩ₀ : ∀ e, InDisc A₀.diagram D e → ∀ s ∈ Icc (0 : ℝ) 1,
      A₀.chart (lineMap (A₀.diagram.tail e) (A₀.diagram.head e) s) ∈ FoamCat.roundDisc c r :=
    fun e he s hs => hdisc₀.subset (mem_image_of_mem _ (hsc.convex.segment_subset he.1 he.2
      (segment_eq_image_lineMap ℝ (A₀.diagram.tail e) (A₀.diagram.head e) ▸
        mem_image_of_mem _ hs)))
  obtain ⟨c₁, u₁, hrun₁⟩ := hrun₀.exists_map (ψ := ψ) (φ := φ)
    (R' := FoamCat.roundDisc c r) ψ.continuous hproj' hΩ₀
    (fun x hx hxΩ => (hmem x hxΩ).2 hx)
    (fun i s hs j t hjt => hfwd i s hs j t hjt)
    (fun y hy hyΩ => by
      have hxΩ : planeProj (ψ.symm y) ∈ FoamCat.roundDisc c r := by
        rw [← φ.injective.mem_set_image, ← hproj',
          Homeomorph.apply_symm_apply]
        exact hφU.superset hyΩ
      refine ⟨ψ.symm y, (hmem _ hxΩ).1 ?_, hxΩ, ψ.apply_symm_apply y⟩
      rwa [Homeomorph.apply_symm_apply])
    fun x _ y _ hxy _ hlt => hup x y hxy hlt
  obtain ⟨ci, ui, hinn⟩ := exists_runsAlong_transfer hrun₁ hins fun x hxo hxu => by
    have hx : m ≤ (x : ℕ) := not_lt.1 fun hlt => (not_inDisc_of_lt hfitE hsc hlt).1 hxo
    obtain ⟨ho, -, hu, -⟩ := hix ⟨x + m₀ - m, by omega⟩ x (by simp only; omega)
      (by simp only; omega)
    exact ⟨_, ho, hu⟩
  -- outside
  obtain ⟨c₂, u₂, hrun₂⟩ := exists_runsAlong_not_inDisc A.draws hcrV hdisc
  rw [hintU] at hrun₂
  have hΩ₂ : ∀ e, ¬InDisc A.diagram D e → ∀ s ∈ Icc (0 : ℝ) 1,
      A.chart (lineMap (A.diagram.tail e) (A.diagram.head e) s) ∈ (Canon.openRoundDisc c r)ᶜ :=
    fun e he s hs hlt => ((discFun_map hr.ne' hdisc _).2 (notMem_interior_of_not_inDisc hfitA he
      (segment_eq_image_lineMap ℝ (A.diagram.tail e) (A.diagram.head e) ▸
        mem_image_of_mem _ hs))).not_gt (sub_neg.2 hlt)
  obtain ⟨c₃, u₃, hrun₃⟩ := hrun₂.exists_agreesOn hΩ₂ hagree.symm
  obtain ⟨co, uo, houtr⟩ := exists_runsAlong_transfer hrun₃ hout.symm fun x hxo _ => by
    have hlt : (x : ℕ) < m := lt_of_not_inDisc hfitE (.inl hxo)
    obtain ⟨ho, -, hu, -⟩ := hox x ⟨x, hlt.trans_le hfitA.1⟩ rfl hlt
    exact ⟨_, ho.symm, hu.symm⟩
  -- the chart
  obtain ⟨g', hg'U, hg'rim, hg'seg⟩ := exists_rimFitted hρ hr A.draws.1 hgiso hdisc hgU
    (fun f : {f // InDisc E D f} => E.tail f.1) (fun f => E.head f.1) (fun f => f.2.1)
    (fun f => f.2.2) (fun f => E.tail_ne_head f.1) fun f w hw h0 => by
      obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, w = lineMap (E.tail f.1) (E.head f.1) s := by
        rcases hw with rfl | rfl
        exacts [⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
      refine (hmark _ ⟨ci f.1, ui f.1 s, (hinn.1 f.1 f.2).2.2 s hs,
        discFun_map_eq_zero hr.ne' hgU (mem_roundDisc_iff_discFun.2 h0.le) fun hi => ?_⟩).symm
      exact ((mem_interior_iff_discFun hρ.ne').1 hi).ne h0
  obtain ⟨h, hiso, hhg, hhA, himg⟩ := exists_gluedChart (isCompact_roundDisc o ρ) hsc.convex
    ⟨o, lt_mem_interior (by simpa using pow_pos hρ 2)⟩ A.draws.1 hg'rim (hg'U.trans hdisc.symm)
  have hsegI : ∀ e, InDisc E D e → ∀ s ∈ Icc (0 : ℝ) 1,
      h (lineMap (E.tail e) (E.head e) s) = g (lineMap (E.tail e) (E.head e) s) :=
    fun e he s hs => by
    have hz := segment_eq_image_lineMap ℝ (E.tail e) (E.head e) ▸ mem_image_of_mem
      (lineMap (E.tail e) (E.head e) : ℝ → ℝ × ℝ) hs
    rw [hhg (hsc.convex.segment_subset he.1 he.2 hz)]
    exact hg'seg ⟨e, he⟩ hz
  have hsegO : ∀ e, ¬InDisc E D e → ∀ s ∈ Icc (0 : ℝ) 1,
      h (lineMap (E.tail e) (E.head e) s) = A.chart (lineMap (E.tail e) (E.head e) s) :=
    fun e he s hs => hhA (notMem_interior_of_not_inDisc hfitE he
      (segment_eq_image_lineMap ℝ (E.tail e) (E.head e) ▸ mem_image_of_mem _ hs))
  have hj : ∀ e e', InDisc E D e → ¬InDisc E D e' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      lineMap (E.tail e') (E.head e') s' = lineMap (E.tail e) (E.head e) s →
      Knot.Link.ofPeriodOne M (Equiv.refl _) (ci e) (ui e s) =
        Knot.Link.ofPeriodOne M (Equiv.refl _) (co e') (uo e' s') := by
    intro e e' he he' s hs s' hs' heq
    have p1 : planeProj (Knot.Link.ofPeriodOne M (Equiv.refl _) (ci e) (ui e s)) =
        h (lineMap (E.tail e) (E.head e) s) :=
      ((hinn.1 e he).2.2 s hs).trans (hsegI e he s hs).symm
    have p2 : planeProj (Knot.Link.ofPeriodOne M (Equiv.refl _) (co e') (uo e' s')) =
        h (lineMap (E.tail e) (E.head e) s) := by
      rw [(houtr.1 e' he').2.2 s' hs', ← hsegO e' he' s' hs', heq]
    refine hcr.injective _ _ _ _ (p1.trans p2.symm) ?_
    rw [p1, mem_frontier_iff_discFun hr.ne']
    refine discFun_map_eq_zero hr.ne' (himg.trans hdisc) (hsc.convex.segment_subset he.1 he.2
      (segment_eq_image_lineMap ℝ (E.tail e) (E.head e) ▸ mem_image_of_mem _ hs)) ?_
    rw [← heq]
    exact notMem_interior_of_not_inDisc hfitE he'
      (segment_eq_image_lineMap ℝ (E.tail e') (E.head e') ▸ mem_image_of_mem _ hs')
  let comp : Fin E.numEdges → Fin M.numComponents := fun e =>
    if InDisc E D e then ci e else co e
  let u : Fin E.numEdges → ℝ → ℝ := fun e => if InDisc E D e then ui e else uo e
  have hI : ∀ e, InDisc E D e → comp e = ci e ∧ u e = ui e := fun e he =>
    ⟨if_pos he, if_pos he⟩
  have hO : ∀ e, ¬InDisc E D e → comp e = co e ∧ u e = uo e := fun e he =>
    ⟨if_neg he, if_neg he⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨⟨E, huE, crossingsApart_of_parts A₀.apart A.apart hplain hag hin, h, hiso, hproj,
    comp, u, fun e => ?_, fun e e' het => ?_, fun i θ => ?_, fun x s hs s' hs' heq => ?_⟩, rfl,
    himg.trans hdisc, ?_⟩
  · by_cases he : InDisc E D e
    · rw [(hI e he).1, (hI e he).2]
      exact ⟨(hinn.1 e he).1, (hinn.1 e he).2.1, fun s hs =>
        ((hinn.1 e he).2.2 s hs).trans (hsegI e he s hs).symm⟩
    · rw [(hO e he).1, (hO e he).2]
      exact ⟨(houtr.1 e he).1, (houtr.1 e he).2.1, fun s hs =>
        ((houtr.1 e he).2.2 s hs).trans (hsegO e he s hs).symm⟩
  · by_cases he : InDisc E D e <;> by_cases he' : InDisc E D e'
    · rw [(hI e he).1, (hI e he).2, (hI e' he').1, (hI e' he').2]
      exact hinn.2.1 e e' he he' het
    · rw [(hI e he).1, (hI e he).2, (hO e' he').1, (hO e' he').2]
      exact (hj e e' he he' 1 h01.2 0 h01.1 (by simpa using het)).symm
    · rw [(hO e he).1, (hO e he).2, (hI e' he').1, (hI e' he').2]
      exact hj e' e he' he 0 h01.1 1 h01.2 (by simpa using het.symm)
    · rw [(hO e he).1, (hO e he).2, (hO e' he').1, (hO e' he').2]
      exact houtr.2.1 e e' he he' het
  · by_cases hV : planeProj (Knot.Link.ofPeriodOne M (Equiv.refl _) i θ) ∈
      FoamCat.roundDisc c r
    · obtain ⟨e, he, s, hs, hes⟩ := hinn.2.2.1 i θ hV
      exact ⟨e, s, hs, by rw [(hI e he).1, (hI e he).2]; exact hes⟩
    · obtain ⟨e, he, s, hs, hes⟩ := houtr.2.2.1 i θ fun h' => hV (le_of_lt (α := ℝ) h')
      exact ⟨e, s, hs, by rw [(hO e he).1, (hO e he).2]; exact hes⟩
  · rcases lt_or_ge (x : ℕ) m with hx | hx
    · obtain ⟨ho, hu⟩ := not_inDisc_of_lt hfitE hsc hx
      rw [(hO _ ho).1, (hO _ ho).2, (hO _ hu).1, (hO _ hu).2]
      exact houtr.2.2.2 x ho hu s hs s' hs' heq
    · obtain ⟨ho, hu⟩ := hfitE.2.2.2 x hx
      rw [(hI _ ho).1, (hI _ ho).2, (hI _ hu).1, (hI _ hu).2]
      exact hinn.2.2.2 x ho hu s hs s' hs' heq
  · intro z hz
    refine hhA fun hi => hz ?_
    exact sub_neg.1 ((mem_interior_iff_discFun hρ.ne').1 hi)

variable {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁} {a b : ℝ}
  {U V : Canon.DrawnDiagram}

/-- **A diagram with the inside of the first slice and the outside of the last draws the spliced
link**, by a chart that is the last one's outside. -/
theorem exists_drawn_splice (hwin : G.IsWindow c r a b) (hU : G.IsSliceAt a U.link)
    (hV : G.IsSliceAt b V.link) (S : G.Splice c r a b U.link V.link) {A₀ : Drawn U.link}
    {A : Drawn V.link} {E : GlFoam.DrawnDiagram} (hρ : 0 < ρ)
    (hdisc₀ : A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hdisc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfollow : RimFollows G c r a b A₀ A)
    (hfit : FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀)
    (hplain : ∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
      FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ))
    (hag : AgreeOutside E A.diagram (Canon.roundDisc o ρ) m)
    (hin : SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m) :
    ∃ B : Drawn S.link, B.diagram = E ∧
      B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r ∧
      EqOn B.chart A.chart (Canon.openRoundDisc o ρ)ᶜ := by
  obtain ⟨n, e, e', -, he', hmot, hchart⟩ := hfollow
  refine exists_drawn_spliced
    (crossesRim_of_rim hwin.radius_pos hwin.rim_transverse hwin.rim_injective
      (left_mem_Icc.2 hwin.lt.le) hU)
    (crossesRim_of_rim hwin.radius_pos hwin.rim_transverse hwin.rim_injective
      (right_mem_Icc.2 hwin.lt.le) hV) S.isGeneric_link S.agreesOn S.exists_isotopy
    S.planeProj_carry S.image_roundDisc S.carry_lt (fun x hx => S.image_link ▸ S.mem_iff x hx)
    S.forward he'.2.1 (fun j => ?_) hchart hρ hdisc₀ hdisc hfit hplain hag hin
  obtain ⟨-, ξ, hξ, hξa, hξb, hm⟩ := hmot j
  rw [← hξa, S.carry_rim ξ hξ hm, hξb]

end FloerLinks.LocalMaps

end
