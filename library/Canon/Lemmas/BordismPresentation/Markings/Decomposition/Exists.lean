/-
Every surface of type (g, n, 0) with negative Euler characteristic has a cutting into
pairs of pants.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Cutting
import Canon.Lemmas.Surface.ClosedTypes.SmallGluings
import Canon.Lemmas.Surface.ClosedTypes.Split
import Canon.Lemmas.Surface.PantsType
import Canon.Lemmas.Surface.PlanarSubset
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Cutting typed surfaces into pairs of pants

A surface of type `(g, n, 0)` with `2 g + n ≥ 3` is cut into pairs of pants: it is
split along circles down to the types `(0, 3, 0)`, the pair of pants, and `(1, 1, 0)`, which is
the torus minus a disc and is cut along a meridian.

## Main results

* `BordismPresentation.Markings.nonempty_pantsCutting`
-/

noncomputable section

open Set Topology Metric Function Surface

namespace BordismPresentation.Markings

universe u

/-- The pair of pants needs no cut. -/
theorem nonempty_cutting_zero_three {P : Type u} [TopologicalSpace P] [T2Space P]
    (hP : IsOfType P 0 3 0) : Nonempty (PantsCutting P) := by
  obtain ⟨δ, hδ, hδi, hδb, hδd, -⟩ := exists_boundary_circles hP
  obtain ⟨H, ε, hH⟩ := PantsModel.isOfType_pantsSurface.exists_homeomorph_of_circles hP
    continuous_pantsCircle injective_pantsCircle not_isPlanarAt_pantsCircle disjoint_pantsCircle
    hδ hδi hδb hδd
  refine nonempty_cutting_of_pants H H.continuous H.injective.injOn (C := ∅) finite_empty
    (fun _ h => h.elim) (pairwise_empty _) (fun _ h => h.elim) ?_ fun k =>
    ⟨H.injective.comp (injective_pantsCircle k), Or.inr fun z => ?_⟩
  · ext x
    obtain ⟨p, rfl⟩ := H.surjective x
    rw [H.injective.mem_set_image]
    simp [isPlanarAt_homeomorph_iff]
  · rw [isPlanarAt_homeomorph_iff]
    exact not_isPlanarAt_pantsCircle k z

/-- The reals as the open interval from `-1` to `1`, openly embedded. -/
theorem exists_squash : ∃ f : ℝ → ℝ, IsOpenEmbedding f ∧ ∀ t, f t ∈ Ioo (-1 : ℝ) 1 :=
  ⟨fun t => (orderIsoIooNegOneOne ℝ t : ℝ), isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
    (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding, fun t => (orderIsoIooNegOneOne ℝ t).2⟩

/-- A disc in the open cylinder. -/
theorem exists_disc_cylinder : ∃ d : EuclideanSpace ℝ (Fin 2) → Circle × unitInterval,
    IsOpenEmbedding d ∧ ∀ v, (d v).2 ≠ 0 ∧ (d v).2 ≠ 1 := by
  obtain ⟨f, hf, hfI⟩ := exists_squash
  have h1 : IsOpenEmbedding fun t : ℝ => Circle.exp (f t) := by
    refine .of_continuous_injective_isOpenMap (Circle.exp.continuous.comp hf.continuous)
      (fun s t h => hf.injective ?_) (isLocalHomeomorph_circleExp.isOpenMap.comp hf.isOpenMap)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hs := hfI s
    have ht := hfI t
    have hm1 : (m : ℝ) < 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_gt_three]
    have hm2 : (-1 : ℝ) < m := by nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_gt_three]
    have hm1' : m < 1 := by exact_mod_cast hm1
    have hm2' : -1 < m := by exact_mod_cast hm2
    obtain rfl : m = 0 := by omega
    simpa using hm
  have hmem : ∀ t, 1 / 2 + f t / 4 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [(hfI t).1], by linarith [(hfI t).2]⟩
  have h2' : IsOpenEmbedding fun t : ℝ => 1 / 2 + f t / 4 :=
    (Homeomorph.addLeft (1 / 2 : ℝ)).isOpenEmbedding.comp
      ((Homeomorph.mulRight₀ (4⁻¹ : ℝ) (by norm_num)).isOpenEmbedding.comp hf)
  have h2 : IsOpenEmbedding fun t : ℝ => (⟨1 / 2 + f t / 4, hmem t⟩ : unitInterval) :=
    ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val h2'.isEmbedding, by
      rw [show range (fun t : ℝ => (⟨1 / 2 + f t / 4, hmem t⟩ : unitInterval)) =
          Subtype.val ⁻¹' range (fun t : ℝ => 1 / 2 + f t / 4) from Set.ext fun y =>
        ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩]
      exact h2'.isOpen_range.preimage continuous_subtype_val⟩
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toHomeomorph
  refine ⟨_, (h1.prodMap h2).comp e.isOpenEmbedding, fun v => ⟨?_, ?_⟩⟩ <;>
    intro h <;> have := congrArg Subtype.val h <;> simp [Prod.map] at this <;>
    linarith [(hfI (e v).2).1, (hfI (e v).2).2]

/-- The torus minus a disc is cut along a meridian. -/
theorem nonempty_cutting_one_one {P : Type u} [TopologicalSpace P] [T2Space P]
    (hP : IsOfType P 1 1 0) : Nonempty (PantsCutting P) := by
  classical
  obtain ⟨r, hrc, hrs, hr⟩ := exists_torus_cylinder
  obtain ⟨d', hd', hd'e⟩ := exists_disc_cylinder
  have hcyl : ∀ x : Circle × unitInterval, x.2 ≠ 0 → x.2 ≠ 1 → IsPlanarAt x := by
    intro x h0 h1
    by_contra hx
    obtain ⟨i, z, rfl⟩ := isOfType_cylinder.exists_eq_of_not_isPlanarAt
      (γ := ![fun w : Circle => (w, (0 : unitInterval)), fun w : Circle => (w, (1 : unitInterval))])
      (fun i => by fin_cases i <;> exact Continuous.prodMk_left _)
      (fun i => by fin_cases i <;> exact fun a b e => congrArg Prod.fst e)
      (fun i z => by
        fin_cases i
        exacts [not_isPlanarAt_cylinder_end z (Or.inl rfl),
          not_isPlanarAt_cylinder_end z (Or.inr rfl)])
      (fun i j hij => by
        refine disjoint_left.2 ?_
        rintro _ ⟨z, rfl⟩ ⟨w, h⟩
        fin_cases i <;> fin_cases j <;> first | exact hij rfl | simp at h) hx
    fin_cases i
    exacts [h0 rfl, h1 rfl]
  -- the fibres off the ends
  have hfib : ∀ x y : Circle × unitInterval, x.2 ≠ 0 → x.2 ≠ 1 → r x = r y → x = y := by
    intro x y h0 h1 e
    rcases (hr x y).1 e with e | ⟨w, rfl, -⟩ | ⟨w, -, rfl⟩
    exacts [e, absurd rfl h0, absurd rfl h1]
  have hd : IsOpenEmbedding (r ∘ d') := by
    refine .of_continuous_injective_isOpenMap (hrc.comp hd'.continuous) (fun v w h =>
      hd'.injective (hfib _ _ (hd'e v).1 (hd'e v).2 h)) fun V hV => ?_
    have hW := hd'.isOpenMap V hV
    rw [image_comp, show r '' (d' '' V) = (r '' (d' '' V)ᶜ)ᶜ from ?_]
    · exact ((hW.isClosed_compl.isCompact.image hrc).isClosed).isOpen_compl
    ext y
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨x, hx, e⟩
      exact hx ⟨v, hv, hfib _ _ (hd'e v).1 (hd'e v).2 e.symm⟩
    · intro hy
      obtain ⟨x, rfl⟩ := hrs y
      exact ⟨x, by_contra fun hx => hy (mem_image_of_mem r hx), rfl⟩
  -- the cylinder minus the disc, and the torus minus it
  set K : Set (Circle × unitInterval) := (d' '' ball 0 1)ᶜ with hKdef
  set L : Set (Circle × Circle) := ((r ∘ d') '' ball 0 1)ᶜ with hLdef
  have hK : IsOfType K 0 3 0 :=
    isOfType_cylinder.compl_image_ball hd' fun v => hcyl _ (hd'e v).1 (hd'e v).2
  have hL : IsOfType L 1 1 0 :=
    isOfType_torus.compl_image_ball hd fun v => isPlanarAt_circle_prod_circle _
  have hKL : ∀ x : K, r x ∈ L := fun x ⟨v, hv, e⟩ =>
    x.2 ⟨v, hv, hfib _ _ (hd'e v).1 (hd'e v).2 e⟩
  -- the circles of the cylinder minus the disc
  have hend : ∀ (w : Circle) (t : unitInterval), t = 0 ∨ t = 1 → (w, t) ∈ K := by
    rintro w t ht ⟨v, -, e⟩
    rcases ht with rfl | rfl
    exacts [(hd'e v).1 (congrArg Prod.snd e), (hd'e v).2 (congrArg Prod.snd e)]
  have hsph : ∀ z : Circle, d' (circlePlane z) ∈ K := fun z ⟨v, hv, e⟩ => by
    rw [mem_ball_zero_iff, hd'.injective e, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  let δ : Fin 3 → Circle → K := ![fun w => ⟨(w, 0), hend w 0 (Or.inl rfl)⟩,
    fun w => ⟨(w, 1), hend w 1 (Or.inr rfl)⟩, fun z => ⟨d' (circlePlane z), hsph z⟩]
  have hδc : ∀ i, Continuous (δ i) := fun i => by
    fin_cases i
    exacts [(Continuous.prodMk_left _).subtype_mk _, (Continuous.prodMk_left _).subtype_mk _,
      (hd'.continuous.comp continuous_circlePlane).subtype_mk _]
  have hδi : ∀ i, Injective (δ i) := fun i => by
    fin_cases i
    exacts [fun a b e => congrArg (fun x : K => x.1.1) e,
      fun a b e => congrArg (fun x : K => x.1.1) e,
      fun a b e => injective_circlePlane (hd'.injective (congrArg Subtype.val e))]
  have hδb : ∀ i z, ¬ IsPlanarAt (δ i z) := by
    have hint : ∀ {x : K}, (x.1.2 = 0 ∨ x.1.2 = 1) → ¬ IsPlanarAt x := by
      rintro ⟨⟨w, t⟩, hwt⟩ ht hx
      have hopen : IsOpen (d' '' closedBall 0 1)ᶜ :=
        (((isCompact_closedBall _ _).image hd'.continuous).isClosed).isOpen_compl
      have hsub : (d' '' closedBall 0 1)ᶜ ⊆ K :=
        compl_subset_compl.2 (image_mono ball_subset_closedBall)
      have hm : (w, t) ∈ (d' '' closedBall 0 1)ᶜ := fun ⟨v, _, e⟩ =>
        ht.elim (fun h => (hd'e v).1 ((congrArg Prod.snd e).trans h))
          fun h => (hd'e v).2 ((congrArg Prod.snd e).trans h)
      have hi : IsOpenEmbedding (inclusion hsub) := ⟨IsEmbedding.inclusion hsub, by
        rw [range_inclusion]
        exact hopen.preimage continuous_subtype_val⟩
      exact not_isPlanarAt_cylinder_end w ht ((isPlanarAt_subtype_iff hopen (x := ⟨_, hm⟩)).2
        ((isPlanarAt_iff_of_isOpenEmbedding hi (x := ⟨_, hm⟩)).1 hx))
    intro i z
    fin_cases i
    · exact hint (Or.inl rfl)
    · exact hint (Or.inr rfl)
    · intro hx
      have hnhds := IsPlanarAt.mem_nhds_of_subtype (hsph z)
        (hcyl _ (hd'e _).1 (hd'e _).2) hx
      have hcl : circlePlane z ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_circlePlane]
      obtain ⟨v, hvK, hv⟩ := mem_closure_iff_nhds.1 hcl _
        (hd'.continuous.continuousAt.preimage_mem_nhds hnhds)
      exact hvK ⟨v, hv, rfl⟩
  have hδd : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j)) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, h⟩
    have h' := congrArg (fun x : K => x.1.2) h
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | exact absurd h' (hd'e _).1
      | exact absurd h' (hd'e _).2
      | exact absurd h'.symm (hd'e _).1
      | exact absurd h'.symm (hd'e _).2
      | simp [δ] at h'
  obtain ⟨H₀, ε, hH₀⟩ := PantsModel.isOfType_pantsSurface.exists_homeomorph_of_circles hK
    continuous_pantsCircle injective_pantsCircle not_isPlanarAt_pantsCircle disjoint_pantsCircle
    hδc hδi hδb hδd
  obtain ⟨a, ha, hai, hab, had, -⟩ := exists_boundary_circles hL
  obtain ⟨b, hb, hbi, hbb, hbd, -⟩ := exists_boundary_circles hP
  obtain ⟨H, -, -⟩ := hL.exists_homeomorph_of_circles hP ha hai hab had hb hbi hbb hbd
  let r' : K → L := fun x => ⟨r x, hKL x⟩
  have hr'c : Continuous r' := (hrc.comp continuous_subtype_val).subtype_mk _
  let μ : Circle → L := fun w => r' (δ 0 w)
  have hμi : Injective μ := fun v w e => by
    rcases (hr _ _).1 (congrArg Subtype.val e) with e | ⟨u, -, e⟩ | ⟨u, -, e⟩
    · exact congrArg Prod.fst e
    · exact absurd (congrArg Prod.snd e) (by simp [δ])
    · exact absurd (congrArg Prod.snd e) (by simp [δ])
  -- planar points
  have hLpl : ∀ y : L, IsPlanarAt y ↔ (y : Circle × Circle) ∉ (r ∘ d') '' sphere 0 1 := by
    intro y
    constructor
    · rintro hy ⟨v, hv, e⟩
      have hn := IsPlanarAt.mem_nhds_of_subtype y.2 (isPlanarAt_circle_prod_circle _) hy
      rw [← e] at hn
      obtain ⟨u, huL, hu⟩ := mem_closure_iff_nhds.1
        (show v ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) by
          rw [closure_ball _ one_ne_zero]
          exact sphere_subset_closedBall hv) _ (hd.continuous.continuousAt.preimage_mem_nhds hn)
      exact huL ⟨u, hu, rfl⟩
    · intro hy
      refine IsPlanarAt.of_mem_interior ?_ (isPlanarAt_circle_prod_circle _)
      refine mem_interior.2 ⟨((r ∘ d') '' closedBall 0 1)ᶜ,
        compl_subset_compl.2 (image_mono ball_subset_closedBall),
        (((isCompact_closedBall _ _).image hd.continuous).isClosed).isOpen_compl, ?_⟩
      rintro ⟨v, hv, e⟩
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
      exacts [y.2 ⟨v, mem_ball_zero_iff.2 h, e⟩, hy ⟨v, mem_sphere_zero_iff_norm.2 h, e⟩]
  have hrμ : ∀ x : K, r' x ∈ range μ ↔ x.1.2 = 0 ∨ x.1.2 = 1 := by
    intro x
    constructor
    · rintro ⟨w, e⟩
      by_contra h
      push Not at h
      exact h.1 (congrArg Prod.snd (hfib x _ h.1 h.2 (congrArg Subtype.val e).symm))
    · intro h
      refine ⟨x.1.1, Subtype.ext ((hr _ _).2 ?_)⟩
      rcases h with h | h
      · exact Or.inl (Prod.ext rfl h.symm)
      · exact Or.inr (Or.inl ⟨x.1.1, rfl, Prod.ext (zpow_one _).symm h⟩)
  have hKpl : ∀ x : K, IsPlanarAt x ↔ IsPlanarAt (r' x) ∧ r' x ∉ range μ := by
    intro x
    rw [hLpl, hrμ]
    constructor
    · refine fun hx => ⟨?_, fun h => ?_⟩
      · rintro ⟨v, hv, e⟩
        rw [← range_circlePlane] at hv
        obtain ⟨z, rfl⟩ := hv
        exact hδb 2 z ((Subtype.ext (hfib _ _ (hd'e _).1 (hd'e _).2 e) : δ 2 z = x) ▸ hx)
      · rcases h with h | h
        · exact hδb 0 x.1.1 ((Subtype.ext (Prod.ext rfl h.symm) : δ 0 x.1.1 = x) ▸ hx)
        · exact hδb 1 x.1.1 ((Subtype.ext (Prod.ext rfl h.symm) : δ 1 x.1.1 = x) ▸ hx)
    · rintro ⟨h1, h2⟩
      by_contra hx
      obtain ⟨i, z, rfl⟩ := hK.exists_eq_of_not_isPlanarAt hδc hδi hδb hδd hx
      fin_cases i
      exacts [h2 (Or.inl rfl), h2 (Or.inr rfl),
        h1 ⟨circlePlane z, mem_sphere_zero_iff_norm.2 (norm_circlePlane z), rfl⟩]
  have hq : ∀ p, IsPlanarAt p ↔
      IsPlanarAt (H (r' (H₀ p))) ∧ H (r' (H₀ p)) ∉ range (H ∘ μ) := fun p => by
    rw [← isPlanarAt_homeomorph_iff H₀, hKpl, isPlanarAt_homeomorph_iff, range_comp,
      H.injective.mem_set_image]
  refine nonempty_cutting_of_pants (fun p => H (r' (H₀ p)))
    (H.continuous.comp (hr'c.comp H₀.continuous)) ?_ (C := {range (H ∘ μ)}) (finite_singleton _)
    ?_ (pairwise_singleton _ _) ?_ ?_ fun k => ?_
  · intro p hp p' _ e
    have h' := (hKpl _).1 ((isPlanarAt_homeomorph_iff H₀).2 hp)
    rw [hrμ] at h'
    exact H₀.injective (Subtype.ext (hfib _ _ (fun h => h'.2 (Or.inl h)) (fun h => h'.2 (Or.inr h))
      (congrArg Subtype.val (H.injective e))))
  · rintro _ rfl
    exact ⟨H ∘ μ, ((H.continuous.comp (hr'c.comp (hδc 0))).isClosedEmbedding
      (H.injective.comp hμi)).isEmbedding, rfl⟩
  · rintro _ rfl _ ⟨w, rfl⟩
    rw [comp_apply, isPlanarAt_homeomorph_iff, hLpl]
    rintro ⟨v, -, e⟩
    exact (hd'e v).1 (congrArg Prod.snd (hfib _ _ (hd'e v).1 (hd'e v).2 e))
  · ext y
    simp only [sUnion_singleton, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨p, hp, e⟩ => e ▸ (hq p).1 hp, fun hy => ?_⟩
    obtain ⟨l, rfl⟩ := H.surjective y
    obtain ⟨x, hx⟩ := hrs l
    have hxK : x ∈ K := fun ⟨v, hv, e⟩ => l.2 ⟨v, hv, (congrArg r e).trans hx⟩
    have e : H (r' (H₀ (H₀.symm ⟨x, hxK⟩))) = H l := by
      rw [H₀.apply_symm_apply]
      exact congrArg H (Subtype.ext hx)
    exact ⟨_, (hq _).2 (e ▸ hy), e⟩
  · have hcomp : ∀ z, ((fun p => H (r' (H₀ p))) ∘ pantsCircle k) z =
        H (r' (δ k (z ^ ((ε k : ℤˣ) : ℤ)))) := fun z => congrArg (fun x => H (r' x)) (hH₀ k z)
    have hpow : Injective fun z : Circle => z ^ ((ε k : ℤˣ) : ℤ) := (signPow (ε k)).injective
    have hsurj : Surjective fun z : Circle => z ^ ((ε k : ℤˣ) : ℤ) := (signPow (ε k)).surjective
    refine ⟨?_, ?_⟩
    · rw [funext hcomp]
      refine H.injective.comp (Injective.comp (g := r' ∘ δ k) ?_ hpow)
      intro z w e
      fin_cases k
      · exact hμi e
      · rcases (hr _ _).1 (congrArg Subtype.val e) with e | ⟨u, e, -⟩ | ⟨u, e, -⟩
        · exact congrArg Prod.fst e
        · exact absurd (congrArg Prod.snd e) (by simp [δ])
        · exact absurd (congrArg Prod.snd e) (by simp [δ])
      · exact hδi 2 (Subtype.ext (hfib _ _ (hd'e _).1 (hd'e _).2 (congrArg Subtype.val e)))
    · have hend : ∀ i : Fin 3, (∀ w, r' (δ i w) = μ w) →
          range (fun z : Circle => H (r' (δ i (z ^ ((ε k : ℤˣ) : ℤ))))) = range (H ∘ μ) := by
        intro i hi
        simp only [hi]
        exact hsurj.range_comp (H ∘ μ)
      rw [funext hcomp]
      fin_cases k
      · exact Or.inl (mem_singleton_iff.2 (hend 0 fun w => rfl))
      · exact Or.inl (mem_singleton_iff.2 (hend 1 fun w =>
          Subtype.ext ((hr _ _).2 (Or.inr (Or.inr ⟨w, rfl, Prod.ext (zpow_one w).symm rfl⟩)))))
      · refine Or.inr fun z => ?_
        show ¬ IsPlanarAt (H (r' (H₀ (pantsCircle 2 z))))
        rw [hH₀, isPlanarAt_homeomorph_iff, hLpl, not_not]
        exact ⟨circlePlane _, mem_sphere_zero_iff_norm.2 (norm_circlePlane _), rfl⟩

/-- **Cutting into pairs of pants.**  A surface of type `(g, n, 0)` of negative Euler
characteristic, closed or not, is cut into pairs of pants. -/
theorem nonempty_pantsCutting {g n : ℕ} {P : Type u} [TopologicalSpace P] [CompactSpace P]
    [T2Space P] (hP : IsOfType P g n 0) (hgn : 3 ≤ 2 * g + n) :
    Nonempty (PantsCutting P) := by
  induction h : 2 * g + n using Nat.strong_induction_on generalizing g n P with
  | _ m ih =>
  subst h
  obtain ⟨γ, hγ, hγi, hγb, hγd, -⟩ := exists_boundary_circles hP
  -- a split into a small piece and the rest
  have key : ∀ g₀ g₁ k₀ k₁ : ℕ, g₀ + g₁ = g → k₀ + k₁ = n →
      (∀ (B : Set P), IsOfType ↥B g₀ (k₀ + 1) 0 → Nonempty (PantsCutting B)) →
      2 * g₁ + (k₁ + 1) < 2 * g + n → 3 ≤ 2 * g₁ + (k₁ + 1) → Nonempty (PantsCutting P) := by
    rintro g₀ g₁ k₀ k₁ rfl rfl hsmall hlt hbig
    obtain ⟨A, B, c, hA, hB, hAB, hint, hc, hci, hBt, hAt, hBc, hAc, hγA, hγB⟩ :=
      hP.exists_split hγ hγi hγb hγd
    have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
    obtain ⟨cA⟩ := ih _ hlt (P := A) hAt hbig rfl
    obtain ⟨cB⟩ := hsmall B hBt
    refine nonempty_cutting_union hA hB hAB hint hc hci (fun z => ?_) hAc hBc cA cB
    by_contra hz
    obtain ⟨i, w, e⟩ := hP.exists_eq_of_not_isPlanarAt hγ hγi hγb hγd hz
    have hcz : c z ∈ A ∩ B := hint ▸ mem_range_self z
    induction i using Fin.addCases with
    | left i => exact hγA i w (e ▸ hcz.1)
    | right i => exact hγB i w (e ▸ hcz.2)
  by_cases h3 : 3 ≤ n
  · by_cases h03 : g = 0 ∧ n = 3
    · obtain ⟨rfl, rfl⟩ := h03
      exact nonempty_cutting_zero_three hP
    exact key 0 g 2 (n - 2) (zero_add g) (by omega)
      (fun B hB => nonempty_cutting_zero_three hB) (by omega) (by omega)
  by_cases h11 : g = 1 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h11
    exact nonempty_cutting_one_one hP
  exact key 1 (g - 1) 0 n (by omega) (zero_add n) (fun B hB => nonempty_cutting_one_one hB)
    (by omega) (by omega)

end BordismPresentation.Markings
