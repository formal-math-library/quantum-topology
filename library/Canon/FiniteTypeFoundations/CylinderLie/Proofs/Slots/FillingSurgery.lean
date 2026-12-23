/-
Surgery in the glued part of a filling changes its germ.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineGerm
import Canon.Lemmas.FiniteTypeFoundations.Topology.RegluingReplace
import Canon.Lemmas.FiniteTypeFoundations.Topology.RegluingRestrict
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable

/-!
# Surgery in a filling

Solid tori in space off the image of the lines, at which a map of space carries out surgery, lie
in every filling by the germ; surgery on the filling along them is a filling by the germ followed
by the map.

## Main results

* `FiniteTypeFoundations.Slots.isOpenEmbedding_domRestrict`: open parts of space in a cobordism.
* `FiniteTypeFoundations.Slots.IsFillingVia.of_regluing`: the surgery.
-/

open Set Metric Topology TopManifold Clasper FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m : ℕ}

/-- A map of an open part of space into a cobordism which is continuous and injective is an open
embedding into the interior. -/
theorem isOpenEmbedding_domRestrict (M : Cobordism g f) {O : Set Space} (hO : IsOpen O)
    {E : Space → M.carrier} (hc : ContinuousOn E O) (hi : InjOn E O) :
    IsOpenEmbedding (O.domRestrict E) ∧ ∀ v ∈ O, E v ∈ manifoldInterior 3 M.carrier := by
  obtain ⟨h, h'⟩ := isOpenEmbedding_interior_of_injective M.isTopologicalManifold (X := O)
    (fun v => have : Nonempty O := ⟨v⟩
      ⟨hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
    hc.domRestrict hi.injective
  exact ⟨h, fun v hv => h' ⟨v, hv⟩⟩

variable {M N N' : Cobordism g f} {E : Space → M.carrier} {γ : SlabTangle m 0}
  {h : Space → Space} {U U' : Set Space} {i : M.carrier → N.carrier} {E' : Space → N.carrier}
  {ι : Type}

/-- **Surgery in the glued part of a filling.**  If a map `F` of space carries out surgery along
solid tori which keep off the image of the lines, then surgery on a filling by `h` along them is
a filling by `F ∘ h`, on any part of the domain of `h` whose image keeps off the cores. -/
theorem IsFillingVia.of_regluing [Finite ι] (hh : IsLineGerm γ h U)
    (hN : IsFillingVia M E m h U N i E') {κ ν : ι → ℝ × ℂ → Space} {F : Space → Space}
    (hκ : IsOpenSolidTori κ) (hF : IsTopologicalRegluing κ F ν)
    (hκh : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ∉ h '' lineTubes m 0)
    (hFo : ∀ p ∉ GraphClasper.tubeCores κ, Carries spaceClass spaceClass F p)
    (hU : U' ⊆ U) (hl : lineTubes m 0 ⊆ U')
    (hoff : ∀ v ∈ U', h v ∉ GraphClasper.tubeCores κ)
    {φ : N.carrier → N'.carrier} {ν' : ι → ℝ × ℂ → N'.carrier}
    (hreg : IsTopologicalRegluing (fun x => E' ∘ κ x) φ ν')
    (hφ : ∀ w, φ (N.param w) = N'.param w)
    (hφo : N.orientation.PreservesOn N'.orientation φ
      (GraphClasper.tubeCores fun x => E' ∘ κ x)ᶜ) :
    ∃ E'', IsFillingVia M E m (F ∘ h) U' N' (φ ∘ i) E'' := by
  classical
  have := N.isTopologicalManifold.t2Space
  have := N'.isTopologicalManifold.t2Space
  set L := h '' lineTubes m 0
  set C := GraphClasper.tubeCores κ
  have hcores : GraphClasper.tubeCores (fun x => E' ∘ κ x) = E' '' C :=
    GraphClasper.tubeCores_comp κ E'
  have hLC : ∀ p ∈ L, p ∉ C := fun p hp hm => by
    obtain ⟨x, t, rfl⟩ : ∃ x t, κ x (t, (0 : ℂ)) = p := by
      simpa [C, GraphClasper.tubeCores, -Prod.exists] using hm
    exact hκh x _ ⟨trivial, mem_ball_self one_pos⟩ hp
  have hFL : (F ∘ h) '' lineTubes m 0 = F '' L := image_comp F h _
  obtain ⟨hFemb, -, -, -, -⟩ := id hF
  have hCo : IsOpen Cᶜ := hκ.isCompact_tubeCores.isClosed.isOpen_compl
  have hFi : InjOn F Cᶜ := injOn_iff_injective.2 hFemb.injective
  -- neither part is empty
  obtain ⟨p₀, hp₀, hp₀C⟩ : (Lᶜ ∩ Cᶜ).Nonempty := by
    obtain ⟨C₀, hC₀, hC₀U, hid⟩ := hh.eventually_id
    obtain ⟨r, hr⟩ := (hC₀.union hκ.isCompact_tubeCores).isBounded.subset_ball 0
    set p : Space := !₂[0, |r| + 1, 0]
    have hpB : p ∉ C₀ ∪ C := fun hm => by
      have h1 : ‖p‖ < r := mem_ball_zero_iff.1 (hr hm)
      have h2 : ‖p 1‖ ≤ ‖p‖ := PiLp.norm_apply_le _ 1
      simp [p, abs_of_nonneg (by positivity : 0 ≤ |r| + 1)] at h2
      linarith [le_abs_self r]
    refine ⟨p, ?_, fun hm => hpB (.inr hm)⟩
    have hpl : p ∉ lineTubes m 0 := fun ⟨l, hl⟩ => by
      have := congrArg Complex.im (norm_le_zero_iff.1 hl)
      simp [lineCoord, p] at this
      linarith [abs_nonneg r]
    have h' := hh.apply_notMem ⟨hC₀U fun hm => hpB (.inl hm), hpl⟩
    rwa [hid p fun hm => hpB (.inl hm)] at h'
  have hne : Nonempty ↥Lᶜ := ⟨⟨p₀, hp₀⟩⟩
  have hne' : Nonempty ↥(F '' L)ᶜ :=
    ⟨⟨F p₀, fun ⟨q, hq, e⟩ => hp₀ (hFi (hLC q hq) hp₀C e ▸ hq)⟩⟩
  -- the glued part and the new one
  obtain ⟨κ₀, ψ₀, σ₀, hκ₀, hψ₀, hκκ, hC₀, hψF⟩ := hF.exists_restrict hκ (L := L) hκh
  have hj : IsOpenEmbedding (fun p : ↥Lᶜ => E' p) :=
    (isOpenEmbedding_domRestrict N hh.isClosed_image.isOpen_compl hN.continuousOn_inside
      hN.injOn_inside).1
  have hreg₀ : IsTopologicalRegluing (fun x => (fun p : ↥Lᶜ => E' p) ∘ κ₀ x) φ ν' := by
    obtain ⟨g1, g2, g3, g4, g5⟩ := hreg
    have e : GraphClasper.tubeCores (fun x => (fun p : ↥Lᶜ => E' p) ∘ κ₀ x) =
        GraphClasper.tubeCores fun x => E' ∘ κ x :=
      iUnion_congr fun x => congrArg range (funext fun t => by
        simp only [Function.comp_apply]
        rw [hκκ x _ ⟨trivial, mem_ball_self one_pos⟩])
    refine ⟨e ▸ g1, g2, e ▸ g3, e ▸ g4, fun x t θ r hr => ?_⟩
    simp only [Function.comp_apply]
    rw [hκκ x _ ⟨trivial, mem_ball_zero_iff.2 (by
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2)⟩]
    exact g5 x t θ r hr
  obtain ⟨G, hG, hGψ, hGr⟩ := hψ₀.exists_push hj hκ₀ hreg₀
  let E'' : Space → N'.carrier := fun y => if hy : y ∈ (F '' L)ᶜ then G ⟨y, hy⟩ else φ (E' y)
  have hE : ∀ y : ↥(F '' L)ᶜ, E'' y = G y := fun y => dif_pos y.2
  have hmem : ∀ p, p ∉ L → p ∉ C → F p ∈ (F '' L)ᶜ := fun p hp hpC ⟨q, hq, e⟩ =>
    hp (hFi (hLC q hq) hpC e ▸ hq)
  have hEF : ∀ p, p ∉ L → p ∉ C → E'' (F p) = φ (E' p) := fun p hp hpC => by
    have h₁ : (⟨p, hp⟩ : ↥Lᶜ) ∈ (GraphClasper.tubeCores κ₀)ᶜ := by
      rw [hC₀]
      exact hpC
    have h₂ : ψ₀ ⟨p, hp⟩ = ⟨F p, hmem p hp hpC⟩ := Subtype.ext (hψF _ hpC)
    rw [show E'' (F p) = G ⟨F p, hmem p hp hpC⟩ from dif_pos _, ← h₂, hGψ _ h₁]
  have hopen : IsOpen (F '' L)ᶜ := by
    have hcl : IsClosed (F '' L) := by
      have hLc : IsClosed L := hh.isClosed_image
      refine isClosed_of_closure_subset fun y hy => ?_
      rcases hF.exists_eq hκ y with ⟨p, hp, rfl⟩ | ⟨x, s, rfl⟩
      · obtain ⟨W, hW, hWL⟩ : ∃ W, IsOpen W ∧ ∀ z ∈ Cᶜ, (F z ∈ W ↔ z ∈ Lᶜ) := by
          refine ⟨Cᶜ.domRestrict F '' (Subtype.val ⁻¹' Lᶜ),
            hFemb.isOpenMap _ (hLc.isOpen_compl.preimage continuous_subtype_val), fun z hz => ?_⟩
          exact ⟨fun ⟨a, ha, e⟩ => hFi hz a.2 e.symm ▸ ha, fun hzL => ⟨⟨z, hz⟩, hzL, rfl⟩⟩
        by_contra hne
        have hpW : F p ∈ W := (hWL p hp).2 fun hm => hne ⟨p, hm, rfl⟩
        obtain ⟨_, hzW, q, hq, rfl⟩ := mem_closure_iff.1 hy W hW hpW
        exact (hWL q (hLC q hq)).1 hzW hq
      · obtain ⟨-, hν, hνc, -, hglue⟩ := hF
        have hWo : IsOpen (ν x '' ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1)) := by
          simpa [image_domRestrict] using (hν.1 x).2 univ isOpen_univ
        obtain ⟨_, ⟨⟨a, w⟩, hw, rfl⟩, q, hq, e⟩ := mem_closure_iff.1 hy _ hWo
          (mem_image_of_mem _ ⟨trivial, mem_ball_self one_pos⟩)
        rcases eq_or_ne w 0 with rfl | hw0
        · exact absurd ⟨q, hLC q hq, e⟩ (hνc x a)
        · have hn : ‖(‖w‖ : ℂ) * Complex.exp (((-a : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
          have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
          have e' := hglue x w.arg (-a) ‖w‖ ⟨norm_pos_iff.2 hw0, hw1⟩
          rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e'
          refine absurd hq (hFi (hLC q hq) ?_ (e.trans e'.symm) ▸
            hκh x _ ⟨trivial, mem_ball_zero_iff.2 (hn.trans_lt hw1)⟩)
          exact hκ.notMem_tubeCores x (q := (w.arg, (‖w‖ : ℂ) * Complex.exp
            (((-a : ℝ) : ℂ) * Complex.I))) (norm_pos_iff.1 (hn.symm ▸ norm_pos_iff.2 hw0))
            (hn.trans_lt hw1)
    exact hcl.isOpen_compl
  have hEc : ContinuousOn E'' (F '' L)ᶜ := continuousOn_iff_continuous_domRestrict.2 (by
    rw [show (F '' L)ᶜ.domRestrict E'' = G from funext hE]
    exact hG.continuous)
  have hEi : InjOn E'' (F '' L)ᶜ := injOn_iff_injective.2 (by
    rw [show (F '' L)ᶜ.domRestrict E'' = G from funext hE]
    exact hG.injective)
  have hEint := (isOpenEmbedding_domRestrict N' hopen hEc hEi).2
  have hiC : ∀ x ∉ E '' U'ᶜ, i x ∈ (E' '' C)ᶜ := fun x hx ⟨p, hp, e⟩ => by
    have hxU : x ∉ E '' Uᶜ := fun hm => hx (image_mono (compl_subset_compl.2 hU) hm)
    obtain ⟨v, hv, e₁, rfl⟩ := (hN.glue x hxU p fun hm => hLC p hm hp).1 e.symm
    exact hoff v (not_not.1 fun hn => hx ⟨v, hn, e₁.symm⟩) hp
  have hsub : (E '' U'ᶜ)ᶜ ⊆ (E '' Uᶜ)ᶜ :=
    compl_subset_compl.2 (image_mono (compl_subset_compl.2 hU))
  obtain ⟨hφemb, -, hνc', -, -⟩ := hreg
  rw [hcores] at hφemb hφo hνc'
  have hφi : InjOn φ (E' '' C)ᶜ := injOn_iff_injective.2 hφemb.injective
  refine ⟨E'', ?_, ?_, hFL ▸ hEc, hFL ▸ hEi, hFL ▸ hEint, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.2 hφemb.continuous).comp
      (hN.continuousOn_outside.mono hsub) hiC
  · exact hφi.comp (hN.injOn_outside.mono hsub) hiC
  · -- the orientations
    rw [hFL]
    have hgood : ∀ p, p ∉ L → p ∉ C →
        Carries spaceClass (localClass N'.orientation) E'' (F p) := fun p hp hpC => by
      have hO : IsOpen (Lᶜ ∩ Cᶜ) := hh.isClosed_image.isOpen_compl.inter hCo
      have hinc : IsOpenEmbedding (inclusion (inter_subset_right : Lᶜ ∩ Cᶜ ⊆ Cᶜ)) :=
        IsOpenEmbedding.of_comp _ hCo.isOpenEmbedding_subtypeVal hO.isOpenEmbedding_subtypeVal
      have hemb : IsOpenEmbedding ((Lᶜ ∩ Cᶜ).domRestrict F) := hFemb.comp hinc
      refine Carries.of_comp hO ⟨hp, hpC⟩ hemb (hFo p hpC) ?_
      have hEp : E' p ∈ (E' '' C)ᶜ := fun ⟨q, hq, e⟩ =>
        hpC (hN.injOn_inside (fun hm => hLC q hm hq) hp e ▸ hq)
      have hCE : IsOpen (E' '' C)ᶜ := ((hκ.isCompact_tubeCores).image_of_continuousOn
        (hN.continuousOn_inside.mono fun q hq hm => hLC q hm hq)).isClosed.isOpen_compl
      have hc := (hN.carries p hp).comp
        ((preservesOn_iff N.isTopologicalManifold N'.isTopologicalManifold hCE hφemb).1 hφo _ hEp
          (hN.mem_interior p hp))
      exact hc.congr (Filter.eventuallyEq_of_mem (hO.mem_nhds ⟨hp, hpC⟩)
        fun z hz => (hEF z hz.1 hz.2).symm)
    intro y hy
    rcases hF.exists_eq hκ y with ⟨p, hpC, rfl⟩ | ⟨x, s, rfl⟩
    · exact hgood p (fun hm => hy ⟨p, hm, rfl⟩) hpC
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hy
      obtain ⟨δ, hδ, hsubδ⟩ := Metric.mem_nhdsWithin_iff.1
        (((hF.2.1.1 x).1 (s, 0) ⟨trivial, mem_ball_self one_pos⟩) (ball_mem_nhds _ hε))
      set a : ℝ := min (δ / 2) (1 / 2) with ha
      have ha0 : 0 < a := lt_min (by linarith) (by norm_num)
      have had : a < δ ∧ a < 1 := ⟨(min_le_left _ _).trans_lt (by linarith),
        (min_le_right _ _).trans_lt (by norm_num)⟩
      have hnear : ν x (s, (a : ℂ)) ∈ ball (ν x (s, 0)) ε := hsubδ ⟨by
        rw [mem_ball, Prod.dist_eq, dist_self, dist_zero_right, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ha0, max_eq_right ha0.le]
        exact had.1, trivial, by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
        exact had.2⟩
      have e := hF.2.2.2.2 x 0 (-s) a ⟨ha0, had.2⟩
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, neg_neg] at e
      set q : ℝ × ℂ := (0, (a : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)) with hq
      have hn : ‖q.2‖ = a := by
        rw [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ha0]
      have h₁ := hgood (κ x q) (hκh x q ⟨trivial, mem_ball_zero_iff.2 (hn.trans_lt had.2)⟩)
        (hκ.notMem_tubeCores x (q := q) (norm_pos_iff.1 (hn.symm ▸ ha0)) (hn.trans_lt had.2))
      rw [e] at h₁
      have := regularSpace_of_manifold N'.isTopologicalManifold
      exact carries_of_carries (isFamilyOn_spaceClass.mono isOpen_ball (subset_univ _))
        (isFamilyOn_localClass _ N'.isTopologicalManifold)
        (convex_ball _ ε).isPreconnected
        (isOpenEmbedding_domRestrict N' isOpen_ball (hEc.mono hball) (hEi.mono hball)).1
        (fun z hz => hEint z (hball hz)) hnear h₁ (mem_ball_self hε)
  · exact fun w => (congrArg φ (hN.param w)).trans (hφ w)
  · rw [hFL]
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ range G
    · obtain ⟨y, rfl⟩ := hz
      exact .inr ⟨y, y.2, hE y⟩
    · rw [hGr, notMem_compl_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rcases hN.cover.ge (mem_univ w) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · refine .inl ⟨x, ?_, rfl⟩
        rintro ⟨v, hv, rfl⟩
        have hvU : v ∈ U \ lineTubes m 0 :=
          ⟨not_not.1 fun hn => hx ⟨v, hn, rfl⟩, fun hm => hv (hl hm)⟩
        exact hw ⟨⟨h v, hh.apply_notMem hvU⟩,
          ((hN.glue _ hx _ (hh.apply_notMem hvU)).2 ⟨v, hvU, rfl, rfl⟩).symm⟩
      · exact absurd ⟨⟨y, hy⟩, rfl⟩ hw
  · rw [hFL]
    intro x hx y hy
    rcases hF.exists_eq hκ y with ⟨p, hpC, rfl⟩ | ⟨k, s, rfl⟩
    · have hpL : p ∉ L := fun hm => hy ⟨p, hm, rfl⟩
      have hEp : E' p ∈ (E' '' C)ᶜ := fun ⟨q, hq, e⟩ =>
        hpC (hN.injOn_inside (fun hm => hLC q hm hq) hpL e ▸ hq)
      rw [hEF p hpL hpC, Function.comp_apply, hφi.eq_iff (hiC x hx) hEp,
        hN.glue x (hsub hx) p hpL]
      constructor
      · rintro ⟨v, hv, e, rfl⟩
        exact ⟨v, ⟨not_not.1 fun hn => hx ⟨v, hn, e.symm⟩, hv.2⟩, e, rfl⟩
      · rintro ⟨v, hv, e, e'⟩
        exact ⟨v, ⟨hU hv.1, hv.2⟩, e, hFi hpC (hoff v hv.1) e'⟩
    · refine iff_of_false (fun e => ?_) ?_
      · have hG' : E'' (ν k (s, 0)) ∉ φ '' (E' '' C)ᶜ := by
          rintro ⟨w, hw, e'⟩
          by_cases hwr : w ∈ E' '' Lᶜ
          · obtain ⟨p, hp, rfl⟩ := hwr
            have hpC : p ∉ C := fun hm => hw ⟨p, hm, rfl⟩
            rw [← hEF p hp hpC] at e'
            exact hF.2.2.1 k s ⟨p, hpC, (hEi (hmem p hp hpC) hy e')⟩
          · have : E'' (ν k (s, 0)) ∈ range G := ⟨_, (hE ⟨_, hy⟩).symm⟩
            rw [hGr] at this
            exact this ⟨w, fun ⟨p, e''⟩ => hwr ⟨p, p.2, e''⟩, e'⟩
        exact hG' ⟨i x, hiC x hx, e⟩
      · rintro ⟨v, hv, -, e⟩
        exact hF.2.2.1 k s ⟨h v, hoff v hv.1, e.symm⟩

end FiniteTypeFoundations.Slots

end
