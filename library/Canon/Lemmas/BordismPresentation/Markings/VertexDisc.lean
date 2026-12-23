/-
Discs at the distinguished points of a marking and products of moves in disjoint discs.
-/
import Canon.Lemmas.BordismPresentation.Markings.Diagram
import Canon.Lemmas.BordismPresentation.Markings.DiscSupport
import Canon.Lemmas.BordismPresentation.Markings.VertexCorrection
import Canon.Lemmas.BordismPresentation.Markings.Transport
import Canon.Lemmas.TopManifold.FiniteHomogeneity

/-!
# Steps of markings supported in discs

A disc step replaces a marking by its image under a homeomorphism supported in a disc which
meets at most one curve and isotopic to the identity there.  At a vertex of the diagram there
are discs in which a homeomorphism fixing the vertex is matched, along the diagram, by a
homeomorphism isotopic to the identity relative to the boundary, and in which the vertex can be
pushed.

## Main results

* `BordismPresentation.Markings.IsDiscStep`: the steps; `IsDiscStep.image`: their images.
* `BordismPresentation.Markings.exists_chain_of_discs`: moves in disjoint discs.
* `BordismPresentation.Markings.exists_vertexDisc`: the discs at the vertices.
* `BordismPresentation.Markings.exists_pushDisc`: pushing a point in a small disc.
-/

open scoped Manifold ContDiff
open Set Metric Topology Filter MarkedSurface

noncomputable section

namespace BordismPresentation.Markings

open Surface

/-- An isotopy fixing a set fixes every smaller set. -/
theorem isotopicThrough_fixing_mono {T : Type*} [TopologicalSpace T] {A B : Set T} (hAB : A ⊆ B)
    {f g : T ≃ₜ T} (h : Homeomorph.IsotopicThrough (Homeomorph.fixing B) f g) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing A) f g := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t =>
    (hF t).imp fun k hk => ⟨fun x hx => hk.1 x (hAB hx), hk.2⟩⟩

/-- A conjugate of an isotopy to the identity fixes the image of the fixed set. -/
theorem isotopicThrough_conj {T : Type*} [TopologicalSpace T] {A : Set T} {f : T ≃ₜ T}
    (h : Homeomorph.IsotopicThrough (Homeomorph.fixing A) f 1) (g : T ≃ₜ T) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (g '' A)) (g * f * g⁻¹) 1 := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => g (F (p.1, g.symm p.2)), by fun_prop⟩,
    fun x => ?_, fun x => ?_, fun t => ?_⟩
  · simp [h0, Homeomorph.inv_def]
  · simp [h1]
  · obtain ⟨k, hk, hkF⟩ := hF t
    refine ⟨g * k * g⁻¹, ?_, fun x => by simp [hkF, Homeomorph.inv_def]⟩
    rintro _ ⟨y, hy, rfl⟩
    simp [Homeomorph.inv_def, hk y hy]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {g n : ℕ}

/-- A *disc step*: the second marking is the image of the first under a homeomorphism isotopic
to the identity through homeomorphisms fixing the boundary and the outside of a compact set,
connected off the boundary, which meets at most one curve. -/
def IsDiscStep (M N : Marking X) : Prop :=
  ∃ D : Set S, IsCompact D ∧ IsConnected (D \ I.boundary S) ∧
    {c | c ∈ M.curves ∧ (c ∩ D).Nonempty}.Subsingleton ∧
    ∃ h : S ≃ₜ S, Homeomorph.IsotopicThrough (Homeomorph.fixing (Dᶜ ∪ I.boundary S)) h 1 ∧
      Marking.IsImage h M N

/-- Two images of one marking under one homeomorphism coincide. -/
theorem isImage_unique {h : S ≃ₜ S} {M N N' : Marking X} (hN : Marking.IsImage h M N)
    (hN' : Marking.IsImage h M N') : N = N' :=
  Marking.ext (hN.1.trans hN'.1.symm) (hN.2.1.trans hN'.2.1.symm) (hN.2.2.trans hN'.2.2.symm)

/-- The image of a disc step under a homeomorphism fixing the boundary is a disc step. -/
theorem IsDiscStep.image {M N M' N' : Marking X} (hMN : IsDiscStep M N) {f : S ≃ₜ S}
    (hf : f ∈ Homeomorph.fixing (I.boundary S)) (hM : Marking.IsImage f M M')
    (hN : Marking.IsImage f N N') : IsDiscStep M' N' := by
  obtain ⟨D, hDc, hDconn, hone, h, hh, hMh⟩ := hMN
  have hbd : f '' I.boundary S = I.boundary S :=
    (image_congr fun x hx => hf x hx).trans (image_id _)
  refine ⟨f '' D, hDc.image f.continuous, ?_, ?_, f * h * f⁻¹, ?_,
    mul_assoc f h f⁻¹ ▸ (hM.symm.trans hMh).trans hN⟩
  · rw [← hbd, ← image_sdiff f.injective]
    exact hDconn.image _ f.continuous.continuousOn
  · rintro _ ⟨hc, hcD⟩ _ ⟨hc', hc'D⟩
    rw [hM.1] at hc hc'
    obtain ⟨c, hc, rfl⟩ := hc
    obtain ⟨c', hc', rfl⟩ := hc'
    rw [← image_inter f.injective, image_nonempty] at hcD hc'D
    rw [hone ⟨hc, hcD⟩ ⟨hc', hc'D⟩]
  · have := isotopicThrough_conj hh f
    rwa [image_union, f.image_compl, hbd] at this

variable [FiniteDimensional ℝ E]

/-- A homeomorphism isotopic to the identity fixing the boundary has an image of each marking. -/
theorem exists_isImage (M : Marking X) {h : S ≃ₜ S}
    (hh : Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) h 1) :
    ∃ N : Marking X, Marking.IsImage h M N :=
  ⟨_, isImage_imageMarking ⟨h, mem_homeoGroup_of_isotopic hh⟩ M⟩

/-- A chain of disc steps is carried to one by an isotopy fixing the boundary. -/
theorem chain_image {M N M' N' : Marking X} (h : Relation.ReflTransGen IsDiscStep M N)
    {f : S ≃ₜ S} (hf : Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) f 1)
    (hM : Marking.IsImage f M M') (hN : Marking.IsImage f N N') :
    Relation.ReflTransGen IsDiscStep M' N' := by
  induction h generalizing N' with
  | refl => rw [isImage_unique hM hN]
  | @tail P Q _ hPQ ih =>
    obtain ⟨P', hP'⟩ := exists_isImage P hf
    exact (ih hP').tail (hPQ.image hf.mem_left hP' hN)

/-- **Moves in disjoint discs.**  Homeomorphisms supported in pairwise disjoint discs, each
meeting at most one curve, are carried out one after the other by disc steps. -/
theorem exists_chain_of_discs (M : Marking X) (T : Finset S) (D : S → Set S) (u : S → S ≃ₜ S)
    (hdisj : ∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → Disjoint (D q) (D q'))
    (hD : ∀ q ∈ T, IsCompact (D q) ∧ IsConnected (D q \ I.boundary S) ∧
      {c | c ∈ M.curves ∧ (c ∩ D q).Nonempty}.Subsingleton)
    (hu : ∀ q ∈ T,
      Homeomorph.IsotopicThrough (Homeomorph.fixing ((D q)ᶜ ∪ I.boundary S)) (u q) 1) :
    ∃ (w : S ≃ₜ S) (N : Marking X),
      Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) w 1 ∧
      (∀ q ∈ T, ∀ x ∈ D q, w x = u q x) ∧ (∀ x, (∀ q ∈ T, x ∉ D q) → w x = x) ∧
      Marking.IsImage w M N ∧ Relation.ReflTransGen IsDiscStep M N := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, M, .refl (one_mem _), fun q hq => absurd hq (Finset.notMem_empty q),
      fun _ _ => rfl, Marking.isImage_one M, .refl⟩
  | @insert a T ha ih =>
    have hins : ∀ q ∈ T, q ∈ insert a T := fun q hq => Finset.mem_insert_of_mem hq
    obtain ⟨w, N, hw, hwD, hwout, hN, hchain⟩ := ih
      (fun q hq q' hq' => hdisj q (hins q hq) q' (hins q' hq')) (fun q hq => hD q (hins q hq))
      fun q hq => hu q (hins q hq)
    have haT : a ∈ insert a T := Finset.mem_insert_self a T
    have hua := (hu a haT).mem_left
    have hne : ∀ q ∈ T, Disjoint (D q) (D a) := fun q hq =>
      hdisj q (hins q hq) a haT fun h => ha (h ▸ hq)
    have hwa : ∀ x ∈ D a, w x = x := fun x hx =>
      hwout x fun q hq hxq => disjoint_left.1 (hne q hq) hxq hx
    have hua' := isotopicThrough_fixing_mono subset_union_right (hu a haT)
    obtain ⟨N', hN'⟩ := exists_isImage N hua'
    refine ⟨u a * w, N', hua'.mul_one hw, fun q hq x hx => ?_, fun x hx => ?_, hN.trans hN',
      hchain.tail ⟨D a, (hD a haT).1, (hD a haT).2.1, ?_, u a, hu a haT, hN'⟩⟩
    · rw [Homeomorph.mul_apply]
      rcases Finset.mem_insert.1 hq with rfl | hq'
      · rw [hwa x hx]
      · rw [hwD q hq' x hx]
        refine hua _ (Or.inl fun h => disjoint_left.1 (hne q hq') ?_ h)
        exact apply_mem_of_forall_notMem (u q)
          (fun y hy => (hu q hq).mem_left y (Or.inl hy)) hx
    · rw [Homeomorph.mul_apply, hwout x fun q hq => hx q (hins q hq)]
      exact hua x (Or.inl (hx a haT))
    · have key : ∀ c : Set S, w '' c ∩ D a = c ∩ D a := fun c => by
        ext x
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hx⟩
          have := w.injective (hwa _ hx)
          exact ⟨this.symm ▸ hy, hx⟩
        · rintro ⟨hy, hx⟩
          exact ⟨⟨x, hy, hwa x hx⟩, hx⟩
      rintro _ ⟨hc, hcD⟩ _ ⟨hc', hc'D⟩
      rw [hN.1] at hc hc'
      obtain ⟨c, hc, rfl⟩ := hc
      obtain ⟨c', hc', rfl⟩ := hc'
      rw [key] at hcD hc'D
      rw [(hD a haT).2.2 ⟨hc, hcD⟩ ⟨hc', hc'D⟩]

omit [FiniteDimensional ℝ E] in
/-- A neighbourhood of a point avoiding the curves not through it meets at most one curve. -/
theorem exists_nhds_subsingleton (M : Marking X) (q : S) :
    ∃ O ∈ 𝓝 q, {c | c ∈ M.curves ∧ (c ∩ O).Nonempty}.Subsingleton := by
  refine ⟨(⋃ c ∈ {c ∈ M.curves | q ∉ c}, c)ᶜ,
    ((M.finite_curves.subset fun c hc => hc.1).isClosed_biUnion fun c hc =>
      isClosed_curve M hc.1).isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro h
    obtain ⟨c, hc, hqc⟩ := mem_iUnion₂.1 h
    exact hc.2 hqc
  · have key : ∀ c ∈ M.curves, (c ∩ (⋃ c ∈ {c ∈ M.curves | q ∉ c}, c)ᶜ).Nonempty → q ∈ c :=
      fun c hc ⟨x, hxc, hxO⟩ => by_contra fun h => hxO (mem_iUnion₂.2 ⟨c, ⟨hc, h⟩, hxc⟩)
    rintro c ⟨hc, hcO⟩ c' ⟨hc', hc'O⟩
    by_contra hne
    exact disjoint_left.1 (M.pairwise_disjoint hc hc' hne) (key c hc hcO) (key c' hc' hc'O)

omit [FiniteDimensional ℝ E] in
/-- **The disc at a vertex of the diagram.**  Near a point `q` there are an open connected set
`W` and a disc `D` around it inside a given neighbourhood, such that every homeomorphism
supported in a compact part of `W` and fixing `q` is matched on the diagram by one isotopic to
the identity through homeomorphisms fixing the boundary and the outside of `D`. -/
theorem exists_vertexDisc (hS : IsOfType S g n 0) (X : ESurface I S) {Q L : Set S}
    (hL : IsCurveDiagram Q L) {q : S} (hq : q ∈ Q) {O : Set S} (hO : O ∈ 𝓝 q) :
    ∃ W D : Set S, IsOpen W ∧ IsPreconnected W ∧ q ∈ W ∧ W ⊆ D ∧ D ⊆ O ∧ IsCompact D ∧
      IsConnected (D \ I.boundary S) ∧
      ∀ G : S ≃ₜ S, ∀ A : Set S, IsCompact A → A ⊆ W → (∀ x, x ∉ A → G x = x) → G q = q →
        ∃ u : S ≃ₜ S, Homeomorph.IsotopicThrough (Homeomorph.fixing (Dᶜ ∪ I.boundary S)) u 1 ∧
          u q = q ∧ ∀ x ∈ L, u x = G x := by
  have := X.t2Space
  by_cases hqb : q ∈ I.boundary S
  · obtain ⟨e, hqe, he0, dirs, hdirs, hLe⟩ : ∃ e : OpenPartialHomeomorph S halfPlane,
        q ∈ e.source ∧ (e q : ℂ) = 0 ∧ ∃ dirs : Finset ℂ, (∀ w ∈ dirs, 0 < w.im) ∧
          ∀ y ∈ e.source, y ∈ L → (e y : ℂ) ∈ MarkedSurface.star dirs := by
      by_cases hqL : q ∈ L
      · obtain ⟨dirs, -, -, h | ⟨hpos, e, hqe, he0, heL⟩⟩ := hL.marked q hqL hq
        · obtain ⟨f, hf, -⟩ := h
          exact absurd hqb (notMem_boundary_of_planarChart X f hf)
        · refine ⟨e, hqe, he0, dirs, hpos, fun y hy hyL => ?_⟩
          exact (heL.subset (mem_image_of_mem e ⟨hyL, hy⟩)).1
      · obtain ⟨e, hqe, he0⟩ := exists_halfChart X hS hqb
        exact ⟨e.restrOpen Lᶜ hL.isCompact.isClosed.isOpen_compl, ⟨hqe, hqL⟩, he0, ∅,
          fun w hw => absurd hw (Finset.notMem_empty w), fun y hy hyL => absurd hyL hy.2⟩
    obtain ⟨r, hr0, hrt, hrO⟩ := exists_halfDisc_chart e hqe he0 hO
    have hlt : {w : halfPlane | ‖(w : ℂ)‖ < r} ⊆ {w | ‖(w : ℂ)‖ ≤ r} :=
      fun w hw => le_of_lt (show ‖(w : ℂ)‖ < r from hw)
    refine ⟨e.symm '' {w | ‖(w : ℂ)‖ < r}, e.symm '' {w | ‖(w : ℂ)‖ ≤ r},
      e.symm.isOpen_image_of_subset_source (isOpen_lt (by fun_prop) continuous_const)
        (hlt.trans hrt), ?_, ⟨e q, by rw [mem_ofPred_eq, he0, norm_zero]; exact hr0,
        e.left_inv hqe⟩, image_mono hlt, hrO,
      (isCompact_halfDisc r).image_of_continuousOn (e.continuousOn_symm.mono hrt), ?_, ?_⟩
    · refine IsPreconnected.image ?_ e.symm (e.continuousOn_symm.mono (hlt.trans hrt))
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      have : ((↑) : halfPlane → ℂ) '' {w | ‖(w : ℂ)‖ < r} = ball 0 r ∩ {z | 0 ≤ z.im} := by
        ext z
        exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨mem_ball_zero_iff.2 hw, w.2⟩,
          fun hz => ⟨⟨z, hz.2⟩, mem_ball_zero_iff.1 hz.1, rfl⟩⟩
      rw [this]
      exact ((convex_ball 0 r).inter (convex_halfSpace_im_ge 0)).isPreconnected
    · have hDb : e.symm '' {w | ‖(w : ℂ)‖ ≤ r} \ I.boundary S =
          e.symm '' {w | ‖(w : ℂ)‖ ≤ r ∧ 0 < (w : ℂ).im} := by
        ext y
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hy⟩
          refine ⟨w, ⟨hw, lt_of_le_of_ne w.2 fun h => hy ?_⟩, rfl⟩
          exact (mem_boundary_iff_of_halfChart X e (e.map_target (hrt hw))).2
            (by rw [e.right_inv (hrt hw)]; exact h.symm)
        · rintro ⟨w, ⟨hw, hwi⟩, rfl⟩
          refine ⟨⟨w, hw, rfl⟩, fun h => hwi.ne' ?_⟩
          have := (mem_boundary_iff_of_halfChart X e (e.map_target (hrt hw))).1 h
          rwa [e.right_inv (hrt hw)] at this
      rw [hDb]
      refine IsConnected.image ⟨?_, ?_⟩ e.symm (e.continuousOn_symm.mono fun w hw => hrt hw.1)
      · refine ⟨⟨((r / 2 : ℝ) : ℂ) * Complex.I, ?_⟩, ?_, ?_⟩
        · show 0 ≤ (((r / 2 : ℝ) : ℂ) * Complex.I).im
          simp; linarith
        · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
          · linarith
          · linarith
        · simp; linarith
      · rw [← IsInducing.subtypeVal.isPreconnected_image]
        have : ((↑) : halfPlane → ℂ) '' {w | ‖(w : ℂ)‖ ≤ r ∧ 0 < (w : ℂ).im} =
            closedBall 0 r ∩ {z | 0 < z.im} := by
          ext z
          exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨mem_closedBall_zero_iff.2 hw.1, hw.2⟩,
            fun hz => ⟨⟨z, show (0 : ℝ) ≤ z.im from le_of_lt hz.2⟩,
              ⟨mem_closedBall_zero_iff.1 hz.1, hz.2⟩, rfl⟩⟩
        rw [this]
        exact ((convex_closedBall 0 r).inter (convex_halfSpace_im_gt 0)).isPreconnected
    · intro G A hA hAW hG hGq
      obtain ⟨c, hcout, hcq, hcL, hGc⟩ :=
        exists_boundaryCorrection e hqe he0 hr0 hrt hdirs hLe G hA hAW hG hGq
      have hout : ∀ x, x ∉ e.symm '' {w | ‖(w : ℂ)‖ < r} → (G * c) x = x := fun x hx => by
        rw [Homeomorph.mul_apply, hcout x hx, hG x fun h => hx (hAW h)]
      have hline : ∀ x ∈ e.source, (e x : ℂ).im = 0 → (G * c) x = x := fun x hx h0 => by
        by_cases hxW : x ∈ e.symm '' {w | ‖(w : ℂ)‖ < r}
        · exact hGc x hxW h0
        · exact hout x hxW
      refine ⟨G * c, isotopicThrough_fixing_mono ?_
        (isotopicThrough_of_halfPlanarChart e hrt hout hline),
        by rw [Homeomorph.mul_apply, hcq, hGq], fun x hx => ?_⟩
      · rintro x (hx | hx)
        · exact Or.inl hx
        · by_cases hxs : x ∈ e.source
          · exact Or.inr ⟨hxs, (mem_boundary_iff_of_halfChart X e hxs).1 hx⟩
          · refine Or.inl ?_
            rintro ⟨w, hw, rfl⟩
            exact hxs (e.map_target (hrt hw))
      · rw [Homeomorph.mul_apply, hcL x hx]
  · obtain ⟨e, hqe, he0⟩ := exists_planarChart X hqb
    obtain ⟨r, hr0, hrt, hrO⟩ := exists_closedBall_chart e hqe he0 hO
    have hsub : e.symm '' closedBall 0 r ⊆ (I.boundary S)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      exact notMem_boundary_of_planarChart X e (e.map_target (hrt hz))
    refine ⟨e.symm '' ball 0 r, e.symm '' closedBall 0 r,
      e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hrt),
      (convex_ball 0 r).isPreconnected.image e.symm
        (e.continuousOn_symm.mono (ball_subset_closedBall.trans hrt)),
      ⟨0, mem_ball_self hr0, by rw [← he0, e.left_inv hqe]⟩, image_mono ball_subset_closedBall,
      hrO, (isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn_symm.mono hrt), ?_, ?_⟩
    · rw [Disjoint.sdiff_eq_left (disjoint_left.2 fun x hx => hsub hx)]
      exact (isConnected_closedBall (x := (0 : ℂ)) hr0.le).image e.symm
        (e.continuousOn_symm.mono hrt)
    · intro G A hA hAW hG hGq
      refine ⟨G, isotopicThrough_fixing_mono ?_
        (isotopicThrough_of_planarChart e hrt fun x hx => hG x fun h => hx (hAW h)),
        hGq, fun x _ => rfl⟩
      rintro x (hx | hx)
      · exact hx
      · exact fun h => hsub h hx

omit [FiniteDimensional ℝ E] in
/-- **Pushing a point in a small disc.**  An interior point has near it a disc inside a given
neighbourhood such that the point is moved to each nearby point by a homeomorphism isotopic to
the identity fixing the boundary and the outside of the disc. -/
theorem exists_pushDisc (X : ESurface I S) {q : S} (hq : q ∉ I.boundary S) {O : Set S}
    (hO : O ∈ 𝓝 q) :
    ∃ W D : Set S, IsOpen W ∧ q ∈ W ∧ W ⊆ D ∧ D ⊆ O ∧ IsCompact D ∧
      IsConnected (D \ I.boundary S) ∧
      ∀ y ∈ W, ∃ u : S ≃ₜ S, u q = y ∧
        Homeomorph.IsotopicThrough (Homeomorph.fixing (Dᶜ ∪ I.boundary S)) u 1 := by
  have := X.t2Space
  obtain ⟨e, hqe, he0⟩ := exists_planarChart X hq
  obtain ⟨r, hr0, hrt, hrO⟩ := exists_closedBall_chart e hqe he0 hO
  have hsub : e.symm '' closedBall 0 r ⊆ (I.boundary S)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact notMem_boundary_of_planarChart X e (e.map_target (hrt hz))
  refine ⟨e.symm '' ball 0 r, e.symm '' closedBall 0 r,
    e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hrt),
    ⟨0, mem_ball_self hr0, by rw [← he0, e.left_inv hqe]⟩, image_mono ball_subset_closedBall, hrO,
    (isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn_symm.mono hrt), ?_, ?_⟩
  · rw [Disjoint.sdiff_eq_left (disjoint_left.2 fun x hx => hsub hx)]
    exact (isConnected_closedBall (x := (0 : ℂ)) hr0.le).image e.symm
      (e.continuousOn_symm.mono hrt)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ρ, hρz, hρr⟩ := exists_between (mem_ball_zero_iff.1 hz)
    obtain ⟨P, hP0, hPout⟩ := TopManifold.exists_homeomorph_push_of_norm_lt (0 : ℂ) hρz
    have hρt : closedBall (0 : ℂ) ρ ⊆ e.target :=
      (closedBall_subset_closedBall hρr.le).trans hrt
    obtain ⟨u, huout, huin⟩ := exists_homeomorph_implant_of_chart e
      (isCompact_closedBall 0 ρ) hρt P hPout
    refine ⟨u, ?_, isotopicThrough_fixing_mono ?_ (isotopicThrough_of_planarChart e hrt
      fun x hx => huout x fun h => hx (image_mono (closedBall_subset_ball hρr) h))⟩
    · refine e.injOn (huin q hqe).1 (e.map_target (hrt (ball_subset_closedBall hz))) ?_
      rw [(huin q hqe).2, he0, hP0, zero_add, e.right_inv (hrt (ball_subset_closedBall hz))]
    · rintro x (hx | hx)
      · exact hx
      · exact fun h => hsub h hx

end BordismPresentation.Markings
