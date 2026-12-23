import Canon.Bridge.Proofs.Knot.Movie.Exist.Image
import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames
import Canon.Bridge.Proofs.Knot.Movie.Family
import Canon.Bridge.Proofs.Knot.Movie.Frame
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.Cobordism.StillFrame
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage

/-!
# Properties closed under the steps of movies

A property of cobordisms between frames is closed under movies when it passes along isotopies,
holds of the elementary cobordism of every step, or of every step but the deaths, and passes to
stacks. It holds of a cobordism
between links, whatever frames those links may get, when it holds of every cobordism between
frames with the same surface; so an elementary cobordism gives it for every parametrization of
its ends.

## Main definitions

* `Knot.IsMovieClosed`, `Knot.Holds`.

## Main results

* `Knot.IsMovieClosed.of_trace`: traces through general position.
* `Knot.IsMovieClosed.holds_isotopicB`, `Knot.IsMovieClosed.holds_stack`,
  `Knot.IsMovieClosed.holds_of_isRealizedBy`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Real

namespace Knot

open Canon (SpaceTime)

/-- A property of cobordisms between frames passes along isotopies, holds of the elementary
cobordisms and passes to stacks.  Of the deaths it is asked only if `deaths` holds; with
`deaths := False` it is closed under the movies without deaths. -/
structure IsMovieClosed
    (P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y),
      LinkCobordism F.link G.link → Prop) (deaths : Prop := True) : Prop where
  /-- It passes along isotopies. -/
  isotopic : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {S S' : LinkCobordism F.link G.link}, S.IsotopicB S' → P F G S → P F G S'
  /-- It holds of the elementary cobordisms, of a death only if `deaths` holds, of a Reidemeister
  move that keeps the number of crossings only when every dart is carried. -/
  step : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y}, s.IsRealizedBy F G E →
    (s.kind = .death → deaths) →
    (s.kind = .reidemeister → X.1.numCrossings = Y.1.numCrossings → ∀ d, ∃ d', s.dart d d') →
    P F G E
  /-- It passes to stacks. -/
  stack : ∀ {X Y Z : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {H : Frame Z}
    {S : LinkCobordism F.link G.link} {S' : LinkCobordism G.link H.link},
    P F G S → P G H S' → P F H (S.stack S')

/-- The property holds of every cobordism between frames with the surface of `S`. -/
def Holds (P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y),
      LinkCobordism F.link G.link → Prop) {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (S : LinkCobordism L₀ L₁) : Prop :=
  ∀ (X Y : Σ P : Diagram.PD, P.Orientation) (F : Frame X) (G : Frame Y)
    (T : LinkCobordism F.link G.link), LinkCobordism.SameFrames S T → P F G T

/-- Links that are the slice of one cobordism at one time are joined by numberings and changes of
parameter. -/
theorem Link.exists_reparam_of_isSliceAt {A B : Canon.Link} {T : Canon.LinkCobordism A B} {t : ℝ}
    {n m : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : T.IsSliceAt t L.toPeriodOne) (h' : T.IsSliceAt t M.toPeriodOne) :
    ∃ (e : Fin n ≃ Fin m) (g : Fin n → Canon.CircleReparam),
      ∀ i θ, M (e i) θ = L i (2 * π * (g i).toFun (θ / (2 * π))) := by
  have himg : M.toPeriodOne.image = L.toPeriodOne.image := h'.1.symm.trans h.1
  obtain ⟨e, g, hg⟩ := Canon.Link.exists_reparam_of_image_eq_of_direction himg fun j => by
    obtain ⟨i, r, hr⟩ := L.toPeriodOne.exists_eq_curve
      (himg ▸ M.toPeriodOne.mem_image_curve j 0)
    obtain ⟨k, hk, hd⟩ := h.exists_pos_smul h' hr.symm
    exact ⟨0, i, r, hr.symm, k, hk, hd⟩
  let e' : Fin m ≃ Fin n := e
  refine ⟨e'.symm, fun i => g (e'.symm i), fun i θ => ?_⟩
  have := hg (e'.symm i) (θ / (2 * π))
  simp only [Link.toPeriodOne_curve] at this
  rw [mul_div_cancel₀ θ (by positivity : 2 * π ≠ 0)] at this
  exact this.trans (by
    rw [show e (e'.symm i) = i from e'.apply_symm_apply i]
    rfl)

/-- A trace through links in general position is the elementary cobordism of a step. -/
theorem IsTrace.exists_isRealizedBy {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : Diagram.PlaneDiagram F.n, D.IsProjectionOf (Φ t)) :
    ∃ s : MovieStep X Y, s.IsRealizedBy F G E ∧ s.kind = .isotopy :=
  ⟨(MoveKind.isotopy, CarriesDart F G Φ e,
      fun j j' => (G.loop j' : Fin G.n) = e (F.loop j), fun j d' => G.comp d' = e (F.loop j),
      fun d j' => (G.loop j' : Fin G.n) = e (F.comp d)),
    (⟨Φ, e, h, hD, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl⟩ : IsIsotopyStep F G E _), rfl⟩

namespace LinkCobordism

variable {n m : ℕ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Every slice of a product is its link. -/
theorem isSliceAt_cylinder {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (cylinder L).toSlab.IsSliceAt t L.toPeriodOne :=
  (cylinder L).isOrientedSlice_end ht (cylinder_isCollarOn L t (mem_univ t)) isOpen_univ
    (mem_univ t) (cylinder_isCollarOn L)

/-- Links that are one slice of a cobordism have products with the same frames. -/
theorem sameFrames_cylinder {A B : Canon.Link} {T : Canon.LinkCobordism A B} {t : ℝ}
    (h : T.IsSliceAt t L.toPeriodOne) (h' : T.IsSliceAt t M.toPeriodOne) :
    (cylinder L).SameFrames (cylinder M) := by
  have hsl : ∀ τ ∈ Icc (0 : ℝ) 1, (cylinder L).toSlab.IsSliceAt τ M.toPeriodOne := fun τ hτ =>
    h.transfer h' (isSliceAt_cylinder hτ)
  obtain ⟨C, hC⟩ := (cylinder L).exists_sameFrames_of_isSliceAt (M₀ := M) (M₁ := M)
    (hsl 0 ⟨le_rfl, zero_le_one⟩) (hsl 1 ⟨zero_le_one, le_rfl⟩)
  have he : C.toSlab = (cylinder M).toSlab :=
    Canon.LinkCobordism.IsTracedBy.ext (c := fun i _ s => M.toPeriodOne.curve i s)
      (fun τ hτ => (hC.isSliceAt_iff hτ).1 (hsl τ hτ)) fun τ hτ => isSliceAt_cylinder hτ
  exact fun p u v => (hC p u v).trans (by rw [he])

end LinkCobordism

namespace IsMovieClosed

variable {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y),
  LinkCobordism F.link G.link → Prop} {deaths : Prop}

/-- The property holds of a trace through links in general position. -/
theorem of_trace (hP : IsMovieClosed P deaths) {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : Diagram.PlaneDiagram F.n, D.IsProjectionOf (Φ t)) :
    P F G E :=
  let ⟨_, hs, hk⟩ := h.exists_isRealizedBy hD
  hP.step hs (fun hk' => by simp [hk] at hk') fun hk' => by simp [hk] at hk'

/-- A cobordism with the surface of a product, between two frames, has the property. -/
theorem of_sameFrames_cylinder (hP : IsMovieClosed P deaths)
    {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y)
    {C : LinkCobordism F.link G.link} (hC : (LinkCobordism.cylinder F.link).SameFrames C) :
    P F G C := by
  obtain ⟨e, g, hg⟩ := Link.exists_reparam_of_isSliceAt
    (LinkCobordism.cylinder F.link).toSlab.slice_one
    ((hC.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 C.toSlab.slice_one)
  let h : Fin F.n → ℝ → ℝ := fun i θ => 2 * π * (g i).toFun (θ / (2 * π))
  have hc : 2 * π ≠ 0 := by positivity
  have hhs : ∀ i, ContDiff ℝ ∞ (h i) := fun i =>
    contDiff_const.mul ((g i).smooth.comp (contDiff_id.div_const _))
  have hhd : ∀ i θ, 0 < deriv (h i) θ := fun i θ => by
    have h1 : HasDerivAt (h i) (2 * π * (deriv (g i).toFun (θ / (2 * π)) * (1 / (2 * π)))) θ :=
      (((g i).differentiable _).hasDerivAt.comp θ ((hasDerivAt_id θ).div_const _)).const_mul _
    rw [h1.deriv]
    have := (g i).deriv_pos (θ / (2 * π))
    positivity
  let φ : ℝ → Fin F.n → ℝ → ℝ := fun t i θ => θ + smoothTransition t * (h i θ - θ)
  have hφs : ∀ t i, ContDiff ℝ ∞ (φ t i) := fun t i =>
    contDiff_id.add (contDiff_const.mul ((hhs i).sub contDiff_id))
  have hφd : ∀ t i θ, 0 < deriv (φ t i) θ := fun t i θ => by
    have h1 : HasDerivAt (φ t i) (1 + smoothTransition t * (deriv (h i) θ - 1)) θ :=
      (hasDerivAt_id θ).add
        ((((hhs i).differentiable (by simp) θ).hasDerivAt.sub (hasDerivAt_id θ)).const_mul _)
    rw [h1.deriv]
    have h2 := smoothTransition.nonneg t
    have h3 := smoothTransition.le_one t
    rcases le_or_gt (smoothTransition t) (1 / 2) with h4 | h4
    · nlinarith [mul_nonneg h2 (hhd i θ).le]
    · nlinarith [mul_pos (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) h4) (hhd i θ)]
  have hφp : ∀ t i θ, φ t i (θ + 2 * π) = φ t i θ + 2 * π := fun t i θ => by
    have : h i (θ + 2 * π) = h i θ + 2 * π := by
      simp only [h]
      rw [add_div, div_self hc, (g i).map_add_one]
      ring
    simp only [φ, this]
    ring
  let Φ := fun t => F.link.reparam (φ t) (hφs t) (hφd t) (hφp t)
  have hcar : ∀ t, (Φ t).carrier = F.link.carrier := fun t => by
    refine iUnion_congr fun i => ?_
    have hsurj : Function.Surjective (φ t i) := by
      intro y
      have hper : Function.Periodic (fun θ => φ t i θ - θ) (2 * π) := fun θ => by
        simp only [hφp]
        ring
      obtain ⟨M, hM⟩ := (Metric.isBounded_range_iff.1
        (hper.isBounded_of_continuous (by positivity) ((hφs t i).continuous.sub continuous_id)))
      have hb : ∀ θ, |φ t i θ - θ - (φ t i 0 - 0)| ≤ M := fun θ => hM θ 0
      refine ((hφs t i).continuous.surjective ?_ ?_) y
      · refine Filter.tendsto_atTop_mono (f := fun θ => θ + (φ t i 0 - M)) (fun θ => ?_)
          (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id)
        linarith [neg_le_of_abs_le (hb θ)]
      · refine Filter.tendsto_atBot_mono (f := fun θ => θ + (φ t i 0 + M)) (fun θ => ?_)
          (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id)
        linarith [le_of_abs_le (hb θ)]
    exact hsurj.range_comp (F.link i)
  have htr : IsTrace F G C Φ e := by
    refine ⟨fun i => (F.link.contDiff i).comp (contDiff_snd.add
      ((smoothTransition.contDiff.comp contDiff_fst).mul
        (((hhs i).comp contDiff_snd).sub contDiff_snd))), ?_, fun i θ => ?_, fun t _ x => ?_⟩
    · refine Link.ext fun i θ => ?_
      simp [Φ, φ, smoothTransition.zero]
    · show F.link i (φ 1 i θ) = G.link (e i) θ
      simp [φ, smoothTransition.one, hg i θ, h]
    · rw [← hC.carrier_eq, hcar]
      rfl
  refine hP.of_trace htr fun t ht => ?_
  have hsl : C.toSlab.IsSliceAt t F.link.toPeriodOne :=
    (hC.isSliceAt_iff ht).1 (LinkCobordism.isSliceAt_cylinder ht)
  exact Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    ((htr.isSliceAt_toSlab ht).isGeneric (hsl.isGenericOver_of_drawing F.toDrawing))

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- It passes along isotopies. -/
theorem holds_isotopicB (hP : IsMovieClosed P deaths) {S S' : LinkCobordism L₀ L₁}
    (h : S.IsotopicB S') (hS : Holds P S) : Holds P S' := fun _ _ F G _ hT =>
  let ⟨_, hT', hiso⟩ := hT.exists_isotopicB h.symm
  hP.isotopic hiso.symm (hS _ _ F G _ hT')

/-- It passes to stacks at a link in general position. -/
theorem holds_stack (hP : IsMovieClosed P deaths) {S : LinkCobordism L₀ L₁}
    {S' : LinkCobordism L₁ L₂}
    {D : Diagram.PlaneDiagram n₁} (hD : D.IsProjectionOf L₁) (hS : Holds P S)
    (hS' : Holds P S') : Holds P (S.stack S') := fun X Z F H T hT => by
  obtain ⟨Q, o, comp, par, hm⟩ := Diagram.PD.exists_presents D
  let M : Frame ⟨Q, o⟩ := ⟨n₁, L₁, D, hD, comp, par, hm,
    (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  obtain ⟨T₁, hT₁⟩ := S.exists_sameFrames_of_isSliceAt (M₀ := F.link) (M₁ := M.link)
    (Canon.LinkCobordism.IsSliceAt.transfer (S.stack S').toSlab.slice_zero
      ((hT.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).2 T.toSlab.slice_zero) S.toSlab.slice_zero)
    S.toSlab.slice_one
  obtain ⟨T₂, hT₂⟩ := S'.exists_sameFrames_of_isSliceAt (M₀ := M.link) (M₁ := H.link)
    S'.toSlab.slice_zero
    (Canon.LinkCobordism.IsSliceAt.transfer (S.stack S').toSlab.slice_one
      ((hT.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 T.toSlab.slice_one) S'.toSlab.slice_one)
  exact hP.isotopic ((hT₁.stack hT₂).symm.trans hT).isotopicB
    (hP.stack (hS _ _ F M T₁ hT₁) (hS' _ _ M H T₂ hT₂))

/-- An elementary cobordism gives the property for all parametrizations of its ends. -/
theorem holds_of_isRealizedBy (hP : IsMovieClosed P deaths) {X Y : Σ P : Diagram.PD, P.Orientation}
    {F₀ : Frame X} {G₀ : Frame Y} {E : LinkCobordism F₀.link G₀.link} {s : MovieStep X Y}
    (hs : s.IsRealizedBy F₀ G₀ E) (hdeath : s.kind = .death → deaths)
    (htot : s.kind = .reidemeister → X.1.numCrossings = Y.1.numCrossings →
      ∀ d, ∃ d', s.dart d d') : Holds P E := fun X' Y' F G T hT => by
  set cF := LinkCobordism.cylinder F.link
  set cG := LinkCobordism.cylinder G₀.link
  obtain ⟨C₁, hC₁⟩ := cF.exists_sameFrames_of_isSliceAt (M₀ := F.link) (M₁ := F₀.link)
    cF.toSlab.slice_zero
    (Canon.LinkCobordism.IsSliceAt.transfer T.toSlab.slice_zero
      ((hT.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).1 E.toSlab.slice_zero) cF.toSlab.slice_one)
  obtain ⟨C₂, hC₂⟩ := cG.exists_sameFrames_of_isSliceAt (M₀ := G₀.link) (M₁ := G.link)
    cG.toSlab.slice_zero
    (Canon.LinkCobordism.IsSliceAt.transfer E.toSlab.slice_one
      ((hT.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 T.toSlab.slice_one) cG.toSlab.slice_one)
  have hP₁ : P F F₀ C₁ := hP.of_sameFrames_cylinder F F₀ hC₁
  have hP₂ : P G₀ G C₂ := hP.of_sameFrames_cylinder G₀ G hC₂
  have hP' := hP.stack (hP.stack hP₁ (hP.step hs hdeath htot)) hP₂
  -- the same cobordism, padded by product cobordisms, between the first links
  have hiso : E.IsotopicB ((LinkCobordism.cylinder F₀.link).stack E |>.stack cG) :=
    (LinkCobordism.isotopic_cylinder_stack E).comp (LinkCobordism.isotopic_stack_cylinder _)
  obtain ⟨T', hT', hTT'⟩ := hT.exists_isotopicB hiso
  refine hP.isotopic (hTT'.symm) (hP.isotopic (LinkCobordism.SameFrames.isotopicB ?_) hP')
  refine ((LinkCobordism.SameFrames.stack ?_ hC₂).symm).trans hT'
  refine (LinkCobordism.SameFrames.stack ?_ (LinkCobordism.SameFrames.refl E))
  exact (LinkCobordism.sameFrames_cylinder T.toSlab.slice_zero
    ((hT.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).1 E.toSlab.slice_zero)).symm.trans hC₁

end IsMovieClosed

end Knot

end
