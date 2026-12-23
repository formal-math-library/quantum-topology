/-
Elementary cobordisms between frames of flipped records.
-/
import Canon.Knot.Movie
import Canon.Lemmas.BarNatan.Flip.Frame
import Canon.Lemmas.Diagram.MoveReorient
import Canon.Lemmas.Knot.Isotopy

/-!
# Elementary cobordisms of flipped records

An elementary cobordism of a step between two records, with any orientation of the same surface,
is an elementary cobordism of the same step between the flipped records, when along the families
of isotopies and moves the chosen components go to chosen ones.

## Main results

* `Knot.MovieStep.IsRealizedBy.flip`: the step between the flipped records is realised.
* `Knot.IsPlanarIsotopy.flip`: a planar isotopy between the flipped frames.
-/

open Set Filter Diagram Diagram.PlaneDiagram
open scoped Manifold ContDiff

noncomputable section

namespace Knot

open BarNatan

variable {X Y : OrientedTangleDiagram []} {F : Frame X.toCode} {G : Frame Y.toCode}
  {f : X.Flip} {g : Y.Flip} {a : Fin F.n → Bool} {b : Fin G.n → Bool}
  (hf : ∀ d : X.toCode.1.Dart, f.point (Sum.inr ⟨d.1, d.2⟩) = a (F.comp d))
  (hg : ∀ d : Y.toCode.1.Dart, g.point (Sum.inr ⟨d.1, d.2⟩) = b (G.comp d))
  {E : LinkCobordism F.link G.link}
  {E' : LinkCobordism (F.flipFrame f a hf).link (G.flipFrame g b hg).link}
  {s : MovieStep X.toCode Y.toCode}

include hf hg

/-- A step that keeps what two frames have in common does so between the flipped frames. -/
theorem TracksStatic.flip (h : TracksStatic F G s) :
    TracksStatic (F.flipFrame f a hf) (G.flipFrame g b hg)
      (s : MovieStep (X.flip f).toCode (Y.flip g).toCode) := by
  refine ⟨fun d d' => ?_, fun l l' => ?_, fun l d' => ?_, fun d l' => ?_⟩
  · rw [F.dartPoint_flipFrame f a hf d, G.dartPoint_flipFrame g b hg d',
      F.dartDir_flipFrame f a hf d, G.dartDir_flipFrame g b hg d']
    exact h.1 d d'
  · rw [F.flipFrame_loop f a hf l, G.flipFrame_loop g b hg l', F.range_flipFrame_diagram,
      G.range_flipFrame_diagram]
    exact h.2.1 l l'
  · rw [F.flipFrame_loop f a hf l, F.range_flipFrame_diagram, G.strand_flipFrame g b hg d']
    exact h.2.2.1 l d'
  · rw [G.flipFrame_loop g b hg l', G.range_flipFrame_diagram, F.strand_flipFrame f a hf d]
    exact h.2.2.2 d l'

variable {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n}

/-- The trace of a family of links is the trace of the reversed family. -/
theorem IsTrace.flip (h : IsTrace F G E Φ e) (hcol : ∀ i, a i = b (e i))
    (hcar : E'.carrier = E.carrier) :
    IsTrace (F.flipFrame f a hf) (G.flipFrame g b hg) E' (fun t => (Φ t).reorient a) e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => ?_, show (Φ 0).reorient a = F.link.reorient a by rw [h2], fun i θ => ?_,
    fun t ht x => ?_⟩
  · have hfl : ContDiff ℝ ∞ (Link.flip (a i)) :=
      contMDiff_iff_contDiff.1 (Link.contMDiff_flip (a i))
    exact (h1 i).comp (contDiff_fst.prodMk (hfl.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))))
  · show Φ 1 i (Link.flip (a i) θ) = G.link (e i) (Link.flip (b (e i)) θ)
    rw [← hcol i]
    exact h3 i _
  · show (x, t) ∈ E'.carrier ↔ x ∈ ((Φ t).reorient a).carrier
    rw [hcar, Link.carrier_reorient]
    exact h4 t ht x

/-- A dart is carried to a dart between the flipped frames just when it is carried between the
frames. -/
theorem carriesDart_flip_iff (hcol : ∀ i, a i = b (e i)) (d : X.toCode.1.Dart)
    (d' : Y.toCode.1.Dart) :
    CarriesDart (F.flipFrame f a hf) (G.flipFrame g b hg) (fun t => (Φ t).reorient a) e d d' ↔
      CarriesDart F G Φ e d d' := by
  refine and_congr_right fun hc => and_congr_right fun hc' => ?_
  change G.comp d' = e (F.comp d) at hc
  change G.comp (Y.toCode.1.rot d') = e (F.comp (X.toCode.1.rot d)) at hc'
  have hb : b (G.comp d') = a (F.comp d) := by rw [hc, hcol]
  have hb' : b (G.comp (Y.toCode.1.rot d')) = a (F.comp (X.toCode.1.rot d)) := by rw [hc', hcol]
  refine and_congr ?_ ?_
  · rw [G.flip_out g b hg d', F.flip_out f a hf d, hb]
    exact Bool.xor_left_inj
  set p := a (F.comp d) with hp
  set q := a (F.comp (X.toCode.1.rot d)) with hq
  have hang : ∀ (c : Bool) (u v : ℝ), ((flipParam c u : ℝ) : Real.Angle) = (flipParam c v : ℝ) ↔
      ((u : ℝ) : Real.Angle) = (v : ℝ) := fun c u v => by
    cases c
    · exact Iff.rfl
    · simp only [flipParam, cond_true, Real.Angle.coe_neg, neg_inj]
  have hcont : ∀ (c : Bool) {u : ℝ → ℝ}, ContinuousOn u (Icc 0 1) →
      ContinuousOn (fun t => flipParam c (u t)) (Icc 0 1) := fun c u hu => by
    cases c
    · exact hu
    · exact hu.neg
  have hparG : (G.flipFrame g b hg).par d' = flipParam p (G.par d') := by rw [← hb]; rfl
  have hparG' : (G.flipFrame g b hg).par (Y.toCode.1.rot d') =
      flipParam q (G.par (Y.toCode.1.rot d')) := by rw [← hb']; rfl
  constructor
  · rintro ⟨u, v, hu, hv, u0, v0, u1, v1, h⟩
    refine ⟨fun t => flipParam p (u t), fun t => flipParam q (v t), hcont p hu, hcont q hv, ?_, ?_,
      ?_, ?_, fun t ht => ?_⟩
    · exact (congrArg (flipParam p) u0).trans (flipParam_flipParam p _)
    · exact (congrArg (flipParam q) v0).trans (flipParam_flipParam q _)
    · rw [← flipParam_flipParam p (G.par d'), hang, ← hparG]
      exact u1
    · rw [← flipParam_flipParam q (G.par (Y.toCode.1.rot d')), hang, ← hparG']
      exact v1
    · refine ⟨(h t ht).1, fun hs => (h t ht).2 ?_⟩
      exact (sameParam_flipParam a).1 hs
  · rintro ⟨u, v, hu, hv, u0, v0, u1, v1, h⟩
    refine ⟨fun t => flipParam p (u t), fun t => flipParam q (v t), hcont p hu, hcont q hv, ?_, ?_,
      ?_, ?_, fun t ht => ?_⟩
    · exact congrArg (flipParam p) u0
    · exact congrArg (flipParam q) v0
    · erw [hparG, hang]
      exact u1
    · erw [hparG', hang]
      exact v1
    · have e₁ : ∀ w, ((Φ t).reorient a) (F.comp d) (flipParam p w) = Φ t (F.comp d) w := fun w => by
        show Φ t (F.comp d) (flipParam p (flipParam p w)) = _
        rw [flipParam_flipParam]
      have e₂ : ∀ w, ((Φ t).reorient a) (F.comp (X.toCode.1.rot d)) (flipParam q w) =
          Φ t (F.comp (X.toCode.1.rot d)) w := fun w => by
        show Φ t _ (flipParam q (flipParam q w)) = _
        rw [flipParam_flipParam]
      show vertProj (((Φ t).reorient a) (F.comp d) _) =
          vertProj (((Φ t).reorient a) (F.comp (X.toCode.1.rot d)) _) ∧ _
      rw [e₁, e₂]
      exact ⟨(h t ht).1, fun hs => (h t ht).2 ((sameParam_flipParam a).1 hs)⟩

/-- A step that follows a family follows the reversed family between the flipped frames. -/
theorem TracksFamily.flip (h : TracksFamily F G Φ e s) (hcol : ∀ i, a i = b (e i)) :
    TracksFamily (F.flipFrame f a hf) (G.flipFrame g b hg) (fun t => (Φ t).reorient a) e
      (s : MovieStep (X.flip f).toCode (Y.flip g).toCode) :=
  ⟨fun d d' => (h.1 d d').trans (carriesDart_flip_iff hf hg hcol d d').symm,
    h.2.1, h.2.2.1, h.2.2.2⟩

omit hf hg in
/-- The reversed link is in general position just when the link is. -/
theorem exists_isProjectionOf_reorient_iff
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n) :
    (∃ D : PlaneDiagram F.n, D.IsProjectionOf (L.reorient a)) ↔
      ∃ D : PlaneDiagram F.n, D.IsProjectionOf L :=
  ⟨fun ⟨D, h⟩ => ⟨D.reorient a, by simpa using h.reorient a⟩,
    fun ⟨D, h⟩ => ⟨D.reorient a, h.reorient a⟩⟩

/-- An isotopy of the plane between the flipped frames. -/
theorem IsIsotopyStep.flip (h : IsIsotopyStep F G E s) (hcar : E'.carrier = E.carrier)
    (hcol : ∀ Φ e, IsTrace F G E Φ e → ∀ i, a i = b (e i)) :
    IsIsotopyStep (F.flipFrame f a hf) (G.flipFrame g b hg) E'
      (s : MovieStep (X.flip f).toCode (Y.flip g).toCode) := by
  obtain ⟨Φ, e, hT, hP, hs⟩ := h
  have hc := hcol Φ e hT
  exact ⟨_, e, hT.flip hf hg hc hcar,
    fun t ht => (exists_isProjectionOf_reorient_iff (Φ t)).2 (hP t ht), hs.flip hf hg hc⟩

/-- A Reidemeister move between the flipped frames. -/
theorem IsReidemeisterStep.flip (h : IsReidemeisterStep F G E s) (hcar : E'.carrier = E.carrier)
    (hcol : ∀ Φ e, IsTrace F G E Φ e → ∀ i, a i = b (e i)) :
    IsReidemeisterStep (F.flipFrame f a hf) (G.flipFrame g b hg) E'
      (s : MovieStep (X.flip f).toCode (Y.flip g).toCode) := by
  obtain ⟨Φ, e, D, c, r, t₀, hT, hD, h0, h1, hgen, hfix, hmove, hs⟩ := h
  have hc := hcol Φ e hT
  refine ⟨_, e, D.reorient a, c, r, t₀, hT.flip hf hg hc hcar, hD.reorient a, h0, h1,
    fun t ht => (exists_isProjectionOf_reorient_iff (Φ t)).trans (hgen t ht),
    fun t ht i θ => hfix t ht i _, ?_, hs.flip hf hg hc⟩
  rcases hmove with ⟨i, a', b', u, v, hk⟩ | ⟨i, j, a', b', a'', b'', p, q, hk⟩ |
    ⟨i, j, k, _, _, _, _, _, _, _, _, _, _, _, _, hk⟩
  · refine Or.inl ?_
    rcases hk with hk | hk
    · obtain ⟨a₁, b₁, u₁, v₁, h'⟩ := hk.exists_reorient a
      exact ⟨i, a₁, b₁, u₁, v₁, Or.inl h'⟩
    · obtain ⟨a₁, b₁, u₁, v₁, h'⟩ := hk.exists_reorient a
      exact ⟨i, a₁, b₁, u₁, v₁, Or.inr h'⟩
  · refine Or.inr (Or.inl ?_)
    rcases hk with hk | hk
    · obtain ⟨a₁, b₁, a₂, b₂, p₁, q₁, h'⟩ := hk.exists_reorient a
      exact ⟨i, j, a₁, b₁, a₂, b₂, p₁, q₁, Or.inl h'⟩
    · obtain ⟨a₁, b₁, a₂, b₂, p₁, q₁, h'⟩ := hk.exists_reorient a
      exact ⟨i, j, a₁, b₁, a₂, b₂, p₁, q₁, Or.inr h'⟩
  · exact Or.inr (Or.inr ⟨i, j, k, hk.exists_reorient a⟩)

/-- **The step between the flipped records is realised** by every cobordism of the flipped links
over the same surface, when along the families of isotopies and moves the chosen components go to
chosen ones. -/
theorem MovieStep.IsRealizedBy.flip (h : s.IsRealizedBy F G E) (hcar : E'.carrier = E.carrier)
    (hcol : s.kind = .isotopy ∨ s.kind = .reidemeister →
      ∀ Φ e, IsTrace F G E Φ e → ∀ i, a i = b (e i)) :
    MovieStep.IsRealizedBy (X := (X.flip f).toCode) (Y := (Y.flip g).toCode) s (F.flipFrame f a hf)
      (G.flipFrame g b hg) E' := by
  have hk : MovieStep.kind (X := (X.flip f).toCode) (Y := (Y.flip g).toCode) s = s.kind := rfl
  have hlink : (F.flipFrame f a hf).link.carrier = F.link.carrier := Link.carrier_reorient _ _
  unfold MovieStep.IsRealizedBy at h ⊢
  rw [hk]
  cases hs : s.kind <;> rw [hs] at h <;> simp only at h ⊢
  · exact IsIsotopyStep.flip hf hg h hcar (hcol (Or.inl hs))
  · exact IsReidemeisterStep.flip hf hg h hcar (hcol (Or.inr hs))
  · obtain ⟨c, r, z, τ, ρ, h0, h1, h2, ho, hi, hρ, ht⟩ := h
    exact ⟨c, r, z, τ, ρ, h0, h1, h2, fun t hu x hx => by rw [hcar, hlink]; exact ho t hu x hx,
      fun t hu x hx => by rw [hcar]; exact hi t hu x hx, hρ, TracksStatic.flip hf hg ht⟩
  · obtain ⟨c, r, z, τ, ρ, h0, h1, h2, ho, hi, hρ, ht⟩ := h
    exact ⟨c, r, z, τ, ρ, h0, h1, h2, fun t hu x hx => by rw [hcar, hlink]; exact ho t hu x hx,
      fun t hu x hx => by rw [hcar]; exact hi t hu x hx, hρ, TracksStatic.flip hf hg ht⟩
  · obtain ⟨A, z, τ, γ, h0, h1, ho, hi, hγ, hsh, ht⟩ := h
    exact ⟨A, z, τ, γ, h0, h1, fun t hu x hx => by rw [hcar, hlink]; exact ho t hu x hx,
      fun t hu x hx => by rw [hcar]; exact hi t hu x hx, hγ, hsh, TracksStatic.flip hf hg ht⟩

omit hf hg in
/-- A planar isotopy between flipped frames of one record. -/
theorem IsPlanarIsotopy.flip {G : Frame X.toCode} {b : Fin G.n → Bool}
    (hf : ∀ d : X.toCode.1.Dart, f.point (Sum.inr ⟨d.1, d.2⟩) = a (F.comp d))
    (hg : ∀ d : X.toCode.1.Dart, f.point (Sum.inr ⟨d.1, d.2⟩) = b (G.comp d))
    {I : LinkCobordism F.link G.link}
    {I' : LinkCobordism (F.flipFrame f a hf).link (G.flipFrame f b hg).link}
    (h : IsPlanarIsotopy F G I) (hcar : I'.carrier = I.carrier)
    (hcol : ∀ Φ e, IsTrace F G I Φ e → ∀ i, a i = b (e i)) :
    IsPlanarIsotopy (F.flipFrame f a hf) (G.flipFrame f b hg) I' :=
  IsIsotopyStep.flip hf hg h hcar hcol

end Knot

end
