/-
The image of the core filling of the trace of a ribbon knot in the trace of the unknot.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.CoreImageCut
import Canon.Lasagna.SphereProduct.Proofs.Dots.AddDiagramClass
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Lemmas.Knot.TubeScaleLinking
import Canon.Knot.Pretzel
import Canon.Lemmas.Knot.PretzelRibbon.Main
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Lasagna.CoreFilling.FramingMove
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Image
import Canon.Lemmas.Lasagna.Transport.Embedding

/-!
# The image of the core filling

The trace of a ribbon knot embeds in that of the unknot so that the image of its core filling is
a ribbon annulus inserted into the core filling of the unknot.  So if ribbon annuli are onto on
link homology, every labelled core filling of the unknot is the image of one of the knot, in the
skein lasagna module.

## Main results

* `Lasagna.exists_traceOfTube`: a tube has a trace with handle maps.
* `Lasagna.exists_coreImage_of_isRibbonDisc`: the image of the core filling.
* `Lasagna.exists_coreImage_of_isPretzel`: the case of `P(3, -3, -8)`.
-/

open Set Metric Function Filter Kirby.ExoticTrace
open scoped Topology ContDiff Manifold

noncomputable section

namespace Lasagna

/-- **Every tube has a trace with handle maps.** -/
theorem exists_traceOfTube {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube L) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
      (η : Fin 1 → ℂ × ℂ → W), IsHandleMaps o T g η := by
  have := Kirby.isManifold_roundedGluing T
  obtain ⟨o, ho⟩ := Kirby.exists_orientation_roundedBall T
  have hd : IsHandleMaps o T (Kirby.roundedBall T) (Kirby.roundedHandle T) := by
    refine ⟨Kirby.roundedTraceHomeomorph T, fun p => rfl, fun i q => rfl, fun p hp => ?_,
      fun i q hq => ?_, ho⟩
    · exact Kirby.isLocalDiffeomorphWithinAt_roundedBall T hp.1 hp.2
    · exact Kirby.isLocalDiffeomorphWithinAt_roundedHandle T i hq.1 fun h => hq.2
        ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩
  exact ⟨(Kirby.roundedGluing T).Space, inferInstance, hd.t2Space, inferInstance, inferInstance, o,
    _, _, hd⟩

/-- **The image of the core filling of a ribbon knot.**  If ribbon annuli are onto on link
homology, the trace of a ribbon knot along a tube of framing `n` maps into a trace of the unknot
so that every labelled core filling of the latter is, up to class, the image of a labelled core
filling of the former. -/
theorem exists_coreImage_of_isRibbonDisc {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (honto : ∀ {K M : SphereLink} (E : Diagram (fun _ : Unit => K) M), E.IsRibbonAnnulus →
      ∀ (p : ℤ × ℤ) (u : A.space M p), ∃ v : A.space K p,
        DirectSum.of (fun q => A.space M q) (E.surface.degree N fun _ => p)
            (A.evaluate E (fun _ => p) fun _ => v) =
          DirectSum.of (fun q => A.space M q) p u)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : Knot.IsRibbonDisc K S) {T : Knot.Tube K}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {n : ℤ}
    (hn : (T.corePair 0).sphereLinkingNumber 0 1 = n)
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] {o₂ : Manifold.Orientation (𝓡∂ 4) X}
    {g₂ : EuclideanSpace ℝ (Fin 4) → X} {η₂ : Fin 1 → ℂ × ℂ → X}
    (hX : IsHandleMaps o₂ T g₂ η₂) :
    ∃ (T₁ : Knot.Tube Knot.SphereTube.greatCircle) (W : Type) (_ : TopologicalSpace W)
      (_ : T2Space W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 1 → ℂ × ℂ → W) (f : X → W),
      (T₁.corePair 0).sphereLinkingNumber 0 1 = n ∧ IsHandleMaps o T₁ g η ∧
      ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f ((𝓡∂ 4).interior X) ∧
      InjOn f ((𝓡∂ 4).interior X) ∧
      (∀ p ∈ (𝓡∂ 4).interior X, o₂.PreservesAt o f p) ∧
      (∀ p ∈ (𝓡∂ 4).interior X, (𝓡∂ 4).IsInteriorPoint (f p)) ∧
      ∀ u : A.space (cable T₁ (fun _ => 1, fun _ => 0)) (0, 0),
      ∃ (v : A.space (cable T (fun _ => 1, fun _ => 0)) (0, 0))
        (F : Filling o₂ (OrientedFramedLink.empty (𝓡∂ 4) X)
          (fun _ : Fin 1 => cable T (fun _ => 1, fun _ => 0)))
        (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
          (fun _ : Fin 1 => cable T (fun _ => 1, fun _ => 0)))
        (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
          (fun _ : Fin 1 => cable T₁ (fun _ => 1, fun _ => 0))),
        IsCoreFilling g₂ η₂ T F ∧ IsImageUnder f F.ball F.surface G.ball G.surface ∧
        IsCoreFilling g η T₁ C ∧
        (SkeinModule.mk ⟨1, fun _ => cable T (fun _ => 1, fun _ => 0), G, fun _ => (0, 0),
            fun _ => v⟩ : SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)) =
          SkeinModule.mk ⟨1, fun _ => cable T₁ (fun _ => 1, fun _ => 0), C, fun _ => (0, 0),
            fun _ => u⟩ := by
  -- the straightening
  have hlk : ((T.twist fun _ => -n).corePair 0).sphereLinkingNumber 0 1 = 0 := by
    rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT, hn,
      add_neg_cancel]
  obtain ⟨Δ, ε, hε, hΔ, hΔi, hΔd, hΔin, hrim, hcen, hrib₀⟩ :=
    exists_ribbonThickDisc hS _ (T.preservesOrientation_twist_sphere hT _) hlk
  let a : Strand ((fun _ => 1, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) := ⟨0, Sum.inl 0⟩
  have hk : ∀ a', a' = a := fun ⟨i, x⟩ => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases x with x | x
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      rfl
    · exact x.elim0
  obtain ⟨τ₀, hτ₀, hτ⟩ :=
    exists_width_isRibbonAt _ hΔ hε hrim hcen hrib₀ n a.norm_point_lt.le
  obtain ⟨P, rfl, hPw⟩ :=
    exists_straightening_of_thickDisc T n hε hΔ hΔi hΔd hΔin hrim hcen hτ₀
  have hrib : ∀ z, z ≠ 0 → ‖z‖ < 1 →
      IsRibbonAt (fun y => P.disc (tilt P.width n a.point y)) z :=
    hτ P.width (by rw [abs_of_pos P.width_pos]; exact hPw)
  -- the two fillings and the embedding
  obtain ⟨W, _, _, _, _, o, g, η, hW⟩ :=
    exists_traceOfTube ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne')
  have : CompactSpace W := hW.compactSpace
  obtain ⟨hρ, hρ2⟩ := CoreImage.cutRadius_mem P a
  obtain ⟨H', C, hC, hCc⟩ := hW.exists_isCoreFilling (fun _ => 1, fun _ => 0)
    (r := CoreImage.cutRadius P a) ⟨by linarith, by linarith⟩
  obtain ⟨H, F, hF, hFc⟩ := hX.exists_isCoreFilling (fun _ => 1, fun _ => 0)
    (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨f, hfi, hfl, hball, hfA, hfB⟩ := P.exists_interiorEmbedding hT hX H W o g η hW H'
  have hfs : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f ((𝓡∂ 4).interior X) := fun x hx =>
    (hfl x hx).1.contMDiffAt.contMDiffWithinAt
  obtain ⟨G, hG, -, -⟩ := F.exists_image_of_subset (o' := o)
    ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)) hfs hfi (fun x hx => (hfl x hx).2.2)
    (fun x hx => (hfl x hx).2.1) F.support_subset_interior
  obtain ⟨D, G₁, F₂, hins, hG₁b, hG₁S, hF₂b, hF₂c, hDrib⟩ :=
    CoreImage.exists_ribbonAnnulus hT hk hrib hW
      (fun q hq => (hfl _ (H.isInteriorPoint' 0 q hq)).1.mdifferentiableAt (by simp))
      hball hfA hfB hF hG hC
  refine ⟨_, W, _, inferInstance, _, inferInstance, o, g, η, f, ?_, hW, hfs, hfi,
    fun p hp => (hfl p hp).2.2, fun p hp => (hfl p hp).2.1, fun u => ?_⟩
  · rw [Knot.Tube.sphereLinkingNumber_corePair_scale _ _ P.width_pos,
      Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  obtain ⟨v, hv⟩ := honto _ hDrib (0, 0) u
  rw [A.of_evaluate_reindex D (Equiv.ofUnique Unit (Fin 1))
    (fun i j hij => absurd (Subsingleton.elim i j) hij.ne) (fun _ => (0, 0)) fun _ => v] at hv
  refine ⟨v, F, G, C, hFc, hG, hCc, ?_⟩
  let _ := sumOrder (Fin 1) (Fin 0)
  let _ := optionOrder (Fin 0)
  obtain ⟨C', hC'b, hC'S⟩ := F₂.exists_reindex (L' := fun _ : Fin 1 =>
      cable ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') (fun _ => 1, fun _ => 0))
    (Equiv.ofUnique (Fin 1) (Option (Fin 0))) fun _ => rfl
  have hC'0 : C'.ball 0 = C.ball 0 :=
    (hC'b 0).trans ((congrArg F₂.ball (Subsingleton.elim _ none)).trans hF₂b)
  obtain ⟨Φ, hΦ⟩ := SkeinModule.exists_labelMap (A := A) F₂ Fin.elim0 fun i => i.elim0
  refine (SkeinModule.mk_eq_mk_ofFilling (A := A)
    ⟨1, fun _ => cable T (fun _ => 1, fun _ => 0), G, fun _ => (0, 0), fun _ => v⟩ G₁
    (Equiv.sumEmpty (Fin 1) (Fin 0)).symm (fun i j hij => absurd (Subsingleton.elim i j) hij.ne)
    (fun _ => rfl) (fun i p _ => by rw [Subsingleton.elim i 0]; exact congrArg (·.toFun p) hG₁b)
    hG₁S (Sum.elim (fun _ => (0, 0)) Fin.elim0) (fun i => match i with
      | .inl _ => v
      | .inr j => j.elim0) (fun _ => rfl) fun _ => HEq.rfl).trans ?_
  refine Eq.trans ?_ ((SkeinModule.mk_of_isInsertion D F₂ G₁ (fun _ => (0, 0)) Fin.elim0
    (fun _ => v) (fun i => i.elim0) hins).trans ?_)
  · exact congrArg (fun l => SkeinModule.mk (LabelledFilling.ofFilling G₁ _ l))
      (funext fun i => by rcases i with i | i <;> first | exact i.elim0 | rfl)
  refine (Eq.trans ?_ ((hΦ _ _).symm.trans ((congrArg Φ hv).trans (hΦ _ _)))).trans ?_
  · exact congrArg (fun l => SkeinModule.mk (LabelledFilling.ofFilling F₂ _ l))
      (funext fun i => by rcases i with _ | i <;> first | exact i.elim0 | rfl)
  refine Eq.trans (congrArg (fun l => SkeinModule.mk (LabelledFilling.ofFilling F₂ _ l))
    (funext fun i : Option (Fin 0) => show _ = (match i with
        | none => u
        | some j => j.elim0) by rcases i with _ | i <;> first | exact i.elim0 | rfl)) ?_
  refine (SkeinModule.mk_eq_mk_ofFilling (A := A)
    ⟨1, fun _ => cable _ (fun _ => 1, fun _ => 0), C', fun _ => (0, 0), fun _ => u⟩ F₂
    (Equiv.ofUnique (Fin 1) (Option (Fin 0)))
    (fun i j hij => absurd (Subsingleton.elim i j) hij.ne) (fun _ => rfl)
    (fun i p _ => ?_) hC'S.symm (fun i => i.elim (0, 0) Fin.elim0) (fun i => match i with
      | none => u
      | some j => j.elim0) (fun _ => rfl) fun _ => HEq.rfl).symm.trans ?_
  · exact (congrArg (·.toFun p) (hC'b i)).symm
  exact HandleChart.IsCores.mk_eq_of_carrier hW hC
    (fun p hp => (congrArg (·.toFun p) hC'0).trans (hC.2.1 p hp))
    ((congrArg Surface.carrier hC'S).trans hF₂c) (fun _ => (0, 0)) fun _ => u

/-- **The image of the core filling of `P(3, -3, -8)`**, which is ribbon. -/
theorem exists_coreImage_of_isPretzel {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (honto : ∀ {K M : SphereLink} (E : Diagram (fun _ : Unit => K) M), E.IsRibbonAnnulus →
      ∀ (p : ℤ × ℤ) (u : A.space M p), ∃ v : A.space K p,
        DirectSum.of (fun q => A.space M q) (E.surface.degree N fun _ => p)
            (A.evaluate E (fun _ => p) fun _ => v) =
          DirectSum.of (fun q => A.space M q) p u)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsPretzel [3, -3, -8] K) (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hn : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] (o₂ : Manifold.Orientation (𝓡∂ 4) X)
    (g₂ : EuclideanSpace ℝ (Fin 4) → X) (η₂ : Fin 1 → ℂ × ℂ → X)
    (hX : IsHandleMaps o₂ T g₂ η₂) :
    ∃ (T₁ : Knot.Tube Knot.SphereTube.greatCircle) (W : Type) (_ : TopologicalSpace W)
      (_ : T2Space W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 1 → ℂ × ℂ → W) (f : X → W),
      (T₁.corePair 0).sphereLinkingNumber 0 1 = -1 ∧ IsHandleMaps o T₁ g η ∧
      ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f ((𝓡∂ 4).interior X) ∧
      InjOn f ((𝓡∂ 4).interior X) ∧
      (∀ p ∈ (𝓡∂ 4).interior X, o₂.PreservesAt o f p) ∧
      (∀ p ∈ (𝓡∂ 4).interior X, (𝓡∂ 4).IsInteriorPoint (f p)) ∧
      ∀ u : A.space (cable T₁ (fun _ => 1, fun _ => 0)) (0, 0),
      ∃ (v : A.space (cable T (fun _ => 1, fun _ => 0)) (0, 0))
        (F : Filling o₂ (OrientedFramedLink.empty (𝓡∂ 4) X)
          (fun _ : Fin 1 => cable T (fun _ => 1, fun _ => 0)))
        (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
          (fun _ : Fin 1 => cable T (fun _ => 1, fun _ => 0)))
        (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
          (fun _ : Fin 1 => cable T₁ (fun _ => 1, fun _ => 0))),
        IsCoreFilling g₂ η₂ T F ∧ IsImageUnder f F.ball F.surface G.ball G.surface ∧
        IsCoreFilling g η T₁ C ∧
        (SkeinModule.mk ⟨1, fun _ => cable T (fun _ => 1, fun _ => 0), G, fun _ => (0, 0),
            fun _ => v⟩ : SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)) =
          SkeinModule.mk ⟨1, fun _ => cable T₁ (fun _ => 1, fun _ => 0), C, fun _ => (0, 0),
            fun _ => u⟩ := by
  obtain ⟨S, hS⟩ : Knot.IsRibbonKnot K :=
    Knot.isRibbonKnot_of_isPretzel_neg (p := -3) (r := -8) ⟨-2, by norm_num⟩ (by norm_num) (by
      rw [neg_neg]
      exact hK.of_isRotated ⟨1, rfl⟩)
  exact exists_coreImage_of_isRibbonDisc A honto hS hT hn hX

end Lasagna

end
