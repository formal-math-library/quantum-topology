/-
The maps of shapes along isotopies of tubes.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DottedAnnuli
import Canon.Lemmas.Lasagna.CableBraid.Model.AnnulusTransfer
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer

/-!
# Shapes along isotopies of tubes

The end of an isotopy of the sphere that carries one tube to another on the closed solid tori
extends over the ball radially on the shell of radii from `1/2`.  So the extension carries the
surface of every shape in this shell over the one tube to that over the other, and the transports
of the cables intertwine the maps of the diagrams of the shapes, dotted or not.  In particular
they intertwine bare born annuli, dots on strands and braid cobordisms.

## Main definitions and results

* `Lasagna.Theory.transportSum`: the transport of all bidegrees together.
* `Lasagna.Shape.image_of_carried`: shapes of carried tubes are carried.
* `Lasagna.Theory.bareMap_comp_transportSum`, `Lasagna.Theory.strandDot_comp_transportSum`: bare
  annuli and dots on strands.
* `Lasagna.Theory.exists_isBraid_comp_transportSum`: braid cobordisms.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {R : Type} [CommRing R] {N : ℕ}

/-- **The transport** along a diffeomorphism of the sphere, of all bidegrees together. -/
def Theory.transportSum (A : Theory.{0} R N) (Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (K K' : SphereLink) (hK : K.IsMappedTo Ξ K') :
    (⨁ d, A.space K d) ≃ₗ[R] ⨁ d, A.space K' d :=
  DirectSum.congrLinearEquiv fun d => A.transport Ξ hΞ K K' hK d

/-- The transport on a homogeneous vector. -/
theorem Theory.transportSum_of (A : Theory.{0} R N) (Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (K K' : SphereLink) (hK : K.IsMappedTo Ξ K') (d : ℤ × ℤ) (v : A.space K d) :
    A.transportSum Ξ hΞ K K' hK (DirectSum.of (fun q => A.space K q) d v) =
      DirectSum.of (fun q => A.space K' q) d (A.transport Ξ hΞ K K' hK d v) := by
  rw [Theory.transportSum, DirectSum.coe_congrLinearEquiv]
  exact DirectSum.lmap_of (M := fun q => A.space K q) (N := fun q => A.space K' q) _ d v

variable {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4}

/-- A norm preserving diffeomorphism keeps the closed balls about the origin. -/
theorem image_closedBall_of_norm_eq (hn : ∀ x, ‖Φ x‖ = ‖x‖) (r : ℝ) :
    Φ '' closedBall 0 r = closedBall (0 : E4) r := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
    ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
  · simpa [mem_closedBall_zero_iff, hn] using hx
  · rw [mem_closedBall_zero_iff, ← hn, Φ.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hx

/-- The image of a centred ball of radius `1/2`. -/
theorem Ball.image_eq_of_half {B : Ball (Manifold.Orientation.euclidean 4)}
    (hB : EqOn B.toFun (fun x => (1 / 2 : ℝ) • x) (closedBall 0 1)) :
    B.image = closedBall 0 (1 / 2) := by
  rw [Ball.image, hB.image_eq, image_smul, smul_closedBall (1 / 2 : ℝ) (0 : E4) zero_le_one]
  norm_num

variable {m : ℕ} {L L' : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L} {T' : Knot.Tube L'}

/-- **Shell vectors of carried tubes are carried.** -/
theorem tangentMap_shellVector_of_carried
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    (hΦ : ∀ (p : S3) (ρ : ℝ), 1 / 2 ≤ ρ → Φ (ρ • (p : E4)) = ρ • (Ξ p : E4))
    (i : Fin m) {p : ℝ × ℂ} (hp : 1 / 2 ≤ p.1) (hp' : ‖p.2‖ < 1) (t : ℝ) (w : ℝ × ℝ × ℂ) :
    tangentMap (𝓡 4) (𝓡 4) Φ (shellVector T i p t w) = shellVector T' i p t w := by
  set s : Set (ℝ × ℝ × ℂ) := Ici (1 / 2 : ℝ) ×ˢ ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1)
  have he : ∀ q ∈ s, Φ (shellMap T i q) = shellMap T' i q := fun q hq => by
    show Φ (q.1 • (T i q.2 : E4)) = q.1 • (T' i q.2 : E4)
    rw [hΦ _ _ hq.1]
    exact congrArg (fun x : S3 => q.1 • (x : E4))
      (hT i q.2.1 q.2.2 (mem_closedBall_zero_iff.1 hq.2.2))
  have hm : (p.1, t, p.2) ∈ s := ⟨hp, mem_univ t, mem_closedBall_zero_iff.2 hp'.le⟩
  have hu : UniqueDiffWithinAt ℝ s (p.1, t, p.2) :=
    (uniqueDiffOn_Ici (1 / 2 : ℝ) p.1 hp).prod (uniqueDiffWithinAt_univ.prod
      (uniqueDiffWithinAt_of_mem_nhds (Filter.mem_of_superset
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp')) ball_subset_closedBall)))
  have hd : DifferentiableAt ℝ Φ (shellMap T i (p.1, t, p.2)) :=
    mdifferentiableAt_iff_differentiableAt.1 (Φ.mdifferentiable (by simp) _)
  have h1 := (hd.hasFDerivAt.comp (p.1, t, p.2)
    ((contDiff_shellMap T i).differentiable (by simp) (p.1, t, p.2)).hasFDerivAt).hasFDerivWithinAt
    (s := s)
  have h2 := (((contDiff_shellMap T' i).differentiable (by simp)
    (p.1, t, p.2)).hasFDerivAt.hasFDerivWithinAt (s := s)).congr (fun q hq => he q hq) (he _ hm)
  rw [tangentMap_euclidean_apply]
  exact Bundle.TotalSpace.ext (he _ hm) (heq_of_eq (DFunLike.congr_fun (hu.eq h1 h2) w))

/-- **Shapes of carried tubes are carried**, in the shell of the radii from `1/2`. -/
theorem Shape.image_of_carried
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    (hΦ : ∀ (p : S3) (ρ : ℝ), 1 / 2 ≤ ρ → Φ (ρ • (p : E4)) = ρ • (Ξ p : E4))
    {S : Shape m} (hS : ∀ q ∈ S, 1 / 2 ≤ q.2.1.1 ∧ ‖q.2.1.2‖ < 1) :
    Φ '' Shape.carrier T S = Shape.carrier T' S ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) Φ) (tangentMap (𝓡 4) (𝓡 4) Φ) '' Shape.frames T S =
        Shape.frames T' S ∧
      tangentMap (𝓡 4) (𝓡 4) Φ '' Shape.normal T S = Shape.normal T' S := by
  have key : ∀ i p v, (i, p, v) ∈ S → ∀ (t : ℝ) (w : ℝ × ℝ × ℂ),
      tangentMap (𝓡 4) (𝓡 4) Φ (shellVector T i p t w) = shellVector T' i p t w :=
    fun i p v h => tangentMap_shellVector_of_carried hT hΦ i (hS _ h).1 (hS _ h).2
  have key' : ∀ i p v, (i, p, v) ∈ S → ∀ t : ℝ,
      Φ (shellMap T i (p.1, t, p.2)) = shellMap T' i (p.1, t, p.2) :=
    fun i p v h t => congrArg Bundle.TotalSpace.proj (key i p v h t 0)
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> constructor
  · rintro ⟨_, ⟨i, p, v, h, t, rfl⟩, rfl⟩
    exact ⟨i, p, v, h, t, key' i p v h t⟩
  · rintro ⟨i, p, v, h, t, rfl⟩
    exact ⟨_, ⟨i, p, v, h, t, rfl⟩, key' i p v h t⟩
  · rintro ⟨_, ⟨i, p, v, h, t, a, b, c, e, hd, rfl⟩, rfl⟩
    exact ⟨i, p, v, h, t, a, b, c, e, hd, Prod.ext (key i p v h t _) (key i p v h t _)⟩
  · rintro ⟨i, p, v, h, t, a, b, c, e, hd, rfl⟩
    exact ⟨_, ⟨i, p, v, h, t, a, b, c, e, hd, rfl⟩, Prod.ext (key i p v h t _) (key i p v h t _)⟩
  · rintro ⟨_, ⟨i, p, v, h, t, rfl⟩, rfl⟩
    exact ⟨i, p, v, h, t, key i p v h t _⟩
  · rintro ⟨i, p, v, h, t, rfl⟩
    exact ⟨_, ⟨i, p, v, h, t, rfl⟩, key i p v h t _⟩

/-- The constant strands lie in the shell, in the open discs. -/
theorem Shape.mem_strands_shell (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    ∀ q ∈ Shape.strands k (Shape.constPath k) (Icc (1 / 2) 1),
      1 / 2 ≤ q.2.1.1 ∧ ‖q.2.1.2‖ < 1 := by
  rintro _ ⟨a, ρ, hρ, c, -, rfl⟩
  exact ⟨hρ.1, norm_strandPoint_lt_one a⟩

/-- A bare annulus lies in the shell, in the open discs. -/
theorem Shape.mem_bareShape_shell (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∀ q ∈ Shape.bareShape k i ε (1 / 2), 1 / 2 ≤ q.2.1.1 ∧ ‖q.2.1.2‖ < 1 := by
  rintro q (h | h)
  · exact Shape.mem_strands_shell k q h
  obtain ⟨u, -, c, -, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [bornCurve, one_mul]
    linarith [le_bornHeight (1 - u)]
  · obtain ⟨s, hs, e⟩ := Shape.bornCurve_snd_mem k i hε hε' 1 u
    show ‖(bornCurve k i ε 1 u).2‖ < 1
    rw [e]
    exact norm_bornArc_lt_one k i hs

section Maps

variable (A : Theory.{0} R N) {K K₁ K' K₁' : SphereLink}
  (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
  (hΦo : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ)
  (hn : ∀ x, ‖Φ x‖ = ‖x‖)
  (hΦ : ∀ (p : S3) (ρ : ℝ), 1 / 2 ≤ ρ → Φ (ρ • (p : E4)) = ρ • (Ξ p : E4))
  (hK : K.IsMappedTo Ξ K') (hK₁ : K₁.IsMappedTo Ξ K₁')

include hΦo hn hΦ hK₁ in
/-- **Carried diagrams with one ball have maps intertwined by the transports.** -/
theorem Theory.totalMap_comp_transportSum {D : Diagram (fun _ : Unit => K) K₁}
    {D' : Diagram (fun _ : Unit => K') K₁'}
    (hG : IsCarriedTo Φ (Equiv.refl Unit) (fun _ => Ξ) D.ball (fun _ => K) D.surface
      D'.ball (fun _ => K') D'.surface) :
    A.totalMap D' ∘ₗ (A.transportSum Ξ hΞ K K' hK).toLinearMap =
      (A.transportSum Ξ hΞ K₁ K₁' hK₁).toLinearMap ∘ₗ A.totalMap D := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of,
    Theory.transportSum_of, Theory.totalMap_of]
  have key := A.evaluate_natural' D D' Φ (Equiv.refl Unit) (fun _ => Ξ) Ξ hG hΦo
    (image_closedBall_of_norm_eq hn 1) (fun p => by simpa using hΦ p 1 (by norm_num)) hΞ hK₁
    (fun _ => d) (fun _ => d) (fun _ => v) (fun _ => A.transport Ξ hΞ K K' hK d v) fun _ => rfl
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  exact key

include hΦo hn hΦ in
/-- **A dot is carried with its map.** -/
theorem Theory.exists_dotMap_transportSum {D : Diagram (fun _ : Unit => K) K₁}
    {D' : Diagram (fun _ : Unit => K') K₁'}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K₁}
    (h : D.IsDottedOn E) (hb : ∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hb' : ∀ x, (D'.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hc : Φ '' D.surface.carrier = D'.surface.carrier)
    (hfr : Prod.map (tangentMap (𝓡 4) (𝓡 4) Φ) (tangentMap (𝓡 4) (𝓡 4) Φ) '' D.surface.frames =
      D'.surface.frames)
    (hnor : tangentMap (𝓡 4) (𝓡 4) Φ '' D.surface.normal = D'.surface.normal) :
    ∃ E' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K₁',
      D'.IsDottedOn E' ∧ (E'.ball none).toFun 0 = Φ ((E.ball none).toFun 0) ∧
      ∀ {p : ℤ × ℤ} (x : A.space roundUnknot p),
        A.dotMap E' x ∘ₗ (A.transportSum Ξ hΞ K K' hK).toLinearMap =
          (A.transportSum Ξ hΞ K₁ K₁' hK₁).toLinearMap ∘ₗ A.dotMap E x := by
  have hmem : ∀ y, Φ y ∈ closedBall (0 : E4) (1 / 2) ↔ y ∈ closedBall (0 : E4) (1 / 2) :=
    fun y => by simp only [mem_closedBall_zero_iff, hn]
  have hfree : ∀ y ∈ DotSlide.freeRegion D, Φ y ∈ DotSlide.freeRegion D' := fun y hy => by
    refine ⟨by simpa [mem_ball_zero_iff, hn] using hy.1, fun hy' => hy.2 ?_⟩
    obtain ⟨u, hu⟩ := mem_iUnion.1 hy'
    rw [Ball.image_eq_of_half (fun x _ => hb' x), hmem, ← Ball.image_eq_of_half
      (fun x _ => hb x)] at hu
    exact mem_iUnion.2 ⟨u, hu⟩
  set ψ := (E.ball none).push Φ hΦo
  have hψ : ∀ S : Set E4, ψ.toFun '' S = Φ '' ((E.ball none).toFun '' S) :=
    fun S => image_comp Φ _ S
  have hcross : D'.surface.Crosses ψ roundUnknot := by
    obtain ⟨h1, h2, h3⟩ := (DotSlide.crosses_of_isDottedOn h).push Φ hΦo
    exact ⟨hc ▸ h1, fun v hv => hfr ▸ h2 v hv, hnor ▸ h3⟩
  obtain ⟨E', hE', hψE, hsome⟩ := Diagram.exists_isDottedOn_of_crosses (E₀ := D') ψ
    (by
      rw [Ball.image_push]
      rintro _ ⟨y, hy, rfl⟩
      exact hfree y (DotSlide.dot_subset h hy))
    (by rw [Ball.image, hψ, hψ, ← hc, ← image_inter (f := ⇑Φ) Φ.injective, h.inter]) hcross
  have hnone : (E'.ball none).toFun = Φ ∘ (E.ball none).toFun := by rw [hψE]; rfl
  refine ⟨E', hE', congrFun hnone 0, fun {p} x => ?_⟩
  have hsep : ∀ {α : Type} (F : α → α) (π : α → E4), (∀ a, π (F a) = Φ (π a)) →
      ∀ S : Set α, F '' {a ∈ S | π a ∉ (E.ball none).toFun '' Metric.ball 0 1} =
        {a ∈ F '' S | π a ∉ (E'.ball none).toFun '' Metric.ball 0 1} := by
    intro α F π hπ S
    ext a
    simp only [hnone, image_comp, mem_ofPred_eq]
    constructor
    · rintro ⟨b, ⟨hbS, hb''⟩, rfl⟩
      exact ⟨mem_image_of_mem F hbS,
        by rwa [hπ, (show Injective ⇑Φ from Φ.injective).mem_set_image]⟩
    · rintro ⟨⟨b, hbS, rfl⟩, hb''⟩
      exact ⟨b, ⟨hbS, by rwa [hπ, (show Injective ⇑Φ from Φ.injective).mem_set_image] at hb''⟩,
        rfl⟩
  have hG : IsCarriedTo Φ (Equiv.refl (Option Unit)) (dottedCarry Ξ) E.ball
      (fun b : Option Unit => b.elim roundUnknot fun _ => K) E.surface E'.ball
      (fun b : Option Unit => b.elim roundUnknot fun _ => K') E'.surface := by
    refine ⟨?_, ?_, ?_, fun b => ?_, fun b q => ?_, fun b => ?_, fun b => ?_⟩
    · rw [h.carrier, hE'.carrier, ← hc, hψE, hψ, image_sdiff (f := ⇑Φ) Φ.injective]
    · rw [h.frames, hE'.frames, ← hfr]
      exact hsep _ (fun r : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => r.1.proj)
        (fun _ => rfl) _
    · rw [h.normal, hE'.normal, ← hnor]
      exact hsep _ (fun r : TangentBundle (𝓡 4) E4 => r.proj) (fun _ => rfl) _
    · rcases b with _ | ⟨⟩
      · show Φ '' (E.ball none).image = (E'.ball none).image
        rw [hψE]
        exact (Ball.image_push Φ hΦo _).symm
      · show Φ '' (E.ball (some ())).image = (E'.ball (some ())).image
        rw [Ball.image_eq_of_half ((h.ball_eq ()).trans fun z _ => hb z),
          Ball.image_eq_of_half ((hE'.ball_eq ()).trans fun z _ => hb' z),
          image_closedBall_of_norm_eq hn]
    · rcases b with _ | ⟨⟩
      · exact congrFun hnone.symm q
      · have hq : ((q : E4)) ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall q.2
        show Φ ((E.ball (some ())).toFun q) = (E'.ball (some ())).toFun (Ξ q)
        rw [h.ball_eq () hq, hE'.ball_eq () (sphere_subset_closedBall (Ξ q).2), hb, hb']
        exact hΦ q _ le_rfl
    · rcases b with _ | ⟨⟩
      exacts [Manifold.Orientation.preserves_diffeomorph_refl _, hΞ]
    · rcases b with _ | ⟨⟩
      exacts [SphereLink.isMappedTo_refl _, hK]
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of,
    Theory.transportSum_of, Theory.dotMap_of]
  have key := A.evaluate_natural' E E' Φ (Equiv.refl (Option Unit)) (dottedCarry Ξ) Ξ hG hΦo
    (image_closedBall_of_norm_eq hn 1) (fun q => by simpa using hΦ q 1 (by norm_num)) hΞ hK₁
    (fun b : Option Unit => b.elim p fun _ => d) (fun b : Option Unit => b.elim p fun _ => d)
    (fun b => match b with
      | none => x
      | some () => v)
    (fun b => match b with
      | none => x
      | some () => A.transport Ξ hΞ K K' hK d v) fun b => by
    rcases b with _ | ⟨⟩
    · exact congrArg _ (A.transport_refl' _ _ _ _ _).symm
    · rfl
  rw [koszulSign_refl, Units.val_one, one_smul] at key
  exact key

end Maps

namespace Theory

variable (A : Theory.{0} R N) (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
  (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))

/-- The transport of the cables of carried tubes. -/
def cableTransport (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    (⨁ d, A.space (cable T k) d) ≃ₗ[R] ⨁ d, A.space (cable T' k) d :=
  A.transportSum Ξ (preserves_of_isotopicRefl hi) _ _ (isMappedTo_cable hT k)

variable {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **Bare annuli of carried tubes** are intertwined. -/
theorem bareMap_comp_transportSum (i : Fin m) :
    A.bareMap T' k i ∘ₗ (A.cableTransport hi hT k).toLinearMap =
      (A.cableTransport hi hT (addPair k i)).toLinearMap ∘ₗ A.bareMap T k i := by
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_shellExtension hi
  have h0 := lt_min (Shape.endWidth_spec T k i).1 (Shape.endWidth_spec T' k i).1
  set ε := min (Shape.endWidth T k i) (Shape.endWidth T' k i) / 2 with hεdef
  have hlt : ε < min (Shape.endWidth T k i) (Shape.endWidth T' k i) := half_lt_self h0
  have hε : ε ∈ Ioo 0 (Shape.endWidth T k i) := ⟨half_pos h0, hlt.trans_le (min_le_left _ _)⟩
  have hε' : ε ∈ Ioo 0 (Shape.endWidth T' k i) := ⟨half_pos h0, hlt.trans_le (min_le_right _ _)⟩
  have hq : ε < 1 / 4 := hε.2.trans_le (Shape.endWidth_spec T k i).2
  obtain ⟨D, hb, hS⟩ := Shape.exists_bareLayer T k i hε.1 hq
  obtain ⟨D', hb', hS'⟩ := Shape.exists_bareLayer T' k i hε.1 hq
  obtain ⟨hc, hf, hnor⟩ := Shape.image_of_carried hT hΦ (Shape.mem_bareShape_shell k i hε.1 hq)
  rw [← A.totalMap_eq_bareMap hε D hb hS, ← A.totalMap_eq_bareMap hε' D' hb' hS']
  refine A.totalMap_comp_transportSum _ hΦo hn hΦ _ (isMappedTo_cable hT _) ⟨?_, ?_, ?_,
    fun u => ?_, fun u p => ?_, fun _ => preserves_of_isotopicRefl hi,
    fun _ => isMappedTo_cable hT k⟩
  · rw [hS.carrier_eq, hS'.carrier_eq, hc]
  · rw [hS.frames_eq, hS'.frames_eq, hf]
  · rw [hS.normal_eq, hS'.normal_eq, hnor]
  · rw [Ball.image_eq_of_half (fun z _ => hb z), Ball.image_eq_of_half (fun z _ => hb' z),
      image_closedBall_of_norm_eq hn]
  · show Φ ((D.ball ()).toFun p) = (D'.ball ()).toFun (Ξ p)
    rw [hb, hb']
    exact hΦ p _ le_rfl

/-- **Dots on strands of carried tubes** are intertwined. -/
theorem strandDot_comp_transportSum (a : Strand k) {p : ℤ × ℤ} (x : A.space roundUnknot p) :
    A.strandDot T' a x ∘ₗ (A.cableTransport hi hT k).toLinearMap =
      (A.cableTransport hi hT k).toLinearMap ∘ₗ A.strandDot T a x := by
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_shellExtension hi
  obtain ⟨I, hb, hS, hF, ha, -⟩ := (Shape.exists_strandDotting T a).choose_spec
  obtain ⟨I₀, hb₀, hS₀, hF₀, ha₀, -⟩ := (Shape.exists_strandDotting T' a).choose_spec
  obtain ⟨hc, hf, hnor⟩ := Shape.image_of_carried hT hΦ (Shape.mem_strands_shell k)
  obtain ⟨G, hG, hG0, hmap⟩ := A.exists_dotMap_transportSum (preserves_of_isotopicRefl hi) hΦo
    hn hΦ (isMappedTo_cable hT k) (isMappedTo_cable hT k) hF hb hb₀
    (by rw [hS.carrier_eq, hS₀.carrier_eq, hc]) (by rw [hS.frames_eq, hS₀.frames_eq, hf])
    (by rw [hS.normal_eq, hS₀.normal_eq, hnor])
  have hG' : (G.ball none).toFun 0 ∈ Shape.strandSheet T' (1 / 2) a := by
    obtain ⟨ρ, hρ, t, e⟩ := ha
    refine ⟨ρ, hρ, t, ?_⟩
    rw [hG0, e]
    exact congrArg Bundle.TotalSpace.proj (tangentMap_shellVector_of_carried hT hΦ a.1
      (p := (ρ, a.point)) hρ.1.le (norm_strandPoint_lt_one a) t 0)
  rw [show A.strandDot T' a x = A.dotMap G x from
    A.dotMap_eq_of_strandSheet hb₀ hS₀ hF₀ hG ha₀ hG' x]
  exact hmap x

/-- **Braid cobordisms of carried tubes** are intertwined. -/
theorem exists_isBraid_comp_transportSum {b : CableBraid k}
    {E' : Diagram (fun _ : Unit => cable T' k) (cable T' k)} (hE : E'.IsBraid T' b) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b ∧
      A.totalMap E' ∘ₗ (A.cableTransport hi hT k).toLinearMap =
        (A.cableTransport hi hT k).toLinearMap ∘ₗ A.totalMap E := by
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_shellExtension hi
  obtain ⟨E, hE', hc⟩ := hE.exists_carried hT (preserves_of_isotopicRefl hi) hΦ hn
  exact ⟨E, hE', A.totalMap_comp_transportSum _ hΦo hn hΦ _ (isMappedTo_cable hT k) hc⟩

end Theory

end Lasagna

end
