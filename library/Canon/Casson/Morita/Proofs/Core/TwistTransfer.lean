/-
Separating twists in a closed surface and in the bordered surface inside it.
-/
import Canon.Casson.Morita.Proofs.Core.CappedSurface
import Canon.Casson.Morita.Proofs.JohnsonKernel.TwistRealisation
import Canon.Lemmas.Surface.TypeGenus
import Canon.Surface.SeparatingCurveType
import Canon.Surface.SeparatingTwist

/-!
# Separating twists across a capping

A twist can be carried by a narrower band about the same curve.  So a separating twist of the
bordered surface extends to one of the closed surface, and a separating twist of the closed
surface is moved by an isotopy off the disc, to a separating twist of the bordered surface.  A
curve whose twist is separating has a type, and either side of it tells the type.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_extend_separatingTwist`: extension.
* `FiniteTypeFoundations.MoritaCore.exists_restrict_separatingTwist`: restriction.
* `FiniteTypeFoundations.MoritaCore.exists_isSeparatingCurveOfType`: the type.
* `FiniteTypeFoundations.MoritaCore.genus_side_eq`: a side tells the type.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open Surface (IsOfType IsPlanarAt circleOrientation)
open Surface.AnnulusExtension (rescale coe_rescale_snd contMDiff_rescale isEmbedding_rescale)

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open JohnsonKernel (preserves_rescale)

section Band

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {o : Manifold.Orientation I S}

/-- **A narrower band.**  A twist is also the twist of a band of the same core inside the open
band, which consists of interior points and is not the whole surface. -/
theorem exists_rescaledBand {c : Set S} {φ : Surface.Mod o (∅ : Set S)}
    (hφ : Surface.IsDehnTwist o ∅ c φ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hmid : α + β * (1 / 2) = 1 / 2) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (f : Surface.diffeoGroup o (∅ : Set S)),
      IsEmbedding b ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ b ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      b '' {p | (p.2 : ℝ) = 1 / 2} = c ∧
      (∀ p, (f : S ≃ₜ S) (b p) = b (Surface.AnnulusTwist.twist 1 p)) ∧
      (∀ x, x ∉ range b → (f : S ≃ₜ S) x = x) ∧ QuotientGroup.mk f = φ ∧
      (∀ p, I.IsInteriorPoint (b p)) ∧ ∃ y, y ∉ range b := by
  obtain ⟨e, f₀, he, hsm, hor, hdisj, hec, hfe, hfo, hf₀⟩ := hφ
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨f, hfb, hfo', hf⟩ := Surface.AnnulusExtension.exists_twist_rescale o he.injective hsm
    hbij hdisj hfe hfo hα.le hβ hαβ.le
  have hsnd : ∀ p, ((rescale α β p).2 : ℝ) = α + β * p.2 :=
    coe_rescale_snd hα.le hβ.le hαβ.le
  refine ⟨e ∘ rescale α β, f, he.comp (isEmbedding_rescale hα.le hβ hαβ.le),
    hsm.comp (contMDiff_rescale hα.le hβ.le hαβ.le), fun p =>
      Manifold.Orientation.PreservesAt.comp (hor _) (preserves_rescale hα hβ hαβ p)
        (hsm.mdifferentiableAt (by simp))
        ((contMDiff_rescale hα.le hβ.le hαβ.le).mdifferentiableAt (by simp)),
    (image_congr (f := e ∘ rescale α β) (g := e) fun p hp =>
      congrArg e (Prod.ext rfl (Subtype.ext ?_))).trans hec,
    hfb, hfo', hf.trans hf₀, fun p => ?_, e (1, ⊥), ?_⟩
  · rw [hsnd, show (p.2 : ℝ) = 1 / 2 from hp, hmid]
  · have hint := Surface.AnnulusExtension.isInteriorPoint_annulus (p := rescale α β p)
      (by rw [hsnd]; nlinarith [p.2.2.1]) (by rw [hsnd]; nlinarith [p.2.2.2])
    exact ((Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hsm hint
      (hbij _)).isInteriorPoint_iff (by simp)).1 hint
  · rintro ⟨p, hp⟩
    have h := congrArg (fun q : Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ)) (he.injective hp)
    simp only [hsnd, Set.Icc.coe_bot] at h
    nlinarith [p.2.2.1]

end Band

variable {g : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡 2) X} {o' : Manifold.Orientation (𝓡∂ 2) S}
  {κ : QuantumRep.Capping S X 1}

/-- The image of a simple closed curve under an embedding. -/
private theorem isSimpleClosedCurve_image {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {k : Y → Z} (hk : IsEmbedding k) {c : Set Y} (hc : Surface.IsSimpleClosedCurve c) :
    Surface.IsSimpleClosedCurve (k '' c) := by
  obtain ⟨γ, hγ, rfl⟩ := hc
  exact ⟨k ∘ γ, hk.comp hγ, range_comp k γ⟩

/-- The core of a band is a simple closed curve. -/
private theorem isSimpleClosedCurve_core {Y : Type*} [TopologicalSpace Y]
    {b : Circle × Icc (0 : ℝ) 1 → Y} (hb : IsEmbedding b) :
    Surface.IsSimpleClosedCurve (b '' {p | (p.2 : ℝ) = 1 / 2}) := by
  refine ⟨fun z => b (z, ⟨1 / 2, by norm_num⟩), hb.comp (isEmbedding_prodMkLeft _), ?_⟩
  ext y
  exact ⟨fun ⟨z, hz⟩ => ⟨(z, ⟨1 / 2, by norm_num⟩), rfl, hz⟩,
    fun ⟨p, hp, hpy⟩ => ⟨p.1, hpy ▸ congrArg b (Prod.ext rfl (Subtype.ext hp.symm))⟩⟩

/-- In a connected space a curve separates its component exactly when it separates the space. -/
theorem exists_not_isPreconnected_iff {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {c : Set Y} :
    (∃ x ∈ c, ¬ IsPreconnected (connectedComponent x \ c)) ↔
      c.Nonempty ∧ ¬ IsPreconnected cᶜ := by
  simp [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff, Set.Nonempty]

/-- **Extension.**  A separating twist of the bordered surface extends, by the identity near the
disc, to a separating twist of the closed surface. -/
theorem exists_extend_separatingTwist (hX : IsOfType X g 0 0) (hS : IsOfType S g 1 0)
    (hκ : o'.Preserves o κ.map) {c : Set S} {ψ : Surface.Mod o' (∅ : Set S)}
    (hψ : Surface.IsDehnTwist o' ∅ c ψ)
    (hsep : ∃ x ∈ c, ¬ IsPreconnected (connectedComponent x \ c)) :
    ∃ (f : Surface.diffeoGroup o' (∅ : Set S)) (F : Surface.diffeoGroup o (∅ : Set X)),
      QuotientGroup.mk f = ψ ∧ (∀ y, κ.map ((f : S ≃ₜ S) y) = (F : X ≃ₜ X) (κ.map y)) ∧
      (QuotientGroup.mk F : Surface.Mod o (∅ : Set X)) ∈ Surface.separatingTwistSubgroup o := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have := hX.connectedSpace
  obtain ⟨b, f, hb, hsm, hor, hbc, hfb, hfo, hfψ, hint, -⟩ :=
    exists_rescaledBand hψ (α := 1 / 4) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨F, hFd, hF, r, hr, hFr⟩ := exists_extend (o' := o) hκ f
    (isCompact_range hb.continuous).isClosed.isOpen_compl
    (fun x hx ⟨p, hp⟩ => ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx)
      (hp ▸ hint p)) hfo
  refine ⟨f, ⟨F, hFd⟩, hfψ, hF, inv_mem_iff.1 (Subgroup.subset_closure ?_)⟩
  have hκe := κ.isClosedEmbedding_map
  refine ⟨κ.map '' c, hbc ▸ isSimpleClosedCurve_image hκe.isEmbedding
    (isSimpleClosedCurve_core hb), exists_not_isPreconnected_iff.2 ?_,
    show Surface.IsDehnTwist o ∅ _ _ from ⟨κ.map ∘ b, ⟨F, hFd⟩, hκe.isEmbedding.comp hb,
      κ.contMDiff_map.comp hsm, fun p => Manifold.Orientation.PreservesAt.comp (hκ _) (hor p)
        (κ.contMDiff_map.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp)),
      disjoint_empty _, by rw [image_comp, hbc], fun p => ?_, fun y hy => ?_, (inv_inv _).symm⟩⟩
  · obtain ⟨hne, hpre⟩ := exists_not_isPreconnected_iff.1 hsep
    refine ⟨hne.image _, fun hconn => ?_⟩
    simp only [IsPreconnected, not_forall] at hpre
    obtain ⟨u, v, hu, hv, hcov, hue, hve, hemp⟩ := hpre
    have hclosed : IsClosed c :=
      hbc ▸ ((isClosed_eq (continuous_subtype_val.comp continuous_snd)
        continuous_const).isCompact.image hb.continuous).isClosed
    set U := u ∩ cᶜ
    set W := v ∩ cᶜ
    have hUW : ∀ x, x ∈ U → x ∉ W := fun x hx hx' => hemp ⟨x, hx.2, hx.1, hx'.1⟩
    have hcovUW : ∀ x, x ∉ c → x ∈ U ∨ x ∈ W := fun x hx =>
      (hcov hx).imp (⟨·, hx⟩) (⟨·, hx⟩)
    have hbdc : (𝓡∂ 2).boundary S ⊆ cᶜ := fun x hx hxc => by
      obtain ⟨p, -, hp⟩ := hbc.symm.subset hxc
      exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hp ▸ hint p)
    have hU : IsOpen U := hu.inter hclosed.isOpen_compl
    have hW : IsOpen W := hv.inter hclosed.isOpen_compl
    have main : ∀ {U W : Set S}, IsOpen U → IsOpen W → U.Nonempty → W.Nonempty →
        (∀ x, x ∈ U → x ∉ W) → (∀ x, x ∉ c → x ∈ U ∨ x ∈ W) → U ⊆ cᶜ → W ⊆ cᶜ →
        (𝓡∂ 2).boundary S ⊆ U → False := by
      intro U W hU hW hUne hWne hUW hcov hUc hWc hbd
      set D := planeDisc κ '' closedBall (0 : ℂ) 1
      have hD : IsClosed D := ((isCompact_closedBall _ _).image
        (contMDiff_planeDisc κ).continuous).isClosed
      have hdisc : ∀ x : S, κ.map x ∈ D → x ∈ U := fun x ⟨z, hz, hzx⟩ => hbd
        (mem_boundary_of_map_eq κ (le_antisymm (mem_closedBall_zero_iff.1 hz)
          ((planeDisc_mem_range_iff κ).1 ⟨x, hzx.symm⟩)) hzx.symm)
      obtain ⟨y, hy, hyP, hyQ⟩ := isPreconnected_closed_iff.1 hconn (κ.map '' Wᶜ ∪ D)
        (κ.map '' Uᶜ) ((hκe.isClosedMap _ hW.isClosed_compl).union hD)
        (hκe.isClosedMap _ hU.isClosed_compl)
        (fun y _ => by
          by_cases hr : y ∈ range κ.map
          · obtain ⟨x, rfl⟩ := hr
            by_cases hxW : x ∈ W
            · exact .inr ⟨x, fun h => hUW x h hxW, rfl⟩
            · exact .inl (.inl ⟨x, hxW, rfl⟩)
          · rw [range_map_eq, mem_compl_iff, not_not] at hr
            exact .inl (.inr (image_mono ball_subset_closedBall hr)))
        (by
          obtain ⟨x, hx⟩ := hUne
          exact ⟨κ.map x, fun ⟨x', hx', hxx⟩ => hUc hx (hκe.injective hxx ▸ hx'),
            .inl ⟨x, hUW x hx, rfl⟩⟩)
        (by
          obtain ⟨x, hx⟩ := hWne
          exact ⟨κ.map x, fun ⟨x', hx', hxx⟩ => hWc hx (hκe.injective hxx ▸ hx'),
            ⟨x, fun h => hUW x h hx, rfl⟩⟩)
      obtain ⟨x, hxU, rfl⟩ := hyQ
      have hxc : x ∉ c := fun h => hy (mem_image_of_mem _ h)
      rcases hyP with ⟨x', hx', hxx⟩ | hxD
      · exact (hcov x hxc).elim hxU (hκe.injective hxx ▸ hx')
      · exact hxU (hdisc x hxD)
    have hUne : U.Nonempty := hue.imp fun x hx => ⟨hx.2, hx.1⟩
    have hWne : W.Nonempty := hve.imp fun x hx => ⟨hx.2, hx.1⟩
    have hbdc' : (𝓡∂ 2).boundary S ⊆ U ∨ (𝓡∂ 2).boundary S ⊆ W := by
      by_contra hcon
      simp only [not_or, not_subset] at hcon
      obtain ⟨⟨a, ha, haU⟩, ⟨a', ha', haW⟩⟩ := hcon
      obtain ⟨x, -, hxU, hxW⟩ := Regluing.isPreconnected_boundary hS U W hU hW
        (fun x hx => hcovUW x (hbdc hx))
        ⟨a', ha', (hcovUW _ (hbdc ha')).resolve_right haW⟩
        ⟨a, ha, (hcovUW _ (hbdc ha)).resolve_left haU⟩
      exact hUW x hxU hxW
    rcases hbdc' with h | h
    · exact main hU hW hUne hWne hUW hcovUW inter_subset_right inter_subset_right h
    · exact main hW hU hWne hUne (fun x hx hx' => hUW x hx' hx)
        (fun x hx => (hcovUW x hx).symm) inter_subset_right inter_subset_right h
  · show F (κ.map (b p)) = κ.map (b _)
    rw [← hF, hfb]
  · by_cases hrange : y ∈ range κ.map
    · obtain ⟨x, rfl⟩ := hrange
      show F (κ.map x) = κ.map x
      rw [← hF, hfo x fun ⟨p, hp⟩ => hy ⟨p, congrArg κ.map hp⟩]
    · rw [range_map_eq, mem_compl_iff, not_not] at hrange
      obtain ⟨z, hz, rfl⟩ := hrange
      exact hFr z (ball_subset_ball hr.le hz)

/-- **Restriction.**  A twist about a separating curve of the closed surface is, up to isotopy,
the extension of one of the bordered surface, about a curve carried to an image of the given
one. -/
theorem exists_restrict_separatingTwist (hX : IsOfType X g 0 0) (hS : IsOfType S g 1 0)
    (hκ : o'.Preserves o κ.map) {c : Set X} {ψ : Surface.Mod o (∅ : Set X)}
    (hψ : Surface.IsDehnTwist o ∅ c ψ)
    (hsep : ∃ x ∈ c, ¬ IsPreconnected (connectedComponent x \ c)) :
    ∃ (u : X ≃ₜ X) (c' : Set S) (f : Surface.diffeoGroup o' (∅ : Set S))
      (F : Surface.diffeoGroup o (∅ : Set X)),
      κ.map '' c' = u '' c ∧ (∀ y, κ.map ((f : S ≃ₜ S) y) = (F : X ≃ₜ X) (κ.map y)) ∧
      QuotientGroup.mk F = ψ ∧ Surface.IsDehnTwist o' ∅ c' (QuotientGroup.mk f) ∧
      ∃ x ∈ c', ¬ IsPreconnected (connectedComponent x \ c') := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have := hX.pathConnectedSpace
  obtain ⟨b, f₁, hb, hsm, hor, hbc, hfb, hfo, hfψ, -, y₁, hy₁⟩ :=
    exists_rescaledBand hψ (α := 1 / 4) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have he := injective_planeDisc κ
  have hes := contMDiff_planeDisc κ
  have hed := bijective_mfderiv_planeDisc κ
  -- the isotopy taking a point off the band to the centre, then the disc shrunk
  obtain ⟨G, p, hG, hGs, hG0, hp, -⟩ := Surface.exists_isotopy_tracking o
    (PathConnectedSpace.somePath y₁ (planeDisc κ 0))
    fun _ => BoundarylessManifold.isInteriorPoint
  have hG1 : G 1 y₁ = planeDisc κ 0 := (hp 1).symm.trans p.target
  have hV : IsOpen (planeDisc κ ⁻¹' (G 1 '' (range b)ᶜ)) :=
    ((G 1).isOpenMap _ (isCompact_range hb.continuous).isClosed.isOpen_compl).preimage
      hes.continuous
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.1 hV 0 ⟨y₁, hy₁, hG1⟩
  obtain ⟨Ψ, hΨ, hΨs, hΨ0, -, -, r, a, hr, -, hΨe⟩ :=
    exists_discScale o he hes hed hε one_lt_two
  let U : Surface.diffeoGroup o (∅ : Set X) := ⟨Ψ 1, hΨ 1⟩⁻¹ * ⟨G 1, hG 1⟩
  have hU : (QuotientGroup.mk U : Surface.Mod o (∅ : Set X)) = 1 := by
    simp only [U, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_eq_one_of_family hΨ hΨs hΨ0,
      mk_eq_one_of_family hG hGs hG0, inv_one, one_mul]
  set u : X ≃ₜ X := (U : X ≃ₜ X) with hu
  have hoff : ∀ p, ∀ z ∈ ball (0 : ℂ) r, u (b p) ≠ planeDisc κ z := fun p z hz hpz => by
    have h1 : G 1 (b p) = planeDisc κ (a • z) := by
      rw [← (hΨe z hz).1]
      exact (Ψ 1).symm_apply_eq.1 hpz
    obtain ⟨y, hy, hyz⟩ := hball (hΨe z hz).2
    exact hy ⟨p, (G 1).injective (h1.trans hyz.symm)⟩
  let F : Surface.diffeoGroup o (∅ : Set X) := U * f₁ * U⁻¹
  have hFb : ∀ p, (F : X ≃ₜ X) (u (b p)) = u (b (Surface.AnnulusTwist.twist 1 p)) := fun p => by
    show u ((f₁ : X ≃ₜ X) (u.symm (u (b p)))) = _
    rw [u.symm_apply_apply, hfb]
  have hFo : ∀ x, x ∉ range (u ∘ b) → (F : X ≃ₜ X) x = x := fun x hx => by
    show u ((f₁ : X ≃ₜ X) (u.symm x)) = x
    rw [hfo _ fun ⟨p, hp⟩ => hx ⟨p, by rw [comp_apply, hp, u.apply_symm_apply]⟩,
      u.apply_symm_apply]
  have hFr : ∀ z ∈ ball (0 : ℂ) r, (F : X ≃ₜ X) (planeDisc κ z) = planeDisc κ z :=
    fun z hz => hFo _ fun ⟨p, hp⟩ => hoff p z hz hp
  obtain ⟨f, hf⟩ := exists_restrict hκ F.2 (image_range_map_of_eqOn κ hr.le hFr) fun x hx => by
    obtain ⟨z, hz, hzx⟩ := image_boundary_eq κ ▸ mem_image_of_mem κ.map hx
    rw [← hzx, hFr z (by simpa [mem_sphere_zero_iff_norm.1 hz] using hr)]
  have hmem : ∀ p, u (b p) ∈ range κ.map := fun p => by
    rw [range_map_eq]
    rintro ⟨z, hz, hzp⟩
    exact hoff p z (ball_subset_ball hr.le hz) hzp.symm
  choose b' hb' using hmem
  have hκe := κ.isClosedEmbedding_map
  have hcomp : κ.map ∘ b' = u ∘ b := funext hb'
  have hus : ContMDiff (𝓡 2) (𝓡 2) ∞ u := Surface.contMDiff_of_mem_diffeoGroup U.2
  have hb's : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b' :=
    contMDiff_of_comp_map κ (hcomp ▸ hus.comp hsm)
  have hcc : κ.map '' (b' '' {p | (p.2 : ℝ) = 1 / 2}) = u '' c := by
    rw [← image_comp, hcomp, image_comp, hbc]
  refine ⟨u, b' '' {p | (p.2 : ℝ) = 1 / 2}, f, F, hcc, hf, ?_, ⟨b', f, ?_, hb's, fun p => ?_,
    disjoint_empty _, rfl, fun p => ?_, fun x hx => ?_, rfl⟩, exists_not_isPreconnected_iff.2 ?_⟩
  · simp only [F, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hU, inv_one, one_mul, mul_one,
      hfψ]
  · rw [← hκe.isEmbedding.of_comp_iff, hcomp]
    exact u.isEmbedding.comp hb
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := κ.map) (hκ _) ?_
      (κ.contMDiff_map.mdifferentiableAt (by simp)) (hb's.mdifferentiableAt (by simp))
    rw [hcomp]
    exact Manifold.Orientation.PreservesAt.comp (U.2.1.1.2.2 _) (hor p)
      (hus.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  · refine κ.injective_map ?_
    rw [hf, hb', hb', hFb]
  · refine κ.injective_map ?_
    rw [hf, hFo _ fun ⟨p, hp⟩ => hx ⟨p, κ.injective_map ((hb' p).trans hp)⟩]
  · obtain ⟨hne, hpre⟩ := exists_not_isPreconnected_iff.1 hsep
    refine ⟨?_, fun hconn => hpre ?_⟩
    · rw [← image_nonempty (f := κ.map), hcc]
      exact hne.image _
    rw [← u.isPreconnected_image, image_compl_eq u.bijective, ← hcc]
    have hsplit : (κ.map '' (b' '' {p | (p.2 : ℝ) = 1 / 2}))ᶜ =
        κ.map '' (b' '' {p | (p.2 : ℝ) = 1 / 2})ᶜ ∪ planeDisc κ '' closedBall (0 : ℂ) 1 := by
      ext y
      constructor
      · intro hy
        by_cases hrange : y ∈ range κ.map
        · obtain ⟨x, rfl⟩ := hrange
          exact .inl ⟨x, fun h => hy (mem_image_of_mem _ h), rfl⟩
        · rw [range_map_eq, mem_compl_iff, not_not] at hrange
          exact .inr (image_mono ball_subset_closedBall hrange)
      · rintro (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact fun ⟨x', hx', hxx⟩ => hx (κ.injective_map hxx ▸ hx')
        · rintro ⟨_, ⟨p, -, rfl⟩, hxz⟩
          rw [hb'] at hxz
          exact hoff p z (closedBall_subset_ball hr hz) hxz
    rw [hsplit]
    obtain ⟨x, hx⟩ : ∃ x, κ.map x = planeDisc κ 1 := (planeDisc_mem_range_iff κ).2 (by simp)
    refine (hconn.image _ κ.contMDiff_map.continuous.continuousOn).union (planeDisc κ 1)
      ⟨x, ?_, hx⟩ (mem_image_of_mem _ (by simp))
      ((convex_closedBall _ _).isPreconnected.image _ hes.continuous.continuousOn)
    rintro ⟨p, -, rfl⟩
    rw [hb'] at hx
    exact hoff p 1 (by simpa using hr) hx

/-- **The type of a curve with a separating twist.** -/
theorem exists_isSeparatingCurveOfType (hX : IsOfType X g 0 0) {c : Set X}
    {ψ : Surface.Mod o (∅ : Set X)} (hψ : Surface.IsDehnTwist o ∅ c ψ)
    (hsep : ∃ x ∈ c, ¬ IsPreconnected (connectedComponent x \ c)) :
    ∃ n, n ≤ g ∧ Surface.IsSeparatingCurveOfType c n (g - n) := by
  have := hX.connectedSpace
  obtain ⟨b, -, hb, hsm, hor, hbc, -, -, -, -, -⟩ := exists_rescaledBand hψ (α := 1 / 4)
    (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- the level one sixth of a narrower band is the core
  have hα : (0 : ℝ) ≤ 5 / 12 := by norm_num
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαβ : (5 / 12 : ℝ) + 1 / 2 ≤ 1 := by norm_num
  obtain ⟨M, _, _, _, oM, Φ, hM, -⟩ := Skein.exists_halfSpace_model o hX
  have := hM.boundarylessManifold (𝓡∂ 2)
  have := hM.compactSpace
  have := hM.connectedSpace
  have := hM.t2Space
  let d : Circle × Icc (0 : ℝ) 1 → M := Φ ∘ b ∘ rescale (5 / 12) (1 / 2)
  have hde : IsEmbedding d :=
    Φ.toHomeomorph.isEmbedding.comp (hb.comp (isEmbedding_rescale hα hβ hαβ))
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor
  have hrs := contMDiff_rescale hα hβ.le hαβ
  obtain ⟨V, Θ, hΘ⟩ := BandTwist.exists_diffeomorph_lowerThird hde
    (Φ.contMDiff.comp (hsm.comp hrs)) fun p => by
      rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _)
          ((hsm.comp hrs).mdifferentiableAt (by simp)),
        mfderiv_comp p (hsm.mdifferentiableAt (by simp)) (hrs.mdifferentiableAt (by simp))]
      exact ((Φ.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp ((hbij _).comp
        (Surface.AnnulusExtension.bijective_mfderiv_of_preserves
          (preserves_rescale (α := 5 / 12) (β := 1 / 2) (by norm_num) hβ (by norm_num)) p))
  have hlevel : ∀ q : Circle × ℝ, q.2 = 0 →
      rescale (5 / 12) (1 / 2) (BandTwist.lowerThird q) = (q.1, ⟨1 / 2, by norm_num⟩) :=
    fun q hq => Prod.ext rfl (Subtype.ext (by
      rw [coe_rescale_snd hα hβ.le hαβ, BandTwist.lowerThird_snd, hq]
      simp [BandTwist.lowerHeight]
      norm_num))
  have hcore : Surface.FiniteOrderSimple.core Θ = Φ.toHomeomorph '' c := by
    rw [← hbc, ← image_comp]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(q.1, ⟨1 / 2, by norm_num⟩), rfl, ?_⟩
      rw [show Surface.FiniteOrderSimple.annulusMap Θ q = d (BandTwist.lowerThird q) from hΘ q]
      exact congrArg (Φ ∘ b) (hlevel q hq).symm
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.1, 0), rfl, ?_⟩
      rw [show Surface.FiniteOrderSimple.annulusMap Θ (p.1, 0) = _ from hΘ _]
      exact congrArg (Φ ∘ b) ((hlevel (p.1, 0) rfl).trans (Prod.ext rfl (Subtype.ext hp.symm)))
  obtain ⟨n, k, A, B, hA, hB, hcov, hAB, -, -, hAt, hBt, -, -, hg⟩ :=
    Surface.FiniteOrderSimple.exists_sides Θ oM (by
      rw [hcore, ← image_compl_eq Φ.toHomeomorph.bijective, Homeomorph.isPreconnected_image]
      exact (exists_not_isPreconnected_iff.1 hsep).2)
  obtain rfl : g = n + k := hM.genus_eq_of_punctured hg rfl
  refine ⟨n, by omega, hbc ▸ isSimpleClosedCurve_core hb, Φ.toHomeomorph ⁻¹' A,
    Φ.toHomeomorph ⁻¹' B, hA.preimage Φ.toHomeomorph.continuous,
    hB.preimage Φ.toHomeomorph.continuous,
    by rw [← preimage_union, hcov, preimage_univ],
    by rw [← preimage_inter, hAB, hcore, preimage_image_eq _ Φ.toHomeomorph.injective],
    hAt.of_homeomorph (Φ.toHomeomorph.subtype fun _ => Iff.rfl).symm, ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact hBt.of_homeomorph (Φ.toHomeomorph.subtype fun _ => Iff.rfl).symm

omit [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  [T2Space S] in
/-- A type is carried by homeomorphisms. -/
theorem isSeparatingCurveOfType_image (u : X ≃ₜ X) {c : Set X} {n m : ℕ}
    (hc : Surface.IsSeparatingCurveOfType c n m) :
    Surface.IsSeparatingCurveOfType (u '' c) n m := by
  obtain ⟨hcc, A, B, hA, hB, hcov, hAB, hAt, hBt⟩ := hc
  exact ⟨isSimpleClosedCurve_image u.isEmbedding hcc, u '' A, u '' B, u.isClosed_image.2 hA,
    u.isClosed_image.2 hB, by rw [← image_union, hcov, image_univ_of_surjective u.surjective],
    by rw [← image_inter u.injective, hAB], hAt.of_homeomorph (u.image A),
    hBt.of_homeomorph (u.image B)⟩

omit [IsManifold (𝓡 2) ∞ X] [T2Space S] in
/-- A side of a curve, less the curve, is open and connected. -/
theorem isConnected_side {γ : Circle → X} (hγ : IsEmbedding γ) {A B : Set X} {k : ℕ}
    (hB : IsClosed B) (hAB : A ∩ B = range γ) (hcov : A ∪ B = univ) (hA : IsOfType ↥A k 1 0) :
    IsConnected (A \ range γ) ∧ A \ range γ = Bᶜ := by
  have hplanar : ∀ x : X, IsPlanarAt x := fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  have hdiff : A \ range γ = Bᶜ := by
    ext y
    rw [← hAB]
    exact ⟨fun hy h => hy.2 ⟨hy.1, h⟩,
      fun hy => ⟨((eq_univ_iff_forall.1 hcov) y).resolve_right hy, fun h => hy h.2⟩⟩
  have hopen : IsOpen (A \ range γ) := hdiff ▸ hB.isOpen_compl
  refine ⟨BandTwist.isConnected_diff_circle hplanar hA hopen ?_, hdiff⟩
  rintro ⟨x, hx⟩ ⟨z, rfl⟩
  exact Surface.IsOfType.not_isPlanarAt_of_isOpen_diff hplanar hA hγ.continuous hγ.injective
    (fun y hy => (hAB.symm.subset hy).1) hopen z

omit [IsManifold (𝓡 2) ∞ X] [T2Space S] in
/-- A curve of some type separates. -/
theorem not_isPreconnected_compl_of_type {c : Set X} {n m : ℕ}
    (hc : Surface.IsSeparatingCurveOfType c n m) : ¬ IsPreconnected cᶜ := by
  obtain ⟨⟨γ, hγ, rfl⟩, A, B, hA, hB, hcov, hAB, hAt, hBt⟩ := hc
  obtain ⟨a, haA, hac⟩ := (isConnected_side hγ hB hAB hcov hAt).1.nonempty
  obtain ⟨b, hbB, hbc⟩ :=
    (isConnected_side hγ hA (inter_comm A B ▸ hAB) (union_comm A B ▸ hcov) hBt).1.nonempty
  intro hpre
  obtain ⟨x, hxc, hxA, hxB⟩ := isPreconnected_closed_iff.1 hpre A B hA hB
    (by rw [hcov]; exact subset_univ _) ⟨a, hac, haA⟩ ⟨b, hbc, hbB⟩
  exact hxc (hAB ▸ ⟨hxA, hxB⟩)

omit [IsManifold (𝓡 2) ∞ X] in
/-- **A side tells the type.**  A closed set of one boundary circle on the curve, meeting another
closed set in the curve and covering the surface with it, has one of the two genera. -/
theorem genus_side_eq {c A₀ B₀ : Set X} {h n m : ℕ} (hA₀ : IsClosed A₀) (hB₀ : IsClosed B₀)
    (hcov₀ : A₀ ∪ B₀ = univ) (hAB₀ : A₀ ∩ B₀ = c) (hA₀t : IsOfType ↥A₀ h 1 0)
    (hc : Surface.IsSeparatingCurveOfType c n m) : h = n ∨ h = m := by
  obtain ⟨⟨γ, hγ, hγc⟩, A, B, hA, hB, hcov, hAB, hAt, hBt⟩ := hc
  subst hγc
  obtain ⟨hcA₀, hdA₀⟩ := isConnected_side hγ hB₀ hAB₀ hcov₀ hA₀t
  obtain ⟨hcA, hdA⟩ := isConnected_side hγ hB hAB hcov hAt
  obtain ⟨hcB, hdB⟩ := isConnected_side hγ hA (inter_comm A B ▸ hAB) (union_comm A B ▸ hcov) hBt
  have hB₀' : B₀ \ range γ = A₀ᶜ := by
    ext y
    rw [← hAB₀]
    exact ⟨fun hy h => hy.2 ⟨h, hy.1⟩,
      fun hy => ⟨((eq_univ_iff_forall.1 hcov₀) y).resolve_left hy, fun h => hy h.1⟩⟩
  -- each side lies in one of the given ones
  have key : ∀ {C : Set X} {k : ℕ}, IsConnected (C \ range γ) → range γ ⊆ C →
      IsOfType ↥C k 1 0 → A₀ \ range γ ⊆ C \ range γ → h = k := by
    intro C k hC hγC hCt hsub
    have hle : C \ range γ ⊆ A₀ \ range γ :=
      hC.isPreconnected.subset_left_of_subset_union (v := B₀ \ range γ)
        (hdA₀ ▸ hB₀.isOpen_compl) (hB₀' ▸ hA₀.isOpen_compl)
        (disjoint_left.2 fun y hy hy' => hy.2 (hAB₀.subset ⟨hy.1, hy'.1⟩))
        (fun y hy => ((eq_univ_iff_forall.1 hcov₀) y).imp (⟨·, hy.2⟩) (⟨·, hy.2⟩))
        (hcA₀.nonempty.mono fun y hy => ⟨hsub hy, hy⟩)
    have : C = A₀ := by
      rw [← sdiff_union_of_subset hγC, hle.antisymm hsub,
        sdiff_union_of_subset (fun y hy => (hAB₀.symm.subset hy).1)]
    exact (this ▸ hA₀t).genus_unique hCt
  have hor : A₀ \ range γ ⊆ A \ range γ ∨ A₀ \ range γ ⊆ B \ range γ :=
    hcA₀.isPreconnected.subset_or_subset (hdA ▸ hB.isOpen_compl) (hdB ▸ hA.isOpen_compl)
      (disjoint_left.2 fun y hy hy' => hy.2 (hAB.subset ⟨hy.1, hy'.1⟩))
      fun y hy => ((eq_univ_iff_forall.1 hcov) y).imp (⟨·, hy.2⟩) (⟨·, hy.2⟩)
  exact hor.imp (key hcA (fun y hy => (hAB.symm.subset hy).1) hAt)
    (key hcB (fun y hy => (hAB.symm.subset hy).2) hBt)

end FiniteTypeFoundations.MoritaCore
