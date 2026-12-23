/-
Arc placed diagrams follow isotopies and handleslides.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.BP.PantsNormal
import Canon.Lemmas.FloerAnalysis.BP.SlidePants
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves.Core
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedMoves.Basic

/-!
# Arc placed diagrams follow isotopies and handleslides

An isotopy of circles off the marked points is carried out by diffeomorphisms of the surface
fixing these points, which drag the shadows along.  In a handleslide the two old circles of the
pair of pants bound discs off the knot, so the pants are capped: the new circle bounds a disc, and
a shadow is pushed off it through the cap.  In both cases nothing moves in the three-manifold.

## Main results

* `FloerAnalysis.BP.IsArcPlaced.of_isIsotopic`: isotopies.
* `FloerAnalysis.BP.IsArcPlaced.of_isHandleslide`: handleslides.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon MOV

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier} {A : Set M.carrier}

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {e : S → M.carrier} {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}

omit [RiemannSurface S] [CompactSpace S] in
/-- A handleslide of the circles of one side off a closed set `R` keeps their discs off `R` and,
for every knot in `R`, the shadows in the part `A'` of the side which meets `R` in the knot only. -/
theorem discs_and_shadows_of_handleslide [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {R : Set M.carrier} (hR : IsClosed R) (he : IsEmbedding e) (heA : ∀ x, e x ∈ A)
    (hγ : ∀ i, IsEmbedding (γ i)) (hγ' : ∀ j, Continuous (γ' j))
    (h : IsSmoothHandleslide (e ⁻¹' R) γ γ')
    (hd : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) :
    (∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ' j u)) ∧
    ∀ {K : Circle → M.carrier} {A' : Set M.carrier}, range K ⊆ R →
      (∀ x, x ∈ A' ↔ x ∈ A ∧ (x ∈ R → x ∈ range K)) →
      ∀ θ θ', HasShadow K A' e (⋃ i, range (γ i)) θ θ' →
        HasShadow K A' e (⋃ j, range (γ' j)) θ θ' := by
  obtain ⟨π, i, j, hij, hsame, U, P, hU, hsub, hinj, hP, hdiff, havoid, hdis, hbd⟩ := h
  have ho : ∀ O ⊆ U, IsOpen O → IsOpen (P '' O) := fun O hOU hO =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hO fun x hx =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (hU.mem_nhds (hOU hx)) fun y hy =>
          hP.contMDiffAt (hU.mem_nhds hy))
        ⟨hdiff x (hOU hx), surjective_of_injective_plane (hdiff x (hOU hx))⟩
  have hbd' : boundaryImages P = {range (γ i), range (γ j), range (γ' (π j))} := hbd
  obtain
    ⟨U', P', ρ₀, a, ρ, hU', hc', hi', ho', hρ, hin, hsep, h0, hQ', hrange, hout, hholes, hall⟩ :=
    exists_pants_outer hU hP.continuousOn hinj ho hsub
      (show range (γ' (π j)) ∈ boundaryImages P by rw [hbd']; simp)
  have hρ₀ : 0 < ρ₀ := by
    obtain ⟨k, -⟩ := h0
    exact (add_nonneg (norm_nonneg (a k)) (hρ k).le).trans_lt (hin k)
  have hcircle : ∀ (c : ℂ) {r : ℝ}, 0 < r →
      range (fun u : Circle => c + r • (u : ℂ)) = Metric.sphere c r := by
    intro c r hr
    ext z
    rw [mem_sphere_iff_norm]
    refine ⟨?_, fun hz => ⟨⟨r⁻¹ • (z - c), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩⟩
    · rintro ⟨u, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hz, inv_mul_cancel₀ hr.ne']
    · show c + r • (r⁻¹ • (z - c)) = z
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hhole : ∀ k, P' '' Metric.sphere (a k) (ρ k) = range (γ i) ∨
      P' '' Metric.sphere (a k) (ρ k) = range (γ j) := fun k => by
    have hk := hholes k
    rw [hbd'] at hk
    rcases hk with hk | hk | hk
    · exact Or.inl hk
    · exact Or.inr hk
    · -- a hole does not go to the outer image
      exfalso
      obtain ⟨x, hx⟩ : (Metric.sphere (a k) (ρ k)).Nonempty :=
        NormedSpace.sphere_nonempty.2 (hρ k).le
      obtain ⟨y, hy, hxy⟩ := (hk.trans hout.symm).le (mem_image_of_mem P' hx)
      have hyQ : y ∈ holedDisc a ρ ρ₀ := ⟨(mem_sphere_zero_iff_norm.1 hy).le,
        fun l => (lt_dist_hole (hin l) (mem_sphere_zero_iff_norm.1 hy).ge).le⟩
      have hxQ : x ∈ holedDisc a ρ ρ₀ := by
        refine ⟨?_, fun l => ?_⟩
        · have := norm_sub_norm_le x (a k)
          rw [← dist_eq_norm, Metric.mem_sphere.1 hx] at this
          exact (sub_le_iff_le_add'.1 this).trans (hin k).le
        · have h' := dist_triangle_left (a 0) (a 1) x
          have hx' := Metric.mem_sphere.1 hx
          fin_cases l <;> fin_cases k <;> simp at * <;> linarith
      rw [hi' (hQ' hyQ) (hQ' hxQ) hxy] at hy
      exact absurd (Metric.mem_sphere.1 hx)
        (lt_dist_hole (hin k) (mem_sphere_zero_iff_norm.1 hy).ge).ne'
  set B : Set M.carrier := A \ R
  set obs : Set S := e ⁻¹' R ∪ ⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, range (γ l) with hobsd
  have hobs : IsClosed obs := (hR.preimage he.continuous).union
    ((toFinite _).isClosed_biUnion fun l _ => (isCompact_range (hγ l).continuous).isClosed)
  have hdisj : ∀ w ∈ holedDisc a ρ ρ₀, P' w ∉ obs := by
    rintro w hw (hm | hm)
    · exact disjoint_left.1 havoid (hrange w hw) hm
    · obtain ⟨l, hl, hlm⟩ := mem_iUnion₂.1 hm
      exact disjoint_left.1 (hdis l hl.1 hl.2) (hrange w hw) hlm
  have hcont : ∀ (c : ℂ) (r : ℝ), 0 < r → (∀ z ∈ Metric.sphere c r, z ∈ U') →
      Continuous fun u : Circle => P' (c + r • (u : ℂ)) := fun c r hr hz =>
    hc'.comp_continuous (by fun_prop) fun u => hz _ ((hcircle c hr).le (mem_range_self u))
  have hrim : ∀ z ∈ Metric.sphere (0 : ℂ) ρ₀, z ∈ holedDisc a ρ ρ₀ := fun z hz =>
    ⟨(mem_sphere_zero_iff_norm.1 hz).le,
      fun l => (lt_dist_hole (hin l) (mem_sphere_zero_iff_norm.1 hz).ge).le⟩
  have hcap : ∀ k, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ B ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (P' (a k + ρ k • (u : ℂ))) := by
    intro k
    have hsubU : ∀ z ∈ Metric.sphere (a k) (ρ k), z ∈ U' := by
      intro z hz
      refine hQ' ⟨?_, fun l => ?_⟩
      · have := norm_sub_norm_le z (a k)
        rw [← dist_eq_norm, Metric.mem_sphere.1 hz] at this
        exact (sub_le_iff_le_add'.1 this).trans (hin k).le
      · have h' := dist_triangle_left (a 0) (a 1) z
        have hz' := Metric.mem_sphere.1 hz
        fin_cases l <;> fin_cases k <;> simp at * <;> linarith
    have hr : range (fun u : Circle => P' (a k + ρ k • (u : ℂ))) =
        P' '' Metric.sphere (a k) (ρ k) := by
      rw [← hcircle (a k) (hρ k), ← range_comp]
      rfl
    obtain ⟨l, hl⟩ : ∃ l, range (fun u : Circle => P' (a k + ρ k • (u : ℂ))) = range (γ l) :=
      (hhole k).elim (fun h' => ⟨i, hr.trans h'⟩) fun h' => ⟨j, hr.trans h'⟩
    exact exists_disc_of_range_eq (g := fun u => e (P' (a k + ρ k • (u : ℂ)))) (he.comp (hγ l))
      (he.continuous.comp (hcont _ _ (hρ k) hsubU))
      (by rw [show (fun u : Circle => e (P' (a k + ρ k • (u : ℂ)))) =
            e ∘ fun u : Circle => P' (a k + ρ k • (u : ℂ)) from rfl, range_comp, range_comp, hl])
      (hd l)
  obtain ⟨houter, hpush⟩ := exists_cap_of_holes hU' hc' hi' ho' hρ hin hsep h0 hQ' hobs hdisj
    he.continuous (B := B) (fun x hx => ⟨heA x, fun hx' => hx (Or.inl hx')⟩) hcap
  refine ⟨fun l' => ?_, fun {K A'} hKR hA' θ θ' hs =>
    hs.prepend fun σ hσ hav h0' h1' hmid => ?_⟩
  · obtain ⟨l, rfl⟩ := π.surjective l'
    by_cases hl : l = j
    · subst hl
      have hemb : IsEmbedding fun u : Circle => e (P' (ρ₀ • (u : ℂ))) := by
        refine he.comp (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
        · simpa using hcont 0 ρ₀ hρ₀ fun z hz => hQ' (hrim z hz)
        · intro u v huv
          have hm : ∀ u : Circle, ρ₀ • (u : ℂ) ∈ holedDisc a ρ ρ₀ := fun u =>
            hrim _ (mem_sphere_zero_iff_norm.2
              (by rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ₀.le]))
          exact Circle.ext (smul_right_injective ℂ hρ₀.ne' (hi' (hQ' (hm u)) (hQ' (hm v)) huv))
      refine exists_disc_of_range_eq (g := fun u => e (γ' (π l) u)) hemb
        (he.continuous.comp (hγ' _)) ?_ houter
      rw [show (fun u => e (γ' (π l) u)) = e ∘ γ' (π l) from rfl, range_comp, ← hout,
        ← hcircle 0 hρ₀, ← range_comp, ← range_comp]
      simp only [zero_add]
      exact Subset.rfl
    · exact exists_disc_of_range_eq (g := fun u => e (γ' (π l) u)) (he.comp (hγ l))
        (he.continuous.comp (hγ' _))
        (by rw [show (fun u => e (γ' (π l) u)) = e ∘ γ' (π l) from rfl, range_comp, range_comp,
              hsame l hl]) (hd l)
  · have hσhole : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, σ s ∉ P' '' Metric.sphere (a k) (ρ k) := by
      intro s hs k hm
      rcases hhole k with h' | h' <;> rw [h'] at hm <;> exact hav s hs (mem_iUnion.2 ⟨_, hm⟩)
    obtain ⟨σ', H, hσ', hH, hσ'out, hedge, hends, hin'⟩ :=
      hpush σ hσ hσhole (Or.inl (hKR h0')) (Or.inl (hKR h1'))
    refine ⟨σ', H, hσ', hH, fun s hs hm => ?_, hedge, hends, fun s hs t ht => ?_⟩
    · obtain ⟨hC, hrest⟩ := hσ'out s hs
      obtain ⟨l', hl'⟩ := mem_iUnion.1 hm
      obtain ⟨l, rfl⟩ := π.surjective l'
      by_cases hlj : l = j
      · subst hlj
        exact hC (hout.ge hl')
      rw [hsame l hlj] at hl'
      rcases hrest with heq | ⟨hobs', hholes'⟩
      · exact hav s hs (mem_iUnion.2 ⟨l, heq ▸ hl'⟩)
      by_cases hli : l = i
      · subst hli
        rcases hall (range (γ l)) (by rw [hbd']; simp) with h' | ⟨k, h'⟩
        · exact hC (hout.ge (h'.le hl'))
        · exact hholes' k (h'.le hl')
      · exact hobs' (Or.inr (mem_iUnion₂.2 ⟨l, ⟨hli, hlj⟩, hl'⟩))
    · rcases hin' s hs t ht with h' | h'
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
        · exact ⟨h' ▸ (hA' _).2 ⟨heA _, fun _ => h0'⟩, fun h => absurd h.1 (lt_irrefl _)⟩
        · exact ⟨h' ▸ (hA' _).2 ⟨heA _, fun _ => h1'⟩, fun h => absurd h.2 (lt_irrefl _)⟩
        · exact ⟨h' ▸ (hmid s hs').1, fun _ => h' ▸ (hmid s hs').2⟩
      · exact ⟨(hA' _).2 ⟨h'.1, fun h => absurd h h'.2⟩, fun _ hm => h'.2 (hKR hm)⟩

namespace IsArcPlaced

variable {D : PointedDiagram} {z : Set D.Surface} {U : Set M.carrier} {e : D.Surface → M.carrier}

/-- The surface lies in both closed sides. -/
theorem mem_sides (h : IsArcPlaced D z K U e) (x : D.Surface) : e x ∈ closure U ∧ e x ∈ Uᶜ := by
  have hx : e x ∈ frontier U := h.range_eq.le (mem_range_self x)
  rw [(isOpen_of_isSide h.isSide).frontier_eq] at hx
  exact hx

/-- A diagram on the same Riemann surface is arc placed when the discs and shadows of each family
pass to the new one. -/
theorem of_sameSurface (h : IsArcPlaced D z K U e) {D' : PointedDiagram} {z' : Set D'.Surface}
    (f : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) (hw : f '' range D.w = range D'.w)
    (hz : f '' z = z')
    (hstep : ∀ e' : D'.Surface → M.carrier, IsEmbedding e' →
      e' ⁻¹' range K = range D'.w ∪ z' →
      (∀ {A : Set M.carrier}, (∀ y, e' y ∈ A) →
        (∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ range K ∧
          ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
            F ζ = e' (f (D.lower i u))) →
        (∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ range K ∧
          ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
            F ζ = e' (D'.lower i u)) ∧
        ∀ θ θ', HasShadow K A e' (⋃ i, range (f ∘ D.lower i)) θ θ' →
          HasShadow K A e' (⋃ j, range (D'.lower j)) θ θ') ∧
      (∀ {A : Set M.carrier}, (∀ y, e' y ∈ A) →
        (∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ range K ∧
          ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
            F ζ = e' (f (D.upper i u))) →
        (∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ range K ∧
          ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
            F ζ = e' (D'.upper i u)) ∧
        ∀ θ θ', HasShadow K A e' (⋃ i, range (f ∘ D.upper i)) θ θ' →
          HasShadow K A e' (⋃ j, range (D'.upper j)) θ θ')) :
    ∃ e', IsArcPlaced D' z' K U e' := by
  set φ := realDiffeomorph f
  have hsymm : ∀ x, e (φ.symm (f x)) = e x := fun x => congrArg e (φ.symm_apply_apply x)
  have hmarks : (e ∘ φ.symm) ⁻¹' range K = range D'.w ∪ z' := by
    rw [← hw, ← hz, ← image_union]
    ext y
    refine ⟨fun hy => ⟨φ.symm y, h.mark_of_mem_range hy, φ.apply_symm_apply y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    show e (φ.symm (f x)) ∈ range K
    rw [hsymm]
    exact h.mark_mem_range hx
  obtain ⟨hl, hu⟩ := hstep _ (h.isEmbedding.comp φ.symm.toHomeomorph.isEmbedding) hmarks
  obtain ⟨hld, hls⟩ := hl (A := closure U) (fun y => (h.mem_sides _).1) fun i => by
    obtain ⟨F, hF, hFu⟩ := h.lower_null i
    exact ⟨F, hF, fun ζ u huζ => (hFu ζ u huζ).trans (hsymm _).symm⟩
  obtain ⟨hud, hus⟩ := hu (A := Uᶜ) (fun y => (h.mem_sides _).2) fun i => by
    obtain ⟨F, hF, hFu⟩ := h.upper_null i
    exact ⟨F, hF, fun ζ u huζ => (hFu ζ u huζ).trans (hsymm _).symm⟩
  have himg : ∀ {p : ℕ} (c : Fin p → Circle → D.Surface),
      φ.toHomeomorph '' (⋃ i, range (c i)) = ⋃ i, range (f ∘ c i) := fun c => by
    simp only [image_iUnion, ← range_comp]
    rfl
  refine ⟨_, h.change φ (isOrientationPreservingOn_biholomorphism f) hw hz hld hud
    (fun θ θ' hs => hls θ θ' ?_) fun θ θ' hs => hus θ θ' ?_⟩
  · exact himg D.lower ▸ hs.transfer φ.toHomeomorph fun x => congrArg e (φ.symm_apply_apply x)
  · exact himg D.upper ▸ hs.transfer φ.toHomeomorph fun x => congrArg e (φ.symm_apply_apply x)

/-- **Arc placed diagrams follow isotopies.** -/
theorem of_isIsotopic (h : IsArcPlaced D z K U e) (hK : Continuous K) {D' : PointedDiagram}
    {z' : Set D'.Surface} (hs : D.IsIsotopic z D' z') : ∃ e', IsArcPlaced D' z' K U e' := by
  obtain ⟨f, hw, hz, hl, hu⟩ := hs
  refine h.of_sameSurface f hw hz fun e' he' hmarks => ⟨fun hA hd => ?_, fun hA hd => ?_⟩
  · exact (discs_and_shadows_of_isotopy (isCompact_range hK).isClosed he' hA
      (fun i => f.toHomeomorph.isEmbedding.comp (D.lower_isSmoothEmbedding i).isEmbedding)
      (fun i => (D'.lower_isSmoothEmbedding i).isEmbedding.continuous) (hmarks ▸ hl) hd).imp_right
      fun h => h Subset.rfl fun _ => (and_iff_left id).symm
  · exact (discs_and_shadows_of_isotopy (isCompact_range hK).isClosed he' hA
      (fun i => f.toHomeomorph.isEmbedding.comp (D.upper_isSmoothEmbedding i).isEmbedding)
      (fun i => (D'.upper_isSmoothEmbedding i).isEmbedding.continuous) (hmarks ▸ hu) hd).imp_right
      fun h => h Subset.rfl fun _ => (and_iff_left id).symm

/-- **Arc placed diagrams follow handleslides.** -/
theorem of_isHandleslide (h : IsArcPlaced D z K U e) (hK : Continuous K) {D' : PointedDiagram}
    {z' : Set D'.Surface} (hs : D.IsHandleslide z D' z') : ∃ e', IsArcPlaced D' z' K U e' := by
  obtain ⟨f, hw, hz, hs⟩ := hs
  refine h.of_sameSurface f hw hz fun e' he' hmarks => ?_
  have hlo := fun i => f.toHomeomorph.isEmbedding.comp (D.lower_isSmoothEmbedding i).isEmbedding
  have hup := fun i => f.toHomeomorph.isEmbedding.comp (D.upper_isSmoothEmbedding i).isEmbedding
  have hlo' := fun i => (D'.lower_isSmoothEmbedding i).isEmbedding.continuous
  have hup' := fun i => (D'.upper_isSmoothEmbedding i).isEmbedding.continuous
  rcases hs with ⟨heq, hslide⟩ | ⟨heq, hslide⟩
  · exact ⟨fun _ hd => (discs_and_shadows_of_range_eq he' hlo hlo' heq hd).imp_right
        fun h θ θ' => h θ θ',
      fun hA hd => (discs_and_shadows_of_handleslide (isCompact_range hK).isClosed he' hA hup hup'
        (hmarks ▸ hslide) hd).imp_right fun h => h Subset.rfl fun _ => (and_iff_left id).symm⟩
  · exact ⟨fun hA hd => (discs_and_shadows_of_handleslide
        (isCompact_range hK).isClosed he' hA hlo hlo'
        (hmarks ▸ hslide) hd).imp_right fun h => h Subset.rfl fun _ => (and_iff_left id).symm,
      fun _ hd => (discs_and_shadows_of_range_eq he' hup hup' heq hd).imp_right
        fun h θ θ' => h θ θ'⟩

end IsArcPlaced

end FloerAnalysis.BP

end
