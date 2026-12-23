/-
Pictures in general position are carried along by homeomorphisms of the plane.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsInputs
import Canon.Lemmas.FloerLinks.PlanarStep.Motion

/-!
# Carriers

While the picture of a surface is in general position, the motion of a column is a flow of space
over one of the plane that carries all slices into one another, so the link of one slice, moved
by it, is a slice at the later time, and its drawings go along with the plane.

## Main results

* `FloerLinks.LocalMaps.isSliceAt_move`: the moved link is a slice.
* `FloerLinks.LocalMaps.hasCarriers`: carriers exist.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism
open scoped ContDiff Manifold

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

section Motion

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c c₀ : ℝ × ℝ} {r ρ a b : ℝ}
  (M : T.ColumnMotion c r c₀ ρ a b)

/-- The ambient isotopy of a motion over a length of time. -/
def motionIsotopy (l : ℝ) : Canon.AmbientIsotopy where
  toFun u x := (M.flow (u * l) (x, a)).1
  invFun u y := (M.flow (-(u * l)) (y, a + u * l)).1
  smooth := (M.contDiff_flow.comp ((contDiff_fst.mul contDiff_const).prodMk
    (contDiff_snd.prodMk contDiff_const))).fst
  smooth_inv := (M.contDiff_flow.comp ((contDiff_fst.mul contDiff_const).neg.prodMk
    (contDiff_snd.prodMk (contDiff_const.add (contDiff_fst.mul contDiff_const))))).fst
  left_inv u x := by
    rw [show ((M.flow (u * l) (x, a)).1, a + u * l) = M.flow (u * l) (x, a) from
      Prod.ext rfl (M.flow_time (u * l) (x, a)).symm, ← M.flow_add, neg_add_cancel, M.flow_zero]
  right_inv u y := by
    rw [show ((M.flow (-(u * l)) (y, a + u * l)).1, a) = M.flow (-(u * l)) (y, a + u * l) from
      Prod.ext rfl (by rw [M.flow_time]; ring), ← M.flow_add, add_neg_cancel, M.flow_zero]
  map_zero x := by rw [zero_mul, M.flow_zero]

/-- The homeomorphism of the plane of a motion over a length of time. -/
def motionPlane (l : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun P := (M.planeFlow l (P, a)).1
  invFun P := (M.planeFlow (-l) (P, a + l)).1
  left_inv P := by
    show (M.planeFlow (-l) ((M.planeFlow l (P, a)).1, a + l)).1 = P
    rw [show ((M.planeFlow l (P, a)).1, a + l) = M.planeFlow l (P, a) from
      Prod.ext rfl (M.planeFlow_time l (P, a)).symm, ← M.planeFlow_add, neg_add_cancel,
      M.planeFlow_zero]
  right_inv P := by
    show (M.planeFlow l ((M.planeFlow (-l) (P, a + l)).1, a)).1 = P
    rw [show ((M.planeFlow (-l) (P, a + l)).1, a) = M.planeFlow (-l) (P, a + l) from
      Prod.ext rfl (by rw [M.planeFlow_time]; ring), ← M.planeFlow_add, add_neg_cancel,
      M.planeFlow_zero]
  continuous_toFun := (M.continuous_planeFlow.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst
  continuous_invFun := (M.continuous_planeFlow.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst

/-- The motion over a shorter time while no event takes place. -/
def motionUpTo (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) {b' : ℝ} (hb : b' ≤ b) :
    T.ColumnMotion c r c₀ ρ a b' :=
  { M with
    field_mem := fun p hp ht _ =>
      M.field_mem p hp (Icc_subset_Icc le_rfl hb ht) (.inr hgen)
    eventually_flow_mem := fun p hp ht _ =>
      (M.eventually_flow_mem p hp (Icc_subset_Icc le_rfl hb ht) (.inr hgen)).mono
        fun _ h hq hqt σ hσ =>
          h hq (Icc_subset_Icc le_rfl hb hqt) σ (Icc_subset_Icc le_rfl hb hσ) }

variable {M}

/-- A link moved by the motion while no event takes place is a slice. -/
theorem isSliceAt_move (hsub : Icc a b ⊆ Icc 0 1) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
    {L : Canon.Link} (hL : T.IsSliceAt a L) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    T.IsSliceAt τ (L.move (motionIsotopy M (τ - a))) := by
  rcases hτ.1.eq_or_lt with rfl | hlt
  · refine hL.of_reparam (Equiv.refl _) (fun _ => .id) fun i u => ?_
    show (M.flow (1 * (a - a)) (L.curve i u, a)).1 = _
    rw [sub_self, mul_zero, M.flow_zero]
    rfl
  obtain ⟨D, L', hL', -⟩ := T.exists_drawing_of_isGenericOver (hsub hτ) (hgen τ hτ)
  set N := motionUpTo M hgen hτ.2
  have hmov : ∀ P, T.IsMovingPart c r a τ P := fun P =>
    .inr fun σ hσ => hgen σ (Icc_subset_Icc le_rfl hτ.2 hσ)
  have hmove : ∀ x, (motionIsotopy M (τ - a)).toFun 1 x = N.spaceMap x := fun x => by
    show (M.flow (1 * (τ - a)) (x, a)).1 = (M.flow (τ - a) (x, a)).1
    rw [one_mul]
  have himg : (L.move (motionIsotopy M (τ - a))).image = L'.image := by
    ext y
    obtain ⟨x, rfl⟩ := N.spaceMap.surjective y
    rw [N.spaceMap_mem_image_iff hlt hL hL' (hmov _)]
    simp only [Canon.Link.image, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, u, hu⟩
      exact ⟨i, u, N.spaceMap.injective ((hmove _).symm.trans hu)⟩
    · rintro ⟨i, u, rfl⟩
      exact ⟨i, u, hmove _⟩
  obtain ⟨e, g, hg⟩ := Canon.Link.exists_reparam_of_image_eq_of_direction himg fun i => by
    obtain ⟨j, u, hju⟩ : ∃ j u, L'.curve j u = N.spaceMap (L.curve i 0) := by
      simpa [Canon.Link.image] using
        (N.spaceMap_mem_image_iff hlt hL hL' (hmov _)).2 (mem_iUnion.2 ⟨i, 0, rfl⟩)
    obtain ⟨k, hk, he⟩ := N.exists_forward hlt hL hL' (hmov _) hju
    refine ⟨0, j, u, (hmove _).trans hju.symm, k, hk, ?_⟩
    have hd := N.hasDerivAt_spaceMap_curve (L := L) i 0
    rw [he] at hd
    exact (hd.congr_of_eventuallyEq (.of_forall fun v => hmove _)).deriv.trans (by simp)
  exact hL'.of_reparam e g hg

/-- A drawing goes along with the moved link, and back. -/
theorem draws_move_iff (hsub : Icc a b ⊆ Icc 0 1) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
    {L : Canon.Link} (hL : T.IsSliceAt a L) {τ : ℝ} (hτ : τ ∈ Icc a b) {D : GlFoam.DrawnDiagram}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} :
    Draws D (Knot.Link.ofPeriodOne L (Equiv.refl _)) h ↔
      Draws D (Knot.Link.ofPeriodOne (L.move (motionIsotopy M (τ - a))) (Equiv.refl _))
        (h.trans (motionPlane M (τ - a))) := by
  set θ : ℝ → ℝ := fun u => u * (τ - a)
  let F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      L.numComponents := fun u =>
    Knot.Link.ofPeriodOne (L.move (motionIsotopy M (θ u))) (Equiv.refl _)
  let G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun u => motionPlane M (θ u)
  have hF : ∀ i, Continuous fun p : ℝ × ℝ => F p.1 i p.2 := fun i => by
    show Continuous fun p : ℝ × ℝ =>
      (M.flow (1 * (p.1 * (τ - a))) (L.curve i ((2 * Real.pi)⁻¹ * p.2), a)).1
    exact (M.contDiff_flow.continuous.comp
      ((continuous_const.mul (continuous_fst.mul continuous_const)).prodMk
        (((L.smooth i).continuous.comp (continuous_const.mul continuous_snd)).prodMk
          continuous_const))).fst
  have hG : Continuous fun p : ℝ × (ℝ × ℝ) => G p.1 p.2 := by
    show Continuous fun p : ℝ × (ℝ × ℝ) => (M.planeFlow (p.1 * (τ - a)) (p.2, a)).1
    exact (M.continuous_planeFlow.comp ((continuous_fst.mul continuous_const).prodMk
      (continuous_snd.prodMk continuous_const))).fst
  have hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram _, P.IsProjectionOf (F u) :=
    fun u hu => by
      have hu' : a + θ u ∈ Icc a b := by
        simp only [θ]
        constructor <;> nlinarith [hu.1, hu.2, hτ.1, hτ.2]
      refine Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne ?_
      have h' := isSliceAt_move hsub hgen hL (M := M) hu'
      rw [add_sub_cancel_left] at h'
      exact (Knot.Link.toPeriodOne_ofPeriodOne (L.move (motionIsotopy M (θ u)))).symm ▸
        h'.isGeneric (hgen _ hu')
  have hGF : ∀ u i s, G u (planeProj (F 0 i s)) = planeProj (F u i s) := fun u i s => by
    show (M.planeFlow (u * (τ - a)) (planeProj
        (M.flow (1 * (0 * (τ - a))) (L.curve i ((2 * Real.pi)⁻¹ * s), a)).1, a)).1 =
      planeProj (M.flow (1 * (u * (τ - a))) (L.curve i ((2 * Real.pi)⁻¹ * s), a)).1
    rw [zero_mul, mul_zero, M.flow_zero, one_mul]
    exact (M.shadowPoint_flow _ _).symm
  have hG0 : ∀ x, G 0 x = x := fun x => by
    show (M.planeFlow (0 * (τ - a)) (x, a)).1 = x
    rw [zero_mul, M.planeFlow_zero]
  have h0 : F 0 = Knot.Link.ofPeriodOne L (Equiv.refl _) := Knot.Link.ext fun i s => by
    show (M.flow (1 * (0 * (τ - a))) (L.curve i ((2 * Real.pi)⁻¹ * s), a)).1 = _
    rw [zero_mul, mul_zero, M.flow_zero]
    rfl
  have e1 : θ 1 = τ - a := one_mul _
  have hF1 : Knot.Link.ofPeriodOne (L.move (motionIsotopy M (τ - a))) (Equiv.refl _) = F 1 := by
    rw [← e1]
    rfl
  rw [← h0, show motionPlane M (τ - a) = G 1 by simp only [G, e1], hF1]
  have hid : ∀ (_ : ℝ) (_ : Fin L.numComponents), Diagram.IsCircleReparam fun s : ℝ => s :=
    fun _ _ => ⟨contDiff_id, fun _ => rfl, fun _ => by simp⟩
  refine ⟨fun hd => PlanarStep.draws_motion hd hF hreg hG hG0
    (φ := fun _ _ s => s) hid (fun _ => continuous_snd)
    (fun _ _ => rfl) (fun u _ i s => hGF u i s) (right_mem_Icc.2 zero_le_one), fun hd => ?_⟩
  have hback := PlanarStep.draws_motion (F := fun u => F (1 - u))
    (G := fun u => (G 1).symm.trans (G (1 - u))) (φ := fun _ _ s => s)
    (h := h.trans (G 1)) (by rwa [sub_zero])
    (fun i => (hF i).comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
      ((continuous_const.sub continuous_fst).prodMk continuous_snd))
    (fun u hu => hreg _ ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩)
    (by
      show Continuous fun p : ℝ × (ℝ × ℝ) => G (1 - p.1) ((G 1).symm p.2)
      exact hG.comp ((continuous_const.sub continuous_fst).prodMk
        ((G 1).symm.continuous.comp continuous_snd)))
    (fun x => by simp)
    hid (fun _ => continuous_snd) (fun _ _ => rfl)
    (fun u _ i s => by
      show G (1 - u) ((G 1).symm (planeProj (F (1 - 0) i s))) = planeProj (F (1 - u) i s)
      rw [sub_zero, ← hGF 1 i s, Homeomorph.symm_apply_apply, hGF])
    (right_mem_Icc.2 zero_le_one)
  convert hback using 2 <;> simp [Homeomorph.ext_iff, hG0]

end Motion

/-- Slices of one time have the same drawings. -/
theorem carries_of_isSliceAt {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {t : ℝ}
    {L L' : Canon.Link} (hL : T.IsSliceAt t L) (hL' : T.IsSliceAt t L') (hg : L.IsGeneric)
    (hg' : L'.IsGeneric) (D : GlFoam.DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    Draws D (Knot.Link.ofPeriodOne L (Equiv.refl _)) h ↔
      Draws D (Knot.Link.ofPeriodOne L' (Equiv.refl _)) h :=
  ⟨SameCurves.draws (hL.exists_reparam hL') hg', SameCurves.draws (hL'.exists_reparam hL) hg⟩

/-- **Carriers exist.** -/
theorem hasCarriers : HasCarriers := by
  intro L₀ L₁ T c r a b X Y W W' K s t hcol hX S S' hst hgen
  rcases hst.eq_or_lt with rfl | hlt
  · refine ⟨fun _ => Homeomorph.refl _, ⟨continuous_snd, fun _ => rfl,
      fun τ hτ => ⟨W.link, (le_antisymm hτ.2 hτ.1).symm ▸ S.isSliceAt,
        W.drawing.generic⟩, fun τ hτ L' hL' hg' D h => ?_⟩, image_id _, fun _ _ => rfl,
      fun q => image_id _⟩
    obtain rfl : τ = s := by simpa using hτ
    convert carries_of_isSliceAt S.isSliceAt hL' W.drawing.generic hg' D h using 2
    exact Homeomorph.ext fun _ => rfl
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc S.time_mem.1 S'.time_mem.2
  obtain ⟨N⟩ := (hcol.restrict S.time_mem.1 hlt S'.time_mem.2 S.isGenericOver
    S'.isGenericOver).exists_motion (fun p hp hpt => K.shadow_mem hX hcol.lt.le hp (hsub hpt))
    K.roundDisc_subset
  obtain ⟨-, hspace, hcirc⟩ := K.moved N hcol hX S.time_mem.1 hst S'.time_mem.2 S.isGenericOver
    S.isSliceAt W.drawing
  have hproj : ∀ x, motionPlane N (t - s) (planeProj x) = planeProj (N.spaceMap x) := fun x =>
    (N.spaceMap_shadow x).symm
  have hmove : ∀ τ ∈ Icc s t, T.IsSliceAt τ (W.link.move (motionIsotopy N (τ - s))) :=
    fun τ hτ => isSliceAt_move (hsub.trans hcol.subset) hgen S.isSliceAt hτ
  refine ⟨fun τ => motionPlane N (τ - s), ⟨?_, fun x => ?_, fun τ hτ =>
    ⟨_, hmove τ hτ, (hmove τ hτ).isGeneric (hgen τ hτ)⟩, fun τ hτ L' hL' hg' D h =>
    (draws_move_iff (hsub.trans hcol.subset) hgen S.isSliceAt hτ).trans
      (carries_of_isSliceAt (hmove τ hτ) hL' ((hmove τ hτ).isGeneric (hgen τ hτ)) hg' D _)⟩,
    Set.ext fun P => ⟨?_, fun hP => ⟨(motionPlane N (t - s)).symm P, ?_,
      Homeomorph.apply_symm_apply _ _⟩⟩, fun i j => ?_, fun q => ?_⟩
  · show Continuous fun p : ℝ × (ℝ × ℝ) => (N.planeFlow (p.1 - s) (p.2, s)).1
    exact (N.continuous_planeFlow.comp ((continuous_fst.sub continuous_const).prodMk
      (continuous_snd.prodMk continuous_const))).fst
  · show (N.planeFlow (s - s) (x, s)).1 = x
    rw [sub_self, N.planeFlow_zero]
  · rintro ⟨Q, hQ, rfl⟩
    exact (N.mem_roundDisc_iff _ (Q, s)).2 hQ
  · exact (N.mem_roundDisc_iff _ _).2 hP
  · rw [hproj]
    exact congrArg planeProj (hspace i j)
  · rw [← hcirc q]
    simp only [image_image]
    exact image_congr fun x _ => hproj _

end FloerLinks.LocalMaps

end
