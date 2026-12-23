/-
First stages from collared discs whose crossings cancel on every sheet of a covering.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.ComplementCover
import Canon.Lemmas.DiscEmbedding.Main.BackEnd
import Canon.Lemmas.DiscEmbedding.SheetCount
import Canon.Lemmas.DiscEmbedding.Tower.FirstStageSheets

/-!
# First stages of collared discs on the sheets of a covering

A tube family of discs and spheres with lifts to a simply connected covering, the sphere `a`
meeting the discs once, in the disc `a`, and the discs crossing one another with zero counts on
every sheet, has collars and paired discs with dual spheres attached to the half collars.  The
preimage of the complement of the half collars is simply connected, and the paired discs lift with
both crossings of every couple on one sheet.

## Main results

* `DiscEmbedding.finsum_coreSign_sheet_eq_zero`: the crossings balance on every sheet.
* `DiscEmbedding.exists_firstStages_of_sheets`: collars and first stages.
-/

open Set Metric Function Module Manifold OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open Plumbing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {ι : Type*} {f : ι → Plane → M} {F : ι → Plane × Plane → M}
  {δ : ℝ} {E G : Type*} [TopologicalSpace E] [Group G] [MulAction G E] {p : E → M}

open scoped Classical in
/-- **The crossings balance on every sheet** when on every sheet the sheet numbers of different
discs vanish and those of one disc with itself, the diagonal left out. -/
theorem finsum_coreSign_sheet_eq_zero {h : ι → ℂ × ℂ → M} (hC : IsCollared F δ)
    (hF : ∀ i, IsNormalThickening (f i) (F i))
    (hcore : ∀ i x, h i (x, 0) = shrunkDisc (F i) δ (x, 0)) (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (hp : IsQuotientCoveringMap p G)
    (fl : ι → Plane → E)
    (hlam : ∀ a c (x : G), (a = c → x ≠ 1) →
      sheetNumber (Orientation.euclidean 2) (Orientation.euclidean 2) o (f a ∘ univUnitBall)
        (f c ∘ univUnitBall) (fl a ∘ univUnitBall) (fl c ∘ univUnitBall) x = 0)
    (hmu : ∀ a, (∑ᶠ q : Plane × Plane,
      if q.1 ≠ q.2 ∧ fl a (univUnitBall q.1) = fl a (univUnitBall q.2) then
        intersectionSign (Orientation.euclidean 2) (Orientation.euclidean 2) o
          (f a ∘ univUnitBall) (f a ∘ univUnitBall) q.1 q.2 else 0) = 0)
    (i k : ι) (x : G) :
    ∑ᶠ z ∈ {z | z ∈ coincidences h ∧ z.1.1 = i ∧ z.2.1 = k ∧
      fl i (shrinkDisc δ z.1.2) = x • fl k (shrinkDisc δ z.2.2)}, coreSign o oc h z = 0 := by
  have := hp.isCancelSMul
  have hall := finsum_coreSign_eq hC hF hcore o oc i k fun q =>
    fl i (univUnitBall q.1) = x • fl k (univUnitBall q.2)
  simp only [univUnitBall_planeParam hC.pos hC.lt_one] at hall
  rw [hall]
  by_cases hx : i = k ∧ x = 1
  · obtain ⟨rfl, rfl⟩ := hx
    refine (finsum_mem_eq_finsum_of_forall ?_ ?_).trans (hmu i)
    · rintro q ⟨hne, -, he⟩
      exact if_pos ⟨fun e => hne (congrArg (Prod.mk i) e), he.trans (one_smul _ _)⟩
    · intro q hq
      split_ifs with he
      · exact intersectionSign_of_ne (f := f i ∘ univUnitBall) (g := f i ∘ univUnitBall)
          (a := q.1) (b := q.2) fun e' =>
            hq ⟨fun h' => he.1 (congrArg Prod.snd h' :), e', he.2.trans (one_smul _ _).symm⟩
      · rfl
  · have hne : i = k → x ≠ 1 := fun h' e => hx ⟨h', e⟩
    refine (finsum_mem_eq_finsum_of_forall ?_ ?_).trans (hlam i k x hne)
    · rintro q ⟨-, -, he⟩
      exact if_pos he
    · intro q hq
      split_ifs with he
      · refine intersectionSign_of_ne (f := f i ∘ univUnitBall) (g := f k ∘ univUnitBall)
          (a := q.1) (b := q.2) fun e' => hq ⟨fun h' => ?_, e', he⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj h'
        subst h1
        refine hne rfl (IsCancelSMul.right_cancel _ _ (fl i (univUnitBall q.1)) ?_)
        rw [one_smul]
        simp only [comp_apply, ← h2] at he
        exact he.symm
      · rfl

variable [T2Space M] [Finite ι] {g : ι → TwoSphere → M} {T : ι → TwoSphere × Plane → M}

open scoped Classical in
/-- **Collars and first stages on sheets.** A tube family whose spheres are geometric duals of the
discs, the discs crossing with zero counts on every sheet of a simply connected covering, has
collars and paired discs with dual spheres.  The preimage of the interior off the half collars is
simply connected, and the paired discs lift, agreeing with the given lifts on the circles, with the
two crossings of every couple on one sheet. -/
theorem exists_firstStages_of_sheets [SimplyConnectedSpace E] (hp : IsQuotientCoveringMap p G)
    (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (h : IsTubeFamily f F g T)
    (hc : HasSimpleCrossings f g) (hdiag : ∀ c ∈ crossings f g, c.1.1 = c.2.1)
    (hone : ∀ a, ∃! c, c ∈ crossings f g ∧ c.1.1 = a)
    (hgen : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1)) {fl : ι → Plane → E}
    (hfl : ∀ a, ContinuousOn (fl a) (closedBall 0 1))
    (hflp : ∀ a, ∀ u ∈ closedBall (0 : Plane) 1, p (fl a u) = f a u)
    (hlam : ∀ a c (x : G), (a = c → x ≠ 1) →
      sheetNumber (Orientation.euclidean 2) (Orientation.euclidean 2) o (f a ∘ univUnitBall)
        (f c ∘ univUnitBall) (fl a ∘ univUnitBall) (fl c ∘ univUnitBall) x = 0)
    (hmu : ∀ a, (∑ᶠ q : Plane × Plane,
      if q.1 ≠ q.2 ∧ fl a (univUnitBall q.1) = fl a (univUnitBall q.2) then
        intersectionSign (Orientation.euclidean 2) (Orientation.euclidean 2) o
          (f a ∘ univUnitBall) (f a ∘ univUnitBall) q.1 q.2 else 0) = 0) :
    ∃ (δ : ℝ) (b : ι → Bool) (P : PairedDiscs (𝓡∂ 4) M ι) (c : ι → TwoSphere)
      (L : ι → ℂ × ℂ → E),
      IsCollared F δ ∧ P.radius ≤ δ / 4 ∧ P.AttachedTo (collarUnion F δ) ∧
      IsSimplyConnected (p ⁻¹' ((𝓡∂ 4).interior M \ collarUnion F δ)) ∧
      P.PreservesOrientation (_root_.Orientation.prod oc oc) o ∧
      (∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ →
        P.toFun i (x, v) = shrunkDisc (F i) δ (x, sheetFlip (b i) v)) ∧
      (∀ i, P.disc i = (fun x => shrunkDisc (F i) δ (x, 0)) '' closedBall 0 1) ∧
      (∀ i, ∃ x, P.IsDualSphere (collarUnion F δ) i (g i) (c i) x) ∧
      (∀ i, ContinuousOn (L i) (ball 0 2 ×ˢ ball 0 P.radius)) ∧
      (∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius, p (L i q) = P.toFun i q) ∧
      (∀ i (x : ℂ), ‖x‖ = 1 → L i (x, 0) = fl i (shrinkDisc δ x)) ∧
      ∀ k ∈ P.couples, ∃ a : G, ∀ b, L k.1.1 (k.1.2 + endShift P.halfLength b, 0) =
        a • L k.2.1 (k.2.2 + endShift P.halfLength b, 0) := by
  have hg : ∀ a, Continuous (g a) := fun a => by
    rw [show g a = fun x => T a (x, 0) from funext fun x => (h.core a x).symm]
    exact (h.sphere a).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hC, hoff⟩ := exists_isCollared (f := f) (F := F)
    (fun i x hx y hy he => (h.rim i x hx i y hy he).2)
    (fun i j hij => disjoint_left.2 fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ =>
      hij (h.rim i x hx j y hy (hxe.trans hye.symm)).1)
    h.disc (X := ⋃ a, range (g a))
    (isClosed_iUnion_of_finite fun a => (isCompact_range (hg a)).isClosed)
    (iUnion_subset fun a => range_subset_iff.2 fun x => h.core a x ▸ (h.sphere a).mem_interior _)
  obtain ⟨b, c, y, H⟩ := exists_isFirstStageInput o oc h hC
    (fun i a x q hq he => hoff i q hq (mem_iUnion.2 ⟨a, x, he.symm⟩)) hc hdiag hone hgen
  have hcore := fun i x => apply_shrunkDisc_core (h.disc i) hC.pos hC.lt_one (b i) x
  have hshrink : ∀ x : ℂ, shrinkDisc δ x ∈ closedBall (0 : Plane) 1 := fun x =>
    ball_subset_closedBall (shrinkDisc_mem_ball hC.pos hC.lt_one x)
  obtain ⟨P, hPr, hPX, hPo, ⟨r', hr', hrim⟩, hdisc, hdual, L, hL, hLp, hLrim, hLk⟩ :=
    exists_pairedDiscs_isDualSphere_of_sheets (o := o) (oc := oc) (r₀ := δ / 4)
      (by linarith [hC.pos])
      (fun i => (H.contMDiff i).contMDiffOn) (fun i q _ => H.mem_interior i q)
      (fun i q _ => H.preservesAt i q) H.norm_lt H.transverse H.unique hp
      (L := fun i x => fl i (shrinkDisc δ x))
      (fun i => (hfl i).comp (contDiff_shrinkDisc δ).continuous.continuousOn fun x _ => hshrink x)
      (fun i x _ => (hflp i _ (hshrink x)).trans (hcore i x).2.symm)
      (finsum_coreSign_sheet_eq_zero hC h.disc (fun i x => (hcore i x).1) o oc hp fl hlam hmu)
      H.attached H.sphere_contMDiff H.sphere_mem H.apply_eq H.sphere_norm_lt H.sphere_unique
      H.sphere_transverse
  exact ⟨δ, b, P, c, L, hC, hPr, hPX,
    hC.isSimplyConnected_preimage_interior_diff_collarUnion h.disc hp, hPo,
    ⟨r', hr', fun i x v hx => hrim i x v hx⟩,
    fun i => (hdisc i).trans (image_congr fun x _ => (hcore i x).1), hdual, hL, hLp, hLrim, hLk⟩

end DiscEmbedding

end
