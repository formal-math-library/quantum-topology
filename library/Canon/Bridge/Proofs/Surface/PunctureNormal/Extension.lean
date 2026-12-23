/-
Diffeomorphisms of a punctured surface made smooth at a puncture.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Bridge.Proofs.Surface.PunctureNormal.Move
import Canon.Surface.MappingClassGroup

/-!
# Normal form at a puncture

Let `j : S → Y` present the surface `S` as the surface `Y` without the point `p`.  A
diffeomorphism of `S` whose extension to `Y` is continuous is smoothly isotopic to one whose
extension is a diffeomorphism of `Y`.

## Main results

* `Surface.mem_diffeoGroup_empty`: membership without marked points and boundary.
* `Surface.exists_smoothIsotopic_extension`: the normal form.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- On a manifold without boundary a diffeomorphism preserving the orientation is in the group
of orientation-preserving diffeomorphisms without marked points. -/
theorem mem_diffeoGroup_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {f : S ≃ₜ S} (h : ContMDiff I I ∞ f)
    (h' : ContMDiff I I ∞ f.symm) (ho : o.Preserves o f) : f ∈ diffeoGroup o (∅ : Set S) := by
  refine ⟨⟨⟨h, h', ho⟩, fun x hx => ?_⟩, image_empty f⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (notMem_empty x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S Y : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [TopologicalSpace Y] [T2Space Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oS : Manifold.Orientation I S} {o : Manifold.Orientation I Y} {j : S → Y} {p : Y} {P : Set S}

/-- **Normal form at a puncture.** A diffeomorphism of the punctured surface which extends
continuously over the puncture is smoothly isotopic to one which extends to a diffeomorphism,
differing from the continuous extension only in a given neighbourhood of the puncture.  The
isotopy keeps the boundary and the marked points. -/
theorem exists_smoothIsotopic_extension [Nonempty S] (hE : Module.finrank ℝ E = 2)
    (hp : I.IsInteriorPoint p) (hj : Injective j) (hrange : range j = {p}ᶜ)
    (hjd : IsLocalDiffeomorph I I ∞ j) (hjo : oS.Preserves o j) {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup oS P) (h : Y ≃ₜ Y) (hh : ∀ x, h (j x) = j (f x)) {N : Set Y}
    (hN : N ∈ 𝓝 p) (hNP : ∀ x ∈ P, j x ∉ N) :
    ∃ f' : S ≃ₜ S, SmoothIsotopicThrough I (diffeoGroup oS P) f f' ∧
      ∃ F ∈ diffeoGroup o (j '' P), F p = p ∧ (∀ y ∉ N, F y = h y) ∧ ∀ x, F (j x) = j (f' x) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hjne : ∀ x, j x ≠ p := fun x => (hrange.le (mem_range_self x) : j x ∈ ({p}ᶜ : Set Y))
  have hjsurj : ∀ y, y ≠ p → ∃ x, j x = y := fun y hy => hrange.ge (mem_compl_singleton_iff.2 hy)
  have hhp : h p = p := by
    by_contra hne
    obtain ⟨x, hx⟩ := hjsurj _ hne
    have : h (j (f.symm x)) = h p := by rw [hh, f.apply_symm_apply, hx]
    exact hjne _ (h.injective this)
  have hfd : IsLocalDiffeomorph I I ∞ f := fun x =>
    (⟨f.toEquiv, hf.1.1.1, hf.1.1.2.1⟩ : Diffeomorph I I S S ∞).isLocalDiffeomorph x
  have hhd : ∀ y, y ≠ p → IsLocalDiffeomorphAt I I ∞ h y := fun y hy => by
    obtain ⟨x, rfl⟩ := hjsurj y hy
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (hjd x) ?_
    rw [show (h ∘ j) = j ∘ f from funext hh]
    exact IsLocalDiffeomorphAt.comp I Y (hfd x) (hjd _)
  have hho : ∀ y, y ≠ p → o.PreservesAt o h y := fun y hy => by
    obtain ⟨x, rfl⟩ := hjsurj y hy
    refine (hjo x).of_comp_right ?_ ((hhd _ hy).contMDiffAt.mdifferentiableAt (by simp))
      ((hjd x).contMDiffAt.mdifferentiableAt (by simp))
    rw [show (h ∘ j) = j ∘ f from funext hh]
    exact (hjo _).comp (hf.1.1.2.2 x) ((hjd _).contMDiffAt.mdifferentiableAt (by simp))
      ((hfd x).contMDiffAt.mdifferentiableAt (by simp))
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hb : ∀ x, j x ∈ I.boundary Y ↔ x ∈ I.boundary S := fun x =>
    Set.ext_iff.1 (hjd.preimage_boundary hn) x
  obtain ⟨D, hD1, hDp, hDN, hDs, hDis, hDo, F, hF, hFo⟩ :=
    Canon.exists_smoothing_move hE hE o o h hp (hhp.symm ▸ hp) hhd hho
      (inter_mem hN ((I.isOpen_interior hn).mem_nhds hp))
  have hDb : ∀ t x, x ∈ I.boundary S → D t (j x) = j x := fun t x hx => hDN t _ fun h =>
    (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 ((hb x).2 hx) h.2
  have hDP : ∀ t, ∀ x ∈ P, D t (j x) = j x := fun t x hx => hDN t _ fun h => hNP x hx h.1
  -- the move read on the punctured surface
  have hje : IsOpenEmbedding j := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hjd.contMDiff.continuous hj hjd.isLocalHomeomorph.isOpenMap
  have hk : ∀ y, y ≠ p → ContMDiffAt I I ∞ (invFun j) y ∧
      o.PreservesAt oS (invFun j) y := fun y hy => by
    obtain ⟨x, rfl⟩ := hjsurj y hy
    have hid : invFun j ∘ j = id := funext (leftInverse_invFun hj)
    have hsm : ContMDiffAt I I ∞ (invFun j) (j x) := by
      rw [← (hjd x).contMDiffAt_comp_iff, hid]
      exact contMDiffAt_id
    exact ⟨hsm, (hjo x).of_comp_right (hid.symm ▸ oS.preservesAt_id x)
      (hsm.mdifferentiableAt (by simp)) ((hjd x).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hjk : ∀ y, y ≠ p → j (invFun j y) = y := fun y hy => invFun_eq (hjsurj y hy)
  have hDne : ∀ t y, y ≠ p → D t y ≠ p ∧ (D t).symm y ≠ p := fun t y hy =>
    ⟨fun e => hy ((D t).injective (e.trans (hDp t).symm)),
      fun e => hy (by rw [← (D t).apply_symm_apply y, e, hDp])⟩
  have hkc : ∀ G : Y → Y, Continuous G → (∀ x, G (j x) ≠ p) →
      Continuous fun x => invFun j (G (j x)) := fun G hG hne => by
    refine hje.toIsInducing.continuous_iff.2 ?_
    rw [show (j ∘ fun x => invFun j (G (j x))) = G ∘ j from funext fun x => hjk _ (hne x)]
    exact hG.comp hjd.contMDiff.continuous
  let R : ℝ → S ≃ₜ S := fun t =>
    { toFun := fun x => invFun j (D t (j x))
      invFun := fun x => invFun j ((D t).symm (j x))
      left_inv := fun x => by
        show invFun j ((D t).symm (j (invFun j (D t (j x))))) = x
        rw [hjk _ (hDne t _ (hjne x)).1, (D t).symm_apply_apply]
        exact leftInverse_invFun hj x
      right_inv := fun x => by
        show invFun j (D t (j (invFun j ((D t).symm (j x))))) = x
        rw [hjk _ (hDne t _ (hjne x)).2, (D t).apply_symm_apply]
        exact leftInverse_invFun hj x
      continuous_toFun := hkc _ (D t).continuous fun x => (hDne t _ (hjne x)).1
      continuous_invFun := hkc _ (D t).symm.continuous fun x => (hDne t _ (hjne x)).2 }
  have hsmG : ∀ G : ℝ → Y → Y, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × Y => G q.1 q.2) (univ ×ˢ {p}ᶜ) → (∀ t x, G t (j x) ≠ p) →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × S => invFun j (G q.1 (j q.2)) := by
    intro G hG hne q
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => G q.1 (j q.2)) q :=
      ContMDiffAt.comp (g := fun w : ℝ × Y => G w.1 w.2) (f := fun w : ℝ × S => (w.1, j w.2)) q
        (hG.contMDiffAt ((isOpen_univ.prod isOpen_compl_singleton).mem_nhds
          ⟨mem_univ _, hjne q.2⟩))
        (contMDiffAt_fst.prodMk ((hjd.contMDiff _).comp q contMDiffAt_snd))
    exact ContMDiffAt.comp (g := invFun j) (f := fun w : ℝ × S => G w.1 (j w.2)) q
      (hk _ (hne q.1 q.2)).1 h1
  have hR := hsmG (fun t => D t) hDs fun t x => (hDne t _ (hjne x)).1
  have hRi := hsmG (fun t => (D t).symm) hDis fun t x => (hDne t _ (hjne x)).2
  have hRfix : ∀ t x, D t (j x) = j x → R t x = x := fun t x hx => by
    show invFun j (D t (j x)) = x
    rw [hx, leftInverse_invFun hj x]
  have hRmem : ∀ t, R t ∈ diffeoGroup oS P := fun t => by
    refine ⟨⟨⟨hR.comp (contMDiff_const.prodMk contMDiff_id (f := fun _ : S => t)),
      hRi.comp (contMDiff_const.prodMk contMDiff_id (f := fun _ : S => t)), fun x => ?_⟩,
      fun x hx => hRfix t x (hDb t x hx)⟩, ?_⟩
    · have hy := (hDne t _ (hjne x)).1
      have hDd : MDifferentiableAt I I (D t) (j x) :=
        (ContMDiffAt.comp (g := fun w : ℝ × Y => D w.1 w.2) (f := fun w : Y => (t, w)) (j x)
          (hDs.contMDiffAt ((isOpen_univ.prod isOpen_compl_singleton).mem_nhds
            ⟨mem_univ _, hjne x⟩)) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
              (by simp)
      have hjdx : MDifferentiableAt I I j x :=
        (hjd x).contMDiffAt.mdifferentiableAt (by simp)
      exact Manifold.Orientation.PreservesAt.comp (f := fun w => D t (j w)) (g := invFun j)
        (hk _ hy).2
        (Manifold.Orientation.PreservesAt.comp (f := j) (g := D t) (hDo t _ (hjne x)) (hjo x)
          hDd hjdx)
        ((hk _ hy).1.mdifferentiableAt (by simp)) (hDd.comp x hjdx)
    · show R t '' P = P
      conv_rhs => rw [← image_id P]
      exact image_congr fun x hx => hRfix t x (hDP t x hx)
  have hFj : ∀ x, F (j x) = j (f (R 0 x)) := fun x => by
    show F (j x) = j (f (invFun j (D 0 (j x))))
    rw [← hh, hjk _ (hDne 0 _ (hjne x)).1, hF]
  have hfR : f * R 0 ∈ diffeoGroup oS P := mul_mem hf (hRmem 0)
  refine ⟨f * R 0, ⟨fun t => f * R (1 - t), fun t => mul_mem hf (hRmem _),
    hf.1.1.1.comp (hR.comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)), ?_, by simp⟩, F.toHomeomorph,
    ⟨⟨⟨F.contMDiff, F.symm.contMDiff, hFo⟩, fun y hy => ?_⟩, ?_⟩, ?_, fun y hy => ?_, hFj⟩
  · ext x
    show f (invFun j (D (1 - 0) (j x))) = f x
    rw [sub_zero, hD1, leftInverse_invFun hj x]
  · obtain ⟨x, rfl⟩ := hjsurj y fun e =>
      (I.isBoundaryPoint_iff_not_isInteriorPoint y).1 hy (e ▸ hp)
    exact (hFj x).trans (congrArg j (hfR.1.2 x ((hb x).1 hy)))
  · show F '' (j '' P) = j '' P
    conv_rhs => rw [← show (f * R 0) '' P = P from hfR.2]
    rw [image_image, image_image]
    exact image_congr fun x _ => hFj x
  · show F p = p
    rw [hF, hDp, hhp]
  · show F y = h y
    rw [hF, hDN 0 y fun h => hy h.1]

end Surface
