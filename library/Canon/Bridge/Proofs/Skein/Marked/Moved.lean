/-
Families of maps moved across framed curves.
-/
import Canon.Bridge.Proofs.Skein.Marked.Germs
import Canon.Bridge.Proofs.Skein.Marked.Strip

/-!
# Families of maps moved across framed curves

A map of the rectangle which carries a framed curve along a line of levels is moved off the curve
by a motion of the surface and a change of height, with coefficients proportional to the distance
from the line.  When the map and the coefficients cross the curve on the same side of the framing,
every convex combination of the two crosses it there, so the moved maps form a family of germs of
bands along the curves.

## Main definitions and results

* `Skein.MarkedBridge.moved`: the moved maps.
* `Skein.MarkedBridge.mfderivWithin_pushMap_comp`: their differentials where nothing is moved.
* `Skein.MarkedBridge.isGermFamily_moved`: they carry families of framed curves.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V × F → F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of moved points where the coefficients vanish. -/
theorem mfderivWithin_pushMap_comp (hP : IsMotion P) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {κ : X → V × ℝ} {G : X → F × ℝ} {s : Set X} {z : X}
    {κ' : X →L[ℝ] V × ℝ} (hκ : HasFDerivWithinAt κ κ' s z)
    (hG : MDifferentiableWithinAt 𝓘(ℝ, X) thickeningModel G s z) (h0 : κ z = 0)
    (hu : UniqueDiffWithinAt ℝ s z) (v : X) :
    (show X →L[ℝ] Vec3 from mfderivWithin 𝓘(ℝ, X) thickeningModel (fun x => pushMap P (κ x, G x))
      s z) v =
      (show X →L[ℝ] Vec3 from mfderivWithin 𝓘(ℝ, X) thickeningModel G s z) v +
        (pushVec P (G z).1 (κ' v).1, (κ' v).2) := by
  have hp : MDifferentiableAt (𝓘(ℝ, V × ℝ).prod thickeningModel) thickeningModel (pushMap P)
      (κ z, G z) := (contMDiff_pushMap hP).mdifferentiableAt (by simp)
  have h := HasMFDerivAt.comp_hasMFDerivWithinAt (g := pushMap P) (f := fun x => (κ x, G x)) z
    hp.hasMFDerivAt (hκ.hasMFDerivWithinAt.prodMk hG.hasMFDerivWithinAt)
  refine (DFunLike.congr_fun
    (h.mfderivWithin hu.uniqueMDiffWithinAt) v).trans ?_
  refine (mfderiv_prod_eq_add_apply (v := ((κ' v, mfderivWithin 𝓘(ℝ, X) thickeningModel G s z v) :
    TangentSpace (𝓘(ℝ, V × ℝ).prod thickeningModel) (κ z, G z))) hp).trans ?_
  show (mfderiv 𝓘(ℝ, V × ℝ) thickeningModel (fun c => pushMap P (c, G z)) (κ z) (κ' v) : Vec3) +
    (mfderiv thickeningModel thickeningModel (fun w => pushMap P (κ z, w)) (G z)
      (mfderivWithin 𝓘(ℝ, X) thickeningModel G s z v) : Vec3) = _
  rw [h0, show (fun w => pushMap P (0, w)) = id from funext (pushMap_zero hP), mfderiv_id,
    mfderiv_pushMap_zero hP, add_comm]
  rfl

/-- The map `G`, moved with the coefficients `f` in proportion to the distance from the line `L`
and to `1 - k`. -/
def moved (P : V × F → F) (f : ℝ → V × ℝ) (L : ℝ → ℝ) (k : ℝ) (G : ℝ × ℝ → F × ℝ)
    (p : ℝ × ℝ) : F × ℝ :=
  pushMap P (((1 - k) * (p.2 - L p.1)) • f p.1, G p)

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem moved_line (hP : IsMotion P) (f : ℝ → V × ℝ) (L : ℝ → ℝ) (k : ℝ) (G : ℝ × ℝ → F × ℝ)
    (t : ℝ) : moved P f L k G (t, L t) = G (t, L t) := by
  simp [moved, pushMap_zero hP]

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem moved_fst_mem_boundary_iff (hP : IsMotion P) (f : ℝ → V × ℝ) (L : ℝ → ℝ) (k : ℝ)
    (G : ℝ × ℝ → F × ℝ) (p : ℝ × ℝ) :
    moved P f L k G p ∈ thickeningModel.boundary (F × ℝ) ↔
      G p ∈ thickeningModel.boundary (F × ℝ) := by
  refine (TangleStack.mem_boundary_prod_real_iff.trans ?_).trans
    TangleStack.mem_boundary_prod_real_iff.symm
  exact hP.isBoundaryPoint_iff _ _

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity across a moved rectangle on the line. -/
theorem bandAcross_moved (hP : IsMotion P) {f : ℝ → V × ℝ} (hf : ContDiff ℝ ∞ f) {L : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (k : ℝ) {G : ℝ × ℝ → F × ℝ}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ G bandRect) {t : ℝ}
    (h : (t, L t) ∈ bandRect) :
    bandAcross (moved P f L k G) (t, L t) =
      bandAcross G (t, L t) + (1 - k) • (pushVec P (G (t, L t)).1 (f t).1, (f t).2) := by
  have hs : HasFDerivAt (fun p : ℝ × ℝ => (1 - k) * (p.2 - L p.1))
      ((1 - k) • (ContinuousLinearMap.snd ℝ ℝ ℝ -
        (fderiv ℝ L t).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) (t, L t) :=
    (hasFDerivAt_snd.sub ((hL.differentiable (by simp) t).hasFDerivAt.comp (t, L t)
      hasFDerivAt_fst)).const_mul _
  have hκ := hs.smul (((hf.differentiable (by simp) t).hasFDerivAt).comp (t, L t) hasFDerivAt_fst)
  refine (mfderivWithin_pushMap_comp hP hκ.hasFDerivWithinAt
    ((hG _ h).mdifferentiableWithinAt (by simp)) (by simp) (uniqueDiffOn_rect _ h) _).trans ?_
  simp [bandAcross]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity across a moved annulus on the core. -/
theorem loopAcross_moved (hP : IsMotion P) {f : ℝ → V × ℝ} (hf : ContDiff ℝ ∞ f) (k : ℝ)
    {G : ℝ × ℝ → F × ℝ} (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ G) (t : ℝ) :
    loopAcross (moved P f (fun _ => 0) k G) (t, 0) =
      loopAcross G (t, 0) + (1 - k) • (pushVec P (G (t, 0)).1 (f t).1, (f t).2) := by
  have hs : HasFDerivAt (fun p : ℝ × ℝ => (1 - k) * (p.2 - 0))
      ((1 - k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, (0 : ℝ)) := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))).const_mul (1 - k)
  have hκ := hs.smul (((hf.differentiable (by simp) t).hasFDerivAt).comp (t, (0 : ℝ))
    hasFDerivAt_fst)
  have h := mfderivWithin_pushMap_comp (G := G) hP (hκ.hasFDerivWithinAt (s := univ))
    (hG.mdifferentiableAt (by simp)).mdifferentiableWithinAt (by simp)
    uniqueDiffWithinAt_univ ((0 : ℝ), (1 : ℝ))
  simp only [mfderivWithin_univ] at h
  refine h.trans ?_
  simp [loopAcross]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of a curve along the core of an annulus. -/
theorem curveVelocity_of_core {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g) {γ : ℝ → F × ℝ}
    (hγ : ∀ t, γ t = g (t, 0)) (t : ℝ) :
    (curveVelocity thickeningModel γ t : Vec3) = loopVel g (t, 0) := by
  rw [show γ = fun u => g (u, 0) from funext hγ]
  refine (curveVelocity_comp_band hg (γ := fun u : ℝ => ((u, 0) : ℝ × ℝ))
    (differentiableAt_id.prodMk (differentiableAt_const _))).trans ?_
  rw [show deriv (fun u : ℝ => ((u, 0) : ℝ × ℝ)) t = (1, 0) from
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0)).deriv]
  simp
  rfl

/-- A multiple of the middle vector can be added to the first. -/
theorem vol_add_smul_left (o : ManifoldOrientation (𝓡∂ 2) F) (x : F) (r : ℝ) (a b c : Vec3) :
    vol o x (a + r • b) b c = vol o x a b c := by
  rw [vol, vol, det3_add_left, det3_smul_left, det3_self_left, mul_zero, add_zero]

/-- A positive frame stays positive after convex combinations in the middle. -/
theorem vol_combination_pos (o : ManifoldOrientation (𝓡∂ 2) F) {x : F} {a b b' c : Vec3} {k : ℝ}
    (hk : k ∈ Icc (0 : ℝ) 1) (h : 0 < vol o x a b c) (h' : 0 < vol o x a b' c) :
    0 < vol o x a (k • b + (1 - k) • b') c := by
  rw [vol_add_middle, vol_smul_middle, vol_smul_middle]
  rcases hk.1.eq_or_lt with rfl | hk0
  · simpa using h'
  · exact add_pos_of_pos_of_nonneg (mul_pos hk0 h) (mul_nonneg (sub_nonneg.2 hk.2) h'.le)

/-- **Moved maps carry families of framed curves.** -/
theorem isGermFamily_moved (o : ManifoldOrientation (𝓡∂ 2) F) (hP : IsMotion P)
    {loop : ℝ → Fin n → ℝ → FramedPoint F} {arc : ℝ → Fin m → ℝ → FramedPoint F}
    (hT : ∀ u, IsMarkedCurves B (loop u) (arc u))
    {fl : Fin n → ℝ → V × ℝ} {f : Fin m → ℝ → V × ℝ} (hfl : ∀ i, ContDiff ℝ ∞ (fl i))
    (hflp : ∀ i, Periodic (fl i) 1) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hfe : ∀ j b, (f j (endTime b)).2 = 0)
    (hlpos : ∀ u i t, 0 < vol o (loop u i t).proj.1
      (curveVelocity thickeningModel (fun x => (loop u i x).proj) t)
      (pushVec P (loop u i t).proj.1 (fl i t).1, (fl i t).2) (loop u i t).vector)
    (hapos : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < vol o (arc u j t).proj.1
      (arcVelocity (fun x => (arc u j x).proj) t)
      (pushVec P (arc u j t).proj.1 (f j t).1, (f j t).2) (arc u j t).vector)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hkm : ∀ u, k u ∈ Icc (0 : ℝ) 1)
    {e : ℝ → Fin m → Bool → ℝ} (he : ∀ j b, ContDiff ℝ ∞ fun u => e u j b)
    (hem : ∀ u j b, e u j b ∈ Icc (-1 : ℝ) 1)
    {G : ℝ → Fin n → ℝ × ℝ → F × ℝ} {H : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : IsSmoothBandDeformation thickeningModel G H)
    (hper : ∀ u i s x, G u i (s + 1, x) = G u i (s, x))
    (hbd : ∀ u j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      H u j p ∈ thickeningModel.boundary (F × ℝ))
    (hhor : ∀ u j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      (H u j p).2 = (H u j q).2)
    (hl : ∀ u i t, (loop u i t).proj = G u i (t, 0))
    (ha : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1,
      (arc u j t).proj = H u j (t, levelLine (e u j false) (e u j true) t))
    (hlA : ∀ u i t, ∃ b, loopAcross (G u i) (t, 0) = k u • b ∧ 0 < vol o (loop u i t).proj.1
      (curveVelocity thickeningModel (fun x => (loop u i x).proj) t) b (loop u i t).vector)
    (haA : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ b,
      bandAcross (H u j) (t, levelLine (e u j false) (e u j true) t) = k u • b ∧
      0 < vol o (arc u j t).proj.1
        (arcVelocity (fun x => (arc u j x).proj) t) b (arc u j t).vector) :
    IsGermFamily B (fun u i => moved P (fl i) (fun _ => 0) (k u) (G u i))
      (fun u j => moved P (f j) (levelLine (e u j false) (e u j true)) (k u) (H u j)) e loop
      arc := by
  have hHu : ∀ u j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (H u j) bandRect := fun u j =>
    (hd.2 j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun p hp => ⟨trivial,
        hp⟩
  have hGu : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (G u i) := fun u i =>
    (hd.1 i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hL : ∀ u j, ContDiff ℝ ∞ (levelLine (e u j false) (e u j true)) := fun u j => by
    show ContDiff ℝ ∞ fun t => (1 - t) * e u j false + t * e u j true
    fun_prop
  have hdC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
      fun p : ℝ × ℝ × ℝ => moved P (fl i) (fun _ => 0) (k p.1) (G p.1 i) p.2 := fun i => by
    refine (contMDiff_pushMap hP).comp (ContMDiff.prodMk ?_ (hd.1 i))
    exact ((contDiff_const.sub (hk.comp contDiff_fst)).mul
      ((contDiff_snd.comp contDiff_snd).sub contDiff_const)).smul
      ((hfl i).comp (contDiff_fst.comp contDiff_snd)) |>.contMDiff
  have hdA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
      (fun p : ℝ × ℝ × ℝ => moved P (f j) (levelLine (e p.1 j false) (e p.1 j true)) (k p.1)
        (H p.1 j) p.2) (univ ×ˢ bandRect) := fun j => by
    refine (contMDiff_pushMap hP).comp_contMDiffOn (ContMDiffOn.prodMk ?_ (hd.2 j))
    refine ((contDiff_const.sub (hk.comp contDiff_fst)).mul
      ((contDiff_snd.comp contDiff_snd).sub ?_)).smul
      ((hf j).comp (contDiff_fst.comp contDiff_snd)) |>.contMDiff.contMDiffOn
    exact ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul
      ((he j false).comp contDiff_fst)).add
      ((contDiff_fst.comp contDiff_snd).mul ((he j true).comp contDiff_fst))
  refine
    { deformation := ⟨hdC, hdA⟩
      periodic := fun u i s x => ?_
      level_smooth := he
      level_mem := hem
      boundary := fun u j p hp hpe => (moved_fst_mem_boundary_iff hP _ _ _ _ p).2 (hbd u j p hp hpe)
      horizontal := fun u j p hp q hq hpq hpe => ?_
      curves := hT
      loop_proj := fun u i t => by rw [moved_line hP _ (fun _ => 0)]; exact hl u i t
      loop_frame := fun u i t => ?_
      arc_proj := fun u j t ht => by rw [moved_line hP]; exact ha u j t ht
      arc_frame := fun u j t ht => ?_ }
  · simp only [moved, hper, hflp i s]
  · obtain ⟨b, hb⟩ : ∃ b, endTime b = p.1 := by
      rcases hpe with h | h
      exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
    simp only [moved, pushMap, ← hpq, ← hb, Prod.smul_snd, hfe j b, smul_zero, add_zero]
    exact hhor u j p hp q hq hpq hpe
  · obtain ⟨b, hb, hpos⟩ := hlA u i t
    set g := moved P (fl i) (fun _ => 0) (k u) (G u i) with hg
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g :=
      (hdC i).comp (contDiff_const.prodMk contDiff_id).contMDiff
    have hv : (curveVelocity thickeningModel (fun x => (loop u i x).proj) t : Vec3) =
        loopVel g (t, 0) :=
      curveVelocity_of_core hs (fun x => by rw [hg, moved_line hP _ (fun _ => 0)]; exact hl u i x) t
    refine linearIndependent_of_vol_ne_zero o (x := (loop u i t).proj.1) (ne_of_gt ?_)
    rw [← hv, hg, loopAcross_moved hP (hfl i) _ (hGu u i), hb, ← hl u i t]
    exact vol_combination_pos o (hkm u) hpos (hlpos u i t)
  · obtain ⟨b, hb, hpos⟩ := haA u j t ht
    set L := levelLine (e u j false) (e u j true)
    set g := moved P (f j) L (k u) (H u j) with hg
    have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect :=
      (hdA j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        fun p hp => ⟨trivial, hp⟩
    have hv := arcVelocity_of_line hs (hem u j) (γ := fun x => (arc u j x).proj)
      (fun x hx => by rw [hg, moved_line hP]; exact ha u j x hx) ht
    have hpt : (t, L t) ∈ bandRect := ⟨ht, levelLine_mem (hem u j) ht⟩
    refine linearIndependent_of_vol_ne_zero o (x := (arc u j t).proj.1) (ne_of_gt ?_)
    have key : 0 < vol o (arc u j t).proj.1 (arcVelocity (fun x => (arc u j x).proj) t)
        (bandAcross g (t, L t)) (arc u j t).vector := by
      rw [hg, bandAcross_moved hP (hf j) (hL u j) _ (hHu u j) hpt, hb, ← ha u j t ht]
      exact vol_combination_pos o (hkm u) hpos (hapos u j t ht)
    rwa [hv, vol_add_smul_left] at key

end Skein.MarkedBridge
