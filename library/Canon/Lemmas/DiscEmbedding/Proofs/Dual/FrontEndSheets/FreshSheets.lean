/-
Fresh pushoffs of dual spheres with their counts on the sheets of a covering.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndInvariance
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndSheets.Counts

/-!
# Fresh pushoffs by sheets

Discs and spheres lifted to a quotient covering `p : E → M` have the sheet numbers of dual
families.  A fresh pushoff of the sphere `c` has a lift next to that of the sphere, and sliding it
back to the sphere shows that its sheet numbers are those of the sphere.  On the sheet `1` of the
sphere with its own pushoff, and of the pushoff with itself, the sum over all sheets decides.

## Main results

* `DiscEmbedding.intersectionNumber_eq_of_sheets`: counts in `M` from the sheets.
* `DiscEmbedding.exists_freshPushoff_of_sheets`: the lifted fresh pushoff and its counts.
-/

open Set Function Filter Metric Topology Module Manifold
open Manifold.Orientation (euclidean)
open OpenPartialHomeomorph (univUnitBall)
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- A thickened disc at rest is a motion. -/
theorem IsDiscMotion.refl {f : Plane → M} {F : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) : IsDiscMotion f f (fun q => f q.2) ∅ :=
  ⟨isCompact_empty, empty_subset _,
    (isTubeOn_of_isNormalThickening hF).contMDiffOn_core.comp contMDiff_snd.contMDiffOn
      fun q hq => hq.2, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ z hz hb => (hF.mem_boundary_iff z hz 0).1 (by rw [hF.apply_zero z hz]; exact hb)⟩

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- A sphere tube with translated fibres is a sphere tube. -/
theorem isSphereTube_translate {H : TwoSphere × Plane → M} (h : IsSphereTube H)
    (v : Plane) : IsSphereTube fun p => H (p.1, p.2 + v) := by
  have hT : ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (Prod.map (id : TwoSphere → TwoSphere) fun w : Plane => w + v) :=
    contMDiff_id.prodMap (contDiff_id.add contDiff_const).contMDiff
  refine ⟨h.contMDiff.comp hT, fun p => ?_, fun p => h.mem_interior _⟩
  rw [show (fun q : TwoSphere × Plane => H (q.1, q.2 + v)) =
      H ∘ Prod.map (id : TwoSphere → TwoSphere) fun w : Plane => w + v from rfl,
    mfderiv_comp p (h.contMDiff.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp)),
    mfderiv_prodMap (f := (id : TwoSphere → TwoSphere)) (g := fun w : Plane => w + v)
      mdifferentiableAt_id (differentiableAt_id.add_const v).mdifferentiableAt,
    mfderiv_id, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  exact (h.bijective_mfderiv _).comp (bijective_id.prodMap bijective_id)

variable {E : Type*} [TopologicalSpace E] {p : E → M} {G : Type*}
  [Group G] [MulAction G E] {o : Manifold.Orientation (𝓡∂ 4) M}

open scoped Classical in
/-- **Counts in the manifold from the sheets**: a finite count whose sheet numbers vanish off the
sheet `1` is the number on that sheet. -/
theorem intersectionNumber_eq_of_sheets (hp : IsQuotientCoveringMap p G) {A B : Type}
    [TopologicalSpace A] [ChartedSpace Plane A] [IsManifold (𝓡 2) 1 A] [TopologicalSpace B]
    [ChartedSpace Plane B] [IsManifold (𝓡 2) 1 B] {oA : Manifold.Orientation (𝓡 2) A}
    {oB : Manifold.Orientation (𝓡 2) B} {φ : A → M} {ψ : B → M} {φl : A → E} {ψl : B → E}
    (hφ : ∀ a, p (φl a) = φ a) (hψ : ∀ b, p (ψl b) = ψ b)
    (hfin : (support fun q : A × B => intersectionSign oA oB o φ ψ q.1 q.2).Finite)
    (h : ∀ x : G, x ≠ 1 → sheetNumber oA oB o φ ψ φl ψl x = 0) :
    intersectionNumber oA oB o φ ψ = sheetNumber oA oB o φ ψ φl ψl (1 : G) := by
  rw [(intersectionNumber_eq_finsum_sheetNumber (oN := o) hp hφ hψ hfin).2]
  exact finsum_eq_single _ _ h

variable [T2Space M]

/-- **Two spheres keep their count on a sheet** along homotopies. -/
theorem sheetNumber_spheres_eq_of_homotopy (hp : IsQuotientCoveringMap p G)
    {T₁ T₂ : TwoSphere × Plane → M} (hT₁ : IsSphereTube T₁) (hT₂ : IsSphereTube T₂)
    {H H' : ℝ × TwoSphere → M} (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ H)
    (hH' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ H') (h₁ : ∀ u, H (1, u) = T₁ (u, 0))
    (h₂ : ∀ u, H' (0, u) = T₂ (u, 0)) {Hl Hl' : ℝ × TwoSphere → E} (hl : Continuous Hl)
    (hl' : Continuous Hl') (hp₁ : ∀ q, p (Hl q) = H q) (hp₂ : ∀ q, p (Hl' q) = H' q) (x : G)
    (htr₀ : ∀ a b, Hl (0, a) = x • Hl' (0, b) → Surjective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4)
      (fun a => H (0, a)) (fun b => H' (0, b)) a b))
    (htr₁ : ∀ a b, Hl (1, a) = x • Hl' (1, b) → Surjective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4)
      (fun a => H (1, a)) (fun b => H' (1, b)) a b)) :
    sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (fun a => H (0, a))
        (fun b => H' (0, b)) (fun a => Hl (0, a)) (fun b => Hl' (0, b)) x =
      sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (fun a => H (1, a))
        (fun b => H' (1, b)) (fun a => Hl (1, a)) (fun b => Hl' (1, b)) x := by
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have := hp.isCoveringMap.t2Space
  have hd := hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  have hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 p := hd.contMDiff.of_le (by simp)
  have hb := IsLocalDiffeomorph.bijective_mfderiv hd
  have hcont : ∀ {K : ℝ × TwoSphere → E}, Continuous K → ∀ (y : G) (t : ℝ),
      Continuous fun u => y • K (t, u) := fun hK y t =>
    (hp.continuous_const_smul y).comp (hK.comp (continuous_const.prodMk continuous_id))
  obtain ⟨Γ₁, hΓ₁, hΓ₁0, -⟩ := exists_lift_sphereTube hp.isCoveringMap hd hT₁
    (hl.comp (continuous_const.prodMk continuous_id) : Continuous fun u => Hl (1, u))
    fun u => (hp₁ _).trans (h₁ u)
  obtain ⟨Γ₂, hΓ₂, hΓ₂0, -⟩ := exists_lift_sphereTube hp.isCoveringMap hd hT₂ (hcont hl' x 0)
    fun u => (hp.map_smul x).trans ((hp₂ _).trans (h₂ u))
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ Hl :=
    (hd.contMDiff_comp_iff_left hl).1 (by rwa [show p ∘ Hl = H from funext hp₁])
  have hsm' : ∀ y : G, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ fun q => y • Hl' q := fun y =>
    (hd.contMDiff_comp_iff_left (f := fun q => y • Hl' q)
      ((hp.continuous_const_smul y).comp hl')).1 (by
      rwa [show (p ∘ fun q => y • Hl' q) = H' from
        funext fun q => (hp.map_smul y).trans (hp₂ q)])
  have hs : ∀ t u, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun u => Hl (t, u)) u := fun t u =>
    (hsm.comp (contMDiff_const.prodMk contMDiff_id) u).mdifferentiableAt (by simp)
  have hs' : ∀ (y : G) t u, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun u => y • Hl' (t, u)) u :=
    fun y t u => ((hsm' y).comp (contMDiff_const.prodMk contMDiff_id) u).mdifferentiableAt
      (by simp)
  have htr : ∀ t, (∀ a b, Hl (t, a) = x • Hl' (t, b) → Surjective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4)
      (fun a => H (t, a)) (fun b => H' (t, b)) a b)) →
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (fun a => Hl (t, a)) fun b => x • Hl' (t, b) := by
    intro t ht a b he
    refine (surjective_sumDeriv_lift_iff (fl := fun a => Hl (t, a))
      (gl := fun b => x • Hl' (t, b)) hc hb he (hs t a)
      (hs' x t b)).1 ?_
    rw [show (p ∘ fun a => Hl (t, a)) = fun a => H (t, a) from funext fun a => hp₁ _,
      show (p ∘ fun b => x • Hl' (t, b)) = fun b => H' (t, b) from
        funext fun b => (hp.map_smul x).trans (hp₂ _)]
    exact ht a b he
  rw [sheetNumber_eq_intersectionNumber (f := fun a => H (0, a)) (g := fun b => H' (0, b)) hp hc
      hb o (hs 0) (fun y b => hs' y 0 b) (fun a => hp₁ _) (fun b => hp₂ _) x,
    sheetNumber_eq_intersectionNumber (f := fun a => H (1, a)) (g := fun b => H' (1, b)) hp hc
      hb o (hs 1) (fun y b => hs' y 1 b) (fun a => hp₁ _) (fun b => hp₂ _) x]
  exact intersectionNumber_eq_of_homotopic_cores_of_compactSpace
    (isLocalDiffeomorph_sphereTube hΓ₁) (isLocalDiffeomorph_sphereTube hΓ₂) hsm (hsm' x)
    (fun a => (hΓ₁0 a).symm) (fun b => (hΓ₂0 b).symm) (htr 0 htr₀) (htr 1 htr₁)

variable {ι : Type*} {f : ι → Plane → M} {F : ι → Plane × Plane → M} {g : ι → TwoSphere → M}
  {T : ι → TwoSphere × Plane → M} {fl : ι → Plane → E} {gl : ι → TwoSphere → E}

open scoped Classical in
/-- **The lifted fresh pushoff.**  From sheet numbers of dual families the sphere `c` has a fresh
pushoff with a lift whose sheet numbers are those of a dual sphere of `c` on the sheet `1`. -/
theorem exists_freshPushoff_of_sheets [Finite ι] (hp : IsQuotientCoveringMap p G)
    (h : IsTubeFamily f F g T) (hf : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hg : IsGenericFamilyOn (𝓡 2) g univ) (hc : HasSimpleCrossings f g)
    (hfl : ∀ d, ContinuousOn (fl d) (closedBall 0 1))
    (hlift : ∀ d, ∀ z ∈ closedBall (0 : Plane) 1, p (fl d z) = f d z)
    (hgl : ∀ b, Continuous (gl b)) (hlifts : ∀ b y, p (gl b y) = g b y)
    (hlam : ∀ d b (y : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f d ∘ univUnitBall)
      (g b) (fl d ∘ univUnitBall) (gl b) y = if d = b ∧ y = 1 then 1 else 0)
    (hsph : ∀ b b' (y : G), sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g b)
      (g b') (gl b) (gl b') y = 0) (c : ι) :
    ∃ (v : Plane) (kl : TwoSphere → E), IsFreshSphere o f g (fun u => T c (u, v)) c ∧
      Continuous kl ∧ (∀ u, p (kl u) = T c (u, v)) ∧
      (∀ d (y : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f d ∘ univUnitBall)
        (fun u => T c (u, v)) (fl d ∘ univUnitBall) kl y = if d = c ∧ y = 1 then 1 else 0) ∧
      (∀ b (y : G), sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g b)
        (fun u => T c (u, v)) (gl b) kl y = 0) ∧
      ∀ y : G, sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (fun u => T c (u, v))
        (fun u => T c (u, v)) kl kl y = 0 := by
  have hUc : ∀ a, univUnitBall a ∈ closedBall (0 : Plane) 1 := fun a =>
    ball_subset_closedBall (univUnitBall_mem_ball a)
  -- the counts in the manifold
  have hfinD : ∀ d b, (support fun q : Plane × TwoSphere => intersectionSign (euclidean 2)
      (sphereOrientation 2) o (f d ∘ univUnitBall) (g b) q.1 q.2).Finite := fun d b => by
    refine (hc.finite.preimage (f := fun q : Plane × TwoSphere =>
      ((d, univUnitBall q.1), (b, q.2))) fun q _ q' _ he => ?_).subset fun q hq =>
      ⟨hUc _, (intersectionSign_ne_zero_iff.1 hq).1⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact Prod.ext (univUnitBall.injOn (mem_univ _) (mem_univ _) (Prod.mk.inj h1).2)
      (Prod.mk.inj h2).2
  have hgen : IsGenericFamilyOn (𝓡 2) (fun b u => T b (u, 0)) univ := by
    rw [show (fun b u => T b (u, 0)) = g from funext fun b => funext (h.core b)]
    exact hg
  have hfinS : ∀ b b', (support fun q : TwoSphere × TwoSphere => intersectionSign
      (sphereOrientation 2) (sphereOrientation 2) o (g b) (g b') q.1 q.2).Finite := fun b b' => by
    refine ((finite_doublePairs_sphere h.sphere hgen).preimage
      (f := fun q : TwoSphere × TwoSphere => ((b, q.1), (b', q.2))) fun q _ q' _ he =>
      Prod.ext (Prod.mk.inj (Prod.mk.inj he).1).2 (Prod.mk.inj (Prod.mk.inj he).2).2).subset
      fun q hq => ⟨fun he => ?_, ?_⟩
    · obtain ⟨rfl, he'⟩ := Prod.mk.inj he
      exact hq (show intersectionSign _ _ _ _ _ q.1 q.2 = 0 by rw [he', intersectionSign_diag])
    · rw [h.core, h.core]
      exact (intersectionSign_ne_zero_iff.1 hq).1
  have hlamM : ∀ d b, intersectionNumber (euclidean 2) (sphereOrientation 2) o
      (f d ∘ univUnitBall) (g b) = if d = b then 1 else 0 := fun d b => by
    rw [intersectionNumber_eq_of_sheets hp (φ := f d ∘ univUnitBall) (φl := fl d ∘ univUnitBall)
      (ψl := gl b)
      (fun a => hlift d _ (hUc a)) (hlifts b) (hfinD d b)
      (fun y hy => by rw [hlam, if_neg fun hh => hy hh.2]), hlam]
    simp
  have hsphM : ∀ b b', intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
      (g b) (g b') = 0 := fun b b' => by
    rw [intersectionNumber_eq_of_sheets hp (hlifts b) (hlifts b') (hfinS b b')
      (fun y _ => hsph b b' y), hsph]
  have hmu : ∀ b, selfIntersectionNumber (sphereOrientation 2) o (g b) = 0 := fun b => by
    have := (intersectionNumber_self (oA := sphereOrientation 2) (oN := o) (by simp)
      (g b)).symm.trans (hsphM b b)
    omega
  obtain ⟨v, hk⟩ := exists_freshPushoff o h hf hg hc hlamM (fun b b' _ => hsphM b b') hmu c
  -- the slide of the sphere to the pushoff
  set H : ℝ × TwoSphere → M := fun q => T c (q.2, q.1 • v) with hHdef
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ H :=
    (h.sphere c).contMDiff.comp (contMDiff_snd.prodMk
      ((contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst))
  have hH0 : (fun u => H (0, u)) = g c := funext fun u => by simp [hHdef, h.core]
  have hH1 : (fun u => H (1, u)) = fun u => T c (u, v) := funext fun u => by simp [hHdef]
  obtain ⟨Hl, hHlc, hHl, hHl0⟩ := exists_continuous_lift hp.isCoveringMap hH.continuous (hgl c)
    fun u => (hlifts c u).trans (congrFun hH0 u).symm
  have hHl0' : (fun u => Hl (0, u)) = gl c := funext hHl0
  -- the spheres
  have hsphere : ∀ b (y : G), (b = c → y ≠ 1) → sheetNumber (sphereOrientation 2)
      (sphereOrientation 2) o (g b) (fun u => T c (u, v)) (gl b) (fun u => Hl (1, u)) y = 0 := by
    intro b y hne
    have hgb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ fun q : ℝ × TwoSphere => T b (q.2, 0) :=
      (h.sphere b).contMDiff.comp (contMDiff_snd.prodMk contMDiff_const)
    have he := sheetNumber_spheres_eq_of_homotopy (o := o) hp (h.sphere b) (h.sphere c) hgb hH
      (fun u => rfl) (fun u => by simp [hHdef]) ((hgl b).comp continuous_snd) hHlc
      (fun q => (hlifts b q.2).trans (h.core b q.2).symm) hHl y ?_ ?_
    · simp only [comp_apply, hH0, hH1, hHl0', h.core] at he
      exact he.symm.trans (hsph b c y)
    · intro u w he
      simp only [comp_apply] at he
      rw [congrFun hHl0' w] at he
      rw [hH0, show (fun a => T b (a, 0)) = g b from funext (h.core b)]
      refine hg.transverse b u (mem_univ _) c w (mem_univ _) (fun hh => ?_) ?_
      · obtain ⟨hbc, huw⟩ := Prod.mk.inj hh
        subst hbc huw
        have := hp.isCancelSMul
        exact hne rfl (IsCancelSMul.right_cancel _ _ (gl b u)
          (he.symm.trans (one_smul G _).symm))
      · rw [← hlifts b u, he, hp.map_smul, hlifts]
    · intro u w he
      simp only [comp_apply] at he
      rw [hH1, show (fun a => T b (a, 0)) = g b from funext (h.core b)]
      have hM : g b u = T c (w, v) := by
        rw [← hlifts b u, he, hp.map_smul, hHl, ← congrFun hH1 w]
      exact (surjective_sumDeriv_iff_intersectionSign_ne_zero (sphereOrientation 2)
        (sphereOrientation 2) o (by simp) hM).2 (hk.sphere_sign w b u hM)
  have hself : ∀ y : G, y ≠ 1 → sheetNumber (sphereOrientation 2) (sphereOrientation 2) o
      (fun u => T c (u, v)) (fun u => T c (u, v)) (fun u => Hl (1, u)) (fun u => Hl (1, u))
      y = 0 := by
    intro y hy
    have he := sheetNumber_spheres_eq_of_homotopy (o := o) hp
      (isSphereTube_translate (h.sphere c) v) (h.sphere c) hH hH
      (fun u => by simp [hHdef]) (fun u => by simp [hHdef]) hHlc hHlc hHl hHl y ?_ ?_
    · simp only [hH0, hH1, hHl0'] at he
      exact he.symm.trans (hsph c c y)
    · intro u w he
      rw [congrFun hHl0' u, congrFun hHl0' w] at he
      rw [hH0]
      refine hg.transverse c u (mem_univ _) c w (mem_univ _) (fun hh => ?_) ?_
      · obtain rfl := (Prod.mk.inj hh).2
        have := hp.isCancelSMul
        exact hy (IsCancelSMul.right_cancel _ _ (gl c u) (he.symm.trans (one_smul G _).symm))
      · rw [← hlifts c u, he, hp.map_smul, hlifts]
    · intro u w he
      rw [hH1]
      have hM : T c (u, v) = T c (w, v) := by
        rw [← congrFun hH1 u, ← congrFun hH1 w, ← hHl (1, u), he, hp.map_smul, hHl]
      have hne : u ≠ w := fun huw => by
        subst huw
        have := hp.isCancelSMul
        exact hy (IsCancelSMul.right_cancel _ _ (Hl (1, u)) (he.symm.trans (one_smul G _).symm))
      exact (surjective_sumDeriv_iff_intersectionSign_ne_zero (sphereOrientation 2)
        (sphereOrientation 2) o (by simp) hM).2 (hk.double_sign u w hne hM)
  have hkl : ∀ u, p (Hl (1, u)) = T c (u, v) := fun u => (hHl _).trans (congrFun hH1 u)
  refine ⟨v, fun u => Hl (1, u), hk, hHlc.comp (continuous_const.prodMk continuous_id), hkl,
    fun d y => ?_, fun b y => ?_, fun y => ?_⟩
  · -- the discs
    have hmot := IsDiscMotion.refl (h.disc d)
    have he := hmot.sheetNumber_sphere_eq hp (h.disc d) (h.disc d) (hfl d) (hlift d) (hfl d)
      (hlift d) (fun _ _ => rfl) (h.sphere c) hH (fun u => by simp [hHdef])
      (fun q => (h.sphere c).mem_interior _) hHlc hHl o y ?_ ?_
    · simp only [hH0, hH1, hHl0'] at he
      exact he.symm.trans (hlam d c y)
    · intro a w he
      rw [hH0]
      refine hc.transverse_discMap (h.disc d) c a w ?_
      rw [congrFun hHl0' w] at he
      show f d (univUnitBall a) = g c w
      rw [← hlift d _ (hUc a), he, hp.map_smul, hlifts]
    · intro a w he
      rw [hH1]
      have hM : f d (univUnitBall a) = T c (w, v) := by
        rw [← hlift d _ (hUc a), he, hp.map_smul, hkl]
      refine (surjective_sumDeriv_iff_intersectionSign_ne_zero (euclidean 2)
        (sphereOrientation 2) o (by simp) (show (f d ∘ univUnitBall) a = T c (w, v) from hM)).2 ?_
      rw [intersectionSign_comp_univUnitBall
        (mdifferentiableAt_of_isNormalThickening (h.disc d) (univUnitBall_mem_ball a))
        (hk.contMDiff.mdifferentiableAt (by simp))]
      exact hk.disc_sign w d _ (univUnitBall_mem_ball a) hM
  · by_cases hy : b = c ∧ y = 1
    · obtain ⟨rfl, rfl⟩ := hy
      refine (intersectionNumber_eq_of_sheets hp (ψl := fun u => Hl (1, u)) (hlifts b) hkl
        ((hk.sphere_finite b).subset fun q hq => (intersectionSign_ne_zero_iff.1 hq).1)
        fun x hx => hsphere b x fun _ => hx).symm.trans (hk.sphere_count b)
    · exact hsphere b y fun hb hy' => hy ⟨hb, hy'⟩
  · by_cases hy : y = 1
    · subst hy
      refine (intersectionNumber_eq_of_sheets hp (φl := fun u => Hl (1, u))
        (ψl := fun u => Hl (1, u)) hkl hkl (hk.double_finite.subset fun q hq => ⟨fun he => hq
          (show intersectionSign _ _ _ _ _ q.1 q.2 = 0 by rw [he, intersectionSign_diag]),
          (intersectionSign_ne_zero_iff.1 hq).1⟩) hself).symm.trans hk.double_count
    · exact hself y hy

end DiscEmbedding
