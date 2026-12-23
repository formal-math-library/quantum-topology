/-
A surgery map supported in a chart, carried to the manifold.
-/
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Knot.TubeComplement

/-!
# Surgery in a chart

A surgery map of the sphere to itself that is the identity off the image of a compact set of
space, in which the solid tori lie, is carried by an oriented parametrisation of an open set about
this compact set to a surgery map of the manifold to itself.

## Main results

* `FieldTheoryResults.Orbifold.exists_tube_of_maps`: oriented solid tori with disjoint images form a tube.
* `FieldTheoryResults.Orbifold.exists_surgeryMap_chart`: the surgery map of the manifold.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Knot (Link Tube stereoInv)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N}

/-- **Oriented solid tori with disjoint images form a tube.** -/
theorem exists_tube_of_maps {n : ℕ} (f : Fin n → ℝ × ℂ → N)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (f i))
    (ho : ∀ i x, ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex)).PreservesAt o (f i) x)
    (hper : ∀ i t w, f i (t + 2 * Real.pi, w) = f i (t, w))
    (hinj : ∀ i j s t w w', f i (s, w) = f j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ (L : Link (𝓡 3) N n) (T : Tube L), T.PreservesOrientation o ∧ (∀ i x, T i x = f i x) ∧
      ∀ i t, L i t = f i (t, 0) := by
  have hs' : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f i) := fun i => by
    have h := hs i
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hd : ∀ i x, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f i) x) := fun i x => by
    have h := (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (ho i x)).1
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  let L : Link (𝓡 3) N n :=
    { toFun := fun i t => f i (t, 0)
      contMDiff' := fun i => (hs i).comp (contDiff_id.prodMk contDiff_const).contMDiff
      periodic' := fun i t => hper i t 0
      mfderiv_ne_zero' := fun i t => Knot.Tube.mfderiv_comp_ne_zero (hs' i) (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hd i (t, 0))
      injective' := fun i j s t h => ⟨(hinj i j s t 0 0 h).1, (hinj i j s t 0 0 h).2.2⟩ }
  exact ⟨L, { toFun := f
              contMDiff' := hs'
              periodic' := hper
              mfderiv_injective' := hd
              injective' := hinj
              core' := fun _ _ => rfl }, ho, fun _ _ => rfl, fun _ _ => rfl⟩

variable {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T : Tube L.toSphere}
    {p q : Fin m → ℤ} {σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere
        (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **Surgery in a chart.**  A surgery map of the sphere to itself that is the identity off the
image of a compact set `K` of space, which holds the solid tori, gives through a parametrisation
`e` of an open set about `K` a surgery map of the manifold to itself, which moves `e x` to `e x'`
where the surgery map of the sphere moves `x` to `x'`. -/
theorem exists_surgeryMap_chart
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T p q
      (Manifold.sphereOrientation 3) σ)
    {K V : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hT : ∀ c, range (T c) ⊆ stereoInv '' K) (hid : ∀ y ∉ stereoInv '' K, σ y = y)
    {e : EuclideanSpace ℝ (Fin 3) → N} (hinj : InjOn e V)
    (he : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o e x) :
    ∃ (L' : Link (𝓡 3) N m) (T' : Tube L') (g : N → N),
      Manifold3.IsSurgeryMap o T' p q o g ∧ (∀ c t, L' c t = e (L c t)) ∧
        (∀ c x, T' c x ∈ e '' K) ∧
        ∀ x ∈ K, ∀ x' ∈ V, σ (stereoInv x) = stereoInv x' → g (e x) = e x' := by
  classical
  have hsm := fun {y} (hy : y ∈ L.toSphere.complement) => hσ.contMDiffAt_preservesAt hy
  have hσi := hσ.injOn
  obtain ⟨-, hTo, h, r, s, -, -, -, hhs, hho, hcov, hdet, hglue, hhinj, hcore⟩ := hσ
  -- the inverse of the projection
  set π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3) := invFunOn stereoInv
      univ with hπdef
  have hπ : ∀ x, π (stereoInv x) = x := fun x =>
    Knot.stereoInv_injective.injOn.leftInvOn_invFunOn (mem_univ x)
  have hπl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ π (stereoInv x) := fun x =>
    Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ Knot.stereoInv_injective.injOn
      (mem_univ x)
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡 3) (J := 𝓡 3) (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun y => Knot.contMDiff_stereoInv y)
        (Knot.mfderiv_stereoInv_bijective x))
  have hπo : ∀ x, (Manifold.sphereOrientation 3).PreservesAt (Manifold.Orientation.euclidean 3)
      π (stereoInv x) := fun x => by
    refine Manifold.Orientation.PreservesAt.of_comp_right (Knot.preserves_stereoInv x) ?_
      ((hπl x).mdifferentiableAt (by simp)) (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    exact (Manifold.Orientation.preservesAt_id _ x).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (hπ z).symm)
  set ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N := e ∘ π with hρdef
  have hρ : ∀ x, ρ (stereoInv x) = e x := fun x => congrArg e (hπ x)
  have hρsm : ∀ x ∈ V, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ρ (stereoInv x) ∧
      (Manifold.sphereOrientation 3).PreservesAt o ρ (stereoInv x) := fun x hx => by
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e (π (stereoInv x)) := by
      rw [hπ]; exact (he x hx).1
    refine ⟨hl.contMDiffAt.comp _ (hπl x).contMDiffAt, ?_⟩
    exact (show (Manifold.Orientation.euclidean 3).PreservesAt o e (π (stereoInv x)) by
      rw [hπ]; exact (he x hx).2).comp (hπo x) (hl.mdifferentiableAt (by simp))
      ((hπl x).mdifferentiableAt (by simp))
  -- off the cores the map keeps the image of `K`
  have hLK : ∀ c t, stereoInv (L c t) ∈ stereoInv '' K := fun c t => hT c ⟨(t, 0), T.core c t⟩
  have hoff : ∀ y ∉ stereoInv '' K, y ∈ L.toSphere.complement := fun y hy => by
    rw [Knot.Link.mem_complement]
    exact fun c t e => hy (e ▸ hLK c t)
  have hσK : ∀ y ∈ L.toSphere.complement, y ∈ stereoInv '' K → σ y ∈ stereoInv '' K := by
    intro y hy hyK
    by_contra hn
    exact hn ((hσi hy (hoff _ hn) (hid _ hn).symm) ▸ hyK)
  have hcl : IsClosed (stereoInv '' K) :=
    (hK.image Knot.contMDiff_stereoInv.continuous).isClosed
  have hexp : ∀ w : ℂ, w ≠ 0 →
      Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w := fun w hw => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
      Complex.norm_mul_exp_arg_mul_I]
  have hhK : ∀ c x, h c x ∈ stereoInv '' K := by
    intro c x
    have hd : Dense {z : ℝ × ℂ | z.2 ≠ 0} :=
      (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd
    refine closure_minimal ?_ (hcl.preimage (hhs c).continuous) (hd x)
    rintro ⟨t, w⟩ hw
    have hy := T.mem_complement c ((q c : ℝ) * w.arg + (s c : ℝ) * t)
      (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
        (((p c : ℝ) * w.arg + (r c : ℝ) * t : ℝ) : ℂ) * Complex.I))
    have e1 := hglue c ⟨_, hy⟩ t (Real.log ‖w‖) w.arg rfl
    rw [hexp w hw] at e1
    show h c (t, w) ∈ stereoInv '' K
    rw [← e1]
    exact hσK _ hy (hT c (mem_range_self _))
  -- the link, the tube and the map
  have hTmem : ∀ c x, ∃ z ∈ K, T c x = stereoInv z := fun c x => by
    obtain ⟨z, hz, e⟩ := hT c (mem_range_self x)
    exact ⟨z, hz, e.symm⟩
  have hρinj : ∀ z ∈ stereoInv '' K, ∀ z' ∈ stereoInv '' K, ρ z = ρ z' → z = z' := by
    rintro - ⟨x, hx, rfl⟩ - ⟨x', hx', rfl⟩ h
    rw [hρ, hρ] at h
    rw [hinj (hKV hx) (hKV hx') h]
  obtain ⟨L', T', hT'o, hT', hL'⟩ := exists_tube_of_maps (o := o) (fun c => ρ ∘ T c)
    (fun c x => by
      obtain ⟨z, hz, e'⟩ := hTmem c x
      exact ((e' ▸ (hρsm z (hKV hz)).1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ρ (T c x))).comp x
        (T.contMDiff_self c x))
    (fun c x => by
      obtain ⟨z, hz, e'⟩ := hTmem c x
      exact ((e' ▸ (hρsm z (hKV hz)).2 :
        (Manifold.sphereOrientation 3).PreservesAt o ρ (T c x))).comp (hTo c x)
        ((e' ▸ (hρsm z (hKV hz)).1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ρ (T c x)).mdifferentiableAt
          (by simp)) ((T.contMDiff_self c).mdifferentiableAt (by simp)))
    (fun c t w => congrArg ρ (T.periodic c t w))
    (fun c c' t t' w w' h => T.injective (hρinj _ (hT c (mem_range_self _)) _
      (hT c' (mem_range_self _)) h))
  have hL'e : ∀ c t, L' c t = e (L c t) := fun c t => by
    rw [hL', comp_apply, T.core, Knot.Link.toSphere_apply, hρ]
  let g : N → N := fun y => if y ∈ e '' K then ρ (σ (stereoInv (invFunOn e V y))) else y
  have hgV : ∀ x ∈ V, g (e x) = ρ (σ (stereoInv x)) := fun x hx => by
    by_cases hxK : x ∈ K
    · simp only [g, if_pos (mem_image_of_mem e hxK), hinj.leftInvOn_invFunOn hx]
    · rw [hid _ fun h => hxK (Knot.stereoInv_injective.mem_set_image.1 h), hρ]
      exact if_neg fun h => hxK ((hinj.mem_image_iff hKV hx).1 h)
  have hgoff : ∀ y ∉ e '' K, g y = y := fun y hy => if_neg hy
  have hmemc : ∀ x ∈ V, e x ∈ L'.complement ↔ stereoInv x ∈ L.toSphere.complement := by
    intro x hx
    simp only [Knot.Link.mem_complement, hL'e, Knot.Link.toSphere_apply]
    refine forall₂_congr fun c t => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨z, hz, e'⟩ := hLK c t
      rw [Knot.stereoInv_injective e'] at hz
      rw [hinj (hKV hz) hx h]
    · rw [Knot.stereoInv_injective h]
  have hgK : ∀ x ∈ K, e x ∈ L'.complement → ∃ z ∈ K, σ (stereoInv x) = stereoInv z ∧
      g (e x) = e z := fun x hx hc => by
    obtain ⟨z, hz, e'⟩ := hσK _ ((hmemc x (hKV hx)).1 hc) (mem_image_of_mem _ hx)
    exact ⟨z, hz, e'.symm, by rw [hgV x (hKV hx), ← e', hρ]⟩
  have hKc : IsClosed (e '' K) := (hK.image_of_continuousOn fun x hx =>
    (he x (hKV hx)).1.contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hgsm : ∀ y ∈ L'.complement,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ o.PreservesAt o g y := by
    intro y hy
    by_cases hyK : y ∈ e '' K
    · obtain ⟨x, hx, rfl⟩ := hyK
      obtain ⟨z, hz, hσx, -⟩ := hgK x hx hy
      obtain ⟨hl, hlo⟩ := he x (hKV hx)
      have hy' := (hmemc x (hKV hx)).1 hy
      have hev : g ∘ e =ᶠ[𝓝 x] ρ ∘ σ ∘ stereoInv :=
        eventually_of_mem (hV.mem_nhds (hKV hx)) hgV
      obtain ⟨hs₁, ho₁⟩ := hρsm z (hKV hz)
      rw [← hσx] at hs₁ ho₁
      have hc₁ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ρ ∘ σ ∘ stereoInv) x :=
        hs₁.comp x ((hsm hy').1.comp x Knot.contMDiff_stereoInv.contMDiffAt)
      have hli := Manifold.isLocalDiffeomorphAt_invFunOn hV hinj (hKV hx) hl
      have hg₁ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (e x) := by
        have hcx : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ρ ∘ σ ∘ stereoInv) (invFunOn e V (e x)) := by
          rwa [hinj.leftInvOn_invFunOn (hKV hx)]
        refine (hcx.comp (e x) hli.contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [(Manifold.isOpen_image_of_isLocalDiffeomorphAt hV fun x hx =>
          (he x hx).1).mem_nhds (mem_image_of_mem e (hKV hx))] with y hy
        obtain ⟨u, hu, rfl⟩ := hy
        simp [hgV u hu, hinj.leftInvOn_invFunOn hu]
      refine ⟨hg₁, Manifold.Orientation.PreservesAt.of_comp_right hlo ?_
        (hg₁.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))⟩
      refine ((ho₁.comp (g := ρ) (f := σ ∘ stereoInv) ((hsm hy').2.comp (Knot.preserves_stereoInv x)
        ((hsm hy').1.mdifferentiableAt (by simp))
        (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)))
        (hs₁.mdifferentiableAt (by simp))
        (((hsm hy').1.comp x Knot.contMDiff_stereoInv.contMDiffAt).mdifferentiableAt
          (by simp)))).congr_of_eventuallyEq hev.symm
    · have hev : g =ᶠ[𝓝 y] id := eventually_of_mem (hKc.isOpen_compl.mem_nhds hyK) hgoff
      exact ⟨contMDiffAt_id.congr_of_eventuallyEq hev,
        (o.preservesAt_id y).congr_of_eventuallyEq hev.symm⟩
  obtain ⟨hemb, hgs, hor⟩ := Manifold3.isOpenEmbedding_of_preservesAt (oY := o) (oM := o)
    (U := L'.complement) (f := g) (fun y hy => (hgsm y hy).1) (fun y hy => (hgsm y hy).2)
    (fun y hy y' hy' h => by
      by_cases hyK : y ∈ e '' K <;> by_cases hyK' : y' ∈ e '' K
      · obtain ⟨x, hx, rfl⟩ := hyK
        obtain ⟨x', hx', rfl⟩ := hyK'
        obtain ⟨z, hz, hσx, e1⟩ := hgK x hx hy
        obtain ⟨z', hz', hσx', e2⟩ := hgK x' hx' hy'
        rw [e1, e2] at h
        rw [hinj (hKV hz) (hKV hz') h] at hσx
        rw [Knot.stereoInv_injective (hσi ((hmemc x (hKV hx)).1 hy)
          ((hmemc x' (hKV hx')).1 hy') (hσx.trans hσx'.symm))]
      · obtain ⟨x, hx, rfl⟩ := hyK
        obtain ⟨z, hz, -, e1⟩ := hgK x hx hy
        rw [e1, hgoff y' hyK'] at h
        exact absurd ⟨z, hz, h⟩ hyK'
      · obtain ⟨x', hx', rfl⟩ := hyK'
        obtain ⟨z, hz, -, e1⟩ := hgK x' hx' hy'
        rw [e1, hgoff y hyK] at h
        exact absurd ⟨z, hz, h.symm⟩ hyK
      · rwa [hgoff y hyK, hgoff y' hyK'] at h)
  refine ⟨L', T', g, ⟨inferInstance, hT'o, fun c => ρ ∘ h c, r, s, hemb, hgs, hor,
    fun c x => ?_, fun c x => ?_, eq_univ_of_forall fun y => ?_, hdet, fun c y t u θ hy => ?_,
    fun c c' t t' w w' h => hhinj c c' t t' w w' (hρinj _ (hhK c _) _ (hhK c' _) h),
    fun c t => ?_⟩, hL'e, fun c x => ?_, fun x hx x' hx' hσx => by rw [hgV x (hKV hx), hσx, hρ]⟩
  · obtain ⟨z, hz, e'⟩ := hhK c x
    exact ((e' ▸ (hρsm z (hKV hz)).1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ρ (h c x))).comp x (hhs c x)
  · obtain ⟨z, hz, e'⟩ := hhK c x
    exact ((e' ▸ (hρsm z (hKV hz)).2 :
      (Manifold.sphereOrientation 3).PreservesAt o ρ (h c x))).comp (hho c x)
      ((e' ▸ (hρsm z (hKV hz)).1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ρ (h c x)).mdifferentiableAt
        (by simp)) ((hhs c).mdifferentiableAt (by simp))
  · by_cases hyK : y ∈ e '' K
    · obtain ⟨z, hz, rfl⟩ := hyK
      rcases (hcov ▸ mem_univ (stereoInv z) : stereoInv z ∈ _) with ⟨⟨y₁, hy₁⟩, e'⟩ | hh
      · obtain ⟨x, hx, rfl⟩ : y₁ ∈ stereoInv '' K := by
          by_contra hn
          exact hn ((hid _ hn).symm.trans e' ▸ mem_image_of_mem _ hz)
        exact Or.inl ⟨⟨e x, (hmemc x (hKV hx)).2 hy₁⟩, (hgV x (hKV hx)).trans
          ((congrArg ρ e').trans (hρ z))⟩
      · obtain ⟨c, x, e'⟩ := mem_iUnion.1 hh
        exact Or.inr (mem_iUnion.2 ⟨c, x, (congrArg ρ e').trans (hρ z)⟩)
    · refine Or.inl ⟨⟨y, ?_⟩, hgoff y hyK⟩
      rw [Knot.Link.mem_complement]
      intro c t e'
      obtain ⟨z, hz, ez⟩ := hLK c t
      exact hyK ⟨z, hz, by rw [← e', hL'e, Knot.stereoInv_injective ez]⟩
  · obtain ⟨z, hz, ez⟩ := hTmem c ((q c : ℝ) * θ + (s c : ℝ) * t,
      Complex.exp ((u : ℂ) + (((p c : ℝ) * θ + (r c : ℝ) * t : ℝ) : ℂ) * Complex.I))
    rw [hT', comp_apply, ez, hρ] at hy
    have hc := hy ▸ y.2
    show g y = ρ (h c _)
    rw [hy, hgV z (hKV hz), hglue c ⟨_, (hmemc z (hKV hz)).1 hc⟩ t u θ ez.symm]
  · rintro ⟨⟨y, hy⟩, e'⟩
    change g y = ρ (h c (t, 0)) at e'
    obtain ⟨z, hz, ez⟩ := hhK c (t, 0)
    by_cases hyK : y ∈ e '' K
    · obtain ⟨x, hx, rfl⟩ := hyK
      rw [hgV x (hKV hx)] at e'
      exact hcore c t ⟨⟨_, (hmemc x (hKV hx)).1 hy⟩, hρinj _
        (hσK _ ((hmemc x (hKV hx)).1 hy) (mem_image_of_mem _ hx)) _ (hhK c _) e'⟩
    · rw [hgoff y hyK, ← ez, hρ] at e'
      exact hyK ⟨z, hz, e'.symm⟩
  · obtain ⟨z, hz, ez⟩ := hTmem c x
    exact ⟨z, hz, by rw [hT', comp_apply, ez, hρ]⟩

end FieldTheoryResults.Orbifold

end
