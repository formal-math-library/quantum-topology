/-
Events of moving surface-knots from coordinates in which the projection is a local model.
-/
import Canon.Lemmas.Checks.Roseman.Spheres
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Events in coordinates

An event of a moving surface-knot is given by maps from the local model to the surface and to
three-space.  It is enough to have coordinates in the other direction: functions on three-space
and on the sheets in which the moving projection is the model.

## Main results

* `Checks.Roseman.exists_inverse`: the inverse function theorem with a parameter.
* `Checks.Roseman.IsSpheres.hasEvent`: events of surface-knots made of spheres.
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SurfaceKnot Module

namespace Checks.Roseman

/-- The inverse function theorem for a function with a real parameter. -/
theorem exists_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ × E → F} {s : ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f (s, x)) (hd : Function.Bijective (fderiv ℝ (fun y => f (s, y)) x)) :
    ∃ g : ℝ × F → E, ContDiffAt ℝ ∞ g (s, f (s, x)) ∧ g (s, f (s, x)) = x ∧
      (∀ᶠ p in 𝓝 (s, x), g (p.1, f p) = p.2) ∧ ∀ᶠ q in 𝓝 (s, f (s, x)), f (q.1, g q) = q.2 := by
  set D := fderiv ℝ f (s, x)
  have hD : HasFDerivAt f D (s, x) := (hf.differentiableAt (by simp)).hasFDerivAt
  have hA : ∀ v, fderiv ℝ (fun y => f (s, y)) x v = D (0, v) := fun v => by
    have h1 := hD.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    rw [show (fun y => f (s, y)) = f ∘ Prod.mk s from rfl, h1.fderiv]
    simp
  set G : ℝ × E → ℝ × F := fun p => (p.1, f p)
  have hG : ContDiffAt ℝ ∞ G (s, x) := contDiffAt_fst.prodMk hf
  set T : ℝ × E →L[ℝ] ℝ × F := (ContinuousLinearMap.fst ℝ ℝ E).prod D
  have hT : HasFDerivAt G T (s, x) := hasFDerivAt_fst.prodMk hD
  have hsplit : ∀ p : ℝ × E, D p = D (p.1, 0) + D (0, p.2) := fun p => by
    rw [← map_add]; simp
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun p hp => by
    have h1 : p.1 = 0 := congrArg Prod.fst hp
    have h2 : D p = 0 := congrArg Prod.snd hp
    rw [hsplit, h1, show ((0 : ℝ), (0 : E)) = 0 from rfl, map_zero, zero_add, ← hA] at h2
    exact Prod.ext h1 (hd.1 (h2.trans (map_zero _).symm))
  have hsurj : Function.Surjective T := fun q => by
    obtain ⟨v, hv⟩ := hd.2 (q.2 - D (q.1, 0))
    refine ⟨(q.1, v), Prod.ext rfl ?_⟩
    show D (q.1, v) = q.2
    rw [hsplit, ← hA]
    simp [hv]
  set e : (ℝ × E) ≃L[ℝ] ℝ × F := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  have he : HasFDerivAt G (e : ℝ × E →L[ℝ] ℝ × F) (s, x) := hT.congr_fderiv (by ext <;> rfl)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set H := hG.toOpenPartialHomeomorph G he hn with hH
  have hsm : ContDiffAt ℝ ∞ H.symm (G (s, x)) := hG.to_localInverse he hn
  have hsrc : (s, x) ∈ H.source := hG.mem_toOpenPartialHomeomorph_source he hn
  have htgt : G (s, x) ∈ H.target := hG.image_mem_toOpenPartialHomeomorph_target he hn
  refine ⟨fun q => (H.symm q).2, contDiffAt_snd.comp _ hsm, ?_, ?_, ?_⟩
  · exact congrArg Prod.snd (H.left_inv hsrc)
  · filter_upwards [H.open_source.mem_nhds hsrc] with p hp
    exact congrArg Prod.snd (H.left_inv hp)
  · filter_upwards [H.open_target.mem_nhds htgt] with q hq
    have h1 := H.right_inv hq
    have h2 : (H.symm q).1 = q.1 := congrArg Prod.fst h1
    have h3 : f (H.symm q) = q.2 := congrArg Prod.snd h1
    rw [← h2]
    exact h3

/-- A map with a left inverse near a point has an injective derivative there. -/
theorem injective_fderiv_of_left_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : Function.Injective (fderiv ℝ f x) := fun u v huv => by
  have e : g ∘ f =ᶠ[𝓝 x] id := h
  have e1 := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hg hf, fderiv_id] at e1
  exact (DFunLike.congr_fun e1 u).symm.trans
    ((congrArg (fderiv ℝ g (f x)) huv).trans (DFunLike.congr_fun e1 v))

/-- A vector in the kernel of the differential is in the kernel of those of the coordinates. -/
theorem apply_eq_zero_of_fderiv_eq_zero {m : ℕ} {f : E3 → EuclideanSpace ℝ (Fin m)} {x v : E3}
    (hf : DifferentiableAt ℝ f x) (h0 : fderiv ℝ f x v = 0) {i : Fin m} {D : E3 →L[ℝ] ℝ}
    (h : HasFDerivAt (fun q => f q i) D x) : D v = 0 := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hf.hasFDerivAt
  have h2 := DFunLike.congr_fun (h.unique h1) v
  rw [h2, ContinuousLinearMap.comp_apply, h0, map_zero]

/-- A coordinate of three-space is its own derivative. -/
theorem hasFDerivAt_coord (x : E3) (i : Fin 3) :
    HasFDerivAt (fun v : E3 => v i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- The derivative of a product where the first factor is zero. -/
theorem hasFDerivAt_mul_of_eq_zero {x : E3} {f m : E3 → ℝ} {D : E3 →L[ℝ] ℝ}
    (hf : HasFDerivAt f D x) (hx : f x = 0) (hm : DifferentiableAt ℝ m x) :
    HasFDerivAt (fun q => f q * m q) (m x • D) x :=
  (hf.fun_mul hm.hasFDerivAt).congr_fderiv (by simp [hx])

/-- The derivative of a multiple of a coordinate where this is zero. -/
theorem hasFDerivAt_coord_mul {x : E3} {i : Fin 3} (hx : x i = 0) {m : E3 → ℝ}
    (hm : DifferentiableAt ℝ m x) :
    HasFDerivAt (fun q : E3 => q i * m q) (m x • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  hasFDerivAt_mul_of_eq_zero (hasFDerivAt_coord x i) hx hm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- **Events in coordinates.**  The surface-knots `K s` are made of spheres, the projections being
`g s i`.  They have an event when there are coordinates `Ψ` of three-space and `χ i` on the sheets,
regular at the event, in which the moving projection is the local model. -/
theorem IsSpheres.hasEvent {n : ℕ} {pt : M → E3} {c : M → Fin n} (h : IsSpheres pt c)
    {K : ℝ → SurfaceKnot M} {g : ℝ → Fin n → E3 → E3}
    (hK : ∀ s a, (K s).shadow a = g s (c a) (pt a))
    (hg : ∀ i, Continuous fun p : ℝ × E3 => g p.1 i p.2)
    {T : RosemanMoveType} {x : E3} {a : Fin T.numSheets → M} (ha : Function.Injective a)
    (hx : ∀ b, (K (1 / 2)).shadow b = x ↔ ∃ i, a i = b)
    {τ : ℝ → ℝ} (hτ0 : τ (1 / 2) = 0) (hτ : ContDiffAt ℝ ∞ τ (1 / 2))
    (hτ' : deriv τ (1 / 2) ≠ 0) {Ψ : ℝ × E3 → E3} (hΨ : ContDiffAt ℝ ∞ Ψ (1 / 2, x))
    (hΨ0 : Ψ (1 / 2, x) = 0)
    (hΨ' : ∀ v, fderiv ℝ (fun q => Ψ (1 / 2, q)) x v = 0 → v = 0)
    {χ : Fin T.numSheets → ℝ × E3 → E2} (hχ : ∀ i, ContDiffAt ℝ ∞ (χ i) (1 / 2, pt (a i)))
    (hχ0 : ∀ i, χ i (1 / 2, pt (a i)) = 0)
    (hχ' : ∀ i v, ⟪pt (a i), v⟫ = 0 → fderiv ℝ (fun q => χ i (1 / 2, q)) (pt (a i)) v = 0 → v = 0)
    (hm : ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), pt (a i)), ‖p.2‖ = 1 →
      Ψ (p.1, g p.1 (c (a i)) p.2) = T.model i (τ p.1) (χ i p)) : HasEvent K T x := by
  have hbij3 : Function.Bijective (fderiv ℝ (fun q => Ψ (1 / 2, q)) x) :=
    have hinj := (injective_iff_map_eq_zero _).2 hΨ'
    ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (fun q => Ψ (1 / 2, q)) x : E3 →ₗ[ℝ] E3)) hinj⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦl, hΦr⟩ := exists_inverse hΨ hbij3
  rw [hΨ0] at hΦ hΦ0 hΦr
  -- the sheets
  have hsheet : ∀ i, ∃ φ : ℝ × E2 → M, φ (1 / 2, 0) = a i ∧
      ContMDiffAt (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) (𝓡 2) ∞ φ (1 / 2, 0) ∧
      Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (fun p => φ (1 / 2, p)) 0) ∧
      ∀ᶠ sp in 𝓝 ((1 / 2 : ℝ), (0 : E2)), χ i (sp.1, pt (φ sp)) = sp.2 := by
    intro i
    set e := extChartAt (𝓡 2) (a i) with he
    set z := e (a i) with hz
    have hez : e.symm z = a i := extChartAt_to_inv (a i)
    have hPs : ContDiffAt ℝ ∞ (pt ∘ e.symm) z := h.contDiffAt_chart (a i)
    have hPz : (pt ∘ e.symm) z = pt (a i) := congrArg pt hez
    set f : ℝ × E2 → E2 := fun p => χ i (p.1, (pt ∘ e.symm) p.2) with hf
    have hfs : ContDiffAt ℝ ∞ f (1 / 2, z) := by
      refine ContDiffAt.comp (g := χ i) (1 / 2, z) (by rw [hPz]; exact hχ i)
        (contDiffAt_fst.prodMk
          (ContDiffAt.comp (g := pt ∘ e.symm) (f := Prod.snd) (1 / 2, z) hPs contDiffAt_snd))
    have hfz : f (1 / 2, z) = 0 := by rw [hf]; simp only [hPz]; exact hχ0 i
    have hχd : DifferentiableAt ℝ (fun q => χ i (1 / 2, q)) (pt (a i)) :=
      ((hχ i).comp (pt (a i)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hfd : fderiv ℝ (fun y => f (1 / 2, y)) z =
        (fderiv ℝ (fun q => χ i (1 / 2, q)) (pt (a i))).comp (dpt pt (a i)) := by
      have h5 := hχd.hasFDerivAt
      rw [← hPz] at h5
      have h6 := (h5.comp z (h.hasFDerivAt_chart (a i))).fderiv
      rw [hPz] at h6
      exact h6
    have hinj : Function.Injective (fderiv ℝ (fun y => f (1 / 2, y)) z) :=
      (injective_iff_map_eq_zero _).2 fun v hv => h.dpt_injective (a i) <| by
        rw [hfd] at hv
        rw [hχ' i _ (h.inner_dpt (a i) v) hv, map_zero]
    obtain ⟨g', hg', hg0, -, hgr⟩ := exists_inverse hfs ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (fun y => f (1 / 2, y)) z : E2 →ₗ[ℝ] E2)) hinj⟩
    rw [hfz] at hg' hg0 hgr
    have hsm : ContMDiffAt (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) (𝓡 2) ∞
        (fun p => e.symm (g' p)) (1 / 2, 0) := by
      have h5 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm (g' (1 / 2, 0)) := by
        rw [hg0]
        exact (contMDiffOn_extChartAt_symm (a i)).contMDiffAt
          ((isOpen_extChartAt_target (a i)).mem_nhds (mem_extChartAt_target (a i)))
      exact h5.comp (1 / 2, 0) hg'.contMDiffAt
    have h0 : e.symm (g' (1 / 2, 0)) = a i := by rw [hg0, hez]
    refine ⟨fun p => e.symm (g' p), h0, hsm, ?_, hgr⟩
    have hin : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) => ((1 / 2 : ℝ), p)) 0 :=
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    have hd1 : MDifferentiableAt (𝓡 2) (𝓡 2) (fun p : E2 => e.symm (g' (1 / 2, p))) 0 :=
      (hsm.comp 0 hin).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt (𝓡 2) (𝓡 2) (fun b => χ i (1 / 2, pt b))
        (e.symm (g' (1 / 2, 0))) := by
      rw [h0]
      exact hχd.mdifferentiableAt.comp (a i) ((h.contMDiff (a i)).mdifferentiableAt (by simp))
    have hcomp : (fun b => χ i (1 / 2, pt b)) ∘ (fun p : E2 => e.symm (g' (1 / 2, p))) =ᶠ[𝓝 0]
        id := hin.continuousAt.tendsto.eventually hgr
    have hid := mfderiv_comp (0 : E2) hd2 hd1
    rw [hcomp.mfderiv_eq, mfderiv_id] at hid
    have hinj2 : Function.Injective
        (mfderiv (𝓡 2) (𝓡 2) (fun p : E2 => e.symm (g' (1 / 2, p))) 0) := fun u w huw =>
      (DFunLike.congr_fun hid u).trans ((congrArg _ huw).trans (DFunLike.congr_fun hid w).symm)
    have hsurj : ∀ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        Function.Injective A → Function.Surjective A := fun A hA =>
      (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hA
    exact ⟨hinj2, hsurj _ hinj2⟩
  choose φ h1 h2 h3 h4 using hsheet
  refine ⟨a, τ, φ, Φ, ha, hx, hτ0, hτ, hτ', hΦ0, hΦ, ?_, fun i => ⟨h1 i, h2 i, h3 i, ?_⟩⟩
  · have hin : ContDiffAt ℝ ∞ (fun q : E3 => ((1 / 2 : ℝ), q)) 0 :=
      contDiffAt_const.prodMk contDiffAt_id
    have hinj := injective_fderiv_of_left_inverse
      ((hΦ.comp 0 hin).differentiableAt (by simp)) (g := fun q => Ψ (1 / 2, q)) (by
        show DifferentiableAt ℝ (fun q => Ψ (1 / 2, q)) (Φ (1 / 2, 0))
        rw [hΦ0]
        exact (hΨ.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
      (hin.continuousAt.tendsto.eventually hΦr)
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (fun q => Φ (1 / 2, q)) 0 : E3 →ₗ[ℝ] E3)) hinj⟩
  · have hφc : Tendsto (φ i) (𝓝 (1 / 2, 0)) (𝓝 (a i)) := by
      have := (h2 i).continuousAt.tendsto
      rwa [h1 i] at this
    have hpc : Tendsto (fun sp : ℝ × E2 => (sp.1, pt (φ i sp))) (𝓝 (1 / 2, 0))
        (𝓝 (1 / 2, pt (a i))) :=
      continuous_fst.continuousAt.tendsto.prodMk_nhds
        ((h.contMDiff.continuous.tendsto (a i)).comp hφc)
    have hgx : g (1 / 2) (c (a i)) (pt (a i)) = x := by rw [← hK, hx]; exact ⟨i, rfl⟩
    have hgc : Tendsto (fun sp : ℝ × E2 => (sp.1, g sp.1 (c (a i)) (pt (φ i sp))))
        (𝓝 (1 / 2, 0)) (𝓝 (1 / 2, x)) := by
      refine continuous_fst.continuousAt.tendsto.prodMk_nhds ?_
      have := ((hg (c (a i))).tendsto (1 / 2, pt (a i))).comp hpc
      rwa [hgx] at this
    filter_upwards [h4 i, hpc.eventually (hm i), hgc.eventually hΦl,
      hφc.eventually (h.eventually_eq (a i))] with sp e1 e2 e3 e4
    rw [hK, e4]
    rw [← e3, e2 (h.norm_eq _), e1]

end Checks.Roseman

end
