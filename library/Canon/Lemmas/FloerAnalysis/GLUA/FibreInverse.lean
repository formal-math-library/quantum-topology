/-
Inverting a family of local coordinates on a manifold.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Inverting a family of coordinates

A smooth `F (p, z)` with values in the model space whose derivative in `z` is invertible is, near
each point, a family of coordinates.  Where `(p, z) ↦ (p, F (p, z))` is injective the families of
inverse charts fit together to one smooth map.

## Main results

* `FloerAnalysis.GLUA.exists_local_fibreInverse`: a local smooth inverse.
* `FloerAnalysis.GLUA.exists_fibreInverse`: the inverse on an open set of injectivity.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FloerAnalysis.GLUA

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : B × X → E} {O : Set (B × X)}

/-- The derivative of `z ↦ F (p, z)` at `z`, as an endomorphism of the model space. -/
def sliceDeriv (F : B × X → E) (q : B × X) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => F (q.1, z)) q.2

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A slice of a smooth map is smooth. -/
theorem contMDiffAt_slice (hO : IsOpen O)
    (hF : ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F O) {q : B × X} (hq : q ∈ O) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z => F (q.1, z)) q.2 :=
  (hF.contMDiffAt (hO.mem_nhds hq)).comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)

omit [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- If near `(p, z)` a differentiable `Λ` gives `z` back from `(p, F (p, z))`, then the derivative
of `F` in `z` is bijective there. -/
theorem bijective_sliceDeriv_of_leftInverse (hO : IsOpen O)
    (hF : ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F O) {q : B × X} (hq : q ∈ O)
    {Λ : B × E → X} (hΛ : MDifferentiableAt 𝓘(ℝ, B × E) 𝓘(ℝ, E) Λ (q.1, F q))
    (hleft : ∀ᶠ z in 𝓝 q.2, Λ (q.1, F (q.1, z)) = z) :
    Function.Bijective (sliceDeriv F q) := by
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => F (q.1, z)) q.2 :=
    (contMDiffAt_slice hO hF hq).mdifferentiableAt (by simp)
  have hk : ContDiff ℝ 1 (fun v : E => (q.1, v)) := contDiff_const.prodMk contDiff_id
  have hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v => Λ (q.1, v)) (F q) :=
    MDifferentiableAt.comp (f := fun v : E => (q.1, v)) (F q) hΛ
      (hk.differentiable one_ne_zero (F q)).mdifferentiableAt
  have hcomp := mfderiv_comp q.2 (g := fun v => Λ (q.1, v)) (f := fun z => F (q.1, z)) hg hf
  have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((fun v => Λ (q.1, v)) ∘ fun z => F (q.1, z)) q.2 =
      ContinuousLinearMap.id ℝ E := by
    have h1 : ((fun v => Λ (q.1, v)) ∘ fun z => F (q.1, z)) =ᶠ[𝓝 q.2] id := hleft
    rw [h1.mfderiv_eq, mfderiv_id]
    rfl
  have hinj : Function.Injective (sliceDeriv F q) := by
    intro v w hvw
    set L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v => Λ (q.1, v)) (F q)
    have h2 : ∀ v : E, v = L (sliceDeriv F q v) := fun v =>
      (DFunLike.congr_fun (hid.symm.trans hcomp) v : v = L (sliceDeriv F q v))
    exact (h2 v).trans ((congrArg L hvw).trans (h2 w).symm)
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (sliceDeriv F q).toLinearMap) hinj⟩

/-- Near a point where the derivative of `F` in `z` is bijective, `(p, z) ↦ (p, F (p, z))` is
injective, has images that are neighbourhoods, and has a smooth inverse. -/
theorem exists_local_fibreInverse (hO : IsOpen O)
    (hF : ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F O) {q₀ : B × X} (hq₀ : q₀ ∈ O)
    (hbij : Function.Bijective (sliceDeriv F q₀)) :
    ∃ U : Set (B × X), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ O ∧ InjOn (fun q => (q.1, F q)) U ∧
      (∀ q ∈ U, Function.Bijective (sliceDeriv F q)) ∧
      (fun q => (q.1, F q)) '' U ∈ 𝓝 (q₀.1, F q₀) ∧
      ∃ Λ : B × E → X, ContMDiffAt 𝓘(ℝ, B × E) 𝓘(ℝ, E) ∞ Λ (q₀.1, F q₀) ∧
        ∀ q ∈ U, Λ (q.1, F q) = q.2 := by
  set φ := extChartAt 𝓘(ℝ, E) q₀.2 with hφ
  set e₀ := φ q₀.2 with he₀
  set a₀ : B × E := (q₀.1, e₀) with ha₀
  have hz₀ : φ.symm e₀ = q₀.2 := extChartAt_to_inv q₀.2
  have hfstC : ContMDiffAt 𝓘(ℝ, B × E) 𝓘(ℝ, B) ∞ Prod.fst a₀ :=
    contDiffAt_fst.contMDiffAt
  have hsndC : ContMDiffAt 𝓘(ℝ, B × E) 𝓘(ℝ, E) ∞ Prod.snd a₀ :=
    contDiffAt_snd.contMDiffAt
  have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm e₀ :=
    (contMDiffOn_extChartAt_symm q₀.2).contMDiffAt (extChartAt_target_mem_nhds q₀.2)
  have hk : ContMDiffAt 𝓘(ℝ, B × E) (𝓘(ℝ, B).prod 𝓘(ℝ, E)) ∞
      (fun a : B × E => (a.1, φ.symm a.2)) a₀ :=
    hfstC.prodMk (hsymm.comp a₀ hsndC)
  have hk₀ : (a₀.1, φ.symm a₀.2) = q₀ := Prod.ext rfl hz₀
  set H : B × E → B × E := fun a => (a.1, F (a.1, φ.symm a.2)) with hH
  have hFk : ContDiffAt ℝ ∞ (fun a : B × E => F (a.1, φ.symm a.2)) a₀ :=
    contMDiffAt_iff_contDiffAt.1
      ((hk₀.symm ▸ hF.contMDiffAt (hO.mem_nhds hq₀)).comp a₀ hk)
  have hHc : ContDiffAt ℝ ∞ H a₀ := contDiffAt_fst.prodMk hFk
  set M := fderiv ℝ (fun a : B × E => F (a.1, φ.symm a.2)) a₀ with hM
  have hMd : HasFDerivAt (fun a : B × E => F (a.1, φ.symm a.2)) M a₀ :=
    (hFk.differentiableAt (by simp)).hasFDerivAt
  have hHd : HasFDerivAt H ((ContinuousLinearMap.fst ℝ B E).prod M) a₀ :=
    (hasFDerivAt_fst).prodMk hMd
  have hslice : ∀ b : E, M (0, b) = sliceDeriv F q₀ b := fun b => by
    have h1 : HasFDerivAt (fun e : E => F (q₀.1, φ.symm e))
        (M.comp (ContinuousLinearMap.inr ℝ B E)) e₀ :=
      hMd.comp (f := fun e : E => (q₀.1, e)) e₀
        ((hasFDerivAt_const q₀.1 e₀).prodMk (hasFDerivAt_id e₀))
    have h2 : sliceDeriv F q₀ = fderiv ℝ (fun e : E => F (q₀.1, φ.symm e)) e₀ := by
      rw [sliceDeriv, ((contMDiffAt_slice hO hF hq₀).mdifferentiableAt (by simp)).mfderiv,
        ModelWithCorners.range_eq_univ, fderivWithin_univ]
      rfl
    rw [h2, h1.fderiv]
    rfl
  have hLinj : Function.Injective ((ContinuousLinearMap.fst ℝ B E).prod M).toLinearMap :=
    LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => by
      obtain ⟨a, b⟩ := v
      have ha : a = 0 := congrArg Prod.fst hv
      subst ha
      have h2 : sliceDeriv F q₀ b = 0 := (hslice b).symm.trans (congrArg Prod.snd hv)
      rw [hbij.1 (h2.trans (map_zero _).symm)]
      rfl)
  set L : (B × E) ≃L[ℝ] B × E :=
    (LinearEquiv.ofInjectiveEndo _ hLinj).toContinuousLinearEquiv with hL
  have hHd' : HasFDerivAt H (L : B × E →L[ℝ] B × E) a₀ := by
    refine hHd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hL]
  have htop : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := hHc.toOpenPartialHomeomorph H hHd' htop with he
  have hecoe : ∀ a, e a = H a := fun a =>
    congrFun (hHc.toOpenPartialHomeomorph_coe hHd' htop) a
  have hesrc : a₀ ∈ e.source := hHc.mem_toOpenPartialHomeomorph_source hHd' htop
  have hes : ContDiffAt ℝ ∞ e.symm (H a₀) := by
    refine e.contDiffAt_symm ?_ (f₀' := L) ?_ ?_
    · rw [← hecoe]; exact e.map_source hesrc
    · rw [← hecoe, e.left_inv hesrc, funext hecoe]; exact hHd'
    · rw [← hecoe, e.left_inv hesrc, funext hecoe]; exact hHc
  have hH₀ : H a₀ = (q₀.1, F q₀) := by simp only [hH, hk₀]; rfl
  set Λ : B × E → X := fun y => φ.symm (e.symm y).2 with hΛ
  have hΛs : ContMDiffAt 𝓘(ℝ, B × E) 𝓘(ℝ, E) ∞ Λ (q₀.1, F q₀) := by
    rw [← hH₀]
    have h3 : ContMDiffAt 𝓘(ℝ, B × E) 𝓘(ℝ, E) ∞ (fun y => (e.symm y).2) (H a₀) :=
      (contDiffAt_snd.comp (H a₀) hes).contMDiffAt
    have hpt : (e.symm (H a₀)).2 = e₀ := by rw [← hecoe, e.left_inv hesrc]
    exact (hpt.symm ▸ hsymm).comp (H a₀) h3
  have hchart : ContinuousOn (fun q : B × X => (q.1, φ q.2)) (univ ×ˢ φ.source) :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt q₀.2).comp continuous_snd.continuousOn fun q hq => hq.2)
  set U₁ : Set (B × X) :=
    (univ ×ˢ φ.source ∩ (fun q : B × X => (q.1, φ q.2)) ⁻¹' e.source) ∩ O with hU₁
  have hU₁o : IsOpen U₁ :=
    (hchart.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_source q₀.2))
      e.open_source).inter hO
  have hq₁ : q₀ ∈ U₁ := ⟨⟨⟨trivial, mem_extChartAt_source q₀.2⟩, hesrc⟩, hq₀⟩
  have hleft : ∀ q ∈ U₁, Λ (q.1, F q) = q.2 := fun q hq => by
    have h4 : H (q.1, φ q.2) = (q.1, F q) := by
      simp only [hH, φ.left_inv hq.1.1.2]
    simp only [hΛ]
    rw [← h4, ← hecoe, e.left_inv hq.1.2, φ.left_inv hq.1.1.2]
  obtain ⟨U₂, hU₂, hU₂o, hq₂⟩ := eventually_nhds_iff.1
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (hΛs.of_le (WithTop.coe_le_coe.2 le_top)))
  set U : Set (B × X) := U₁ ∩ (fun q => (q.1, F q)) ⁻¹' U₂ with hU
  have hUo : IsOpen U :=
    (continuous_fst.continuousOn.prodMk
      (hF.continuousOn.mono fun q hq => hq.2)).isOpen_inter_preimage hU₁o hU₂o
  have hUq : q₀ ∈ U := ⟨hq₁, hq₂⟩
  refine ⟨U, hUo, hUq, fun q hq => hq.1.2, fun q hq q' hq' h => ?_, fun q hq => ?_, ?_, Λ, hΛs,
    fun q hq => hleft q hq.1⟩
  · refine Prod.ext (congrArg Prod.fst h :) ?_
    rw [← hleft q hq.1, ← hleft q' hq'.1]
    exact congrArg Λ h
  · refine bijective_sliceDeriv_of_leftInverse hO hF hq.1.2
      ((hU₂ _ hq.2).mdifferentiableAt one_ne_zero) ?_
    filter_upwards [(Continuous.prodMk_right q.1).continuousAt.preimage_mem_nhds
      (hU₁o.mem_nhds hq.1)] with z hz
    exact hleft (q.1, z) hz
  · set S : Set (B × E) := e.source ∩ ((univ ×ˢ φ.target) ∩ (fun a => (a.1, φ.symm a.2)) ⁻¹' U)
      with hS
    have hk' : ContinuousOn (fun a : B × E => (a.1, φ.symm a.2)) (univ ×ˢ φ.target) :=
      continuous_fst.continuousOn.prodMk
        ((continuousOn_extChartAt_symm q₀.2).comp continuous_snd.continuousOn fun a ha => ha.2)
    have hSo : IsOpen S :=
      e.open_source.inter (hk'.isOpen_inter_preimage
        (isOpen_univ.prod (isOpen_extChartAt_target q₀.2)) hUo)
    have hSa : a₀ ∈ S :=
      ⟨hesrc, ⟨trivial, mem_extChartAt_target q₀.2⟩, by show (a₀.1, φ.symm a₀.2) ∈ U; rwa [hk₀]⟩
    refine mem_of_superset ((e.isOpen_image_of_subset_source hSo inter_subset_left).mem_nhds
      ⟨a₀, hSa, (hecoe a₀).trans hH₀⟩) ?_
    rintro y ⟨a, ha, rfl⟩
    exact ⟨(a.1, φ.symm a.2), ha.2.2, (hecoe a).symm⟩

/-- On an open set where `(p, z) ↦ (p, F (p, z))` is injective and the derivative in `z` is
bijective, the inverse is smooth on the open image. -/
theorem exists_fibreInverse [Nonempty X]
    (hF : ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F O) {N : Set (B × X)} (hN : IsOpen N)
    (hNO : N ⊆ O) (hinj : InjOn (fun q => (q.1, F q)) N)
    (hbij : ∀ q ∈ N, Function.Bijective (sliceDeriv F q)) :
    (∀ N' ⊆ N, IsOpen N' → IsOpen ((fun q => (q.1, F q)) '' N')) ∧
      ∃ Φ : B × E → X, (∀ q ∈ N, Φ (q.1, F q) = q.2) ∧
        ContMDiffOn 𝓘(ℝ, B × E) 𝓘(ℝ, E) ∞ Φ ((fun q => (q.1, F q)) '' N) := by
  classical
  set G : B × X → B × E := fun q => (q.1, F q) with hG
  have himg : ∀ N' ⊆ N, IsOpen N' → IsOpen (G '' N') := by
    intro N' hN' hN'o
    refine isOpen_iff_mem_nhds.2 ?_
    rintro y ⟨q, hq, rfl⟩
    obtain ⟨U, -, -, hUN, -, -, himU, -⟩ :=
      exists_local_fibreInverse (O := N') hN'o (hF.mono (hN'.trans hNO)) hq (hbij q (hN' hq))
    exact mem_of_superset himU (image_mono hUN)
  refine ⟨himg, fun y => Function.invFunOn G N y |>.2, fun q hq => ?_, ?_⟩
  · exact congrArg Prod.snd (hinj.leftInvOn_invFunOn hq)
  · rintro y ⟨q, hq, rfl⟩
    obtain ⟨U, hUo, hqU, hUO, -, -, himU, Λ, hΛ, hleft⟩ :=
      exists_local_fibreInverse (O := N) hN (hF.mono hNO) hq (hbij q hq)
    refine (hΛ.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [himU] with y hy
    obtain ⟨q', hq', rfl⟩ := hy
    exact (congrArg Prod.snd (hinj.leftInvOn_invFunOn (hUO hq'))).trans (hleft q' hq').symm

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The fibre derivative of the inverse family is invertible. -/
theorem isInvertible_fibreDeriv {F : (ℝ × ℝ) × X → E} {O : Set ((ℝ × ℝ) × X)} (hO : IsOpen O)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F O)
    {Φ : (ℝ × ℝ) × E → X} {q : (ℝ × ℝ) × E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ q) (hq : (q.1, Φ q) ∈ O)
    (hright : ∀ᶠ v in 𝓝 q.2, F (q.1, Φ (q.1, v)) = v) :
    (GLUB.fibreDeriv Φ q).IsInvertible := by
  have hk : ContDiff ℝ 1 (fun v : E => (q.1, v)) := contDiff_const.prodMk contDiff_id
  have hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v => Φ (q.1, v)) q.2 :=
    MDifferentiableAt.comp (f := fun v : E => (q.1, v)) q.2 hΦ
      (hk.differentiable one_ne_zero q.2).mdifferentiableAt
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => F (q.1, z)) (Φ q) :=
    (contMDiffAt_slice hO hF hq).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp q.2 (g := fun z => F (q.1, z)) (f := fun v => Φ (q.1, v)) hf hg
  have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((fun z => F (q.1, z)) ∘ fun v => Φ (q.1, v)) q.2 =
      ContinuousLinearMap.id ℝ E := by
    have h1 : ((fun z => F (q.1, z)) ∘ fun v => Φ (q.1, v)) =ᶠ[𝓝 q.2] id := hright
    rw [h1.mfderiv_eq, mfderiv_id]
    rfl
  have hchain := mfderiv_comp q.2 (g := Φ) (f := fun v : E => (q.1, v))
    (show MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (q.1, q.2) from hΦ)
    (hk.differentiable one_ne_zero q.2).mdifferentiableAt
  have heq : GLUB.fibreDeriv Φ q = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v => Φ (q.1, v)) q.2 := by
    have h3 : fderiv ℝ (fun v : E => (q.1, v)) q.2 =
        (0 : E →L[ℝ] ℝ × ℝ).prod (ContinuousLinearMap.id ℝ E) :=
      ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).fderiv
    rw [mfderiv_eq_fderiv (f := fun v : E => (q.1, v)), h3] at hchain
    exact hchain.symm
  have hinj : Function.Injective (GLUB.fibreDeriv Φ q) := by
    intro v w hvw
    set L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => F (q.1, z)) (Φ q)
    set K : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v => Φ (q.1, v)) q.2
    rw [show GLUB.fibreDeriv Φ q = K from heq] at hvw
    have h2 : ∀ v : E, v = L (K v) := fun v =>
      (DFunLike.congr_fun (hid.symm.trans hcomp) v : v = L (K v))
    exact (h2 v).trans ((congrArg L hvw).trans (h2 w).symm)
  exact ⟨(LinearEquiv.ofInjectiveEndo (GLUB.fibreDeriv Φ q).toLinearMap
    hinj).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => by simp⟩

end FloerAnalysis.GLUA
