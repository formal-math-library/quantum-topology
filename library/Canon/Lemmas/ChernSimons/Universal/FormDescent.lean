/-
Basic forms on the total space of a smooth principal bundle.
-/
import Canon.Lemmas.ChernSimons.Universal.InvariantForms
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Manifold.SubmersionDescent

/-!
# Basic forms on a smooth principal bundle

A form on the total space of a smooth principal bundle is basic when it is invariant under the
right translations and its contractions with the velocities of the orbits vanish.  The velocities
of the orbits are all vectors killed by the projection, so a basic form is the pullback of exactly
one form on the base, which is smooth when the form is.

## Main results

* `PrincipalBundle.IsSmooth.exists_orbitVector_eq`: vertical vectors are velocities of orbits.
* `ChernSimons.Universal.exists_pullback_proj_eq`: descent of a basic form.
* `ChernSimons.Universal.eq_of_pullback_proj_eq`: uniqueness of the form on the base.
* `ChernSimons.Universal.chainIntegral_eq_of_basic_primitive`: forms on the base whose pullbacks
  differ by the derivative of a basic form have the same periods.
-/

open Bundle MulOpposite Set Manifold ChernSimons.Universal
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{u} G B} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]

namespace PrincipalBundle

/-- A tangent vector killed by the projection is the velocity of an orbit. -/
theorem IsSmooth.exists_orbitVector_eq [LieGroup I ∞ G] (hP : P.IsSmooth IB I IP) (p : P.E)
    (w : EP) (hw : mfderiv IP IB P.proj p w = 0) :
    ∃ ξ : GroupLieAlgebra I G, orbitVector I IP p ξ = w := by
  obtain ⟨t, hb, ht, hts, htsymm⟩ := hP.exists_trivialization (P.proj p)
  set s : B → P.E := fun y => t.toOpenPartialHomeomorph.symm (y, (1 : G)) with hs_def
  set h : P.E → G := fun q => (t q).2
  set r : P.E → P.E := fun q => s (P.proj q)
  have hp : p ∈ t.source := t.mem_source.2 hb
  have hfix : ∀ q ∈ t.source, op (h q) • r q = q := fun q hq => by
    have hq' : P.proj q ∈ t.baseSet := t.mem_source.1 hq
    refine (P.symm_mk_eq_smul ht hq' (h q)).symm.trans ?_
    exact t.symm_apply_mk_proj hq
  have hs : MDifferentiableAt IB IP s (P.proj p) :=
    (((htsymm.contMDiffAt (t.open_target.mem_nhds (t.mem_target.2 hb))).comp (P.proj p)
      (contMDiffAt_id.prodMk contMDiffAt_const))).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt IP I h p :=
    (contMDiff_snd.contMDiffAt.comp p
      (hts.contMDiffAt (t.open_source.mem_nhds hp))).mdifferentiableAt (by simp)
  have hproj : MDifferentiableAt IP IB P.proj p := hP.contMDiff_proj.mdifferentiableAt (by simp)
  have hr : MDifferentiableAt IP IP r p := hs.comp p hproj
  have hr0 : (mfderiv IP IP r p w : EP) = 0 := by
    refine (mfderiv_comp_apply p hs hproj w).trans ?_
    rw [hw]
    exact map_zero _
  have hA : ContMDiff (IP.prod I) IP ∞ (fun z : P.E × G ↦ op z.2 • z.1) := hP.contMDiff_smul
  have e1 := mfderiv_comp_apply_of_eq (g := fun z : P.E × G ↦ op z.2 • z.1)
    (f := fun q => (r q, h q)) p (hA.mdifferentiableAt (by simp)) (hr.prodMk hh) rfl w
  rw [mfderiv_prodMk hr hh] at e1
  have e2 := mfderiv_prod_eq_add_apply (I := IP) (I' := I) (I'' := IP)
    (f := fun z : P.E × G ↦ op z.2 • z.1) (p := (r p, h p))
    (v := ((mfderiv IP IP r p w : EP), (mfderiv IP I h p w : E)))
    (hA.mdifferentiableAt (by simp))
  have hid : mfderiv IP IP ((fun z : P.E × G ↦ op z.2 • z.1) ∘ fun q => (r q, h q)) p =
      ContinuousLinearMap.id ℝ EP := by
    have hev : ((fun z : P.E × G ↦ op z.2 • z.1) ∘ fun q => (r q, h q)) =ᶠ[𝓝 p] id :=
      Filter.eventuallyEq_of_mem (t.open_source.mem_nhds hp) hfix
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  rw [hid] at e1
  have e3 : w =
      @id EP (mfderiv IP IP (fun q : P.E ↦ op (h p) • q) (r p) (mfderiv IP IP r p w)) +
        @id EP (mfderiv I IP (fun z : G ↦ op z • r p) (h p) (mfderiv IP I h p w)) :=
    e1.trans e2
  refine ⟨mfderiv I I (fun z : G => (h p)⁻¹ * z) (h p) (mfderiv IP I h p w), ?_⟩
  have b1 : (fun z : G ↦ op z • r p) =
      (fun a : G ↦ op a • p) ∘ fun z : G ↦ (h p)⁻¹ * z := by
    funext z
    show op z • r p = op ((h p)⁻¹ * z) • p
    refine ((congrArg (op ((h p)⁻¹ * z) • ·) (hfix p hp).symm).trans ?_).symm
    show op ((h p)⁻¹ * z) • op (h p) • r p = op z • r p
    rw [smul_smul, ← op_mul, mul_inv_cancel_left]
  have b2 := mfderiv_comp_apply_of_eq (g := fun a : G ↦ op a • p)
    (f := fun z : G ↦ (h p)⁻¹ * z) (h p)
    ((hP.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
    (inv_mul_cancel (h p)) (mfderiv IP I h p w)
  rw [← b1] at b2
  refine (b2.symm.trans ?_)
  conv_rhs => rw [e3]
  rw [hr0]
  simp only [map_zero]
  exact (zero_add _).symm

end PrincipalBundle

namespace ChernSimons.Universal

variable [LieGroup I ∞ G] [FiniteDimensional ℝ EB] {k : ℕ}

/-- **A basic form descends.** A smooth invariant form whose contractions with the velocities of
the orbits vanish is the pullback of a smooth form on the base. -/
theorem exists_pullback_proj_eq (hP : P.IsSmooth IB I IP)
    {α : (p : P.E) → TangentSpace IP p [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hα : IsSmoothForm IP α)
    (hinv : IsInvariantForm G IP α) (hhor : ∀ X : GroupLieAlgebra I G, interiorProduct I IP X α = 0) :
    ∃ Ω : (b : B) → TangentSpace IB b [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      IsSmoothForm IB Ω ∧ pullback IP IB P.proj Ω = α := by
  have hor : ∀ p (v : Fin (k + 1) → TangentSpace IP p),
      (∃ i, mfderiv IP IB P.proj p (v i) = 0) → α p v = 0 := by
    rintro p v ⟨i, hi⟩
    obtain ⟨ξ, hξ⟩ := hP.exists_orbitVector_eq p (v i) hi
    set f := (show EP [⋀^Fin (k + 1)]→L[ℝ] ℝ from α p)
    set u : Fin (k + 1) → EP := fun j => v (Equiv.swap 0 i j)
    have hu : f u = 0 := by
      have h := congrArg (fun η : (p : P.E) → TangentSpace IP p [⋀^Fin k]→L[ℝ] ℝ =>
        (show EP [⋀^Fin k]→L[ℝ] ℝ from η p) (Matrix.vecTail u)) (hhor ξ)
      refine Eq.trans (congrArg f ?_) h
      show u = Matrix.vecCons (orbitVector I IP p ξ) (Matrix.vecTail u)
      rw [hξ]
      refine funext fun j => Fin.cases ?_ (fun j => rfl) j
      show v (Equiv.swap 0 i 0) = v i
      rw [Equiv.swap_apply_left]
    have h := f.toAlternatingMap.map_perm (v : Fin (k + 1) → EP) (Equiv.swap 0 i)
    rw [show (f.toAlternatingMap ((v : Fin (k + 1) → EP) ∘ Equiv.swap 0 i)) = 0 from hu] at h
    exact (smul_eq_zero_iff_eq _).1 h.symm
  obtain ⟨Ω, hΩ⟩ := exists_pullback_eq_of_basic (I := IB) (J := IP)
    (hP.contMDiff_proj.mdifferentiable (by simp)) P.surjective_proj hP.surjective_mfderiv_proj
    (α := α) hor fun a b hab => by
      obtain ⟨g, hg⟩ := P.exists_smul_eq hab
      exact ⟨fun q => op g • q,
        (contMDiff_translate hP.contMDiff_smul g).mdifferentiableAt (by simp), hg,
        Filter.Eventually.of_forall fun q => P.proj_smul _ q, congrFun (hinv g) a⟩
  refine ⟨Ω, isSmoothForm_of_pullback_section
    (fun p => hP.contMDiff_proj.mdifferentiableAt (by simp)) (fun b => ?_) (hΩ ▸ hα), hΩ⟩
  obtain ⟨p, rfl⟩ := P.surjective_proj b
  obtain ⟨U, s, hU, hb, hs, -, hsU⟩ := hP.exists_section p
  refine ⟨s, ?_, Filter.eventually_of_mem (hU.mem_nhds hb) hsU⟩
  filter_upwards [hU.mem_nhds hb] with y hy
  exact hs.contMDiffAt (hU.mem_nhds hy)

omit [LieGroup I ∞ G] [FiniteDimensional ℝ EB] in
/-- A form on the base is determined by its pullback to the total space. -/
theorem eq_of_pullback_proj_eq (hP : P.IsSmooth IB I IP)
    {Ω Ω' : (b : B) → TangentSpace IB b [⋀^Fin k]→L[ℝ] ℝ}
    (h : pullback IP IB P.proj Ω = pullback IP IB P.proj Ω') : Ω = Ω' := by
  refine sub_eq_zero.1 (eq_zero_of_pullback_eq_zero (I := IP) P.surjective_proj
    hP.surjective_mfderiv_proj ?_)
  funext p
  ext v
  exact sub_eq_zero.2 (congrFun (congrArg DFunLike.coe (congrFun h p)) v)

/-- Two forms on the base whose pullbacks differ by the derivative of a basic form have equal
integrals over every cycle. -/
theorem chainIntegral_eq_of_basic_primitive (hP : P.IsSmooth IB I IP)
    {β : (p : P.E) → TangentSpace IP p [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hβ : IsSmoothForm IP β)
    (hinv : IsInvariantForm G IP β)
    (hhor : ∀ X : GroupLieAlgebra I G, interiorProduct I IP X β = 0)
    {Ω η : (b : B) → TangentSpace IB b [⋀^Fin (k + 2)]→L[ℝ] ℝ} (hΩ : IsSmoothForm IB Ω)
    (hd : Manifold.extDeriv IP β = pullback IP IB P.proj η - pullback IP IB P.proj Ω)
    {z : SmoothSimplex IB B (k + 2) →₀ ℤ} (hz : chainBoundary (k + 1) z = 0) :
    chainIntegral IB Ω z = chainIntegral IB η z := by
  obtain ⟨σ, hσ, hσβ⟩ := exists_pullback_proj_eq hP hβ hinv hhor
  have hη : η = Ω + Manifold.extDeriv IB σ := by
    refine eq_of_pullback_proj_eq hP ?_
    rw [pullback_add, ← extDeriv_pullback hσ hP.contMDiff_proj, hσβ, hd, add_sub_cancel]
  rw [hη, chainIntegral_add hΩ hσ.extDeriv, chainIntegral_extDeriv hσ, hz, map_zero,
    add_zero]

end ChernSimons.Universal
