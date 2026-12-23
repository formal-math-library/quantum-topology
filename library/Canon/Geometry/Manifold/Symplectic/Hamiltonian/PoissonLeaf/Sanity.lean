import Canon.Geometry.Manifold.Symplectic.Hamiltonian.PoissonLeaf
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

namespace PoissonLeafSanity

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

/-- An alternating 2-form on the line `ℝ →L[ℝ] ℝ` vanishes. -/
theorem alt_real_eq_zero (w : (ℝ →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ) (a b : ℝ →L[ℝ] ℝ) :
    w ![a, b] = 0 := by
  have key : ∀ a : ℝ →L[ℝ] ℝ, a = a 1 • ContinuousLinearMap.id ℝ ℝ := fun a => by
    ext; simp
  have h : ![a, b] = Function.update (Function.update
      (fun _ : Fin 2 => ContinuousLinearMap.id ℝ ℝ) 0 (a 1 • ContinuousLinearMap.id ℝ ℝ)) 1
        (b 1 • ContinuousLinearMap.id ℝ ℝ) := by
    ext i : 1; fin_cases i
    · exact key _
    · exact key _
  rw [h, ContinuousAlternatingMap.map_update_smul, Function.update_comm (by decide),
    ContinuousAlternatingMap.map_update_smul]
  simp [w.map_eq_zero_of_eq (fun _ : Fin 2 => ContinuousLinearMap.id ℝ ℝ) (i := 0) (j := 1) rfl
    (by decide)]

theorem bivectorBracket_real_eq_zero (P : PoissonStructure 𝓘(ℝ, ℝ) ℝ) (f g : ℝ → ℝ) :
    bivectorBracket 𝓘(ℝ, ℝ) P.bivector f g = 0 :=
  funext fun x => alt_real_eq_zero (P.bivector x) _ _

/-- The Poisson bivector `∂x ∧ ∂y` on `ℝ²`. -/
def stdBivector : ((Fin 2 → ℝ) →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.apply ℝ ℝ (![1, 0] : Fin 2 → ℝ)).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin 2 → ℝ) →L[ℝ] ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.apply ℝ ℝ (![0, 1] : Fin 2 → ℝ))))

theorem stdBivector_apply (a b : (Fin 2 → ℝ) →L[ℝ] ℝ) :
    stdBivector ![a, b] = a ![1, 0] * b ![0, 1] - b ![1, 0] * a ![0, 1] := by
  simp [stdBivector, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply, ContinuousLinearMap.apply_apply]
  ring

theorem fderiv_coord (i : Fin 2) (x : Fin 2 → ℝ) :
    fderiv ℝ (fun p : Fin 2 → ℝ => p i) x = ContinuousLinearMap.proj i :=
  (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv

theorem bivectorBracket_std (f g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    bivectorBracket 𝓘(ℝ, Fin 2 → ℝ) (fun _ => stdBivector) f g x =
      fderiv ℝ f x ![1, 0] * fderiv ℝ g x ![0, 1] -
        fderiv ℝ g x ![1, 0] * fderiv ℝ f x ![0, 1] := by
  simp only [bivectorBracket, mfderiv_eq_fderiv]
  exact stdBivector_apply _ _

theorem bivectorBracket_std_fun (f g : (Fin 2 → ℝ) → ℝ) :
    bivectorBracket 𝓘(ℝ, Fin 2 → ℝ) (fun _ => stdBivector) f g = fun x =>
      fderiv ℝ f x ![1, 0] * fderiv ℝ g x ![0, 1] - fderiv ℝ g x ![1, 0] * fderiv ℝ f x ![0, 1] :=
  funext fun x => bivectorBracket_std f g x

theorem contDiff_fderiv_of_contMDiff {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  (contDiff_infty_iff_fderiv.mp (contMDiff_iff_contDiff.mp hf)).2

theorem hasFDerivAt_fderiv_apply {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ (fderiv ℝ f))
    (v x : Fin 2 → ℝ) :
    HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.differentiable (by simp)).differentiableAt
  simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)

theorem fderiv_bracket_std {f g : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ (fderiv ℝ f))
    (hg : ContDiff ℝ ∞ (fderiv ℝ g)) (x w : Fin 2 → ℝ) :
    fderiv ℝ (bivectorBracket 𝓘(ℝ, Fin 2 → ℝ) (fun _ => stdBivector) f g) x w =
      fderiv ℝ f x ![1, 0] * fderiv ℝ (fderiv ℝ g) x w ![0, 1] +
        fderiv ℝ g x ![0, 1] * fderiv ℝ (fderiv ℝ f) x w ![1, 0] -
      (fderiv ℝ g x ![1, 0] * fderiv ℝ (fderiv ℝ f) x w ![0, 1] +
        fderiv ℝ f x ![0, 1] * fderiv ℝ (fderiv ℝ g) x w ![1, 0]) := by
  have hA := hasFDerivAt_fderiv_apply hf ![1, 0] x
  have hB := hasFDerivAt_fderiv_apply hg ![0, 1] x
  have hC := hasFDerivAt_fderiv_apply hg ![1, 0] x
  have hD := hasFDerivAt_fderiv_apply hf ![0, 1] x
  have h := (hA.mul hB).sub (hC.mul hD)
  rw [bivectorBracket_std_fun]
  refine (congrArg (fun L => L w) h.fderiv).trans ?_
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]

theorem two_le_infty : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

/-- The standard Poisson structure `∂x ∧ ∂y` on `ℝ²`, `{f, g} = ∂ₓf ∂ᵧg − ∂ᵧf ∂ₓg`; Jacobi holds
by the symmetry of second derivatives. -/
def stdPoisson : PoissonStructure 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) :=
  { bivector := fun _ => stdBivector
    contMDiff_bracket := fun f g hf hg => by
      rw [bivectorBracket_std_fun, contMDiff_iff_contDiff]
      have hf' := contDiff_fderiv_of_contMDiff hf
      have hg' := contDiff_fderiv_of_contMDiff hg
      exact ((hf'.clm_apply contDiff_const).mul (hg'.clm_apply contDiff_const)).sub
        ((hg'.clm_apply contDiff_const).mul (hf'.clm_apply contDiff_const))
    jacobi := fun f g k hf hg hk => by
      have hf' := contDiff_fderiv_of_contMDiff hf
      have hg' := contDiff_fderiv_of_contMDiff hg
      have hk' := contDiff_fderiv_of_contMDiff hk
      funext x
      have sf := ((contMDiff_iff_contDiff.mp hf).contDiffAt (x := x)).isSymmSndFDerivAt
        two_le_infty
      have sg := ((contMDiff_iff_contDiff.mp hg).contDiffAt (x := x)).isSymmSndFDerivAt
        two_le_infty
      have sk := ((contMDiff_iff_contDiff.mp hk).contDiffAt (x := x)).isSymmSndFDerivAt
        two_le_infty
      simp only [Pi.add_apply, Pi.zero_apply, bivectorBracket_std, fderiv_bracket_std hg' hk',
        fderiv_bracket_std hk' hf', fderiv_bracket_std hf' hg', sf.eq ![0, 1] ![1, 0],
        sg.eq ![0, 1] ![1, 0], sk.eq ![0, 1] ![1, 0]]
      ring }

/-- A straight segment `s ↦ p + s • v` is a flow segment of `h` for `∂x ∧ ∂y` when the bracket
`{h, g}` is the derivative of `g` along `v`. -/
theorem leafRel_std_of (h : (Fin 2 → ℝ) → ℝ) (hh : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) ∞ h)
    (v : Fin 2 → ℝ)
    (hv : ∀ g x, bivectorBracket 𝓘(ℝ, Fin 2 → ℝ) stdPoisson.bivector h g x = fderiv ℝ g x v)
    (p : Fin 2 → ℝ) (c : ℝ) : stdPoisson.leafRel p (p + c • v) := by
  refine Relation.EqvGen.rel _ _ ⟨h, hh, fun s => p + s • v, c, by simp, rfl, fun g hg s _ => ?_⟩
  have hd : Differentiable ℝ g := (contMDiff_iff_contDiff.mp hg).differentiable (by simp)
  have hc : HasDerivAt (fun s : ℝ => p + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p
  rw [hv]
  exact ((hd _).hasFDerivAt.comp_hasDerivAt s hc).hasDerivWithinAt

theorem leafRel_std (x y : Fin 2 → ℝ) : stdPoisson.leafRel x y := by
  have h0 := leafRel_std_of (fun p => p 0)
    (contMDiff_iff_contDiff.mpr (contDiff_apply ℝ ℝ (0 : Fin 2))) ![0, 1]
    (fun g q => by
      change bivectorBracket 𝓘(ℝ, Fin 2 → ℝ) (fun _ => stdBivector) _ g q = _
      rw [bivectorBracket_std, fderiv_coord]
      simp) x (y 1 - x 1)
  have h1 := leafRel_std_of (fun p => p 1)
    (contMDiff_iff_contDiff.mpr (contDiff_apply ℝ ℝ (1 : Fin 2))) ![-1, 0]
    (fun g q => by
      change bivectorBracket 𝓘(ℝ, Fin 2 → ℝ) (fun _ => stdBivector) _ g q = _
      rw [bivectorBracket_std, fderiv_coord]
      have e : (![-1, 0] : Fin 2 → ℝ) = -![1, 0] := by
        funext i; fin_cases i <;> simp
      rw [e, map_neg]
      simp) (x + (y 1 - x 1) • ![0, 1]) (x 0 - y 0)
  have he : x + (y 1 - x 1) • (![0, 1] : Fin 2 → ℝ) + (x 0 - y 0) • ![-1, 0] = y := by
    funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  rw [he] at h1
  exact Relation.EqvGen.trans _ _ _ h0 h1

/-- Degenerate case (probe): every Poisson structure on the line has zero bracket, so its leaves
are single points; the translation field `∂ₜ` of the line is the Hamiltonian field of no smooth
function. -/
theorem leaf_real_eq_singleton : ∀ P : PoissonStructure 𝓘(ℝ, ℝ) ℝ, ∀ x : ℝ, P.leaf x = {x} := by
  intro P x
  have key : ∀ a b : ℝ, P.leafRel a b → a = b := by
    intro a b h
    unfold PoissonStructure.leafRel at h
    induction h with
    | rel x y hr =>
      obtain ⟨f, -, γ, t, rfl, rfl, hγ⟩ := hr
      have hd : ∀ s ∈ uIcc 0 t, HasDerivWithinAt γ 0 (uIcc 0 t) s := fun s hs => by
        simpa [bivectorBracket_real_eq_zero] using hγ id contMDiff_id s hs
      have hb := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd
        (fun _ _ => by simp : ∀ s ∈ uIcc 0 t, ‖(0 : ℝ)‖ ≤ 0) left_mem_uIcc right_mem_uIcc
      exact (by simpa [sub_eq_zero] using hb : γ t = γ 0).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  ext y
  exact ⟨fun h => (key x y h).symm,
    fun h => (mem_singleton_iff.mp h) ▸ Relation.EqvGen.refl _⟩

/-- On the line the leaf relation of every Poisson structure is equality. -/
theorem leafRel_real_iff (P : PoissonStructure 𝓘(ℝ, ℝ) ℝ) (a b : ℝ) : P.leafRel a b ↔ a = b := by
  have h := leaf_real_eq_singleton P a
  constructor
  · intro hab
    have hm : b ∈ P.leaf a := hab
    rw [h] at hm
    exact (mem_singleton_iff.mp hm).symm
  · rintro rfl
    have hm : a ∈ ({a} : Set ℝ) := rfl
    rw [← h] at hm
    exact hm

/-- Chains of Hamiltonian flow segments for `∂x ∧ ∂y` join `0` to `(1, 1)`. -/
theorem exists_leafRel_std :
    ∃ P : PoissonStructure 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ), P.leafRel 0 ![1, 1] :=
  ⟨stdPoisson, leafRel_std _ _⟩

/-- Test (nondegenerate case): the plane with `∂x ∧ ∂y` is a single symplectic leaf. -/
theorem exists_leaf_eq_univ :
    ∃ P : PoissonStructure 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ), ∀ x, P.leaf x = univ :=
  ⟨stdPoisson, fun x => eq_univ_of_forall fun y => leafRel_std x y⟩

/-- Instance of the premise: `ℝˣ` acting on the line by multiplication preserves the leaf
relation of every Poisson structure there. -/
theorem leafRel_real_smul : ∀ P : PoissonStructure 𝓘(ℝ, ℝ) ℝ, ∀ (g : ℝˣ) (a b : ℝ),
    P.leafRel a b → P.leafRel (g • a) (g • b) := by
  intro P g a b h
  rw [leafRel_real_iff] at h ⊢
  rw [h]

/-- Under `ℝˣ` acting by multiplication, `2` lies in the equivariant leaf of `1` (scale
by `2`), though the leaves of the line are points. -/
theorem two_mem_equivariantLeaf_real : ∀ P : PoissonStructure 𝓘(ℝ, ℝ) ℝ,
    ∀ hT : (∀ (g : ℝˣ) (a b : ℝ), P.leafRel a b → P.leafRel (g • a) (g • b)),
      (2 : ℝ) ∈ P.equivariantLeaf ℝˣ hT 1 := by
  intro P hT
  exact ⟨Units.mk0 2 two_ne_zero, (leafRel_real_iff P _ _).mpr (by simp [Units.smul_def])⟩

/-- Non-instance: `0` is not in the equivariant leaf of `1` under `ℝˣ` on the line. -/
theorem zero_not_mem_equivariantLeaf_real : ∀ P : PoissonStructure 𝓘(ℝ, ℝ) ℝ,
    ∀ hT : (∀ (g : ℝˣ) (a b : ℝ), P.leafRel a b → P.leafRel (g • a) (g • b)),
      (0 : ℝ) ∉ P.equivariantLeaf ℝˣ hT 1 := by
  rintro P hT ⟨g, hg⟩
  have e := (leafRel_real_iff P _ _).mp hg
  simp [Units.smul_def] at e

/-- Characterisation: when each `g` preserves the leaf relation, lying in one equivariant leaf
is an equivalence relation, whose classes are the equivariant leaves. -/
theorem equivalence_equivariantLeaf {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (P : PoissonStructure I M) (T : Type*) [Group T] [MulAction T M]
    (hT : ∀ (g : T) (a b : M), P.leafRel a b → P.leafRel (g • a) (g • b)) :
    Equivalence fun x y => y ∈ P.equivariantLeaf T hT x := by
  refine ⟨fun x => ⟨1, by rw [one_smul]; exact Relation.EqvGen.refl _⟩, ?_, ?_⟩
  · rintro x y ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    have h := hT g⁻¹ _ _ hg
    rw [inv_smul_smul] at h
    exact Relation.EqvGen.symm _ _ h
  · rintro x y z ⟨g, hg⟩ ⟨k, hk⟩
    refine ⟨k * g, ?_⟩
    have h := hT k _ _ hg
    rw [← mul_smul] at h
    exact Relation.EqvGen.trans _ _ _ h hk

end

end PoissonLeafSanity

