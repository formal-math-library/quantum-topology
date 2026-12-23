/-
The density of the area of a map of the plane into a symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# The area density along a map into the symmetric product

Let `g` be a Hermitian metric on a Riemann surface `S`, with area form `η(v, w) = g(i v, w)`, and
`u` a map of the plane into `Sym^d(S)`.  At a point `z` at which `u z` has distinct points, the
quotient map is a local diffeomorphism, so the derivative of `u` lifts to a pair of tangent
vectors of the product, and the sum of their areas in the factors does not depend on the lift.
This number is the density of the pullback of the form induced by `η × ⋯ × η`; its integral is
what bounds the energy of a holomorphic disc.

## Main definitions and results

* `FloerAnalysis.mkDeriv p`: the derivative of the quotient map at a tuple.
* `FloerAnalysis.factorArea g p v w`: the sum of the areas in the factors.
* `FloerAnalysis.areaDensity g u z`: the density, zero where `u z` has a repeated point.
* `FloerAnalysis.areaDensity_eq_of_lift`: it is computed by any lift.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace FloerAnalysis

open SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The derivative, for the real structures, of the quotient map onto the symmetric product at
the tuple `p`. -/
def mkDeriv (p : Fin d → S) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
    (mk : (Fin d → S) → SymmetricProductSpace S d) p

/-- The derivative of the quotient map for the complex structures. -/
private def mkDerivComplex (p : Fin d → S) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
    (mk : (Fin d → S) → SymmetricProductSpace S d) p

/-- The real derivative of the quotient map is the complex one. -/
private theorem mkDeriv_apply (p : Fin d → S) (v : Fin d → ℂ) :
    mkDeriv p v = mkDerivComplex p v :=
  HeegaardFloer.ComplexStructurePath.mfderiv_mk_real p v

/-- The derivative of the quotient map commutes with multiplication by `i`. -/
theorem mkDeriv_smul_I (p : Fin d → S) (v : Fin d → ℂ) :
    mkDeriv p (Complex.I • v) = Complex.I • mkDeriv p v := by
  rw [mkDeriv_apply, mkDeriv_apply, map_smul]

/-- At a tuple of distinct points the derivative of the quotient map is bijective. -/
theorem bijective_mkDeriv {p : Fin d → S} (hp : Function.Injective p) :
    Function.Bijective (mkDeriv p) := by
  rw [show (mkDeriv p : (Fin d → ℂ) → Fin d → ℂ) = mkDerivComplex p from funext (mkDeriv_apply p)]
  exact bijective_mfderiv_mk hp

/-- The derivative of the quotient map does not see the order of the entries. -/
theorem mkDeriv_comp_perm (σ : Equiv.Perm (Fin d)) (p : Fin d → S) (v : Fin d → ℂ) :
    mkDeriv (p ∘ σ) (v ∘ σ) = mkDeriv p v := by
  have hmk : (mk (p ∘ σ) : SymmetricProductSpace S d) = mk p :=
    ((mk_eq_mk_iff p (p ∘ σ)).2 ⟨σ, rfl⟩).symm
  have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  set f : (Fin d → S) → (Fin d → ℂ) → Fin d → ℂ := fun p => writtenInExtChartAt
    (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
    (mk : (Fin d → S) → SymmetricProductSpace S d) with hf
  set P : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (σ k) with hP
  have hPz : ∀ z : Fin d → ℂ, P z = z ∘ σ := fun z => rfl
  set z₀ : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k) with hz₀
  have hd : ∀ p : Fin d → S, DifferentiableAt ℂ (f p) (fun k => chartAt ℂ (p k) (p k)) ∧
      mkDerivComplex p = fderiv ℂ (f p) (fun k => chartAt ℂ (p k) (p k)) := fun p => by
    refine ⟨?_, ?_⟩
    · have := ((mdifferentiableAt_iff _ p).1 (mdifferentiable_mk (S := S) (d := d) p)).2
      rw [hrange, differentiableWithinAt_univ] at this
      exact this
    · rw [mkDerivComplex, (mdifferentiable_mk p).mfderiv, hrange, fderivWithin_univ]
      rfl
  have hfun : f p = f (p ∘ σ) ∘ P := by
    funext z
    simp only [hf, writtenInExtChartAt_mk, Function.comp_apply, hPz, hmk]
    congr 1
    refine ((mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩)
  have hz : P z₀ = fun k => chartAt ℂ ((p ∘ σ) k) ((p ∘ σ) k) := rfl
  rw [mkDeriv_apply, mkDeriv_apply, (hd p).2, (hd (p ∘ σ)).2, hfun,
    fderiv_comp z₀ (by rw [hz]; exact (hd (p ∘ σ)).1) P.differentiableAt, P.fderiv, hz]
  rfl

variable (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)

/-- The sum over the factors of the areas `η(v_k, w_k) = g(i v_k, w_k)` of two tangent vectors
of the product at `p`. -/
def factorArea (p : Fin d → S) (v w : Fin d → ℂ) : ℝ :=
  ∑ k, g.inner (p k) (Complex.I * v k) (w k)

omit [Nonempty S] in
/-- The sum of the areas does not depend on the order of the factors. -/
theorem factorArea_comp_perm (σ : Equiv.Perm (Fin d)) (p : Fin d → S) (v w : Fin d → ℂ) :
    factorArea g (p ∘ σ) (v ∘ σ) (w ∘ σ) = factorArea g p v w :=
  Equiv.sum_comp σ fun k => g.inner (p k) (Complex.I * v k) (w k)

omit [Nonempty S] in
/-- On a complex line the sum of the areas is a sum of squared lengths. -/
theorem factorArea_smul_I_nonneg (p : Fin d → S) (v : Fin d → ℂ) :
    0 ≤ factorArea g p v (Complex.I • v) := by
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases h : Complex.I * v k = 0
  · simp only [Pi.smul_apply, smul_eq_mul, h]
    exact (map_zero ((g.inner (p k)) (0 : ℂ))).ge
  · exact (g.pos (p k) (Complex.I * v k) h).le

/-- The derivative of a map of the plane into the symmetric product, in the coordinates of the
chart at the image. -/
def planeDeriv (u : ℂ → SymmetricProductSpace S d) (z : ℂ) : ℂ →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z

/-- The vectors `v`, `w` at the tuple `p` of distinct points lift the images of `1` and `i`
under the derivative of `u` at `z`. -/
def IsVectorLift (u : ℂ → SymmetricProductSpace S d) (z : ℂ) (p : Fin d → S)
    (v w : Fin d → ℂ) : Prop :=
  mk p = u z ∧ Function.Injective p ∧ mkDeriv p v = planeDeriv u z 1 ∧
    mkDeriv p w = planeDeriv u z Complex.I

open Classical in
/-- The density of the pullback along `u` of the form induced on the symmetric product, off the
diagonal, by `η × ⋯ × η`; zero at the points that `u` sends to the diagonal. -/
def areaDensity (u : ℂ → SymmetricProductSpace S d) (z : ℂ) : ℝ :=
  if h : ∃ a : (Fin d → S) × (Fin d → ℂ) × (Fin d → ℂ), IsVectorLift u z a.1 a.2.1 a.2.2 then
    factorArea g h.choose.1 h.choose.2.1 h.choose.2.2
  else 0

variable {g} {u : ℂ → SymmetricProductSpace S d} {z : ℂ} {p : Fin d → S} {v w : Fin d → ℂ}

/-- The density is computed by any lift of the two vectors. -/
theorem areaDensity_eq_of_lift (h : IsVectorLift u z p v w) :
    areaDensity g u z = factorArea g p v w := by
  classical
  have hex : ∃ a : (Fin d → S) × (Fin d → ℂ) × (Fin d → ℂ), IsVectorLift u z a.1 a.2.1 a.2.2 :=
    ⟨(p, v, w), h⟩
  rw [areaDensity, dif_pos hex]
  obtain ⟨hp', hinj', hv', hw'⟩ := hex.choose_spec
  obtain ⟨hp, hinj, hv, hw⟩ := h
  generalize hex.choose.1 = p', hex.choose.2.1 = v', hex.choose.2.2 = w' at hp' hinj' hv' hw' ⊢
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p p').1 (hp.trans hp'.symm)
  have hb := bijective_mkDeriv hinj'
  obtain rfl : v' = v ∘ σ := hb.1 (by rw [hv', mkDeriv_comp_perm, hv])
  obtain rfl : w' = w ∘ σ := hb.1 (by rw [hw', mkDeriv_comp_perm, hw])
  exact factorArea_comp_perm g σ p v w

/-- At a point whose image has distinct points the derivative lifts. -/
theorem exists_isVectorLift (hp : mk p = u z) (hinj : Function.Injective p) :
    ∃ v w, IsVectorLift u z p v w := by
  obtain ⟨v, hv⟩ := (bijective_mkDeriv hinj).2 (planeDeriv u z 1)
  obtain ⟨w, hw⟩ := (bijective_mkDeriv hinj).2 (planeDeriv u z Complex.I)
  exact ⟨v, w, hp, hinj, hv, hw⟩

/-- The density is zero at a point whose image has a repeated point. -/
theorem areaDensity_eq_zero_of_not_nodup (h : ¬ (points (u z)).Nodup) :
    areaDensity g u z = 0 := by
  classical
  rw [areaDensity, dif_neg]
  rintro ⟨a, ha, hinj, -⟩
  exact h (ha ▸ nodup_points_mk.2 hinj)

/-- Where the derivative is complex linear the density is not negative. -/
theorem areaDensity_nonneg_of_complexLinear
    (h : planeDeriv u z Complex.I = Complex.I • planeDeriv u z 1) :
    0 ≤ areaDensity g u z := by
  by_cases hz : (points (u z)).Nodup
  · obtain ⟨p, hp⟩ := mk_surjective (u z)
    have hinj : Function.Injective p := nodup_points_mk.1 (hp ▸ hz)
    obtain ⟨v, w, hl⟩ := exists_isVectorLift hp hinj
    rw [areaDensity_eq_of_lift hl]
    obtain rfl : w = Complex.I • v := (bijective_mkDeriv hinj).1 (by
      rw [hl.2.2.2, h, mkDeriv_smul_I, hl.2.2.1])
    exact factorArea_smul_I_nonneg g p v
  · exact (areaDensity_eq_zero_of_not_nodup hz).ge

end FloerAnalysis
