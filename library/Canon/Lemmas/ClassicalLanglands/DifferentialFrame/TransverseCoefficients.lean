import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SplitCoefficients
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.UniqueExtension
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExternalFrameModule

/-!
# Characters with coefficients

Weighted coordinates with a character whose values lie in an algebra are transverse to the modules
with coefficients in this algebra if the specialisations of the character at its points are
transverse. So the values of the operators are a finitely generated module over the algebra.

## Main definitions

* `DifferentialFrame.WeightedCoordinates.withValue`: the same coordinates with another character.
* `DifferentialFrame.WeightedCoordinates.baseEnd`: the operators with coefficients.

## Main results

* `DifferentialFrame.comap_map_mem_characteristicPrimes`: the characteristic variety of a module
  with coefficients.
* `DifferentialFrame.WeightedCoordinates.isTransverse_withCoefficients`
* `DifferentialFrame.WeightedCoordinates.finite_quotient_baseEnd`
-/

noncomputable section

universe u

open MvPolynomial TensorProduct

namespace DifferentialFrame

section Coefficients

variable {k D M M' : Type*} {R A : Type u} [Field k] [CommRing R] [Algebra k R] [Ring D]
  [Algebra k D] {n : ℕ} {Φ : DifferentialFrame R D n} [AddCommGroup M] [Module D M]
  [Module.Finite D M] [CommRing A] [Algebra k A] [IsNoetherianRing R] [IsNoetherianRing (A ⊗[k] R)]
  [AddCommGroup M'] [Module (A ⊗[k] D) M'] {j : M →+ M'}

/-- The characteristic variety of a module with coefficients lies over that of a module which
generates it. -/
theorem comap_map_mem_characteristicPrimes (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)
    (hj : ∀ (d : D) m, j (d • m) = (1 ⊗ₜ d : A ⊗[k] D) • j m)
    (hj' : Submodule.span (A ⊗[k] D) (Set.range j) = ⊤)
    {P : PrimeSpectrum (MvPolynomial (Fin n) (A ⊗[k] R))}
    (hP : P ∈ (Φ.withCoefficients hΦ A).characteristicPrimes M') :
    PrimeSpectrum.comap (MvPolynomial.map (Algebra.TensorProduct.includeRight :
      R →ₐ[k] A ⊗[k] R).toRingHom) P ∈ Φ.characteristicPrimes M := by
  let Ψ := Φ.withCoefficients hΦ A
  let _ : Algebra R (A ⊗[k] R) :=
    (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).toRingHom.toAlgebra
  have hΨ (a : A) (r : R) : Ψ.coeff (a ⊗ₜ r) = a ⊗ₜ Φ.coeff r := rfl
  have hgen : AddSubgroup.closure
      (Set.range fun p : (A ⊗[k] R) × M => Ψ.coeff p.1 • j p.2) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hz : z ∈ Submodule.span (A ⊗[k] D) (Set.range j) := hj' ▸ trivial
    induction hz using Submodule.closure_induction with
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem (hy trivial) (hz trivial)
    | smul_mem x y hy =>
      obtain ⟨m, rfl⟩ := hy
      induction x with
      | zero => rw [zero_smul]; exact zero_mem _
      | add x y hx hy => rw [add_smul]; exact add_mem (hx trivial) (hy trivial)
      | tmul a d =>
        refine AddSubgroup.subset_closure ⟨(a ⊗ₜ 1, d • m), ?_⟩
        simp only [hΨ, hj, map_one, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul]
  have hop (i) (m : M) : Ψ.op i • j m = ∑ l, Ψ.coeff (if i = l then 1 else 0) • j (Φ.op l • m) := by
    simp [apply_ite Ψ.coeff, ite_smul, hj]
    rfl
  have hcoeff (r : R) (m : M) : j (Φ.coeff r • m) = Ψ.coeff (algebraMap R (A ⊗[k] R) r) • j m :=
    hj _ _
  obtain ⟨G, hG⟩ := exists_isGood Φ M
  have hac (l l' : Fin n) : ∑ i, (if l = i then 1 else 0) * (if i = l' then 1 else 0) =
      if l = l' then (1 : A ⊗[k] R) else 0 := by simp
  have h1 := (hG.pullback hcoeff hop hgen hac).characteristicPrimes_eq ▸ hP
  rw [hG.characteristicPrimes_eq]
  have h2 : Filtration.symbolPullback (fun l i : Fin n => if l = i then (1 : A ⊗[k] R) else 0) =
      MvPolynomial.map (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp; rfl) (by simp [apply_ite C, ite_mul])
  exact fun s hs => h2 ▸ h1 (G.symbolPullback_mem_annihilator hcoeff hop hgen hac hs)

end Coefficients

namespace WeightedCoordinates

/-- The same coordinates and weights with another character. -/
@[simps]
def withValue {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
    {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A) (v : Fin n → A)
    (hv : ∀ i, W.weight i ≠ 1 → v i = 0) : Φ.WeightedCoordinates A :=
  { W with value := v, value_eq_zero := hv }

variable {k D : Type*} {R : Type u} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  {n : ℕ} {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k) {M : Type*} [AddCommGroup M]
  [Module D M]

/-- **Characters with values in an algebra** are transverse if their specialisations are. -/
theorem isTransverse_withCoefficients [IsAlgClosed k] [Algebra.FiniteType k R] [Module.Finite D M]
    {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {v : Fin n → A}
    (hv : ∀ i, W.weight i ≠ 1 → v i = 0)
    (h : ∀ φ : A →ₐ[k] k, (W.withValue (φ ∘ v) fun i hi => by simp [hv i hi]).IsTransverse M)
    {M' : Type*} [AddCommGroup M'] [Module (A ⊗[k] D) M'] {j : M →+ M'}
    (hj : ∀ (d : D) m, j (d • m) = (1 ⊗ₜ d : A ⊗[k] D) • j m)
    (hj' : Submodule.span (A ⊗[k] D) (Set.range j) = ⊤) :
    ((W.withCoefficients A).withValue v hv).IsTransverse M' := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : Algebra.FiniteType k (A ⊗[k] R) := .trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing (A ⊗[k] R) := Algebra.FiniteType.isNoetherianRing k _
  intro P hP h0 i
  by_contra hi
  obtain ⟨ψ, hψ⟩ := ClassicalLanglands.Picard.exists_algHom_ne_zero (k := k)
    (c := Ideal.Quotient.mk P.asIdeal _) fun h => hi (Ideal.Quotient.eq_zero_iff_mem.1 h)
  let θ := ψ.comp (Ideal.Quotient.mkₐ k P.asIdeal)
  have hθ {s} (hs : s ∈ P.asIdeal) : θ s = 0 :=
    (congrArg ψ (Ideal.Quotient.eq_zero_iff_mem.2 hs)).trans (map_zero ψ)
  let f : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) (A ⊗[k] R) :=
    MvPolynomial.map (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).toRingHom
  let φ := θ.comp ((IsScalarTower.toAlgHom k (A ⊗[k] R) (MvPolynomial (Fin n) (A ⊗[k] R))).comp
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] R))
  obtain ⟨S, G, hG, h1⟩ := comap_map_mem_characteristicPrimes W.coeff_algebraMap hj hj' hP
  have h2 := h φ (PrimeSpectrum.comap (θ.toRingHom.comp f) ⊥) ⟨S, G, hG, fun s hs => hθ (h1 hs)⟩
    (fun l => ?_) i
  · refine hψ ?_
    change θ (if 0 < W.weight i then C (1 ⊗ₜ W.coord i) else X i) = 0
    change θ (f (if 0 < W.weight i then C (W.coord i) else X i)) = 0 at h2
    split_ifs at h2 ⊢ <;> simpa [f] using h2
  · have h3 := hθ (h0 l)
    change θ (if 0 < W.weight l then X l - C (v l ⊗ₜ 1) else C (1 ⊗ₜ W.coord l)) = 0 at h3
    change θ (f (if 0 < W.weight l then X l - C (algebraMap k R (φ (v l))) else C (W.coord l))) = 0
    have h4 : θ (f (C (algebraMap k R (φ (v l))))) = θ (C (v l ⊗ₜ 1)) :=
      (congrArg θ ((map_C _ _).trans (congrArg C ((Algebra.TensorProduct.includeRight :
        R →ₐ[k] A ⊗[k] R).commutes _)))).trans (θ.commutes _)
    split_ifs at h3 ⊢
    · rw [map_sub, map_sub, h4]
      simpa [f] using h3
    · simpa [f] using h3

theorem withValue_operator {v : Fin n → k} (hv : ∀ i, W.weight i ≠ 1 → v i = 0) (i : Fin n) :
    (W.withValue v hv).operator i =
      (W.withValue 0 fun _ _ => rfl).operator i - algebraMap k D (v i) := by
  by_cases hi : 0 < W.weight i
  · simp [operator, hi]
  · simp [operator, hi, hv i (by omega)]

variable [Module k M] [IsScalarTower k D M]

variable (M) in
/-- The operators for a character with values in an algebra. -/
def baseEnd {A : Type*} [CommRing A] [Algebra k A] (w : Fin n → A) (i : Fin n) :
    Module.End A (A ⊗[k] M) :=
  (Algebra.lsmul k k M ((W.withValue 0 fun _ _ => rfl).operator i)).baseChange A - w i • 1

theorem baseEnd_tmul {A : Type*} [CommRing A] [Algebra k A] (w : Fin n → A) (i : Fin n) (a : A)
    (m : M) :
    W.baseEnd M w i (a ⊗ₜ m) =
      a ⊗ₜ ((W.withValue 0 fun _ _ => rfl).operator i • m) - (w i * a) ⊗ₜ m := rfl

/-- **The values of the operators** for a character with values in an algebra are finitely generated
if its specialisations are transverse. -/
theorem finite_quotient_baseEnd [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k R] [Module ℚ M]
    [Module.Finite D M] {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) {w : Fin n → A}
    (hw : ∀ i, W.weight i ≠ 1 → w i = 0)
    (h : ∀ φ : A →ₐ[k] k, (W.withValue (φ ∘ w) fun i hi => by simp [hw i hi]).IsTransverse M) :
    Module.Finite A (A ⊗[k] M ⧸ ⨆ i, LinearMap.range (W.baseEnd M w i)) := by
  let _ := externalModule k A D A M
  have hs (a : A) (d : D) (b : A) (m : M) :
      (a ⊗ₜ d : A ⊗[k] D) • (b ⊗ₜ[k] m) = (a * b) ⊗ₜ (d • m) := rfl
  have : IsScalarTower A (A ⊗[k] D) (A ⊗[k] M) := ⟨fun a x z => by
    induction x with
    | zero => simp
    | add x y hx hy => rw [smul_add, add_smul, add_smul, smul_add, hx, hy]
    | tmul b d =>
      induction z with
      | zero => simp
      | add x y hx hy => rw [smul_add, smul_add, smul_add, hx, hy]
      | tmul c m => rw [smul_tmul', hs, hs, smul_tmul', smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  let _ : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  let _ : Module ℚ (A ⊗[k] M) := Module.compHom _ (algebraMap ℚ A)
  have : Algebra.FiniteType k (A ⊗[k] R) := .trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing (A ⊗[k] R) := Algebra.FiniteType.isNoetherianRing k _
  let j : M →+ A ⊗[k] M := (TensorProduct.mk k A M 1).toAddMonoidHom
  have hj (d : D) (m : M) : j (d • m) = (1 ⊗ₜ d : A ⊗[k] D) • j m := by
    refine Eq.trans ?_ (hs _ _ _ _).symm
    rw [one_mul]
    rfl
  have hj' : Submodule.span (A ⊗[k] D) (Set.range j) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    induction z with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul a m =>
      have h1 := Submodule.smul_mem (Submodule.span (A ⊗[k] D) (Set.range j)) (a ⊗ₜ 1)
        (Submodule.subset_span ⟨m, rfl⟩)
      rwa [show j m = 1 ⊗ₜ m from rfl, hs, mul_one, one_smul] at h1
  have : Module.Finite (A ⊗[k] D) (A ⊗[k] M) := by
    classical
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := D) (M := M)
    refine ⟨⟨t.image j, eq_top_iff.2 (hj' ▸ Submodule.span_le.2 ?_)⟩⟩
    rintro _ ⟨m, rfl⟩
    have hm : m ∈ Submodule.span D (t : Set M) := ht ▸ trivial
    rw [Finset.coe_image]
    induction hm using Submodule.span_induction with
    | mem m hm => exact Submodule.subset_span ⟨m, hm, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul d x _ hx => rw [hj]; exact Submodule.smul_mem _ _ hx
  have hE' : ⨆ μ,
      (((W.withCoefficients A).withValue w hw).eulerEnd (A ⊗[k] M)).eigenspace μ = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    induction z with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul a m =>
      have hm : m ∈ ⨆ μ, (W.eulerEnd M).eigenspace μ := hE ▸ trivial
      induction hm using Submodule.iSup_induction' with
      | mem μ m hm =>
        refine Submodule.mem_iSup_of_mem μ ((mem_eigenspace _).2 ?_)
        refine (congrArg (· • a ⊗ₜ[k] m) (W.withCoefficients_euler A)).trans ((hs _ _ _ _).trans ?_)
        rw [one_mul, W.mem_eigenspace.1 hm]
        exact map_rat_smul (TensorProduct.mk k A M a) μ m
      | zero => rw [tmul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [tmul_add]; exact add_mem (hx trivial) (hy trivial)
  have h1 (i) : ((W.withCoefficients A).withValue w hw).operator i =
      1 ⊗ₜ (W.withValue 0 fun _ _ => rfl).operator i - w i ⊗ₜ 1 := by
    by_cases hi : 0 < W.weight i
    · refine (((W.withCoefficients A).withValue w hw).operator_of_pos hi).trans ?_
      rw [(W.withValue 0 fun _ _ => rfl).operator_of_pos hi]
      simp
      rfl
    · refine (((W.withCoefficients A).withValue w hw).operator_of_nonpos hi).trans ?_
      rw [(W.withValue 0 fun _ _ => rfl).operator_of_nonpos hi, hw i (by omega), zero_tmul,
        sub_zero]
      rfl
  have h2 (i) : ((W.withCoefficients A).withValue w hw).toEnd (A ⊗[k] M) i = W.baseEnd M w i := by
    ext m
    refine (congrArg (· • (1 : A) ⊗ₜ[k] m) (h1 i)).trans ((sub_smul _ _ _).trans ?_)
    rw [hs, hs, one_mul, one_smul]
    rfl
  have h3 := finite_quotient hE' (W.isTransverse_withCoefficients hw h hj hj')
  exact (iSup_congr fun i => congrArg LinearMap.range (h2 i)) ▸ h3

end WeightedCoordinates

end DifferentialFrame

end
