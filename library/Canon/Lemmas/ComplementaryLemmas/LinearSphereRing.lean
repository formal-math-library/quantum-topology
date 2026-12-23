import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor
import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Basic
import Canon.FurtherNotions.CommutativeRingSpectrum

/-!
# The Eilenberg-MacLane ring spectrum

For a commutative ring `R` the reduced linearisations `R[Sⁿ]` of the spheres form a commutative
orthogonal ring spectrum.  An element of `R[Sⁿ]` is a function on the sphere with finite support
and with the value zero at infinity, and the product of two such functions is
`(f g) (x, y) = f x * g y`.

## Main definitions

* `ComplementaryLemmas.linearSphereRing`: the ring spectrum.
-/

open OnePoint OrthogonalSpectrum FurtherNotions Topology MatrixGroupSpectrum

noncomputable section

namespace ComplementaryLemmas

namespace LinearSphereRing

open LinearSphere (combination continuous_combination continuous_prod_iff)

variable {R : Type} {n m k : ℕ}

section Topology

variable [AddCommMonoid R]

/-- The function on the sphere that belongs to an element of `R[Sⁿ]`. -/
def value (f : LinearSphere R n) : OnePoint (Fin n → ℝ) →₀ R :=
  (show {f : OnePoint (Fin n → ℝ) →₀ R // f ∞ = 0} from f).1

theorem value_infty (f : LinearSphere R n) : value f ∞ = 0 :=
  (show {f : OnePoint (Fin n → ℝ) →₀ R // f ∞ = 0} from f).2

/-- Two elements of `R[Sⁿ]` with the same values at vectors are equal. -/
theorem ext_value {f g : LinearSphere R n} (h : ∀ x : Fin n → ℝ, value f x = value g x) : f = g :=
  LinearSphere.ext h

open Classical in
theorem value_combination {j : ℕ} (a : Fin j → R) (x : Fin j → OnePoint (Fin n → ℝ))
    (z : Fin n → ℝ) : value (combination a x) z =
      ∑ i, if x i = (z : OnePoint (Fin n → ℝ)) then a i else 0 :=
  LinearSphere.coeff_combination a x z

end Topology

section Coordinates

/-- The first `n` coordinates of a vector. -/
def left (h : n + m = k) (z : Fin k → ℝ) : Fin n → ℝ :=
  fun i => z (Fin.cast h (Fin.castAdd m i))

/-- The last `m` coordinates of a vector. -/
def right (h : n + m = k) (z : Fin k → ℝ) : Fin m → ℝ :=
  fun j => z (Fin.cast h (Fin.natAdd n j))

theorem sphereSmash_eq_coe_iff (h : n + m = k) {u : OnePoint (Fin n → ℝ)}
    {v : OnePoint (Fin m → ℝ)} {z : Fin k → ℝ} :
    MatrixGroupSpectrum.sphereSmash n m k h u v = (z : OnePoint (Fin k → ℝ)) ↔
      u = (left h z : OnePoint (Fin n → ℝ)) ∧ v = (right h z : OnePoint (Fin m → ℝ)) := by
  subst h
  induction u using OnePoint.rec with
  | infty =>
    refine ⟨fun h => absurd h.symm ?_, fun h => absurd h.1.symm (coe_ne_infty _)⟩
    induction v using OnePoint.rec <;> exact coe_ne_infty _
  | coe u =>
    induction v using OnePoint.rec with
    | infty => exact ⟨fun h => absurd h.symm (coe_ne_infty _),
        fun h => absurd h.2.symm (coe_ne_infty _)⟩
    | coe v =>
      simp only [coe_eq_coe]
      refine coe_eq_coe.trans ⟨?_, ?_⟩
      · rintro rfl
        exact ⟨funext fun i => by simp [left], funext fun i => by simp [right]⟩
      · rintro ⟨rfl, rfl⟩
        refine funext fun i => ?_
        induction i using Fin.addCases <;> simp [left, right]

end Coordinates

section Product

variable [CommRing R]

/-- The product of two elements: its value at `(x, y)` is `f x * g y`. -/
def product (h : n + m = k) (f : (reducedLinearization R).X n) (g : (reducedLinearization R).X m) :
    (reducedLinearization R).X k :=
  show {f : OnePoint (Fin k → ℝ) →₀ R // f ∞ = 0} from
    ⟨Finsupp.ofSupportFinite
      (fun z => z.elim 0 fun z => value f (left h z) * value g (right h z))
      (((value f).support ×ˢ (value g).support).finite_toSet.image
        (fun p => MatrixGroupSpectrum.sphereSmash n m k h p.1 p.2) |>.subset fun z hz => by
          induction z using OnePoint.rec with
          | infty => exact absurd rfl hz
          | coe z =>
            refine ⟨(left h z, right h z), ?_, (sphereSmash_eq_coe_iff h).2 ⟨rfl, rfl⟩⟩
            have hz' : value f (left h z) * value g (right h z) ≠ 0 := hz
            simpa using ⟨left_ne_zero_of_mul hz', right_ne_zero_of_mul hz'⟩), rfl⟩

theorem value_product (h : n + m = k) (f : (reducedLinearization R).X n)
    (g : (reducedLinearization R).X m) (z : Fin k → ℝ) :
    value (product h f g) z = value f (left h z) * value g (right h z) :=
  rfl

theorem product_combination (h : n + m = k) {i j : ℕ} (a : Fin i → R)
    (x : Fin i → OnePoint (Fin n → ℝ)) (b : Fin j → R) (y : Fin j → OnePoint (Fin m → ℝ)) :
    product h (combination a x) (combination b y) =
      combination (fun p => a (finProdFinEquiv.symm p).1 * b (finProdFinEquiv.symm p).2)
        fun p => MatrixGroupSpectrum.sphereSmash n m k h (x (finProdFinEquiv.symm p).1)
          (y (finProdFinEquiv.symm p).2) := by
  classical
  refine ext_value fun z => ?_
  rw [value_product, value_combination, value_combination, value_combination, Finset.sum_mul_sum,
    finProdFinEquiv.symm.sum_comp (fun p : Fin i × Fin j =>
      if MatrixGroupSpectrum.sphereSmash n m k h (x p.1) (y p.2) = (z : OnePoint (Fin k → ℝ)) then
        a p.1 * b p.2 else 0), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [sphereSmash_eq_coe_iff h]
  split_ifs <;> simp_all

theorem continuous_product_combination (h : n + m = k) {i j : ℕ} (a : Fin i → R) (b : Fin j → R) :
    Continuous fun q : (Fin i → OnePoint (Fin n → ℝ)) × (Fin j → OnePoint (Fin m → ℝ)) =>
      product h (combination a q.1) (combination b q.2) := by
  simp only [product_combination]
  refine (continuous_combination _).comp (continuous_pi fun p => ?_)
  exact ((MatrixGroupSpectrum.sphere ℝ).continuous_σ n m k h).comp
    (f := fun q : (Fin i → OnePoint (Fin n → ℝ)) × (Fin j → OnePoint (Fin m → ℝ)) =>
      (q.1 (finProdFinEquiv.symm p).1, q.2 (finProdFinEquiv.symm p).2)) (by fun_prop)

/-- The product of two continuous families over a compact Hausdorff space is continuous. -/
theorem continuous_product (h : n + m = k) {P : Type} [TopologicalSpace P] [CompactSpace P]
    [T2Space P] {f : P → (reducedLinearization R).X n} {g : P → (reducedLinearization R).X m}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun p => product h (f p) (g p) := by
  have h1 (i : ℕ) (a : Fin i → R) : Continuous fun q : (reducedLinearization R).X m ×
      (Fin i → OnePoint (Fin n → ℝ)) => product h (combination a q.2) q.1 := by
    refine continuous_prod_iff.2 fun j b => ?_
    have h2 := (continuous_product_combination h a b).comp
      (continuous_swap (X := Fin j → OnePoint (Fin m → ℝ)) (Y := Fin i → OnePoint (Fin n → ℝ)))
    exact h2
  have h2 : Continuous fun q : (reducedLinearization R).X n × P => product h q.1 (g q.2) := by
    refine continuous_prod_iff.2 fun i a => ?_
    have h3 : Continuous fun q : (Fin i → OnePoint (Fin n → ℝ)) × P => (g q.2, q.1) :=
      (hg.comp continuous_snd).prodMk continuous_fst
    have h4 := (h1 i a).comp h3
    exact h4
  have h5 := h2.comp (hf.prodMk continuous_id)
  exact h5

end Product

section Values

variable [AddCommMonoid R]

/-- The value of a rotated element. -/
theorem value_act (B : Matrix.orthogonalGroup (Fin n) ℝ) (f : (reducedLinearization R).X n)
    (z : Fin n → ℝ) :
    value ((reducedLinearization R).act n B f) ((B : Matrix (Fin n) (Fin n) ℝ).mulVec z) =
      value f z := by
  have hB : Function.Injective (B : Matrix (Fin n) (Fin n) ℝ).mulVec :=
    Matrix.mulVec_injective_of_isUnit ⟨Unitary.toUnits B, rfl⟩
  exact (Finsupp.erase_ne (coe_ne_infty _)).trans
    (Finsupp.mapDomain_apply (Option.map_injective hB) (value f) (z : OnePoint (Fin n → ℝ)))

open Classical in
/-- The value of the structure maps. -/
theorem value_σ (h : n + m = k) (f : (reducedLinearization R).X n) (v : OnePoint (Fin m → ℝ))
    (z : Fin k → ℝ) : value ((reducedLinearization R).σ n m k h f v) z =
      if v = (right h z : OnePoint (Fin m → ℝ)) then value f (left h z) else 0 := by
  have hφ : (fun x : OnePoint (Fin n → ℝ) => v.elim ∞ fun b => x.elim ∞ fun a =>
      ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ))) =
      fun x => MatrixGroupSpectrum.sphereSmash n m k h x v := by
    subst h
    funext x
    induction v using OnePoint.rec with
    | infty => induction x using OnePoint.rec <;> rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        refine congrArg OnePoint.some (funext fun i => ?_)
        induction i using Fin.addCases <;> simp
  refine (Finsupp.erase_ne (coe_ne_infty _)).trans ?_
  rw [hφ, Finsupp.mapDomain, Finsupp.sum_apply]
  simp only [Finsupp.single_apply, sphereSmash_eq_coe_iff h]
  split_ifs with hv
  · simp only [hv, and_true]
    exact Finsupp.sum_ite_self_eq' (value f) _
  · simp [hv]

end Values

section Ring

variable [CommRing R]

/-- The product is commutative up to the exchange of the two blocks of coordinates. -/
theorem product_swap (h : n + m = k) (h' : m + n = k) (s : Equiv.Perm (Fin k))
    (hs : ∀ i, (s i : ℕ) = if (i : ℕ) < n then i + m else i - n)
    (C : Matrix.orthogonalGroup (Fin k) ℝ) (hC : (C : Matrix (Fin k) (Fin k) ℝ) = s.permMatrix ℝ)
    (f : (reducedLinearization R).X n) (g : (reducedLinearization R).X m) :
    product h f g = (reducedLinearization R).act k C (product h' g f) := by
  refine ext_value fun z => ?_
  have hz : (C : Matrix (Fin k) (Fin k) ℝ).mulVec (z ∘ s.symm) = z := by
    rw [hC, Matrix.permMatrix_mulVec, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
  rw [← hz, value_act, value_product, value_product, mul_comm, hz]
  congr 2
  · refine congrArg OnePoint.some (funext fun i => congrArg z ?_)
    rw [Equiv.eq_symm_apply]
    exact Fin.ext (by simp [hs])
  · refine congrArg OnePoint.some (funext fun i => congrArg z ?_)
    rw [Equiv.eq_symm_apply]
    exact Fin.ext (by simp [hs, add_comm])

variable (R) in
/-- The unit, with the value `1` at the only vector. -/
def one : (reducedLinearization R).X 0 :=
  combination (fun _ : Fin 1 => 1) fun _ => ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))

theorem value_one (z : Fin 0 → ℝ) : value (one R) z = 1 := by
  rw [one, value_combination, Subsingleton.elim z 0]
  simp

theorem left_right_mulVec (h : n + m = k) {B : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin k) (Fin k) ℝ}
    (hD : D = Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks B 0 0 C)) (z : Fin k → ℝ) :
    left h (D.mulVec z) = B.mulVec (left h z) ∧ right h (D.mulVec z) = C.mulVec (right h z) := by
  subst h
  subst hD
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec]
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simp only [left, Function.comp_def, Equiv.symm_trans_apply, Fin.cast_eq_self, finCongr_symm,
      finCongr_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Matrix.zero_mulVec, add_zero]
    rfl
  · simp only [right, Function.comp_def, Equiv.symm_trans_apply, Fin.cast_eq_self, finCongr_symm,
      finCongr_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Matrix.zero_mulVec, zero_add]
    rfl

variable (R) in
/-- The linearisations of the spheres as an orthogonal ring spectrum. -/
def orthogonalRing : OrthogonalRing where
  toMatrixGroupSpectrum := reducedLinearization R
  μ _ _ _ h := product h
  ι := one R
  kcont_μ _ _ _ h _ g := continuous_product h (continuous_fst.comp g.continuous)
    (continuous_snd.comp g.continuous)
  μ_base n m k h f g := by
    refine ⟨ext_value fun z => ?_, ext_value fun z => ?_⟩
    · exact (value_product h _ g z).trans (zero_mul _)
    · exact (value_product h f _ z).trans (mul_zero _)
  μ_equivariant n m k h B C D hD f g := by
    refine ext_value fun z => ?_
    obtain ⟨w, rfl⟩ : ∃ w, (D : Matrix (Fin k) (Fin k) ℝ).mulVec w = z :=
      ⟨(star D : Matrix (Fin k) (Fin k) ℝ).mulVec z, by
        rw [Matrix.mulVec_mulVec, (Matrix.mem_unitaryGroup_iff).1 D.2, Matrix.one_mulVec]⟩
    rw [value_act, value_product, value_product, (left_right_mulVec h hD w).1,
      (left_right_mulVec h hD w).2, value_act, value_act]
  μ_assoc n m p k l h₁ h₂ f g e := by
    refine ext_value fun z => ?_
    have h₃ : n + (m + p) = l := by omega
    have e₁ : left h₁ (left h₂ z) = left h₃ z := funext fun i => congrArg z (Fin.ext (by simp))
    have e₂ : right h₁ (left h₂ z) = left rfl (right h₃ z) :=
      funext fun i => congrArg z (Fin.ext (by simp))
    have e₃ : right h₂ z = right rfl (right h₃ z) :=
      funext fun i => congrArg z (Fin.ext (by simp; omega))
    simp only [value_product, mul_assoc, e₁, e₂, e₃]
  μ_unit n f := by
    refine ⟨ext_value fun z => ?_, ext_value fun z => ?_⟩
    · rw [value_product, value_one, one_mul]
      exact congrArg (value f ·) (congrArg OnePoint.some
        (funext fun i => congrArg z (Fin.ext (by simp))))
    · rw [value_product, value_one, mul_one]
      rfl
  σ_eq_μ n m k h f v := by
    classical
    refine ext_value fun z => ?_
    have e : right (Nat.zero_add m) (right h z) = right h z :=
      funext fun i => congrArg z (Fin.ext (by simp))
    rw [value_σ, value_product, value_σ, value_one, mul_ite, mul_one, mul_zero, e]
  central n C hC f t := by
    refine product_swap rfl (Nat.add_comm 1 n) (finRotate (n + 1)) (fun i => ?_) C hC _ _
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp

end Ring

end LinearSphereRing

open LinearSphereRing

/-- The Eilenberg-MacLane ring spectrum of a commutative ring `R`, with the levels `R[Sⁿ]`. -/
def linearSphereRing (R : Type) [CommRing R] : CommutativeRingSpectrum where
  obj := orthogonalRing R
  property n m k h h' f g := by
    subst h
    refine product_swap rfl h' _ (fun i => ?_) _ rfl f g
    induction i using Fin.addCases with
    | left i => simp [Nat.add_comm]
    | right i => simp

namespace LinearSphereRing

variable {R : Type} [CommRing R] {n m k : ℕ}

/-- The underlying spectrum is the reduced linearisation of the spheres. -/
theorem toMatrixGroupSpectrum_obj :
    (linearSphereRing R).obj.toMatrixGroupSpectrum = reducedLinearization R :=
  rfl

/-- The values of a product. -/
theorem mu_apply (h : n + m = k) (f : {f : OnePoint (Fin n → ℝ) →₀ R // f ∞ = 0})
    (g : {g : OnePoint (Fin m → ℝ) →₀ R // g ∞ = 0}) (x : Fin k → ℝ) :
    (show {f : OnePoint (Fin k → ℝ) →₀ R // f ∞ = 0} from
      (linearSphereRing R).obj.μ n m k h f g).1 (x : OnePoint (Fin k → ℝ)) =
      f.1 ((fun i => x (Fin.cast h (Fin.castAdd m i)) : Fin n → ℝ) : OnePoint (Fin n → ℝ)) *
        g.1 ((fun j => x (Fin.cast h (Fin.natAdd n j)) : Fin m → ℝ) : OnePoint (Fin m → ℝ)) :=
  rfl

/-- The value of the unit. -/
theorem iota_apply (x : Fin 0 → ℝ) :
    (show {f : OnePoint (Fin 0 → ℝ) →₀ R // f ∞ = 0} from (linearSphereRing R).obj.ι).1
      (x : OnePoint (Fin 0 → ℝ)) = 1 :=
  value_one x

end LinearSphereRing

end ComplementaryLemmas
