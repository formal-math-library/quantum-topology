import Canon.Geometry.Manifold.FlatConnection.ReidemeisterTorsion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section

open MeasureTheory Set Real
open scoped Manifold ContDiff TensorProduct Matrix

theorem Circle.eq_of_exp_two_pi_mul_eq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) (h : Circle.exp (2 * π * a) = Circle.exp (2 * π * b)) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h2 : (2 * π) * (a - b - m) = 0 := by linear_combination hm
  have hab : a - b - m = 0 := (mul_eq_zero.1 h2).resolve_left (by positivity)
  have h1' : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  have h2' : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero] at hab
  linarith

theorem Module.Basis.exteriorPower_univ {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (h : Module.Basis (Fin n) ℝ V) :
    h.exteriorPower n ⟨Finset.univ, by simp⟩ = exteriorPower.ιMulti ℝ n h := by
  rw [exteriorPower.basis_apply]
  show exteriorPower.ιMulti ℝ n (h ∘ Finset.univ.orderEmbOfFin _) = _
  rw [← Finset.orderEmbOfFin_unique (by simp) (f := id) (fun _ ↦ Finset.mem_univ _) strictMono_id]
  rfl

theorem exists_dual_tprod_ιMulti_eq_one {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (h : ∀ i, Module.Basis (Fin (Module.finrank ℝ (V i))) ℝ (V i)) :
    ∃ f : Module.Dual ℝ (⨂[ℝ] i, ⋀[ℝ]^(Module.finrank ℝ (V i)) (V i)),
      f (⨂ₜ[ℝ] i, exteriorPower.ιMulti ℝ _ (h i)) = 1 := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℝ (⨂[ℝ] i, ⋀[ℝ]^(Module.finrank ℝ (V i)) (V i)),
      f (Basis.piTensorProduct (fun i ↦ (h i).exteriorPower _)
        (fun i ↦ ⟨Finset.univ, by simp⟩)) = 1 :=
    ⟨Module.Basis.coord _ _, by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]⟩
  refine ⟨f, ?_⟩
  simp only [Basis.piTensorProduct_apply, Module.Basis.exteriorPower_univ] at hf
  exact hf

theorem Submodule.eq_of_isEmpty_fin {n : ℕ} [IsEmpty (Fin n)] (p q : Submodule ℝ (Fin n → ℝ)) :
    p = q := by
  ext v
  rw [Subsingleton.elim v 0]
  exact ⟨fun _ ↦ zero_mem _, fun _ ↦ zero_mem _⟩

theorem Matrix.chainTorsion_of_isEmpty (d : ℕ) (n : ℕ → ℕ) [hn : ∀ i, IsEmpty (Fin (n i))]
    (δ : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) ℝ) (r : ℕ → ℕ)
    (z : ∀ i, Fin (r i) → Fin (n i) → ℝ) (hr : ∀ i, r i = 0) :
    Matrix.chainTorsion d n δ r z = 1 := by
  have hS : ∃ S : ∀ i, Finset (Fin (n i)), S 0 = ∅ ∧ ∀ i,
      LinearIndependent ℝ (fun s : S (i + 1) => fun r => δ i r s) ∧
      Submodule.span ℝ (range fun s : S (i + 1) => fun r => δ i r s) =
        LinearMap.range (δ i).mulVecLin :=
    ⟨fun _ ↦ ∅, rfl, fun i ↦ ⟨by
      have : IsEmpty ((∅ : Finset (Fin (n (i + 1)))) : Type) := ⟨fun s ↦ isEmptyElim s.1⟩
      exact linearIndependent_empty_type, Submodule.eq_of_isEmpty_fin _ _⟩⟩
  rw [Matrix.chainTorsion, dif_pos hS]
  simp [hr, Matrix.det_isEmpty]

theorem isEmpty_fin_finrank (X : Type*) [AddCommGroup X] [Module ℝ X] [Subsingleton X] :
    IsEmpty (Fin (Module.finrank ℝ X)) := by
  rw [Module.finrank_zero_of_subsingleton]; infer_instance

/-- A functional on `⨂ᵢ det Vᵢ` is determined by its value on `⨂ᵢ det hᵢ` (the space is a line). -/
theorem dual_eq_of_tprod_ιMulti_eq {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (h : ∀ i, Module.Basis (Fin (Module.finrank ℝ (V i))) ℝ (V i))
    {f g : Module.Dual ℝ (⨂[ℝ] i, Module.detLine ℝ (V i))}
    (hfg : f (⨂ₜ[ℝ] i, (exteriorPower.ιMulti ℝ _ (h i) : Module.detLine ℝ (V i))) =
      g (⨂ₜ[ℝ] i, (exteriorPower.ιMulti ℝ _ (h i) : Module.detLine ℝ (V i)))) : f = g := by
  refine (Basis.piTensorProduct fun i ↦ ((h i).exteriorPower _ :
    Module.Basis _ ℝ (Module.detLine ℝ (V i)))).ext fun p ↦ ?_
  obtain rfl : p = fun i ↦ ⟨Finset.univ, by simp⟩ := funext fun i ↦
    Subtype.ext (Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact (p i).2))
  simp only [Basis.piTensorProduct_apply, Module.Basis.exteriorPower_univ]
  exact hfg

theorem span_range_const_eq_top {n m : ℕ} (hn : n = 1) (hm : 0 < m) {c : ℝ} (hc : c ≠ 0)
    (z : Fin m → Fin n → ℝ) (hz : ∀ a r, z a r = c) : Submodule.span ℝ (range z) = ⊤ := by
  subst hn
  refine eq_top_iff.2 fun v _ ↦ ?_
  have : v = (c⁻¹ * v 0) • z ⟨0, hm⟩ := funext fun r ↦ by
    rw [Subsingleton.elim r 0, Pi.smul_apply, hz, smul_eq_mul]; field_simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem Matrix.det_of_getD_ofFn {m k : ℕ} (hm : m = 1) (hk : 0 < k) (z : Fin k → Fin m → ℝ) :
    (Matrix.of fun s (t : Fin m) ↦ ((List.ofFn z).getD t 0) s).det =
      z ⟨0, hk⟩ ⟨0, hm ▸ Nat.zero_lt_one⟩ := by
  subst hm
  rw [Matrix.det_unique]
  simp [hk]

/-- `chainTorsion` when every boundary matrix vanishes: the chosen column sets are empty, so the
`i`-th determinant is that of the cycles `z i` alone. -/
theorem Matrix.chainTorsion_of_forall_eq_zero (d : ℕ) (n : ℕ → ℕ)
    (δ : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) ℝ) (hδ : ∀ i, δ i = 0) (r : ℕ → ℕ)
    (z : ∀ i, Fin (r i) → Fin (n i) → ℝ) :
    Matrix.chainTorsion d n δ r z = (-1) ^ (∑ i ∈ Finset.range (d + 1),
      (∑ j ∈ Finset.range (i + 1), n j) * ∑ j ∈ Finset.range (i + 1), r j) *
      ∏ i ∈ Finset.range (d + 1), (Matrix.of fun s (t : Fin (n i)) ↦
        ((List.ofFn (z i)).getD t 0) s).det ^ ((-1 : ℤ) ^ (i + 1)) := by
  have hS : ∃ S : ∀ i, Finset (Fin (n i)), S 0 = ∅ ∧ ∀ i,
      LinearIndependent ℝ (fun s : S (i + 1) => fun r => δ i r s) ∧
      Submodule.span ℝ (range fun s : S (i + 1) => fun r => δ i r s) =
        LinearMap.range (δ i).mulVecLin := by
    refine ⟨fun _ ↦ ∅, rfl, fun i ↦ ?_⟩
    beta_reduce
    have : IsEmpty ((∅ : Finset (Fin (n (i + 1)))) : Type) :=
      ⟨fun s ↦ Finset.notMem_empty _ s.2⟩
    refine ⟨linearIndependent_empty_type, ?_⟩
    rw [range_eq_empty, Submodule.span_empty, hδ, Matrix.mulVecLin_zero, LinearMap.range_zero]
  have hc : hS.choose = fun _ ↦ ∅ := funext fun i ↦ by
    rcases i with _ | i
    · exact hS.choose_spec.1
    · refine Finset.eq_empty_of_forall_notMem fun s hs ↦ ?_
      exact (hS.choose_spec.2 i).1.ne_zero ⟨s, hs⟩ (funext fun r ↦ by simp [hδ])
  rw [Matrix.chainTorsion, dif_pos hS, hc]
  simp

instance ContinuousAlternatingMap.subsingleton_of_subsingleton {E' F ι : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Subsingleton F] : Subsingleton (E' [⋀^ι]→L[ℝ] F) :=
  ⟨fun _ _ ↦ ContinuousAlternatingMap.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- The circle as a complex with one vertex `1` and one edge `t ↦ e^{2πit}`, both faces at the vertex. -/
def circleDeltaComplex : SmoothDeltaComplex (𝓡 1) Circle where
  c k := if k ≤ 1 then 1 else 0
  c_eq_zero k hk := by
    rw [finrank_euclideanSpace_fin] at hk
    exact if_neg (by omega)
  simplex _ _ x := Circle.exp (2 * π * ∑ j, x j)
  contMDiff_simplex k _ := contMDiff_circleExp.comp
    ((contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_apply ℝ ℝ j)).contMDiff)
  faceCell k s _ := ⟨0, by
    have : (s : ℕ) < if k + 1 ≤ 1 then 1 else 0 := s.2
    show 0 < if k ≤ 1 then 1 else 0
    split_ifs at this ⊢ <;> omega⟩
  simplex_faceCell k s i x _ _ := by
    rcases k with _ | k
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [SmoothDeltaComplex.faceMap]
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [SmoothDeltaComplex.faceMap, Fin.cases_succ]
        simp
    · exact absurd s.2 (by simp)
  existsUnique_cell p := by
    by_cases hp : p = 1
    · subst hp
      refine ⟨⟨0, ⟨0, by simp⟩, fun j ↦ j.elim0⟩, ⟨⟨fun j ↦ j.elim0, by simp⟩, by simp⟩, ?_⟩
      rintro ⟨k, s, x⟩ ⟨⟨hpos, hsum⟩, hsx⟩
      have hsx' : Circle.exp (2 * π * ∑ j, x j) = 1 := hsx
      rcases k with _ | _ | k
      · have hs1 : (s : ℕ) < 1 := by have := s.2; split_ifs at this <;> omega
        have hs : s = ⟨0, by simp⟩ := Fin.ext (by show (s : ℕ) = 0; omega)
        have hx : x = fun j ↦ j.elim0 := funext fun j ↦ j.elim0
        subst hs hx; rfl
      · exfalso
        rw [Fin.sum_univ_one] at hsx'
        have h0 : Circle.exp (2 * π * x 0) = Circle.exp (2 * π * 0) := by
          rw [hsx', mul_zero, Circle.exp_zero]
        have := Circle.eq_of_exp_two_pi_mul_eq (hpos 0).le (by simpa using hsum) le_rfl
          one_pos h0
        exact (hpos 0).ne' this
      · exact absurd s.2 (by simp)
    · set θ := Complex.arg (p : ℂ)
      set t := Int.fract (θ / (2 * π))
      have ht : Circle.exp (2 * π * t) = p := by
        refine (Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩).trans (Circle.exp_arg p)
        have e : 2 * π * (θ / (2 * π)) = θ := by field_simp
        show 2 * π * Int.fract (θ / (2 * π)) = θ + _
        rw [← Int.self_sub_floor]; push_cast; linear_combination e
      have ht0 : 0 < t := (Int.fract_nonneg _).lt_of_ne fun h ↦ hp (by
        rw [← ht, show t = 0 from h.symm, mul_zero, Circle.exp_zero])
      have ht1 : t < 1 := Int.fract_lt_one _
      refine ⟨⟨1, ⟨0, by simp⟩, fun _ ↦ t⟩, ⟨⟨fun _ ↦ ht0, by simpa using ht1⟩,
        by simpa using ht⟩, ?_⟩
      rintro ⟨k, s, x⟩ ⟨⟨hpos, hsum⟩, hsx⟩
      have hsx' : Circle.exp (2 * π * ∑ j, x j) = p := hsx
      rcases k with _ | _ | k
      · exact absurd (by simpa using hsx'.symm) hp
      · have hs1 : (s : ℕ) < 1 := by have := s.2; split_ifs at this <;> omega
        have hs : s = ⟨0, by simp⟩ := Fin.ext (by show (s : ℕ) = 0; omega)
        rw [Fin.sum_univ_one] at hsx' hsum
        have hx0 := Circle.eq_of_exp_two_pi_mul_eq (hpos 0).le hsum ht0.le ht1 (hsx'.trans ht.symm)
        have hx : x = fun _ ↦ t := funext fun j ↦ by
          rw [show j = 0 from Fin.ext (Nat.lt_one_iff.1 j.2)]; exact hx0
        subst hs hx; rfl
      · exact absurd s.2 (by simp)

instance : Subsingleton (Fin (circleDeltaComplex.c 0)) := inferInstanceAs (Subsingleton (Fin 1))

instance : Subsingleton (Fin (circleDeltaComplex.c 1)) := inferInstanceAs (Subsingleton (Fin 1))

section Delta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- Distinct vertices of a smooth Δ-complex are distinct points (uniqueness of the open cell). -/
theorem SmoothDeltaComplex.eq_of_simplex_zero_eq (T : SmoothDeltaComplex I' M)
    {s t : Fin (T.c 0)} (h : T.simplex 0 s 0 = T.simplex 0 t 0) : s = t := by
  have := (T.existsUnique_cell (T.simplex 0 t 0)).unique
    (y₁ := ⟨0, s, 0⟩) (y₂ := ⟨0, t, 0⟩) ⟨⟨fun j ↦ j.elim0, by simp⟩, h⟩
    ⟨⟨fun j ↦ j.elim0, by simp⟩, rfl⟩
  exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj this).2)).1

/-- With identity frames (the trivial connection) the coboundary is the plain simplicial one. -/
theorem SmoothDeltaComplex.coboundary_id (T : SmoothDeltaComplex I' M) (k : ℕ)
    (φ : Fin (T.c k) → E) (s : Fin (T.c (k + 1))) :
    T.coboundary (fun _ _ _ ↦ ContinuousLinearMap.id ℝ E) k φ s =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) • φ (T.faceCell k s i) := by
  rw [Fin.sum_univ_succ]
  simp [SmoothDeltaComplex.coboundary]

/-- The de Rham map on `0`-cells is evaluation at the vertex, transported by `U_s(0)`. -/
theorem SmoothDeltaComplex.deRhamMap_zero [CompleteSpace E] (T : SmoothDeltaComplex I' M)
    (U : ∀ k, Fin (T.c k) → (Fin k → ℝ) → E →L[ℝ] E) (η : M → E' [⋀^Fin 0]→L[ℝ] E)
    (s : Fin (T.c 0)) : T.deRhamMap U 0 η s = U 0 s 0 (η (T.simplex 0 s 0) 0) := by
  have hs : {x : Fin 0 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} = univ := by ext x; simp
  simp only [SmoothDeltaComplex.deRhamMap]
  rw [hs, Measure.restrict_univ, volume_pi, Measure.pi_of_empty, integral_dirac]
  exact congrArg₂ (fun (x : Fin 0 → ℝ) (v : Fin 0 → E') ↦ U 0 s x (η (T.simplex 0 s x) v))
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- With zero frames the de Rham map vanishes: the frames are part of the integrand. -/
theorem SmoothDeltaComplex.deRhamMap_zero_frame (T : SmoothDeltaComplex I' M) (k : ℕ)
    (η : M → E' [⋀^Fin k]→L[ℝ] E) :
    T.deRhamMap (fun _ _ _ ↦ (0 : E →L[ℝ] E)) k η = 0 := by
  funext s; simp [SmoothDeltaComplex.deRhamMap]

/-- On the empty manifold every smooth Δ-complex has no cells: a cell would be a map from the
nonempty `ℝᵏ` to `M`. -/
theorem SmoothDeltaComplex.c_eq_zero_of_isEmpty [IsEmpty M] (T : SmoothDeltaComplex I' M)
    (k : ℕ) : T.c k = 0 := by
  by_contra h
  exact isEmptyElim (T.simplex k ⟨0, Nat.pos_of_ne_zero h⟩ 0)

/-- `coboundaryMatrix` is the matrix of the coboundary in the coordinates it names: applied to the
`b`-coordinates of `φ` (indexed through `finProdFinEquiv`) it gives the `b`-coordinates of `δφ`. -/
theorem SmoothDeltaComplex.coboundaryMatrix_mulVec (T : SmoothDeltaComplex I' M)
    (U : ∀ k, Fin (T.c k) → (Fin k → ℝ) → E →L[ℝ] E) {m : ℕ} (b : Module.Basis (Fin m) ℝ E)
    (k : ℕ) (φ : Fin (T.c k) → E) :
    (T.coboundaryMatrix U b k).mulVec
        (fun t ↦ b.repr (φ (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2) =
      fun r ↦ b.repr (T.coboundary U k φ (finProdFinEquiv.symm r).1)
        (finProdFinEquiv.symm r).2 := by
  let L : (Fin (T.c k) → E) →ₗ[ℝ] (Fin (T.c (k + 1)) → E) :=
    { toFun := T.coboundary U k
      map_add' := fun φ ψ ↦ funext fun s ↦ by
        simp only [SmoothDeltaComplex.coboundary, Pi.add_apply, map_add, smul_add,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun c φ ↦ funext fun s ↦ by
        simp only [SmoothDeltaComplex.coboundary, Pi.smul_apply, map_smul, RingHom.id_apply,
          smul_add, Finset.smul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _) }
  have hφ : φ = ∑ t : Fin (T.c k * m), b.repr (φ (finProdFinEquiv.symm t).1)
      (finProdFinEquiv.symm t).2 • Pi.single (finProdFinEquiv.symm t).1
        (b (finProdFinEquiv.symm t).2) := by
    rw [finProdFinEquiv.symm.sum_comp (fun p : Fin (T.c k) × Fin m ↦
      b.repr (φ p.1) p.2 • (Pi.single p.1 (b p.2) : Fin (T.c k) → E)), Fintype.sum_prod_type]
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    rw [Finset.sum_eq_single s (fun t _ ht ↦ by simp [Ne.symm ht]) (by simp)]
    simp only [↓reduceIte]
    exact (b.sum_repr (φ s)).symm
  funext r
  conv_rhs => rw [hφ]
  change _ = b.repr (L (∑ t, _) (finProdFinEquiv.symm r).1) _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
    SmoothDeltaComplex.coboundaryMatrix]
  exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

end Delta

/-- On the circle, `δφ = U(e₀)φ - φ`: the transport along the edge enters through face `0`. -/
theorem coboundary_circle (U : ∀ k, Fin (circleDeltaComplex.c k) → (Fin k → ℝ) → ℝ →L[ℝ] ℝ)
    (φ : Fin (circleDeltaComplex.c 0) → ℝ) (e : Fin (circleDeltaComplex.c 1))
    (v : Fin (circleDeltaComplex.c 0)) :
    circleDeltaComplex.coboundary U 0 φ e = U 1 e (Pi.single 0 1) (φ v) - φ v := by
  have hf : ∀ i, circleDeltaComplex.faceCell 0 e i = v := fun _ ↦ Subsingleton.elim _ _
  simp [SmoothDeltaComplex.coboundary, hf, sub_eq_add_neg]

/-- The matrix of `δ` on the circle in the basis `1` of `ℝ` is `U(e₀)(1) - 1`. -/
theorem coboundaryMatrix_circle
    (U : ∀ k, Fin (circleDeltaComplex.c k) → (Fin k → ℝ) → ℝ →L[ℝ] ℝ)
    (r : Fin (circleDeltaComplex.c 1 * 1)) (t : Fin (circleDeltaComplex.c 0 * 1)) :
    circleDeltaComplex.coboundaryMatrix U (Module.Basis.singleton (Fin 1) ℝ) 0 r t =
      U 1 (finProdFinEquiv.symm r).1 (Pi.single 0 1) 1 - 1 := by
  simp only [SmoothDeltaComplex.coboundaryMatrix]
  rw [coboundary_circle U _ _ (finProdFinEquiv.symm t).1]
  simp

namespace LieGroup

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- For the trivial connection the identity frame is flat. -/
theorem isFlatFrame_zero_id {k : ℕ} (σ : (Fin k → ℝ) → M) :
    IsFlatFrame I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) σ
      (fun _ ↦ ContinuousLinearMap.id ℝ E) := by
  refine ⟨rfl, fun x _ _ ↦ ?_⟩
  convert hasFDerivWithinAt_const (ContinuousLinearMap.id ℝ E) x
    {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} using 1
  have h0 : ∀ a : GroupLieAlgebra I G, a = 0 → lieBracketL I G a = 0 := fun a ha ↦ by
    rw [ha]; exact map_zero _
  ext
  simp [h0]

/-- `2 • id` is a flat frame for no connection: a flat frame is `id` at the vertex `0`. -/
theorem not_isFlatFrame_two_smul [Nontrivial E]
    (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) {k : ℕ} (σ : (Fin k → ℝ) → M) :
    ¬ IsFlatFrame I I' A σ (fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ E) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h2 := congrArg (fun L : E →L[ℝ] E ↦ L v) h.1
  change (2 : ℝ) • v = v at h2
  rw [two_smul] at h2
  exact hv (add_left_cancel (h2.trans (add_zero v).symm))

/-- In even dimension nothing is a Reidemeister torsion (the odd-dimension clause). -/
theorem not_isReidemeisterTorsion_of_even [CompactSpace M] [T2Space M] [IsManifold I' ∞ M]
    [LieGroup I ∞ G]
    [BoundarylessManifold I' M] (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)
    (τ : torsionLine I I' A) (h : Even (Module.finrank ℝ E')) :
    ¬ IsReidemeisterTorsion I I' A τ :=
  fun hτ ↦ Nat.not_even_iff_odd.2 hτ.1 h

/-- The frames of a model are normalised: `U_s(0) = id` at the first vertex of every cell. -/
theorem TorsionModel.U_zero [CompactSpace M] [IsManifold I' ∞ M] [LieGroup I ∞ G]
    {A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G} (m : TorsionModel I I' A) (k : ℕ)
    (s : Fin (m.T.c k)) : m.U k s 0 = ContinuousLinearMap.id ℝ E :=
  (m.isFlatFrame k s).1

end Frames

instance : Subsingleton (GroupLieAlgebra 𝓘(ℝ, PUnit.{1}) (PUnit.{1})ˣ) :=
  inferInstanceAs (Subsingleton PUnit.{1})

/-- The zero connection of the group `PUnitˣ` (Lie algebra `0`) on the circle. -/
def zeroConnection : ∀ x : Circle, TangentSpace (𝓡 1) x →L[ℝ]
    GroupLieAlgebra 𝓘(ℝ, PUnit.{1}) (PUnit.{1})ˣ := 0

instance (k : ℕ) : Subsingleton (twistedCohomology 𝓘(ℝ, PUnit.{1}) (𝓡 1) zeroConnection k) :=
  ⟨fun a b ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Subsingleton.elim a b]⟩

instance (n : ℕ) : IsEmpty (Fin (n * Module.finrank ℝ PUnit.{1})) := by
  rw [Module.finrank_zero_of_subsingleton, mul_zero]; infer_instance

instance (k : ℕ) :
    IsEmpty (Fin (Module.finrank ℝ (twistedCohomology 𝓘(ℝ, PUnit.{1}) (𝓡 1) zeroConnection k))) :=
  isEmpty_fin_finrank _

instance : IsEmpty (Fin (Module.finrank ℝ PUnit.{1})) := isEmpty_fin_finrank _

/-- The degenerate model: `𝔤 = 0` on the circle complex; every cochain space and every
`H^i(M, d_A)` is `0`, all matrices are empty. -/
def degenerateModel : TorsionModel 𝓘(ℝ, PUnit.{1}) (𝓡 1) zeroConnection where
  isFlatConnection := ⟨fun _ ↦ (contDiffOn_const (c := (0 : EuclideanSpace ℝ (Fin 1)
      [⋀^Fin 1]→L[ℝ] PUnit.{1}))).congr fun _ _ ↦ Subsingleton.elim _ _,
    fun _ _ _ ↦ Subsingleton.elim _ _⟩
  T := circleDeltaComplex
  U _ _ _ := 0
  isFlatFrame k _ := ⟨ContinuousLinearMap.ext fun _ ↦ rfl, fun x _ _ ↦ by
    convert hasFDerivWithinAt_const (0 : PUnit.{1} →L[ℝ] PUnit.{1}) x
      {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} using 1
    exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  b := Module.Basis.empty _
  h _ := Module.Basis.empty _
  rep _ a := isEmptyElim a
  mk_rep _ a := isEmptyElim a
  z _ a := isEmptyElim a
  transpose_mul_transpose _ := Matrix.ext fun i _ ↦ isEmptyElim i
  span_zero := Submodule.eq_of_isEmpty_fin _ _
  span_succ _ := Submodule.eq_of_isEmpty_fin _ _
  coboundary_deRhamMap _ a := isEmptyElim a
  pairing _ a := isEmptyElim a
  f := (exists_dual_tprod_ιMulti_eq_one _ fun i : {i : Fin (Module.finrank ℝ
    (EuclideanSpace ℝ (Fin 1)) + 1) // ¬ Even (i : ℕ)} ↦ Module.Basis.empty (ι := Fin
      (Module.finrank ℝ (twistedCohomology 𝓘(ℝ, PUnit.{1}) (𝓡 1) zeroConnection i.1))) _).choose
  f_tprod := (exists_dual_tprod_ιMulti_eq_one _ _).choose_spec

/-- The torsion of the degenerate model is `(⨂_{i even} det h_i) ⊗ f`: `chainTorsion = 1` (not the
junk value `0`), with no sign. -/
theorem torsion_degenerateModel : degenerateModel.torsion =
    (show torsionLine _ _ zeroConnection from
      (⨂ₜ[ℝ] i : {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 1) // Even (i : ℕ)},
        (exteriorPower.ιMulti ℝ _ (degenerateModel.h i.1) : Module.detLine ℝ _)) ⊗ₜ[ℝ]
          degenerateModel.f) := by
  simp only [TorsionModel.torsion, Matrix.chainTorsion_of_isEmpty _ _ _ _ _
    (fun _ ↦ Module.finrank_zero_of_subsingleton), inv_one]
  exact one_smul ℝ _

/-- The torsion of the degenerate model is a Reidemeister torsion of the circle (odd dimension,
`𝔤 = 0` unimodular). -/
theorem isReidemeisterTorsion_degenerateModel :
    IsReidemeisterTorsion 𝓘(ℝ, PUnit.{1}) (𝓡 1) zeroConnection degenerateModel.torsion :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact odd_one, fun v ↦ by
    convert map_zero (LinearMap.trace ℝ PUnit.{1}) using 2
    exact LinearMap.ext fun _ ↦ rfl, degenerateModel, Or.inl rfl⟩

instance : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun _ _ ↦ PiLp.ext fun j ↦ j.elim0⟩

/-- A point has no Reidemeister torsion: the torsion is defined in odd dimensions only. -/
theorem not_isReidemeisterTorsion_point :
    ∀ τ : torsionLine 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (0 : ∀ x : EuclideanSpace ℝ (Fin 0), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x →L[ℝ]
          GroupLieAlgebra 𝓘(ℝ, PUnit.{1}) (PUnit.{1})ˣ),
      ¬ IsReidemeisterTorsion 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 0 τ :=
  fun τ ↦ not_isReidemeisterTorsion_of_even 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 0 τ
    (by rw [finrank_euclideanSpace_fin]; exact Even.zero)

end LieGroup

namespace TrivialCircle

open LieGroup Filter Topology

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- Real-valued `k`-forms on the circle. -/
abbrev Form (k : ℕ) : Type := Circle → E1 [⋀^Fin k]→L[ℝ] ℝ

theorem infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

/-- The loop `t ↦ e^{2πit}`. -/
def loop (t : ℝ) : Circle := Circle.exp (2 * π * t)

theorem contMDiff_loop {n : WithTop ℕ∞} : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) n loop :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

theorem loop_add_one (t : ℝ) : loop (t + 1) = loop t :=
  Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩

theorem loop_eq_loop {s t : ℝ} (h : loop s = loop t) : ∃ m : ℤ, s = t + m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  refine ⟨m, ?_⟩
  have h2 : (2 * π) * (s - t - m) = 0 := by linear_combination hm
  have := (mul_eq_zero.1 h2).resolve_left (by positivity)
  linarith

theorem loop_surjective : Function.Surjective loop := fun p ↦
  ⟨Complex.arg (p : ℂ) / (2 * π), by
    simp only [loop]; rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg p⟩

theorem coe_loop (t : ℝ) : (loop t : ℂ) = Complex.exp (↑(2 * π * t) * Complex.I) := rfl

attribute [local instance] finrank_real_complex_fact'

theorem contMDiff_coe {n : WithTop ℕ∞} :
    ContMDiff (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) n (fun z ↦ (z : ℂ)) := by
  exact (contMDiff_coe_sphere (E := ℂ) (n := 1) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) n ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ))

theorem contMDiffAt_chart {n : WithTop ℕ∞} [IsManifold (𝓡 1) n Circle] (x0 : Circle) {p : Circle}
    (hp : p ∈ (extChartAt (𝓡 1) x0).source) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, E1) n (extChartAt (𝓡 1) x0) p := by
  have := (isOpen_extChartAt_source (I := 𝓡 1) x0).mem_nhds hp
  rw [extChartAt_source] at this
  exact (contMDiffOn_extChartAt (n := n)).contMDiffAt this

theorem mdifferentiableAt_symm (x0 : Circle) {y : E1} (hy : y ∈ (extChartAt (𝓡 1) x0).target) :
    MDifferentiableAt 𝓘(ℝ, E1) (𝓡 1) (extChartAt (𝓡 1) x0).symm y :=
  ((contMDiffOn_extChartAt_symm (n := ∞) x0).contMDiffAt
    ((isOpen_extChartAt_target x0).mem_nhds hy)).mdifferentiableAt infty_ne_zero

theorem eventually_mem_source (x0 : Circle) {t : ℝ} (ht : loop t ∈ (extChartAt (𝓡 1) x0).source) :
    ∀ᶠ s in 𝓝 t, loop s ∈ (extChartAt (𝓡 1) x0).source :=
  (contMDiff_loop (n := ∞)).continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source x0).mem_nhds ht)

/-- The velocity of the loop, read through the chart at `x0`. -/
theorem mfderiv_loop_eq (x0 : Circle) {t : ℝ} (ht : loop t ∈ (extChartAt (𝓡 1) x0).source) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) loop t (1 : ℝ) = mfderiv 𝓘(ℝ, E1) (𝓡 1) (extChartAt (𝓡 1) x0).symm
      (extChartAt (𝓡 1) x0 (loop t)) (fderiv ℝ (extChartAt (𝓡 1) x0 ∘ loop) t 1) := by
  set φ := extChartAt (𝓡 1) x0
  have hev : loop =ᶠ[𝓝 t] φ.symm ∘ (φ ∘ loop) := by
    filter_upwards [eventually_mem_source x0 ht] with s hs
    exact (φ.left_inv hs).symm
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E1) (φ ∘ loop) t :=
    ((contMDiffAt_chart (n := ∞) x0 ht).comp t contMDiff_loop.contMDiffAt).mdifferentiableAt
      infty_ne_zero
  have h2 := mdifferentiableAt_symm x0 (φ.map_source ht)
  rw [hev.mfderiv_eq]
  refine (mfderiv_comp_apply t h2 h1 (1 : ℝ)).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

theorem formInChartFin_apply (σ : Form 1) (x0 : Circle) (y w : E1) :
    formInChartFin (𝓡 1) σ x0 y (fun _ ↦ w) = σ ((extChartAt (𝓡 1) x0).symm y)
      (fun _ ↦ mfderiv 𝓘(ℝ, E1) (𝓡 1) (extChartAt (𝓡 1) x0).symm y w) := by
  simp only [formInChartFin, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  rfl

/-- A `1`-form evaluated on the velocity of the loop. -/
def ev1 (σ : Form 1) (t : ℝ) : ℝ := σ (loop t) (fun _ ↦ mfderiv 𝓘(ℝ, ℝ) (𝓡 1) loop t (1 : ℝ))

theorem ev1_eq_chart (σ : Form 1) (x0 : Circle) {t : ℝ}
    (ht : loop t ∈ (extChartAt (𝓡 1) x0).source) :
    ev1 σ t = formInChartFin (𝓡 1) σ x0 (extChartAt (𝓡 1) x0 (loop t))
      (fun _ ↦ fderiv ℝ (extChartAt (𝓡 1) x0 ∘ loop) t 1) := by
  rw [formInChartFin_apply, (extChartAt (𝓡 1) x0).left_inv ht]
  exact congrArg (fun w ↦ σ (loop t) (fun _ ↦ w)) (mfderiv_loop_eq x0 ht)

theorem apply_const_eq (Λ : E1 [⋀^Fin 1]→L[ℝ] ℝ) (w : E1) :
    Λ (fun _ ↦ w) = (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E1) (F := ℝ)
      (0 : Fin 1)).symm Λ w := by
  conv_lhs => rw [← (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E1) (F := ℝ)
    (0 : Fin 1)).apply_symm_apply Λ]
  rfl

theorem contDiff_ev1 (σ : Form 1) (hσ : IsSmoothForm (𝓡 1) σ) : ContDiff ℝ ∞ (ev1 σ) := by
  rw [contDiff_iff_contDiffAt]
  intro t0
  set x0 := loop t0
  set φ := extChartAt (𝓡 1) x0
  have h0 : loop t0 ∈ φ.source := mem_extChartAt_source x0
  have hg : ContDiffAt ℝ ω (φ ∘ loop) t0 :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_chart (n := ω) x0 h0).comp t0
      contMDiff_loop.contMDiffAt)
  have hω : ContDiffAt ℝ ∞ (formInChartFin (𝓡 1) σ x0) ((φ ∘ loop) t0) :=
    (hσ x0).contDiffAt ((isOpen_extChartAt_target x0).mem_nhds (φ.map_source h0))
  have hd : ContDiffAt ℝ ∞ (fun t ↦ fderiv ℝ (φ ∘ loop) t) t0 := hg.fderiv_right le_top
  have hL := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E1) (F := ℝ)
    (0 : Fin 1)).symm.contDiff (n := ∞)
  have key : ContDiffAt ℝ ∞ (fun t ↦ formInChartFin (𝓡 1) σ x0 (φ (loop t))
      (fun _ ↦ fderiv ℝ (φ ∘ loop) t 1)) t0 := by
    simp_rw [apply_const_eq]
    exact (hL.contDiffAt.comp t0 (hω.comp t0 (hg.of_le le_top))).clm_apply
      (hd.clm_apply contDiffAt_const)
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_source x0 h0] with t ht
  exact ev1_eq_chart σ x0 ht

local notation "Iu" => 𝓘(ℝ, ℝ)

/-- The trivial connection of `ℝˣ` on the circle. -/
def A0 : ∀ x : Circle, TangentSpace (𝓡 1) x →L[ℝ] GroupLieAlgebra Iu ℝˣ := 0

theorem twistedDiff_A0 {k : ℕ} (σ : Form k) :
    twistedDiff Iu (𝓡 1) A0 σ = fun x ↦ extDerivForm (𝓡 1) σ x := by
  funext x
  have : lieWedge Iu (𝓡 1) A0 σ x = 0 := by
    ext v
    simp only [lieWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans rfl
    change (-1 : ℤ) ^ (i : ℕ) • (lieBracketL Iu ℝˣ 0 _) = 0
    simp
  simp [twistedDiff, this]

theorem form1_ext {Λ Λ' : E1 [⋀^Fin 1]→L[ℝ] ℝ} (h : ∀ w, Λ (fun _ ↦ w) = Λ' (fun _ ↦ w)) :
    Λ = Λ' := by
  ext v
  have : v = fun _ ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [this]; exact h _

/-- A function as a `0`-form. -/
def toForm0 (f : Circle → ℝ) : Form 0 :=
  fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E1 (Fin 0) (f x)

theorem toForm0_val (η : Form 0) : toForm0 (fun x ↦ η x 0) = η := by
  funext x; ext v; simp [toForm0, Subsingleton.elim v 0]

theorem formInChartFin_toForm0 (f : Circle → ℝ) (x0 : Circle) :
    formInChartFin (𝓡 1) (toForm0 f) x0 = fun y ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ E1 (Fin 0) (f ((extChartAt (𝓡 1) x0).symm y)) := by
  funext y; ext v; rfl

theorem isSmoothForm_toForm0 {f : Circle → ℝ} (hf : ContMDiff (𝓡 1) Iu ∞ f) :
    IsSmoothForm (𝓡 1) (toForm0 f) := by
  intro x0
  rw [formInChartFin_toForm0]
  have h : ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡 1) x0).symm) (extChartAt (𝓡 1) x0).target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x0))
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E1 ℝ (Fin 0)).contDiff.comp_contDiffOn h

theorem contMDiff_of_isSmoothForm {f : Circle → ℝ} (hf : IsSmoothForm (𝓡 1) (toForm0 f)) :
    ContMDiff (𝓡 1) Iu ∞ f := by
  intro x0
  set φ := extChartAt (𝓡 1) x0
  have h1 : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target := by
    have := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E1 ℝ (Fin 0)).symm.contDiff
      |>.comp_contDiffOn
      (hf x0)
    rw [formInChartFin_toForm0] at this
    convert this using 1
    funext y; rfl
  have hsrc : φ.source ∈ 𝓝 x0 := extChartAt_source_mem_nhds x0
  have h2 : ContMDiffOn (𝓡 1) Iu ∞ ((f ∘ φ.symm) ∘ φ) φ.source := by
    refine (contMDiffOn_iff_contDiffOn.2 h1).comp ?_ φ.mapsTo
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  refine (h2.contMDiffAt hsrc).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with p hp
  simp [φ.left_inv hp]

theorem extDerivForm_toForm0 {f : Circle → ℝ} (hf : IsSmoothForm (𝓡 1) (toForm0 f)) (x : Circle)
    (v : E1) : extDerivForm (𝓡 1) (toForm0 f) x (fun _ ↦ v) = mfderiv (𝓡 1) Iu f x v := by
  set φ := extChartAt (𝓡 1) x
  have hd : DifferentiableAt ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E1 (Fin 0)
      (f (φ.symm y))) (φ x) := by
    have := ((hf x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChartAt_target x))).differentiableAt infty_ne_zero
    rwa [formInChartFin_toForm0] at this
  have hmd : MDifferentiableAt (𝓡 1) Iu f x :=
    (contMDiff_of_isSmoothForm hf x).mdifferentiableAt infty_ne_zero
  rw [extDerivForm, ModelWithCorners.range_eq_univ, extDerivWithin_univ, formInChartFin_toForm0,
    extDeriv_apply hd, hmd.mfderiv]
  simp [writtenInExtChartAt]
  rfl

theorem mfderiv_loop_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Circle → F}
    {t : ℝ} (hg : MDifferentiableAt (𝓡 1) 𝓘(ℝ, F) g (loop t)) :
    mfderiv (𝓡 1) 𝓘(ℝ, F) g (loop t) (mfderiv Iu (𝓡 1) loop t (1 : ℝ)) = deriv (g ∘ loop) t := by
  refine (mfderiv_comp_apply t hg ((contMDiff_loop (n := ∞) t).mdifferentiableAt infty_ne_zero)
    (1 : ℝ)).symm.trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

theorem ev1_d {f : Circle → ℝ} (hf : IsSmoothForm (𝓡 1) (toForm0 f)) (t : ℝ) :
    ev1 (twistedDiff Iu (𝓡 1) A0 (toForm0 f)) t = deriv (f ∘ loop) t := by
  simp only [ev1, twistedDiff_A0]
  exact (extDerivForm_toForm0 hf (loop t) _).trans <|
    mfderiv_loop_apply ((contMDiff_of_isSmoothForm hf (loop t)).mdifferentiableAt
    infty_ne_zero)

theorem hasDerivAt_coe_loop (t : ℝ) : HasDerivAt (fun s ↦ ((loop s : Circle) : ℂ))
    ((loop t : ℂ) * (2 * π * Complex.I)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ ((2 * π * s : ℝ) : ℂ) * Complex.I) (2 * π * Complex.I) t := by
    have := (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I
    simpa using this
  exact h.cexp

theorem mfderiv_loop_ne (t : ℝ) : mfderiv Iu (𝓡 1) loop t (1 : ℝ) ≠ 0 := by
  intro h
  have := mfderiv_loop_apply (g := fun z : Circle ↦ (z : ℂ))
    ((contMDiff_coe (n := ∞) (loop t)).mdifferentiableAt infty_ne_zero)
  rw [h, map_zero, show ((fun z : Circle ↦ (z : ℂ)) ∘ loop) = fun s ↦ ((loop s : Circle) : ℂ)
    from rfl, (hasDerivAt_coe_loop t).deriv] at this
  have hz : (loop t : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  exact mul_ne_zero hz h2 this.symm

/-- The smooth `k`-forms. -/
def smoothForms (k : ℕ) : Submodule ℝ (Form k) where
  carrier := {σ | IsSmoothForm (𝓡 1) σ}
  add_mem' {a b} ha hb x := by
    have : formInChartFin (𝓡 1) (a + b) x =
        formInChartFin (𝓡 1) a x + formInChartFin (𝓡 1) b x := by
      funext y; ext v; rfl
    rw [this]; exact (ha x).add (hb x)
  zero_mem' x := by
    have : formInChartFin (𝓡 1) (0 : Form k) x = 0 := by funext y; ext v; rfl
    rw [this]; exact contDiffOn_const
  smul_mem' c a ha x := by
    have : formInChartFin (𝓡 1) (c • a) x = c • formInChartFin (𝓡 1) a x := by
      funext y; ext v; rfl
    rw [this]; exact (ha x).const_smul c

theorem isSmoothForm_of_mem {k : ℕ} {σ : Form k} (h : σ ∈ twistedCocycles Iu (𝓡 1) A0 k) :
    IsSmoothForm (𝓡 1) σ :=
  (Submodule.span_le.2 (fun _ hσ ↦ hσ.1) : twistedCocycles Iu (𝓡 1) A0 k ≤ smoothForms k) h

theorem const_of_closed (η : Form 0) (hs : IsSmoothForm (𝓡 1) η)
    (hc : twistedDiff Iu (𝓡 1) A0 η = 0) (x y : Circle) : η x = η y := by
  rw [← toForm0_val η] at hs hc ⊢
  set f := fun x ↦ η x 0
  have hmd := contMDiff_of_isSmoothForm hs
  have hz : ∀ p v, mfderiv (𝓡 1) Iu f p v = 0 := fun p v ↦ by
    have h1 := congrFun hc p
    rw [twistedDiff_A0] at h1
    simp only [Pi.zero_apply] at h1
    have h2 := extDerivForm_toForm0 hs p v
    rw [h1] at h2
    exact h2.symm.trans rfl
  have hfl : ContDiff ℝ ∞ (f ∘ loop) := contMDiff_iff_contDiff.1 (hmd.comp contMDiff_loop)
  have hconst : ∀ s t, f (loop s) = f (loop t) := by
    refine is_const_of_deriv_eq_zero (f := f ∘ loop) (hfl.differentiable infty_ne_zero) ?_
    intro t
    rw [← mfderiv_loop_apply ((hmd (loop t)).mdifferentiableAt infty_ne_zero), hz]
    rfl
  obtain ⟨s, rfl⟩ := loop_surjective x
  obtain ⟨t, rfl⟩ := loop_surjective y
  simp only [toForm0]; rw [hconst s t]

theorem closed_toForm0_const (c : ℝ) : twistedDiff Iu (𝓡 1) A0 (toForm0 fun _ ↦ c) = 0 := by
  have hs := isSmoothForm_toForm0 (contMDiff_const (c := c))
  rw [twistedDiff_A0]
  funext p
  exact form1_ext fun w ↦ by rw [extDerivForm_toForm0 hs]; simp; rfl

theorem toForm0_const_mem (c : ℝ) :
    toForm0 (fun _ ↦ c) ∈ twistedCocycles Iu (𝓡 1) A0 0 :=
  Submodule.subset_span ⟨isSmoothForm_toForm0 contMDiff_const, closed_toForm0_const c⟩

/-- Evaluation of a closed `0`-form at `1`. -/
def L0 : twistedCocycles Iu (𝓡 1) A0 0 →ₗ[ℝ] ℝ where
  toFun η := η.1 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem L0_const (c : ℝ) : L0 ⟨_, toForm0_const_mem c⟩ = c := by simp [L0, toForm0]

theorem L0_surjective : Function.Surjective L0 := fun c ↦ ⟨_, L0_const c⟩

/-- The constant `0`-forms. -/
def constForms : Submodule ℝ (Form 0) where
  carrier := {η | ∀ x y, η x = η y}
  add_mem' ha hb x y := by simp [ha x y, hb x y]
  zero_mem' _ _ := rfl
  smul_mem' c a ha x y := by simp [ha x y]

theorem ker_L0 : LinearMap.ker L0 =
    (twistedCoboundaries Iu (𝓡 1) A0 0).comap (twistedCocycles Iu (𝓡 1) A0 0).subtype := by
  have hc : twistedCocycles Iu (𝓡 1) A0 0 ≤ constForms :=
    Submodule.span_le.2 fun η hη ↦ const_of_closed η hη.1 hη.2
  show _ = Submodule.comap _ ⊥
  rw [Submodule.comap_bot, Submodule.ker_subtype]
  ext η
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  refine ⟨fun h ↦ Subtype.ext (funext fun x ↦ ?_), fun h ↦ by rw [h, map_zero]⟩
  ext v
  rw [hc η.2 x 1, Subsingleton.elim v 0]
  exact h

/-- `H⁰ ≅ ℝ` for the trivial connection on the circle. -/
def eH0 : twistedCohomology Iu (𝓡 1) A0 0 ≃ₗ[ℝ] ℝ :=
  (Submodule.quotEquivOfEq _ _ ker_L0.symm).trans (L0.quotKerEquivOfSurjective L0_surjective)

theorem eH0_mk (η : twistedCocycles Iu (𝓡 1) A0 0) : eH0 (Submodule.Quotient.mk η) = L0 η := by
  simp [eH0, LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

theorem subsingleton_form (k : ℕ) : Subsingleton (E1 [⋀^Fin (k + 2)]→L[ℝ] ℝ) :=
  ⟨fun a b ↦ by
    ext v
    have hv : ¬ LinearIndependent ℝ v := fun hli ↦ by
      have := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at this
      omega
    exact (a.toAlternatingMap.map_linearDependent v hv).trans
      (b.toAlternatingMap.map_linearDependent v hv).symm⟩

theorem mem_cocycles1 {σ : Form 1} (hs : IsSmoothForm (𝓡 1) σ) :
    σ ∈ twistedCocycles Iu (𝓡 1) A0 1 :=
  Submodule.subset_span ⟨hs, funext fun _ ↦ (subsingleton_form 0).elim _ _⟩

theorem ev1_add (a b : Form 1) : ev1 (a + b) = ev1 a + ev1 b := rfl

theorem ev1_smul (c : ℝ) (a : Form 1) : ev1 (c • a) = c • ev1 a := rfl

/-- Integration of a closed `1`-form over the circle. -/
def L1 : twistedCocycles Iu (𝓡 1) A0 1 →ₗ[ℝ] ℝ where
  toFun σ := ∫ t in (0 : ℝ)..1, ev1 σ.1 t
  map_add' a b := by
    simp only [Submodule.coe_add, ev1_add, Pi.add_apply]
    exact intervalIntegral.integral_add
      ((contDiff_ev1 _ (isSmoothForm_of_mem a.2)).continuous.intervalIntegrable _ _)
      ((contDiff_ev1 _ (isSmoothForm_of_mem b.2)).continuous.intervalIntegrable _ _)
  map_smul' c a := by
    simp only [SetLike.val_smul, ev1_smul, Pi.smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul, RingHom.id_apply]

/-- `1`-forms with continuous restriction to the loop and integral `0`. -/
def P1 : Submodule ℝ (Form 1) where
  carrier := {σ | Continuous (ev1 σ) ∧ ∫ t in (0 : ℝ)..1, ev1 σ t = 0}
  add_mem' {a b} ha hb := ⟨by rw [ev1_add]; exact ha.1.add hb.1, by
    rw [ev1_add]; simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (ha.1.intervalIntegrable _ _) (hb.1.intervalIntegrable _ _),
      ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨by change Continuous fun _ : ℝ ↦ (0 : ℝ); exact continuous_const, by
    change ∫ _ in (0 : ℝ)..1, (0 : ℝ) = 0; simp⟩
  smul_mem' c a ha := ⟨by rw [ev1_smul]; exact ha.1.const_smul c, by
    rw [ev1_smul]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, ha.2, mul_zero]⟩

theorem coboundaries_le : twistedCoboundaries Iu (𝓡 1) A0 1 ≤ P1 := by
  show Submodule.span ℝ (twistedDiff Iu (𝓡 1) A0 '' {η | IsSmoothForm (𝓡 1) η}) ≤ P1
  refine Submodule.span_le.2 ?_
  rintro _ ⟨η, hη, rfl⟩
  rw [← toForm0_val η] at hη ⊢
  set f := fun x ↦ η x 0
  have hfl : ContDiff ℝ ∞ (f ∘ loop) :=
    contMDiff_iff_contDiff.1 ((contMDiff_of_isSmoothForm hη).comp contMDiff_loop)
  have he : ev1 (twistedDiff Iu (𝓡 1) A0 (toForm0 f)) = deriv (f ∘ loop) := funext (ev1_d hη)
  refine ⟨by rw [he]; exact hfl.continuous_deriv one_le_infty, ?_⟩
  rw [he, intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ (hfl.differentiable infty_ne_zero) x)
    ((hfl.continuous_deriv one_le_infty).intervalIntegrable _ _)]
  have : loop 1 = loop 0 := by simpa using loop_add_one 0
  simp [this]

theorem mfderiv_loop_add_one (t : ℝ) :
    mfderiv Iu (𝓡 1) loop (t + 1) (1 : ℝ) = mfderiv Iu (𝓡 1) loop t (1 : ℝ) := by
  have h : loop ∘ (· + 1) = loop := funext loop_add_one
  have hd : MDifferentiableAt Iu Iu (· + (1 : ℝ)) t :=
    ((contDiff_id.add (contDiff_const (c := (1 : ℝ)))).contMDiff (n := ∞) t).mdifferentiableAt
      infty_ne_zero
  have := mfderiv_comp_apply t ((contMDiff_loop (n := ∞) (t + 1)).mdifferentiableAt infty_ne_zero)
    hd (1 : ℝ)
  rw [h, mfderiv_eq_fderiv] at this
  have hfd : fderiv ℝ (fun x : ℝ ↦ x + 1) t (1 : ℝ) = 1 := by simp
  exact (this.trans (congrArg (mfderiv Iu (𝓡 1) loop (t + 1)) hfd)).symm

theorem ev1_periodic (σ : Form 1) : Function.Periodic (ev1 σ) 1 := fun t ↦ by
  rw [ev1, ev1, mfderiv_loop_add_one, loop_add_one]

theorem exists_smul_eq_of_ne (v w : E1) (hv : v ≠ 0) : ∃ c : ℝ, c • v = w :=
  (finrank_eq_one_iff_of_nonzero' v hv).1 (finrank_euclideanSpace_fin) w

theorem exact_of_integral_zero (σ : Form 1) (hs : IsSmoothForm (𝓡 1) σ)
    (h0 : ∫ t in (0 : ℝ)..1, ev1 σ t = 0) :
    ∃ η : Form 0, IsSmoothForm (𝓡 1) η ∧ twistedDiff Iu (𝓡 1) A0 η = σ := by
  have hg := contDiff_ev1 σ hs
  set g := ev1 σ
  set F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hF : ∀ t, HasDerivAt F (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  have hFd : deriv F = g := funext fun t ↦ (hF t).deriv
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hF t).differentiableAt, hFd ▸ hg⟩
  have hFp : Function.Periodic F 1 := fun t ↦ by
    simp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.continuous.intervalIntegrable 0 t)
      (hg.continuous.intervalIntegrable t (t + 1)), (ev1_periodic σ).intervalIntegral_add_eq t 0,
      zero_add, h0, add_zero]
  have hFe : ∀ s t, loop s = loop t → F s = F t := fun s t h ↦ by
    obtain ⟨m, rfl⟩ := loop_eq_loop h
    simpa using hFp.int_mul m t
  have hloop : ∀ p : Circle, loop (Complex.arg (p : ℂ) / (2 * π)) = p := fun p ↦ by
    simp only [loop]; rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg _
  set f : Circle → ℝ := fun p ↦ F (Complex.arg (p : ℂ) / (2 * π))
  have hfl : ∀ t, f (loop t) = F t := fun t ↦ hFe _ _ (hloop _)
  have hfs : ContMDiff (𝓡 1) Iu ∞ f := by
    intro x0
    obtain ⟨t0, rfl⟩ := loop_surjective x0
    have hθ : ∀ p, f p = ((F ∘ fun r ↦ t0 + r / (2 * π)) ∘
        fun p : Circle ↦ Complex.arg ((p * (loop t0)⁻¹ : Circle) : ℂ)) p := fun p ↦ by
      refine hFe _ _ ?_
      rw [hloop]
      simp only [loop]
      rw [mul_add, mul_div_cancel₀ _ (by positivity), Circle.exp_add, Circle.exp_arg,
        mul_comm p, ← mul_assoc, mul_inv_cancel, one_mul]
    have harg : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Complex.arg z) 1 := by
      have e : (fun z : ℂ ↦ Complex.arg z) = fun z ↦ (Complex.log z).im :=
        funext fun z ↦ (Complex.log_im z).symm
      rw [e]
      exact Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log (by simp : (1 : ℂ) ∈ Complex.slitPlane)).restrict_scalars ℝ)
    have hmul : ContMDiff (𝓡 1) (𝓡 1) ω (fun p : Circle ↦ p * (loop t0)⁻¹) :=
      contMDiff_id.mul contMDiff_const
    have hm : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun p : Circle ↦ ((p * (loop t0)⁻¹ : Circle) : ℂ)) :=
      contMDiff_coe.comp (hmul.of_le le_top)
    have hA : ContMDiffAt (𝓡 1) Iu ∞
        (fun p : Circle ↦ Complex.arg ((p * (loop t0)⁻¹ : Circle) : ℂ)) (loop t0) :=
      harg.contMDiffAt.comp_of_eq (hm (loop t0)) (by simp)
    rw [show f = _ from funext hθ]
    exact ((hFs.comp (contDiff_const.add (contDiff_id.div_const _))).contMDiff (n := ∞)
      ).contMDiffAt.comp _ hA
  refine ⟨toForm0 f, isSmoothForm_toForm0 hfs, ?_⟩
  rw [twistedDiff_A0]
  funext p
  obtain ⟨t, rfl⟩ := loop_surjective p
  refine form1_ext fun w ↦ ?_
  set v0 : E1 := mfderiv Iu (𝓡 1) loop t (1 : ℝ)
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_ne v0 w (mfderiv_loop_ne t)
  refine (extDerivForm_toForm0 (isSmoothForm_toForm0 hfs) _ _).trans ?_
  have e1 : mfderiv (𝓡 1) Iu f (loop t) (c • v0) = c • mfderiv (𝓡 1) Iu f (loop t) v0 :=
    ContinuousLinearMap.map_smul _ _ _
  have e2 : σ (loop t) (fun _ ↦ c • v0) = c • σ (loop t) (fun _ ↦ v0) := by
    rw [apply_const_eq, apply_const_eq, map_smul]
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine congrArg (c • ·) ?_
  have := mfderiv_loop_apply ((hfs (loop t)).mdifferentiableAt infty_ne_zero)
  rw [show f ∘ loop = F from funext hfl, hFd] at this
  exact this

/-- `Kmap z w = Im (conj z * w)`. -/
def Kmap : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
    ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)

/-- The angular form `dθ = Im (z̄ dz)` on the circle. -/
def angForm : Form 1 := fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E1 ℝ (0 : Fin 1)
  ((Kmap (p : ℂ)).comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) p : E1 →L[ℝ] ℂ))

theorem ev1_angForm (t : ℝ) : ev1 angForm t = 2 * π := by
  show Kmap (loop t : ℂ) (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (loop t)
    (mfderiv Iu (𝓡 1) loop t (1 : ℝ))) = 2 * π
  rw [mfderiv_loop_apply ((contMDiff_coe (n := ∞) (loop t)).mdifferentiableAt infty_ne_zero),
    show ((fun z : Circle ↦ (z : ℂ)) ∘ loop) = fun s ↦ ((loop s : Circle) : ℂ) from rfl,
    (hasDerivAt_coe_loop t).deriv]
  have h1 : (starRingEnd ℂ) (loop t : ℂ) * (loop t : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  simp [Kmap, ← mul_assoc, h1]

theorem isSmoothForm_angForm : IsSmoothForm (𝓡 1) angForm := by
  intro x0
  set φ := extChartAt (𝓡 1) x0
  have hc : ContDiffOn ℝ ω ((fun z : Circle ↦ (z : ℂ)) ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_coe.comp_contMDiffOn (contMDiffOn_extChartAt_symm x0))
  have hD : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ ((fun z : Circle ↦ (z : ℂ)) ∘ φ.symm) y) φ.target :=
    hc.fderiv_of_isOpen (isOpen_extChartAt_target x0) le_top
  have hK : ContDiffOn ℝ ∞ (fun y ↦ Kmap (((fun z : Circle ↦ (z : ℂ)) ∘ φ.symm) y)) φ.target :=
    Kmap.contDiff.comp_contDiffOn (hc.of_le le_top)
  have hL := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E1) (F := ℝ)
    (0 : Fin 1)).contDiff (n := ∞)
  refine (hL.comp_contDiffOn (hK.clm_comp hD)).congr fun y hy ↦ ?_
  refine form1_ext fun w ↦ ?_
  rw [formInChartFin_apply]
  show Kmap _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) _ (φ.symm y) (mfderiv 𝓘(ℝ, E1) (𝓡 1) φ.symm y w)) =
    Kmap _ (fderiv ℝ _ y w)
  refine congrArg (Kmap _) ?_
  rw [← mfderiv_eq_fderiv]
  exact (mfderiv_comp_apply y ((contMDiff_coe (n := ∞) _).mdifferentiableAt infty_ne_zero)
    (mdifferentiableAt_symm x0 hy) w).symm

/-- The normalised angular form `dθ / 2π`, a closed `1`-form of integral `1`. -/
def rep1 : twistedCocycles Iu (𝓡 1) A0 1 :=
  (2 * π)⁻¹ • ⟨angForm, mem_cocycles1 isSmoothForm_angForm⟩

theorem L1_rep1 : L1 rep1 = 1 := by
  rw [rep1, map_smul]
  show (2 * π)⁻¹ • ∫ t in (0 : ℝ)..1, ev1 angForm t = 1
  simp only [ev1_angForm, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem L1_surjective : Function.Surjective L1 := fun r ↦
  ⟨r • rep1, by rw [map_smul, L1_rep1, smul_eq_mul, mul_one]⟩

theorem ker_L1 : LinearMap.ker L1 =
    (twistedCoboundaries Iu (𝓡 1) A0 1).comap (twistedCocycles Iu (𝓡 1) A0 1).subtype := by
  ext σ
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · intro h
    obtain ⟨η, hη, hd⟩ := exact_of_integral_zero σ.1 (isSmoothForm_of_mem σ.2) h
    rw [← hd]
    show _ ∈ Submodule.span ℝ _
    exact Submodule.subset_span ⟨η, hη, rfl⟩
  · intro h; exact (coboundaries_le h).2

/-- `H¹ ≅ ℝ` for the trivial connection on the circle, by integration. -/
def eH1 : twistedCohomology Iu (𝓡 1) A0 1 ≃ₗ[ℝ] ℝ :=
  (Submodule.quotEquivOfEq _ _ ker_L1.symm).trans (L1.quotKerEquivOfSurjective L1_surjective)

theorem eH1_mk (σ : twistedCocycles Iu (𝓡 1) A0 1) : eH1 (Submodule.Quotient.mk σ) = L1 σ := by
  simp [eH1, LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem circle_c0 : circleDeltaComplex.c 0 = 1 := rfl

theorem circle_c1 : circleDeltaComplex.c 1 = 1 := rfl

theorem circle_c (k : ℕ) : circleDeltaComplex.c (k + 2) = 0 := by
  show (if k + 2 ≤ 1 then 1 else 0) = 0
  exact if_neg (by omega)

instance (k : ℕ) : IsEmpty (Fin (circleDeltaComplex.c (k + 2))) := by
  rw [circle_c]; infer_instance

/-- The identity frames (the connection is trivial). -/
def Uid : ∀ k, Fin (circleDeltaComplex.c k) → (Fin k → ℝ) → ℝ →L[ℝ] ℝ :=
  fun _ _ _ ↦ ContinuousLinearMap.id ℝ ℝ

theorem coboundary_Uid (k : ℕ) (φ : Fin (circleDeltaComplex.c k) → ℝ) :
    circleDeltaComplex.coboundary Uid k φ = 0 := by
  rcases k with _ | k
  · funext e
    rw [coboundary_circle Uid φ e ⟨0, by rw [circle_c0]; exact Nat.zero_lt_one⟩]
    simp [Uid]
  · funext e; exact isEmptyElim e

/-- The basis `1` of `𝔤 = ℝ`. -/
def bR : Module.Basis (Fin (Module.finrank ℝ ℝ)) ℝ ℝ :=
  (Module.Basis.singleton (Fin 1) ℝ).reindex (finCongr (Module.finrank_self ℝ).symm)

theorem bR_repr (x : ℝ) (j : Fin (Module.finrank ℝ ℝ)) : bR.repr x j = x := by simp [bR]

theorem coboundaryMatrix_Uid (k : ℕ) : circleDeltaComplex.coboundaryMatrix Uid bR k = 0 := by
  ext r t; simp [SmoothDeltaComplex.coboundaryMatrix, coboundary_Uid]

/-- A basis of a line, from an isomorphism with `ℝ`. -/
def basisOfEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] (e : V ≃ₗ[ℝ] ℝ) :
    Module.Basis (Fin (Module.finrank ℝ V)) ℝ V :=
  ((Module.Basis.singleton (Fin 1) ℝ).map e.symm).reindex
    (finCongr (by rw [e.finrank_eq, Module.finrank_self]))

theorem basisOfEquiv_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (e : V ≃ₗ[ℝ] ℝ)
    (a : Fin (Module.finrank ℝ V)) : basisOfEquiv e a = e.symm 1 := by
  simp [basisOfEquiv]

instance (k : ℕ) : Subsingleton (twistedCohomology Iu (𝓡 1) A0 (k + 2)) := by
  have := subsingleton_form k
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Subsingleton.elim a b]

theorem finrank_H0 : Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 0) = 1 := by
  rw [eH0.finrank_eq, Module.finrank_self]

theorem finrank_H1 : Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 1) = 1 := by
  rw [eH1.finrank_eq, Module.finrank_self]

/-- The bases of `H⁰ ≅ ℝ` (the constant `1`), `H¹ ≅ ℝ` (`dθ/2π`) and `Hⁱ = 0`, `i ≥ 2`. -/
def hB : (i : ℕ) → Module.Basis (Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i))) ℝ
    (twistedCohomology Iu (𝓡 1) A0 i)
  | 0 => basisOfEquiv eH0
  | 1 => basisOfEquiv eH1
  | k + 2 => haveI := isEmpty_fin_finrank (twistedCohomology Iu (𝓡 1) A0 (k + 2))
    Module.Basis.empty _

/-- The constant `0`-form `1`. -/
def rep0 : twistedCocycles Iu (𝓡 1) A0 0 := ⟨toForm0 fun _ ↦ 1, toForm0_const_mem 1⟩

/-- Closed representatives. -/
def repB : (i : ℕ) → Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i)) →
    twistedCocycles Iu (𝓡 1) A0 i
  | 0, _ => rep0
  | 1, _ => rep1
  | k + 2, a => haveI := isEmpty_fin_finrank (twistedCohomology Iu (𝓡 1) A0 (k + 2))
    isEmptyElim a

theorem mk_repB : ∀ (i : ℕ) (a : Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i))),
    (Submodule.Quotient.mk (repB i a) : twistedCohomology Iu (𝓡 1) A0 i) = hB i a
  | 0, a => by
    show Submodule.Quotient.mk rep0 = basisOfEquiv eH0 a
    rw [basisOfEquiv_apply, LinearEquiv.eq_symm_apply, eH0_mk]
    exact L0_const 1
  | 1, a => by
    show Submodule.Quotient.mk rep1 = basisOfEquiv eH1 a
    rw [basisOfEquiv_apply, LinearEquiv.eq_symm_apply, eH1_mk, L1_rep1]
  | k + 2, a => by
    have := isEmpty_fin_finrank (twistedCohomology Iu (𝓡 1) A0 (k + 2))
    exact isEmptyElim a

theorem span_const_top {n m : ℕ} (hn : n = 1) (hm : 0 < m) (z : Fin m → Fin n → ℝ)
    (hz : ∀ a r, z a r = 1) : Submodule.span ℝ (range z) = ⊤ := by
  subst hn
  rw [eq_top_iff]
  intro v _
  have : v = v 0 • z ⟨0, hm⟩ := funext fun r ↦ by rw [Subsingleton.elim r 0]; simp [hz]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem deRhamMap_one (σ : Form 1) (s : Fin (circleDeltaComplex.c 1)) :
    circleDeltaComplex.deRhamMap Uid 1 σ s = ∫ t in (0 : ℝ)..1, ev1 σ t := by
  have hsimp : circleDeltaComplex.simplex 1 s = loop ∘ (fun x : Fin 1 → ℝ ↦ x 0) :=
    funext fun x ↦ by
      show Circle.exp (2 * π * ∑ j, x j) = Circle.exp (2 * π * x 0)
      rw [Fin.sum_univ_one]
  have hint : ∀ x : Fin 1 → ℝ, Uid 1 s x (σ (circleDeltaComplex.simplex 1 s x) fun j ↦
      mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 1) (circleDeltaComplex.simplex 1 s) x (Pi.single j 1)) =
      ev1 σ (x 0) := by
    intro x
    rw [hsimp]
    show σ (loop (x 0)) _ = σ (loop (x 0)) _
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
    have hp : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) Iu (fun x : Fin 1 → ℝ ↦ x 0) x :=
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff (n := ∞) x).mdifferentiableAt infty_ne_zero
    refine (mfderiv_comp_apply x ((contMDiff_loop (n := ∞) (x 0)).mdifferentiableAt
      infty_ne_zero) hp _).trans ?_
    rw [mfderiv_eq_fderiv, (hasFDerivAt_apply (0 : Fin 1) x).fderiv]
    rfl
  have hS : {x : Fin 1 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 := by
    ext x; simp [Fin.forall_fin_one]
  simp only [SmoothDeltaComplex.deRhamMap, hint]
  rw [hS]
  refine ((volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (ev1 σ) (Icc 0 1)).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem isFlatConnection_A0 :
    IsSmoothForm (𝓡 1) (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E1 ℝ (0 : Fin 1)
        (A0 x : E1 →L[ℝ] ℝ)) ∧
      ∀ x v w, curvatureForm Iu (𝓡 1) A0 x v w = 0 := by
  refine ⟨fun x ↦ (contDiffOn_const (c := (0 : E1 [⋀^Fin 1]→L[ℝ] ℝ))).congr fun y _ ↦ by
    ext v; rfl, fun x v w ↦ ?_⟩
  have : formInChart Iu (𝓡 1) A0 x = fun _ ↦ 0 := by funext y; ext v; rfl
  simp only [curvatureForm, this]
  simp [extDerivWithin, A0, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem deRham0 (s : Fin (circleDeltaComplex.c 0)) :
    circleDeltaComplex.deRhamMap Uid 0 (toForm0 fun _ ↦ 1) s = 1 := by
  rw [SmoothDeltaComplex.deRhamMap_zero]; rfl

theorem pairing0 (a a' : Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 0))) :
    ∑ r, (1 : ℝ) * bR.repr (circleDeltaComplex.deRhamMap Uid 0 (repB 0 a' : Form 0)
      (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2 = if a = a' then 1 else 0 := by
  obtain rfl : a = a' := (finCongr finrank_H0).injective (Subsingleton.elim _ _)
  simp only [bR_repr, one_mul]
  refine (Finset.sum_congr rfl fun r _ ↦ deRham0 _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, circle_c0, Module.finrank_self]
  simp

theorem pairing1 (a a' : Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 1))) :
    ∑ r, (1 : ℝ) * bR.repr (circleDeltaComplex.deRhamMap Uid 1 (repB 1 a' : Form 1)
      (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2 = if a = a' then 1 else 0 := by
  obtain rfl : a = a' := (finCongr finrank_H1).injective (Subsingleton.elim _ _)
  simp only [bR_repr, one_mul, deRhamMap_one]
  have h1 : ∫ t in (0 : ℝ)..1, ev1 (repB 1 a : Form 1) t = 1 := L1_rep1
  refine (Finset.sum_congr rfl fun r _ ↦ h1).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, circle_c1, Module.finrank_self]
  simp

/-- A functional `1` on `det H¹` exists. -/
theorem exists_fB : ∃ f : Module.Dual ℝ (⨂[ℝ] i : {i : Fin (Module.finrank ℝ E1 + 1) //
    ¬ Even (i : ℕ)}, Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1)),
    f (⨂ₜ[ℝ] i, (exteriorPower.ιMulti ℝ _ (hB i.1) :
      Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1))) = 1 :=
  exists_dual_tprod_ιMulti_eq_one _ _

/-- The trivial connection of `ℝˣ` on the circle `S¹` (one vertex, one edge `t ↦ e^{2πit}`,
identity frames): `𝔤 = ℝ`, `H⁰ ≅ ℝ` with basis the constant `1`, `H¹ ≅ ℝ` with basis
`[dθ/2π]`, dual cycles `1` in `C₀ = C₁ = ℝ`, all coboundary matrices `0`.
This is the model with `A = 0` on the circle, where `H⁰ ≅ H¹ ≅ ℝ`. -/
def circleTrivialModel : TorsionModel Iu (𝓡 1) A0 where
  isFlatConnection := isFlatConnection_A0
  T := circleDeltaComplex
  U := Uid
  isFlatFrame _ _ := isFlatFrame_zero_id Iu (𝓡 1) _
  b := bR
  h := hB
  rep := repB
  mk_rep := mk_repB
  z _ _ _ := 1
  transpose_mul_transpose k := by rw [coboundaryMatrix_Uid, coboundaryMatrix_Uid]; simp
  span_zero := by
    rw [span_const_top (by rw [circle_c0, Module.finrank_self]) (by rw [finrank_H0]; norm_num) _
      (fun _ _ ↦ rfl), top_sup_eq]
  span_succ i := by
    rcases i with _ | k
    · rw [span_const_top (by rw [circle_c1, Module.finrank_self]) (by rw [finrank_H1]; norm_num) _
        (fun _ _ ↦ rfl), top_sup_eq, eq_comm, eq_top_iff]
      intro v _
      simp [coboundaryMatrix_Uid]
    · have : IsEmpty (Fin (circleDeltaComplex.c (k + 1 + 1) * Module.finrank ℝ ℝ)) := by
        rw [show circleDeltaComplex.c (k + 1 + 1) = 0 from circle_c k, zero_mul]; infer_instance
      exact Submodule.eq_of_isEmpty_fin _ _
  coboundary_deRhamMap i _ := coboundary_Uid i _
  pairing i a a' := by
    rcases i with _ | _ | k
    · exact pairing0 a a'
    · exact pairing1 a a'
    · have := isEmpty_fin_finrank (twistedCohomology Iu (𝓡 1) A0 (k + 2))
      exact isEmptyElim a
  f := exists_fB.choose
  f_tprod := exists_fB.choose_spec

theorem val_lt_two (i : Fin (Module.finrank ℝ E1 + 1)) : (i : ℕ) < 2 := by
  have := i.isLt; have h1 : Module.finrank ℝ E1 = 1 := finrank_euclideanSpace_fin; omega

/-- The only odd degree below `dim S¹ + 1 = 2` is `1`. -/
@[instance_reducible]
def uniqueOdd : Unique {i : Fin (Module.finrank ℝ E1 + 1) // ¬ Even (i : ℕ)} :=
  ⟨⟨⟨⟨1, by rw [finrank_euclideanSpace_fin]; norm_num⟩, Nat.not_even_one⟩⟩, fun j ↦ by
    refine Subtype.ext (Fin.ext ?_)
    have h0 : (j.1 : ℕ) ≠ 0 := fun h ↦ j.2 (by rw [h]; exact ⟨0, rfl⟩)
    have := val_lt_two j.1
    show (j.1 : ℕ) = 1
    omega⟩

theorem tmul_smul_torsionLine
    (X : ⨂[ℝ] i : {i : Fin (Module.finrank ℝ E1 + 1) // Even (i : ℕ)},
      Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1))
    (f : Module.Dual ℝ (⨂[ℝ] i : {i : Fin (Module.finrank ℝ E1 + 1) // ¬ Even (i : ℕ)},
      Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1))) (c : ℝ) :
    (show torsionLine Iu (𝓡 1) A0 from X ⊗ₜ[ℝ] (c • f)) =
      c • (show torsionLine Iu (𝓡 1) A0 from X ⊗ₜ[ℝ] f) :=
  TensorProduct.tmul_smul c X f

/-- `f x = c` and `g x = 1` give `f x = (c • g) x`; stated over an arbitrary `V` so that no rewrite
runs over the `detLine` tensor types. -/
theorem dual_apply_eq_smul_apply_of_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : Module.Dual ℝ V} {x : V} {c : ℝ} (hf : f x = c) (hg : g x = 1) :
    f x = (c • g) x := by
  rw [LinearMap.smul_apply, hg, hf, smul_eq_mul, mul_one]

/-- The Reidemeister number of the circle complex with identity frames: all coboundary matrices
vanish, and for dual cycles with constant values `c₀` in degree `0` and `c₁` in degree `1` it is
`(-1)^5 · c₀⁻¹ · c₁` (sign exponent `1·1 + 2·2`). -/
theorem chainTorsion_circle
    (z : ∀ i, Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i)) →
      Fin (circleDeltaComplex.c i * Module.finrank ℝ ℝ) → ℝ)
    (c₀ c₁ : ℝ) (h₀ : ∀ a r, z 0 a r = c₀) (h₁ : ∀ a r, z 1 a r = c₁) :
    Matrix.chainTorsion (Module.finrank ℝ E1) (fun i ↦ circleDeltaComplex.c i * Module.finrank ℝ ℝ)
      (fun i ↦ (circleDeltaComplex.coboundaryMatrix Uid bR i)ᵀ)
      (fun i ↦ Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i)) z = -(c₀⁻¹ * c₁) := by
  rw [Matrix.chainTorsion_of_forall_eq_zero _ _ _
    (fun i ↦ by rw [coboundaryMatrix_Uid, Matrix.transpose_zero]), finrank_euclideanSpace_fin]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [Matrix.det_of_getD_ofFn (by rw [circle_c0, Module.finrank_self]) (by rw [finrank_H0]; simp),
    Matrix.det_of_getD_ofFn (by rw [circle_c1, Module.finrank_self]) (by rw [finrank_H1]; simp),
    h₀, h₁]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, circle_c0, circle_c1, finrank_H0,
    finrank_H1, Module.finrank_self]
  norm_num

/-- The bases of `circleTrivialModel` with `h 1` doubled: `h 1 = 2 [dθ/2π]`. -/
def hS : (i : ℕ) → Module.Basis (Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i))) ℝ
    (twistedCohomology Iu (𝓡 1) A0 i)
  | 1 => (hB 1).unitsSMul fun _ ↦ Units.mk0 2 two_ne_zero
  | i => hB i

/-- The representatives of `circleTrivialModel` with `rep 1` doubled: `rep 1 = 2 · dθ/2π`. -/
def repS : (i : ℕ) → Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i)) →
    twistedCocycles Iu (𝓡 1) A0 i
  | 1, a => (2 : ℝ) • repB 1 a
  | i, a => repB i a

/-- The dual cycles of `circleTrivialModel` with `z 1` halved: `z 1 = 1/2`. -/
def zS : (i : ℕ) → Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i)) →
    Fin (circleDeltaComplex.c i * Module.finrank ℝ ℝ) → ℝ
  | 1, _, _ => 1 / 2
  | _, _, _ => 1

theorem hS_of_ne_one : ∀ n : ℕ, n ≠ 1 → hS n = hB n
  | 0, _ => rfl
  | 1, h => absurd rfl h
  | _ + 2, _ => rfl

theorem ιMulti_hS : ∀ n : ℕ, n ≠ 0 → n < 2 →
    exteriorPower.ιMulti ℝ (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 n)) (hS n) =
      (2 : ℝ) • exteriorPower.ιMulti ℝ (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 n)) (hB n)
  | 0, h, _ => absurd rfl h
  | 1, _, _ => by
    have : ⇑(hS 1) = fun a ↦ (2 : ℝ) • hB 1 a := funext fun a ↦ by
      show ((hB 1).unitsSMul _) a = _
      rw [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
    calc _ = exteriorPower.ιMulti ℝ _ (fun a ↦ (2 : ℝ) • hB 1 a) := congrArg _ this
      _ = (∏ _a : Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 1)), (2 : ℝ)) •
          exteriorPower.ιMulti ℝ _ (hB 1) := AlternatingMap.map_smul_univ _ _ _
      _ = _ := by
        congr 1
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, finrank_H1, pow_one]
  | _ + 2, _, h => by omega

theorem mk_repS : ∀ (i : ℕ) (a : Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i))),
    (Submodule.Quotient.mk (repS i a) : twistedCohomology Iu (𝓡 1) A0 i) = hS i a
  | 0, a => mk_repB 0 a
  | 1, a => by
    rw [repS, hS, Module.Basis.unitsSMul_apply, Submodule.Quotient.mk_smul, mk_repB,
      Units.smul_def, Units.val_mk0]
  | k + 2, a => mk_repB (k + 2) a

theorem pairingS1 (a a' : Fin (Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 1))) :
    ∑ r, zS 1 a r * bR.repr (circleDeltaComplex.deRhamMap Uid 1 (repS 1 a' : Form 1)
      (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2 = if a = a' then 1 else 0 := by
  obtain rfl : a = a' := (finCongr finrank_H1).injective (Subsingleton.elim _ _)
  simp only [bR_repr, deRhamMap_one]
  have h2 : ∫ t in (0 : ℝ)..1, ev1 (repS 1 a : Form 1) t = 2 := by
    show L1 ((2 : ℝ) • repB 1 a) = 2
    rw [map_smul, show repB 1 a = rep1 from rfl, L1_rep1, smul_eq_mul, mul_one]
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (b := ∑ _r, (1 : ℝ)) ?_
  · rw [h2]; show (1 / 2 : ℝ) * 2 = 1; norm_num
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, circle_c1, Module.finrank_self]
  simp

/-- A functional `1` on `det H¹` for the doubled basis. -/
theorem exists_fS : ∃ f : Module.Dual ℝ (⨂[ℝ] i : {i : Fin (Module.finrank ℝ E1 + 1) //
    ¬ Even (i : ℕ)}, Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1)),
    f (⨂ₜ[ℝ] i, (exteriorPower.ιMulti ℝ _ (hS i.1) :
      Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1))) = 1 :=
  exists_dual_tprod_ιMulti_eq_one _ _

/-- The factors `det h_i` of the odd determinant for the doubled bases. -/
def xS (i : {i : Fin (Module.finrank ℝ E1 + 1) // ¬ Even (i : ℕ)}) :
    Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1) :=
  exteriorPower.ιMulti ℝ _ (hS i.1)

/-- The factors `det h_i` of the odd determinant for the bases of `circleTrivialModel`. -/
def xB (i : {i : Fin (Module.finrank ℝ E1 + 1) // ¬ Even (i : ℕ)}) :
    Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1) :=
  exteriorPower.ιMulti ℝ _ (hB i.1)

/-- `circleTrivialModel` with `h 1` doubled (`rep 1 = 2 · dθ/2π`, `z 1 = 1/2`, so the pairing is
still `1`) and `f` the functional `1` on the doubled odd determinant, hence half the old one
(`f_circleScaledModel`). -/
def circleScaledModel : TorsionModel Iu (𝓡 1) A0 where
  isFlatConnection := isFlatConnection_A0
  T := circleDeltaComplex
  U := Uid
  isFlatFrame _ _ := isFlatFrame_zero_id Iu (𝓡 1) _
  b := bR
  h := hS
  rep := repS
  mk_rep := mk_repS
  z := zS
  transpose_mul_transpose k := by rw [coboundaryMatrix_Uid, coboundaryMatrix_Uid]; simp
  span_zero := by
    rw [span_range_const_eq_top (by rw [circle_c0, Module.finrank_self])
      (by rw [finrank_H0]; norm_num) one_ne_zero (zS 0) (fun _ _ ↦ rfl), top_sup_eq]
  span_succ i := by
    rcases i with _ | k
    · rw [span_range_const_eq_top (by rw [circle_c1, Module.finrank_self])
        (by rw [finrank_H1]; norm_num) (by norm_num : (1 / 2 : ℝ) ≠ 0) (zS 1)
        (fun _ _ ↦ rfl), top_sup_eq, eq_comm, eq_top_iff]
      intro v _
      simp [coboundaryMatrix_Uid]
    · have : IsEmpty (Fin (circleDeltaComplex.c (k + 1 + 1) * Module.finrank ℝ ℝ)) := by
        rw [show circleDeltaComplex.c (k + 1 + 1) = 0 from circle_c k, zero_mul]; infer_instance
      exact Submodule.eq_of_isEmpty_fin _ _
  coboundary_deRhamMap i _ := coboundary_Uid i _
  pairing i a a' := by
    rcases i with _ | _ | k
    · exact pairing0 a a'
    · exact pairingS1 a a'
    · have := isEmpty_fin_finrank (twistedCohomology Iu (𝓡 1) A0 (k + 2))
      exact isEmptyElim a
  f := exists_fS.choose
  f_tprod := exists_fS.choose_spec

/-- The odd determinant line `⨂_{i odd} det H^i` of the circle models (only `i = 1`). -/
abbrev OddDet : Type :=
  ⨂[ℝ] i : {i : Fin (Module.finrank ℝ E1 + 1) // ¬ Even (i : ℕ)},
    Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1)

/-- The odd determinant element of the doubled bases is twice that of `circleTrivialModel`. -/
theorem tprod_xS : (⨂ₜ[ℝ] i, xS i : OddDet) = (2 : ℝ) • (⨂ₜ[ℝ] i, xB i : OddDet) := by
  have := uniqueOdd
  have hodd : ∀ i, xS i = (2 : ℝ) • xB i := fun i ↦
    ιMulti_hS (i.1 : ℕ) (fun h ↦ i.2 (by rw [h]; exact ⟨0, rfl⟩)) (val_lt_two i.1)
  calc (⨂ₜ[ℝ] i, xS i : OddDet) = PiTensorProduct.tprod ℝ (fun i ↦ (fun _ ↦ (2 : ℝ)) i • xB i) :=
        congrArg _ (funext hodd)
    _ = (∏ _i, (2 : ℝ)) • PiTensorProduct.tprod ℝ xB :=
        (PiTensorProduct.tprod ℝ).map_smul_univ _ _
    _ = (2 : ℝ) • ⨂ₜ[ℝ] i, xB i := by rw [Fintype.prod_unique]

theorem circleScaledModel_f_tprod_xS :
    (circleScaledModel.f : Module.Dual ℝ OddDet) (⨂ₜ[ℝ] i, xS i) = 1 :=
  circleScaledModel.f_tprod

/-- The odd functional of `circleScaledModel` is `1/2` on the odd determinant of
`circleTrivialModel`. -/
theorem circleScaledModel_f_tprod_xB :
    (circleScaledModel.f : Module.Dual ℝ OddDet) (⨂ₜ[ℝ] i, xB i) = 1 / 2 := by
  have h := circleScaledModel_f_tprod_xS
  rw [tprod_xS, LinearMap.map_smul, smul_eq_mul] at h
  linarith

theorem circleTrivialModel_f_tprod_xB :
    (circleTrivialModel.f : Module.Dual ℝ OddDet) (⨂ₜ[ℝ] i, xB i) = 1 :=
  circleTrivialModel.f_tprod

/-- The odd functional of `circleScaledModel` is half that of `circleTrivialModel`: the odd
determinant `det h₁` is doubled. -/
theorem f_circleScaledModel : circleScaledModel.f = (1 / 2 : ℝ) • circleTrivialModel.f := by
  refine dual_eq_of_tprod_ιMulti_eq
    (fun i : {i : Fin (Module.finrank ℝ E1 + 1) // ¬ Even (i : ℕ)} ↦
      twistedCohomology Iu (𝓡 1) A0 i.1) (fun i ↦ hB i.1) ?_
  show (circleScaledModel.f : Module.Dual ℝ OddDet) (⨂ₜ[ℝ] i, xB i) =
    ((1 / 2 : ℝ) • (circleTrivialModel.f : Module.Dual ℝ OddDet)) (⨂ₜ[ℝ] i, xB i)
  exact dual_apply_eq_smul_apply_of_eq_one circleScaledModel_f_tprod_xB
    circleTrivialModel_f_tprod_xB

/-- Rescaling `h 1` by `2` leaves the torsion fixed: `chainTorsion` goes from `-1` to `-1/2` and
the odd functional is halved, so `(-1/2)⁻¹ • (d₀ ⊗ f/2) = (-1)⁻¹ • (d₀ ⊗ f)`. With `chainTorsion`
in place of its inverse the two would differ by a factor `4`. -/
theorem torsion_circleScaledModel : circleScaledModel.torsion = circleTrivialModel.torsion := by
  have hcS : Matrix.chainTorsion (Module.finrank ℝ E1)
      (fun i ↦ circleScaledModel.T.c i * Module.finrank ℝ ℝ)
      (fun i ↦ (circleScaledModel.T.coboundaryMatrix circleScaledModel.U circleScaledModel.b i)ᵀ)
      (fun i ↦ Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i)) circleScaledModel.z =
      -(1⁻¹ * (1 / 2)) :=
    chainTorsion_circle zS 1 (1 / 2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hcB : Matrix.chainTorsion (Module.finrank ℝ E1)
      (fun i ↦ circleTrivialModel.T.c i * Module.finrank ℝ ℝ)
      (fun i ↦ (circleTrivialModel.T.coboundaryMatrix circleTrivialModel.U circleTrivialModel.b
        i)ᵀ)
      (fun i ↦ Module.finrank ℝ (twistedCohomology Iu (𝓡 1) A0 i)) circleTrivialModel.z =
      -(1⁻¹ * 1) :=
    chainTorsion_circle _ 1 1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have he : circleScaledModel.h = hS := rfl
  have he' : circleTrivialModel.h = hB := rfl
  have heven : ∀ i : {i : Fin (Module.finrank ℝ E1 + 1) // Even (i : ℕ)},
      (exteriorPower.ιMulti ℝ _ (hS i.1) : Module.detLine ℝ (twistedCohomology Iu (𝓡 1) A0 i.1)) =
        exteriorPower.ιMulti ℝ _ (hB i.1) := fun i ↦ by
    have hi : (i.1 : ℕ) ≠ 1 := fun h ↦ Nat.not_even_one (h ▸ i.2)
    simp only [hS_of_ne_one _ hi]
  simp only [TorsionModel.torsion, hcS, hcB, he, he', heven, f_circleScaledModel,
    tmul_smul_torsionLine]
  refine (smul_smul _ _ _).trans ?_
  congr 1
  norm_num

end TrivialCircle

end
