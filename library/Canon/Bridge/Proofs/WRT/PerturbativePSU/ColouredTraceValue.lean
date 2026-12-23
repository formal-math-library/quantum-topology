/-
The traces of the symmetrised integral in orthogonal coordinates as coloured invariants of sl_n.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.SymmetrizedIntegral
import Canon.Bridge.Proofs.WRT.PerturbativePSU.CartanPoint
import Canon.Bridge.Proofs.WRT.PerturbativePSU.ColouredValue
import Canon.Lemmas.LieSuper.SlTrace.Colours
import Canon.Lemmas.LieSuper.SlTrace.Character
import Canon.Lemmas.LieSuper.SlTrace.Dimension
import Canon.Lemmas.LieSuper.SlTrace.HighestVector
import Canon.Lemmas.LieSuper.SlTrace.Weyl
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredSplitCurl

/-!
# The trace series of `σ Ž(T)` at dominant points

At a point of the orthogonal coordinates whose entries increase, in every colour, by a weight `w`
plus one, the Weyl denominator times the traces of `σ Ž(T)` is the product of the denominators at
`ρ` times the expansion at `q = exp ħ` of the quantum dimensions times the coloured invariant of
the closure in the Weyl modules of the weights `w`.

## Main results

* `OhtsukiGauss.eval_traceColours_prod_indexProd`
* `OhtsukiGauss.ofPowerSeries_eval_weylDenominator_mul_traceColours_symmetrizedIntegral`
-/

open scoped Manifold Matrix
open Canon.LusztigSpecialisation (IsColouredInvariant WeylModule)

noncomputable section

namespace OhtsukiGauss

attribute [local instance 100] LieRing.ofAssociativeRing

open Jacobi SlTrace MvPolynomial LieAlgebra.SpecialLinear

/-- The factor of a colour of a list of legs is the monomial of its counts. -/
theorem prod_map_X_eq_monomial {σ : Type*} (l : List σ) :
    (l.map (X : σ → MvPolynomial σ ℂ)).prod =
      monomial (l.map fun a => Finsupp.single a 1).sum 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih, X, monomial_mul, one_mul]

/-- **The traces at a point** turn the products of the legs of the colours into the products of
the averaged traces, in representations with the characters of the point. -/
theorem eval_traceColours_prod_indexProd {n : ℕ} {ι : Type*} [Fintype ι]
    (E : ι → Matrix (Fin n) (Fin n) ℂ) {p : ℕ} {κ : Colour p → Type*} [∀ x, Fintype (κ x)]
    [∀ x, DecidableEq (κ x)] (ρ : ∀ x, Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (κ x) (κ x) ℂ)
    (hρ : ∀ x y z, ρ x (y * z - z * y) = ρ x y * ρ x z - ρ x z * ρ x y)
    (t : Colour p × Fin (n - 1) → ℂ)
    (hchar : ∀ (x : Colour p) (k : ℕ) (y : Fin n → ℂ),
      Matrix.trace (ρ x (Matrix.diagonal y) ^ k) = (k.factorial : ℂ) *
        eval y (MvPolynomial.map (eval fun i => ∑ j, t (x, j) * cartanVector ℂ i j)
          (PowerSeries.coeff k (traceSeries n))))
    (c : Colour p → List ι) :
    eval t (traceColours E (Colour p) (∏ s, indexProd ℂ p s (c s))) =
      ∏ s, (((c s).length.factorial : ℂ)⁻¹ *
        ((c s).permutations.map (tensorTrace (fun s a => ρ s (E a)) s)).sum) := by
  set e : Colour p → (Colour p × ι →₀ ℕ) :=
    fun s => ((c s).map fun a => Finsupp.single (s, a) 1).sum with he
  have hmon : ∏ s, indexProd ℂ p s (c s) = monomial (∑ s, e s) 1 := by
    rw [monomial_sum_one]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [indexProd, show (c s).map (fun a => X (s, a)) =
      ((c s).map (Prod.mk s)).map (X : Colour p × ι → MvPolynomial (Colour p × ι) ℂ) by
        rw [List.map_map]; rfl, prod_map_X_eq_monomial, List.map_map, he]
    rfl
  have hpart : ∀ x, colourPart (∑ s, e s) x = ((c x).map fun a => Finsupp.single a 1).sum :=
    fun x => by
      classical
      refine Finsupp.ext fun a => ?_
      have h : ∀ s (l : List ι), (l.map fun b => Finsupp.single (s, b) 1).sum (x, a) =
          if s = x then (l.map fun b => Finsupp.single b 1).sum a else 0 := fun s l => by
        induction l with
        | nil => simp
        | cons b l ih =>
          simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih]
          split_ifs with hs
          · subst hs
            simp [Finsupp.single_apply]
          · simp [hs]
      simp [colourPart, he, h, Finsupp.finsetSum_apply]
  rw [hmon, traceColours_monomial, one_smul, map_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [eval_cartanPullback, hpart, ← prod_map_X_eq_monomial,
    show ((c x).map (X : ι → MvPolynomial ι ℂ)).prod = ∏ i, X ((c x).get i) by
      rw [← List.prod_ofFn]
      conv_lhs => rw [← List.ofFn_get (c x), List.map_ofFn]
      rfl,
    eval_tracePolynomial_prod E (ρ x) (hρ x) _ (hchar x), Aarhus.sum_map_permutations_eq_sum_perm]
  refine congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
  rw [tensorTrace, List.map_ofFn]
  rfl

/-- **The representation of a point**: for a vector increasing by `g + 1`, an irreducible
representation whose highest weight decreases by `g` reversed, with the characters of the
point. -/
theorem exists_representation_of_increasing {k : ℕ} (μ : Fin (k + 2) → ℂ) (g : Fin (k + 1) → ℕ)
    (hμ : ∀ i : Fin (k + 1), μ i.succ - μ i.castSucc = (g i : ℂ) + 1) :
    ∃ (d : ℕ) (π : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
      (ν : Fin (k + 2) → ℂ) (v : Fin d → ℂ),
      v ≠ 0 ∧ (∀ x y, π (x * y - y * x) = π x * π y - π y * π x) ∧
      (∀ W : Submodule ℂ (Fin d → ℂ), (∀ x, ∀ w ∈ W, π x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ a b, a < b → π (Matrix.single a b 1) *ᵥ v = 0) ∧
      (∀ x, π (Matrix.diagonal x) *ᵥ v = (∑ i, ν i * x i) • v) ∧
      (∀ i : Fin (k + 1), ν i.castSucc - ν i.succ = (g i.rev : ℂ)) ∧
      (∀ (q : ℕ) (y : Fin (k + 2) → ℂ), Matrix.trace (π (Matrix.diagonal y) ^ q) =
        (q.factorial : ℂ) *
          eval y (MvPolynomial.map (eval μ) (PowerSeries.coeff q (traceSeries (k + 2))))) := by
  set ν : Fin (k + 2) → ℂ := fun i => μ i.rev - rhoVector (k + 2) i.rev with hν₀
  have hν : ∀ i : Fin (k + 1), ν i.castSucc - ν i.succ = (g i.rev : ℂ) := fun i => by
    simp only [ν, rhoVector, Fin.rev_succ, Fin.rev_castSucc, Fin.val_succ, Fin.val_castSucc]
    push_cast
    linear_combination hμ i.rev
  have hdom : ∀ a b : Fin (k + 2), a ≤ b → ∃ l : ℕ, ν a - ν b = l := fun a b hab => by
    induction b using Fin.induction with
    | zero => exact ⟨0, by rw [le_antisymm hab (Fin.zero_le a)]; simp⟩
    | succ i ih =>
      rcases eq_or_lt_of_le hab with rfl | h
      · exact ⟨0, by simp⟩
      · obtain ⟨l, hl⟩ := ih (Fin.le_castSucc_iff.2 h)
        exact ⟨l + g i.rev, by push_cast; linear_combination hl + hν i⟩
  obtain ⟨d, π, v, hv, hπ, hirr, hup, hwt, -⟩ := exists_irreducible_highest_diagonal_upper ν hdom
  refine ⟨d, π, ν, v, hv, hπ, hirr, hup, hwt, hν, fun q y => ?_⟩
  rw [trace_pow_diagonal_of_highest_upper π hπ hirr hv hup ν hwt hdom q y,
    show (fun l => ν (Fin.rev l) + rhoVector (k + 2) l) = μ from funext fun l => by simp [hν₀]]

variable {N k : ℕ} (b : Module.Basis (Fin N) ℂ (sl (Fin (k + 2)) ℂ))
  (hb : ∀ i j, slWeightSeries.form ℂ (k + 2) (b i) (b j) = if i = j then 1 else 0)

include hb in
/-- The traces of `σ Ž(T)` at a point with the characters of given representations. -/
theorem ofPowerSeries_eval_weylDenominator_mul_traceColours_of_representations {m : ℕ} {J : Type}
    [Fintype J] [DecidableEq J] {d : J → ℕ}
    (π : ∀ j, Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ →ₗ[ℂ] Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (hπ : ∀ j x y, π j (x * y - y * x) = π j x * π j y - π j y * π j x)
    (hirr : ∀ j, ∀ W : Submodule ℂ (Fin (d j) → ℂ),
      (∀ x, ∀ w ∈ W, π j x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    (v : ∀ j, Fin (d j) → ℂ) (hv : ∀ j, v j ≠ 0)
    (hup : ∀ j a b, a < b → π j (Matrix.single a b 1) *ᵥ v j = 0)
    (ν : J → Fin (k + 2) → ℂ)
    (hwt : ∀ j x, π j (Matrix.diagonal x) *ᵥ v j = (∑ i, ν j i * x i) • v j)
    {G : J → Fin (k + 1) → ℕ} (hG : Function.Injective G)
    (hν : ∀ j (i : Fin (k + 1)), ν j i.castSucc - ν j i.succ = (G j i.rev : ℂ))
    (κ : Fin m → J) (t : Colour m × Fin (k + 2 - 1) → ℂ)
    (hchar : ∀ (i : Colour m) (q : ℕ) (y : Fin (k + 2) → ℂ),
      Matrix.trace (π (κ i) (Matrix.diagonal y) ^ q) =
        (q.factorial : ℂ) * eval y (MvPolynomial.map
          (eval fun l => ∑ j, t (i, j) * cartanVector ℂ l j)
          (PowerSeries.coeff q (traceSeries (k + 2)))))
    {T : TangleB m 0} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) {n : ℕ} {β : List (Fin (n - 1) × Bool)}
    {e : Fin m → ReshetikhinTuraev.Component β}
    (hβ : Braid.IsFramedClosure β L.toSphere e) {lab : Fin n → Fin m}
    (hlab : ∀ p, e (lab p) = ReshetikhinTuraev.Component.mk β p)
    {s : (LaurentSeries ℂ)ˣ}
    (hs : (s : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
      ((2 * (Canon.CartanDatum.typeA (k + 1)).weightDenominator : ℂ)⁻¹) (PowerSeries.exp ℂ)))
    {y : LaurentSeries ℂ}
    (hy : IsColouredInvariant (Canon.CartanDatum.typeA (k + 1))
      (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) s
      (fun j => WeylModule (Canon.CartanDatum.typeA (k + 1))
        (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) (G j))
      (Canon.BraidGroup.ofWord β) (κ ∘ lab) y) :
    HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.map (eval t) (PowerSeries.mk fun d =>
          weylDenominator ℂ (Colour m) (k + 2) * traceColours (fun a => (b a).1) (Colour m)
            (tensorPolynomial ℂ m (isStructureTensor_slStructure b hb)
              (GradedCompletion.component _ d (Aarhus.symmetrizedIntegral T L.framing))))) =
      HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.C (eval (rhoVector (k + 2)) (vandermondeProd (k + 2) ℂ) ^ m)) *
        ((∏ i, (Canon.CartanDatum.typeA (k + 1)).weylQuantumDimension
          (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) (G (κ i))) * y) := by
  have key := ofPowerSeries_prod_dim_mul_mk_tensorPolynomial_symmetrizedIntegral π hπ hirr v hv
    hup ν hwt hG hν b hb κ
    ((aeval t).toLinearMap ∘ₗ traceColours (fun a => (b a).1) (Colour m))
    (fun l => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]
      exact eval_traceColours_prod_indexProd _ (fun i => π (κ i)) (fun i => hπ (κ i)) t hchar l)
    hT hTL hβ hlab hs hy
  -- the denominators
  have hd : ∀ i : Colour m, (d (κ i) : ℂ) * eval (rhoVector (k + 2)) (vandermondeProd (k + 2) ℂ) =
      eval (fun l => ∑ j, t (i, j) * cartanVector ℂ l j) (vandermondeProd (k + 2) ℂ) := fun i => by
    simpa using natCast_card_mul_eval_vandermondeProd_rhoVector (π (κ i)) _ (hchar i)
  rw [← key, ← map_mul]
  congr 1
  ext q
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, ← map_prod, ← mul_assoc, ← map_mul,
    PowerSeries.coeff_C_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]
  rw [map_mul, weylDenominator, map_prod]
  congr 1
  rw [Finset.prod_congr rfl fun i _ => (eval_cartanPullback i t _).trans (hd i).symm,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]


include hb in
/-- **The traces of `σ Ž(T)` at a dominant point.** At a point whose entries increase by
`w i + 1`, the Weyl denominator times the traces is the product of the denominators at `ρ`
times the expansion at `q = exp ħ` of the quantum dimensions times the coloured invariant in the
Weyl modules of the weights `w`. -/
theorem ofPowerSeries_eval_weylDenominator_mul_traceColours_symmetrizedIntegral {m : ℕ}
    (w : Fin m → Fin (k + 1) → ℕ) (t : Colour m × Fin (k + 2 - 1) → ℂ)
    (ht : ∀ (x : Colour m) (i : Fin (k + 1)),
      (∑ j, t (x, j) * cartanVector ℂ i.succ j) - ∑ j, t (x, j) * cartanVector ℂ i.castSucc j =
        (w x i : ℂ) + 1)
    {T : TangleB m 0} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) {n : ℕ} {β : List (Fin (n - 1) × Bool)}
    {e : Fin m → ReshetikhinTuraev.Component β}
    (hβ : Braid.IsFramedClosure β L.toSphere e) {lab : Fin n → Fin m}
    (hlab : ∀ p, e (lab p) = ReshetikhinTuraev.Component.mk β p)
    {s : (LaurentSeries ℂ)ˣ}
    (hs : (s : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
      ((2 * (Canon.CartanDatum.typeA (k + 1)).weightDenominator : ℂ)⁻¹) (PowerSeries.exp ℂ)))
    {x : LaurentSeries ℂ}
    (hx : IsColouredInvariant (Canon.CartanDatum.typeA (k + 1))
      (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) s
      (fun j => WeylModule (Canon.CartanDatum.typeA (k + 1))
        (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) (w j))
      (Canon.BraidGroup.ofWord β) lab x) :
    HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.map (eval t) (PowerSeries.mk fun d =>
          weylDenominator ℂ (Colour m) (k + 2) * traceColours (fun a => (b a).1) (Colour m)
            (tensorPolynomial ℂ m (isStructureTensor_slStructure b hb)
              (GradedCompletion.component _ d (Aarhus.symmetrizedIntegral T L.framing))))) =
      HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.C (eval (rhoVector (k + 2)) (vandermondeProd (k + 2) ℂ) ^ m)) *
        ((∏ i, (Canon.CartanDatum.typeA (k + 1)).weylQuantumDimension
          (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) (w i)) * x) := by
  classical
  -- one representation for every colour that occurs
  obtain ⟨J, hJ, G, κ, hG, hκ, hwG⟩ : ∃ (J : Type) (_ : Fintype J) (G : J → Fin (k + 1) → ℕ)
      (κ : Fin m → J), Function.Injective G ∧ Function.Surjective κ ∧ ∀ i, G (κ i) = w i := by
    refine ⟨↥(Finset.univ.image w), inferInstance, Subtype.val,
      fun i => ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩, Subtype.val_injective,
      fun j => ?_, fun i => rfl⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 j.2
    exact ⟨i, Subtype.ext hi⟩
  obtain rfl : w = fun i => G (κ i) := funext fun i => (hwG i).symm
  choose c hc using hκ
  let μ : Fin m → Fin (k + 2) → ℂ := fun x i => ∑ j, t (x, j) * cartanVector ℂ i j
  choose d π ν v hv hπ hirr hup hwt hν hchar₀ using fun j =>
    exists_representation_of_increasing (μ (c j)) (G j) fun i => by
      have h := ht (c j) i
      simp only [hc] at h
      exact h
  have hμc : ∀ i, μ (c (κ i)) = μ i := fun i =>
    MvPolynomial.eq_of_sum_eq_of_sub_succ_eq
      ((sum_cartanCombination _).trans (sum_cartanCombination _).symm) fun l => by
        have h1 := ht (c (κ i)) l
        simp only [hc] at h1
        linear_combination (ht i l) - h1
  have hchar : ∀ (i : Colour m) (q : ℕ) (y : Fin (k + 2) → ℂ),
      Matrix.trace (π (κ i) (Matrix.diagonal y) ^ q) =
        (q.factorial : ℂ) *
        eval y (MvPolynomial.map (eval (μ i)) (PowerSeries.coeff q (traceSeries (k + 2)))) :=
    fun i q y => hμc i ▸ hchar₀ (κ i) q y
  -- the coloured invariant with the colours that occur
  obtain ⟨y, hy⟩ := Canon.LusztigSpecialisation.exists_isColouredInvariant_weylModule G
    ((QuantumGroup.CartanDatum.typeA (k + 1)).isFiniteType_toOther
      (QuantumGroup.CartanDatum.isFiniteType_typeA _)) (s := s) rfl
    (Canon.BraidGroup.ofWord β) (κ ∘ lab) fun p => congrArg κ (hx.2.2.2.1 p)
  obtain rfl := Canon.LusztigSpecialisation.IsColouredInvariant.eq_of_rename
    ((QuantumGroup.CartanDatum.typeA (k + 1)).isFiniteType_toOther
      (QuantumGroup.CartanDatum.isFiniteType_typeA _)) κ hx hy
  exact ofPowerSeries_eval_weylDenominator_mul_traceColours_of_representations b hb π hπ hirr v hv
    hup ν hwt hG hν κ t hchar hT hTL hβ hlab hs hy

end OhtsukiGauss

end
