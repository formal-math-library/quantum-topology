/-
Tests for categorified quantum `sl_m` with the scalars of Lauda, Queffelec and Rose.
-/
import Canon.FoamCategories.CategorifiedGl
import Canon.KacMoody.DividedPower.Letter.Sanity
import Canon.KacMoody.DividedPower.Sanity
import Canon.KacMoody.IdempotentCompletion.Sanity
import Canon.KacMoody.TwoCategory.Sanity
import Canon.Lemmas.Bicategory.FormalSumsAdjunction
import Canon.Lemmas.Bicategory.Graded
import Canon.Lemmas.Bicategory.ShiftedAdjunction
import Canon.Lemmas.FurtherTheory.KacMoody.CommutationIso
import Canon.Lemmas.FurtherTheory.KacMoody.DividedPowerAdjunction
import Canon.Lemmas.FurtherTheory.KacMoody.DividedPowerComposite
import Canon.Lemmas.FurtherTheory.KacMoody.DividedPowerSplitter
import Canon.Lemmas.FoamCategories.Foamation.OneSum
import Canon.Lemmas.FoamCategories.SlTwoStates
import Canon.Lemmas.KacMoody.DividedPowerObject
import Canon.Lemmas.KacMoody.Gamma.Assembly
import Canon.Lemmas.KacMoody.Gamma.Finiteness
import Canon.Lemmas.KacMoody.SerreMate
import Canon.Models.FurtherTheory.FoamCategories.LaudaQueffelecRoseComparison

/-!
# Tests for categorified quantum `sl_m`

The 1-morphism `x{s}` of the source, a word `x` in `E_i` and `F_i` with the shift `s`, is
`braces k x s`.

* `U_Q(sl_m)`: objects, 1-morphisms and 2-morphisms; the degrees of the generating diagrams; bubbles
  and double crossings; `E_i` and `F_i` are biadjoint, and `E_i F_i` and `F_i E_i` differ by shifted
  identities. It is isomorphic to the 2-category that the source presents.
* `U̇_Q(sl_m)`: idempotents split; divided powers, their adjoints, composites and sums; the
  relations of the quantum group hold for their classes.
-/

namespace FoamCat.Sl2.QuantumSlSanity

open KacMoody CategoryTheory Bicategory FurtherTheory Limits

noncomputable section

variable {m : ℕ} (k : Type) [CommRing k]

/-! ### Diagrams -/

/-- The weight `λ` as an object of the 2-category of diagrams. -/
abbrev weight (lam : Fin (m - 1) → ℤ) : SlDiagrams k m :=
  U.obj k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) lam

/-- The word `E_i 1_λ`. -/
abbrev E (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    weight k lam ⟶ weight k (lam + slRoot m i) :=
  U.E k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) i lam (lam + slRoot m i) rfl

/-- The word `F_i 1_{λ + α_i}`. -/
abbrev F (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    weight k (lam + slRoot m i) ⟶ weight k lam :=
  U.F k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) i (lam + slRoot m i) lam
    (add_sub_cancel_right lam (slRoot m i))

/-- The dot on `E_i 1_λ`. -/
abbrev dot (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) : E k i lam ⟶ E k i lam :=
  U.dot k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) i lam

/-- The word `E_i E_j 1_λ`. -/
abbrev EE (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    weight k lam ⟶ weight k (lam + slRoot m j + slRoot m i) :=
  E k j lam ≫ E k i (lam + slRoot m j)

/-- The word `E_j E_i 1_λ`, to the target of `E_i E_j 1_λ`. -/
abbrev EE' (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    weight k lam ⟶ weight k (lam + slRoot m j + slRoot m i) :=
  EE k j i lam ≫ eqToHom (congrArg (weight k) (add_right_comm lam (slRoot m i) (slRoot m j)))

/-- The crossing from `E_i E_j 1_λ` to `E_j E_i 1_λ`. -/
abbrev cross (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) : EE k i j lam ⟶ EE' k i j lam :=
  U.cross k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) i j lam

/-- The crossing from `E_j E_i 1_λ` back to `E_i E_j 1_λ`. -/
abbrev crossBack (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) : EE' k i j lam ⟶ EE k i j lam :=
  (cross k j i lam ▷ eqToHom _) ≫
    eqToHom (show (EE k i j lam ≫ eqToHom _) ≫ eqToHom _ = _ from Subtype.ext (by simp))

/-- The cup from `1_λ` to `F_i E_i 1_λ`. -/
abbrev cupFE (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    𝟙 (weight k lam) ⟶ E k i lam ≫ F k i lam :=
  U.unit k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) i lam

/-- The cap from `F_i E_i 1_λ` to `1_λ`. -/
abbrev capFE (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    E k i lam ≫ F k i lam ⟶ 𝟙 (weight k lam) :=
  U.lcounit k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) i lam

/-- The cup from `1_{λ + α_i}` to `E_i F_i 1_{λ + α_i}`. -/
abbrev cupEF (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    𝟙 (weight k (lam + slRoot m i)) ⟶ F k i lam ≫ E k i lam :=
  U.lunit k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) i (lam + slRoot m i)

/-- The cap from `E_i F_i 1_{λ + α_i}` to `1_{λ + α_i}`. -/
abbrev capEF (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    F k i lam ≫ E k i lam ⟶ 𝟙 (weight k (lam + slRoot m i)) :=
  U.counit k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) i (lam + slRoot m i)

/-- The counterclockwise bubble of colour `i` with `r` dots in the region `λ`. -/
abbrev counterclockwise (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (r : ℕ) :
    𝟙 (weight k lam) ⟶ 𝟙 (weight k lam) :=
  cupFE k i lam ≫ (End.of (dot k i lam) ^ r) ▷ F k i lam ≫ capFE k i lam

/-- The clockwise bubble of colour `i` with `r` dots in the region `λ + α_i`. -/
abbrev clockwise (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (r : ℕ) :
    𝟙 (weight k (lam + slRoot m i)) ⟶ 𝟙 (weight k (lam + slRoot m i)) :=
  cupEF k i lam ≫ F k i lam ◁ (End.of (dot k i lam) ^ r) ≫ capEF k i lam

/-- The value of the double crossing of `E_i E_j 1_λ`: zero for `i = j`, the dot on the lower node
minus the dot on the upper one for neighbours and the identity for distant nodes. -/
def doubleCrossing (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) : EE k i j lam ⟶ EE k i j lam :=
  if i = j then 0
  else if (j : ℕ) = i + 1 then
    E k j lam ◁ dot k i (lam + slRoot m j) - dot k j lam ▷ E k i (lam + slRoot m j)
  else if (i : ℕ) = j + 1 then
    dot k j lam ▷ E k i (lam + slRoot m j) - E k j lam ◁ dot k i (lam + slRoot m j)
  else 𝟙 _

/-! ### The 2-category `U_Q(sl_m)` -/

/-- A weight as an object of `U_Q(sl_m)`. -/
abbrev object (lam : Fin (m - 1) → ℤ) : CategorifiedSl k m := FormalSums.of ⟨weight k lam⟩

/-- The 1-morphism `x{s}` of `U_Q(sl_m)`. -/
abbrev braces {lam mu : Fin (m - 1) → ℤ} (x : weight k lam ⟶ weight k mu) (s : ℤ) :
    object k lam ⟶ object k mu :=
  Shifted.oneSum (Shifted.shift x (-s))

/-- The diagram of a 2-morphism from `x{s}` to `y{t}`. -/
abbrev entry {lam mu : Fin (m - 1) → ℤ} {x y : weight k lam ⟶ weight k mu} {s t : ℤ}
    (φ : braces k x s ⟶ braces k y t) : x ⟶ y := (φ ⟨⟩ ⟨⟩).1

/-- The diagram `D` is a 2-morphism from `x{s}` to `y{s + n}`. -/
def HasDegree {lam mu : Fin (m - 1) → ℤ} {x y : weight k lam ⟶ weight k mu} (D : x ⟶ y) (n : ℤ) :
    Prop :=
  ∀ s, ∃ φ : braces k x s ⟶ braces k y (s + n), entry k φ = D

/-- The simple roots of `sl_3` are the columns of its Cartan matrix. -/
theorem slRoot_three : slRoot 3 0 = ![2, -1] ∧ slRoot 3 1 = ![-1, 2] := by
  constructor
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

/-- The simple root of `sl_2` is the weight `2`. -/
theorem slRoot_two (i : Fin (2 - 1)) : slRoot 2 i = fun _ => 2 := by
  funext j
  fin_cases i
  fin_cases j
  rfl

/-- In `sl_2` the entry of `Q` is `0`. -/
theorem slQ_two (i j : Fin (2 - 1)) : slQ ℤ 2 i j = 0 := by
  simp [slQ, show i = j from Fin.ext (by omega)]

/-- The objects of `U_Q(sl_m)` are the weights. -/
theorem categorifiedSl_objects :
    Function.Bijective (object k : (Fin (m - 1) → ℤ) → CategorifiedSl k m) := by
  have h := KacMoody.Sanity.U_obj_bijective k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m)
  refine ⟨fun lam mu e => h.1 ?_, fun a => ?_⟩
  · exact congrArg (fun a : Shifted (SlDiagrams k m) => a.as) (e :)
  · obtain ⟨lam, hl⟩ := h.2 (Shifted.as a : SlDiagrams k m)
    exact ⟨lam, congrArg Shifted.mk hl⟩

/-- Every 1-morphism of `U_Q(sl_m)` is a finite direct sum of shifted words. -/
theorem categorifiedSl_oneMorphisms {lam mu : Fin (m - 1) → ℤ} (M : object k lam ⟶ object k mu) :
    ∃ (n : ℕ) (x : Fin n → (weight k lam ⟶ weight k mu)) (s : Fin n → ℤ),
      Nonempty (M ≅ ⨁ fun i => braces k (x i) (s i)) := by
  let e := (Fintype.equivFin M.ι).symm
  refine ⟨Fintype.card M.ι, fun i => (M.X (e i)).hom, fun i => -(M.X (e i)).shift,
    ⟨Mat_.isoBiproductEmbedding M ≪≫ biproduct.whiskerEquiv e.symm fun i => eqToIso ?_⟩⟩
  change Shifted.oneSum (Shifted.shift (M.X (e (e.symm i))).hom (- -(M.X (e (e.symm i))).shift)) = _
  rw [neg_neg, e.apply_symm_apply]
  rfl

/-- The finite direct sums of 1-morphisms of `U_Q(sl_m)` exist. -/
theorem categorifiedSl_hasFiniteBiproducts (a b : CategorifiedSl k m) :
    let _ := (CategorifiedSl k m).str.bicategory
    let _ := (CategorifiedSl k m).str.preadditive
    HasFiniteBiproducts (a ⟶ b) :=
  inferInstanceAs (HasFiniteBiproducts (Mat_ _))

/-- A 2-morphism from `x{s}` to `y{t}` is a combination of diagrams of degree `t - s`. -/
theorem categorifiedSl_twoMorphisms {lam mu : Fin (m - 1) → ℤ} (x y : weight k lam ⟶ weight k mu)
    (s t : ℤ) :
    Function.Injective (entry k : (braces k x s ⟶ braces k y t) → (x ⟶ y)) ∧
      Set.range (entry k : (braces k x s ⟶ braces k y t) → (x ⟶ y)) =
        Grading.deg x y (t - s) := by
  refine ⟨fun φ ψ h => funext fun _ => funext fun _ => Subtype.ext h, Set.ext fun D => ⟨?_, ?_⟩⟩
  · rintro ⟨φ, rfl⟩
    exact Grading.mem_of_eq (by ring) (φ ⟨⟩ ⟨⟩).2
  · exact fun h => ⟨fun _ _ => ⟨D, Grading.mem_of_eq (by ring) h⟩, rfl⟩

/-- The diagram of a composite is the composite of the diagrams. -/
theorem entry_comp {lam mu : Fin (m - 1) → ℤ} {x y z : weight k lam ⟶ weight k mu} {s t u : ℤ}
    (φ : braces k x s ⟶ braces k y t) (ψ : braces k y t ⟶ braces k z u) :
    entry k (φ ≫ ψ) = entry k φ ≫ entry k ψ :=
  comp_apply_oneSum φ ψ _ _

/-- The degree of a 2-morphism is that of its diagram. -/
theorem hasDegree_iff {lam mu : Fin (m - 1) → ℤ} {x y : weight k lam ⟶ weight k mu} (D : x ⟶ y)
    (n : ℤ) : HasDegree k D n ↔ D ∈ (SlDiagrams.grading (k := k) (m := m)).deg x y n := by
  refine ⟨fun h => ?_, fun h s => ?_⟩
  · exact Grading.mem_of_eq (by ring) ((categorifiedSl_twoMorphisms k x y 0 (0 + n)).2.subset (h 0))
  · exact (categorifiedSl_twoMorphisms k x y s (s + n)).2.superset (Grading.mem_of_eq (by ring) h)

/-- The Cartan matrix of `sl_m` is symmetric. -/
theorem glCartan_d (i : Fin (m - 1)) : ((QuantumGroup.glCartan m).d i : ℤ) = 1 := rfl

/-- The degrees of the generating diagrams. -/
theorem categorifiedSl_degrees (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    HasDegree k (dot k i lam) 2 ∧
      HasDegree k (cross k i j lam) (-CartanMatrix.A (m - 1) i j) ∧
      HasDegree k (cupFE k i lam) (1 + lam i) ∧ HasDegree k (capFE k i lam) (1 + lam i) ∧
      HasDegree k (cupEF k i lam) (1 - (lam + slRoot m i) i) ∧
      HasDegree k (capEF k i lam) (1 - (lam + slRoot m i) i) := by
  have h₁ := KacMoody.Sanity.U_dot_cross_mem_deg k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m)
    (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun a => by simp [slQ]) slQ_isWeightedHomogeneous
    i j lam
  have h₂ := KacMoody.Sanity.U_unit_lcounit_mem_deg k (slRoot m) (slCoroot m) (slQ k m)
    (slBubble k m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun a => by simp [slQ])
    slQ_isWeightedHomogeneous i lam
  have h₃ := KacMoody.Sanity.U_counit_lunit_mem_deg k (slRoot m) (slCoroot m) (slQ k m)
    (slBubble k m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun a => by simp [slQ])
    slQ_isWeightedHomogeneous i (lam + slRoot m i)
  simp only [glCartan_d, one_mul, mul_one] at h₁ h₂ h₃
  exact ⟨(hasDegree_iff k _ _).2 h₁.1, (hasDegree_iff k _ _).2 h₁.2, (hasDegree_iff k _ _).2 h₂.1,
    (hasDegree_iff k _ _).2 h₂.2, (hasDegree_iff k _ _).2 h₃.2, (hasDegree_iff k _ _).2 h₃.1⟩

/-- In `sl_2` the dot on `E 1_{-2}` has the degree `2` alone. -/
theorem categorifiedSl_dot_two (n : ℤ) :
    HasDegree ℤ (dot ℤ (m := 2) 0 fun _ => -2) n ↔ n = 2 := by
  have h₀ : dot ℤ (m := 2) 0 (fun _ => -2) ≠ 0 := SlTwoStates.dot_ne_zero (slRoot 2) (slCoroot 2)
    (slQ ℤ 2) (slBubble ℤ 2) slRoot_two (fun _ _ => rfl) slQ_two
  have h₂ := (categorifiedSl_degrees ℤ (m := 2) 0 0 fun _ => -2).1
  refine ⟨fun h => ?_, fun h => h ▸ h₂⟩
  rw [hasDegree_iff] at h h₂
  by_contra hn
  exact h₀ (Grading.eq_zero_of_mem_of_mem hn h h₂)

/-- The dots on a strand have degree `2` each. -/
theorem dot_pow_mem_deg (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (r : ℕ) :
    (End.of (dot k i lam) ^ r : E k i lam ⟶ E k i lam) ∈
      (SlDiagrams.grading (k := k) (m := m)).deg _ _ (2 * (r : ℤ)) := by
  have h := (hasDegree_iff k _ _).1 (categorifiedSl_degrees k i i lam).1
  induction r with
  | zero => simpa using Grading.id_mem (E k i lam)
  | succ n ih =>
    rw [pow_succ]
    exact Grading.mem_of_eq (by push_cast; ring) (Grading.comp_mem h ih)

/-- The counterclockwise bubble with `r` dots in the region `λ` has degree `2 (1 + λ_i + r)`. It is
zero in negative degree and the inverse of the sign of the region in degree zero. -/
theorem categorifiedSl_counterclockwise (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (r : ℕ) :
    HasDegree k (counterclockwise k i lam r) (2 * (1 + lam i + r)) ∧
      ((r : ℤ) < -lam i - 1 → counterclockwise k i lam r = 0) ∧
      ((r : ℤ) = -lam i - 1 →
        counterclockwise k i lam r = (((slBubble k m lam i)⁻¹ : kˣ) : k) • 𝟙 _) := by
  obtain ⟨-, -, hu, hc, -, -⟩ := categorifiedSl_degrees k i i lam
  rw [hasDegree_iff] at hu hc
  exact ⟨(hasDegree_iff k _ _).2 (Grading.mem_of_eq (by ring) (Grading.comp_mem hu
      (Grading.comp_mem (Grading.whiskerRight_mem _ (dot_pow_mem_deg k i lam r)) hc))),
    KacMoody.Sanity.U_unit_comp_dot_pow_comp_lcounit_eq_zero k _ (slCoroot m) _ _ i lam r,
    KacMoody.Sanity.U_unit_comp_dot_pow_comp_lcounit k _ (slCoroot m) _ (slBubble k m) i lam r⟩

/-- The clockwise bubble with `r` dots in the region `μ = λ + α_i` has degree `2 (1 - μ_i + r)`. It
is zero in negative degree and the sign of the region in degree zero. -/
theorem categorifiedSl_clockwise (i : Fin (m - 1)) (lam mu : Fin (m - 1) → ℤ)
    (hmu : lam + slRoot m i = mu) (r : ℕ) :
    HasDegree k (clockwise k i lam r) (2 * (1 - mu i + r)) ∧
      ((r : ℤ) < mu i - 1 → clockwise k i lam r = 0) ∧
      ((r : ℤ) = mu i - 1 → clockwise k i lam r = (slBubble k m mu i : k) • 𝟙 _) := by
  subst hmu
  obtain ⟨-, -, -, -, hu, hc⟩ := categorifiedSl_degrees k i i lam
  rw [hasDegree_iff] at hu hc
  exact ⟨(hasDegree_iff k _ _).2 (Grading.mem_of_eq (by ring) (Grading.comp_mem hu
      (Grading.comp_mem (Grading.whiskerLeft_mem _ (dot_pow_mem_deg k i lam r)) hc))),
    KacMoody.Sanity.U_lunit_comp_dot_pow_comp_counit_eq_zero k _ (slCoroot m) _ _ i lam r,
    KacMoody.Sanity.U_lunit_comp_dot_pow_comp_counit k _ (slCoroot m) _ (slBubble k m) i lam r⟩

/-- An identification of equal 1-morphisms has degree zero. -/
theorem eqToHom_mem {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {a b : B} {f g : a ⟶ b} (h : f = g) : eqToHom h ∈ Grading.deg f g 0 := by
  subst h
  exact Grading.id_mem f

/-- A sum over the monomials of `C a * u + C b * v` has two terms. -/
theorem sum_support_C_mul_X_add {M : Type*} [AddCommMonoid M] [Module k M] (a b : k)
    (f : (Fin 2 →₀ ℕ) → M) :
    ∑ d ∈ (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) k).support,
      (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) k).coeff d • f d =
      a • f (Finsupp.single 0 1) + b • f (Finsupp.single 1 1) := by
  rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul_X_eq_monomial,
    ← MvPolynomial.sum_def (b := fun d r => r • f d)]
  have h1 := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := Finsupp.single 0 1)
    (r := a) (b := fun d r => r • f d) (by simp)
  have h2 := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := Finsupp.single 1 1)
    (r := b) (b := fun d r => r • f d) (by simp)
  rw [← h1, ← h2]
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])

/-- The double crossing of `E_i E_j 1_λ` and its degree. -/
theorem categorifiedSl_double_crossing (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    HasDegree k (cross k i j lam ≫ crossBack k i j lam) (-2 * CartanMatrix.A (m - 1) i j) ∧
      cross k i j lam ≫ crossBack k i j lam = doubleCrossing k i j lam := by
  constructor
  · have hs : CartanMatrix.A (m - 1) j i = CartanMatrix.A (m - 1) i j := by
      simp [CartanMatrix.A, eq_comm, or_comm]
    have h := (hasDegree_iff k _ _).1 (categorifiedSl_degrees k i j lam).2.1
    have h' := (hasDegree_iff k _ _).1 (categorifiedSl_degrees k j i lam).2.1
    exact (hasDegree_iff k _ _).2 (Grading.mem_of_eq (by rw [hs]; ring) (Grading.comp_mem h
      (Grading.comp_mem (Grading.whiskerRight_mem _ h') (eqToHom_mem _))))
  have hQ : ((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) → slQ k m j i =
      MvPolynomial.C (slScalar k m j i : k) * MvPolynomial.X 0 +
        MvPolynomial.C (slScalar k m i j : k) * MvPolynomial.X 1 := fun h => by
    rw [slQ, if_neg (by rintro rfl; omega), if_pos h.symm]
  refine (KacMoody.Sanity.U_cross_comp_cross k (slRoot m) (slCoroot m) (slQ k m)
    (slBubble k m) i j lam).trans ?_
  unfold doubleCrossing
  split_ifs with h₀ h₁ h₂
  · simp [slQ, h₀]
  · rw [hQ (Or.inl h₁), sum_support_C_mul_X_add, slScalar, slScalar, if_pos h₁,
      if_neg (by omega)]
    refine (add_comm _ _).trans ?_
    simp [sub_eq_add_neg]
  · rw [hQ (Or.inr h₂), sum_support_C_mul_X_add, slScalar, slScalar, if_neg h₁, if_pos h₂]
    simp [sub_eq_add_neg]
  · rw [show slQ k m j i = 1 by simp [slQ, slScalar, Ne.symm h₀, h₁, h₂]]
    rcases subsingleton_or_nontrivial k
    · exact (Module.subsingleton k _).elim _ _
    · simp [MvPolynomial.support_one, End.one_def]

/-- `E_i` and `F_i` are biadjoint up to shift. -/
theorem categorifiedSl_biadjoint (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (s : ℤ) :
    Nonempty (Bicategory.Adjunction (braces k (E k i lam) s)
        (braces k (F k i lam) (1 + lam i - s))) ∧
      Nonempty (Bicategory.Adjunction (braces k (F k i lam) s)
        (braces k (E k i lam) (-(1 + lam i) - s))) := by
  have hd : slCoroot m i (slRoot m i) = 2 := by
    simp [slCoroot, slRoot, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A]
  have hl : slCoroot m i lam = lam i := rfl
  have h1 : Shifted.shift (E k i lam) (-s) ⊣ Shifted.shift (F k i lam) (-(1 + lam i - s)) :=
    Shifted.adjunction (KacMoody.Sanity.U_adjunction k _ _ _ _ i lam)
      (Grading.mem_of_eq (by rw [glCartan_d, hl])
        (KacMoody.Sanity.U_unit_mem_deg k _ _ _ _ (QuantumGroup.glCartan m) (fun _ _ => rfl)
          (fun a => by simp [slQ]) slQ_isWeightedHomogeneous i lam))
      (Grading.mem_of_eq (by rw [glCartan_d, map_add, hd, hl]; ring)
        (KacMoody.Sanity.U_counit_mem_deg k _ _ _ _ (QuantumGroup.glCartan m) (fun _ _ => rfl)
          (fun a => by simp [slQ]) slQ_isWeightedHomogeneous i (lam + slRoot m i)))
      (by ring)
  have h2 : Shifted.shift (F k i lam) (-s) ⊣ Shifted.shift (E k i lam) (-(-(1 + lam i) - s)) :=
    Shifted.adjunction (KacMoody.Sanity.U_adjunction' k _ _ _ _ i lam)
      (Grading.mem_of_eq (by rw [glCartan_d, map_add, hd, hl])
        (KacMoody.Sanity.U_lunit_mem_deg k _ _ _ _ (QuantumGroup.glCartan m) (fun _ _ => rfl)
          (fun a => by simp [slQ]) slQ_isWeightedHomogeneous i (lam + slRoot m i)))
      (Grading.mem_of_eq (by rw [glCartan_d, hl]; ring)
        (KacMoody.Sanity.U_lcounit_mem_deg k _ _ _ _ (QuantumGroup.glCartan m) (fun _ _ => rfl)
          (fun a => by simp [slQ]) slQ_isWeightedHomogeneous i lam))
      (by ring)
  exact ⟨⟨FormalSums.adjunctionSingle h1⟩, ⟨FormalSums.adjunctionSingle h2⟩⟩

/-- The composite of two shifted words. -/
def bracesComp {lam mu nu : Fin (m - 1) → ℤ} (x : weight k lam ⟶ weight k mu)
    (y : weight k mu ⟶ weight k nu) (s t : ℤ) :
    braces k x s ≫ braces k y t ≅ braces k (x ≫ y) (s + t) :=
  singleComp (Shifted.shift x (-s)) (Shifted.shift y (-t)) ≪≫
    eqToIso (congrArg (fun r => Shifted.oneSum (Shifted.shift (x ≫ y) r)) (by ring))

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- In a region `μ` with `μ_i = d ≥ 0` the composite `E_i F_i 1_μ` is the direct sum of
`F_i E_i 1_μ` and of `d` shifted identities. -/
theorem categorifiedSl_E_comp_F (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (d : ℕ)
    (hd : (lam + slRoot m i) i = d) :
    Nonempty (braces k (F k i lam) 0 ≫ braces k (E k i lam) 0 ≅
      braces k (E k i (lam + slRoot m i)) 0 ≫ braces k (F k i (lam + slRoot m i)) 0 ⊞
        ⨁ fun t : Fin d => braces k (𝟙 _) (2 * ((t : ℕ) : ℤ) + 1 - d)) := by
  have h := nonempty_iso_E_F (α := slRoot m) (h := slCoroot m) (Q := slQ k m)
    (c := slBubble k m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun a => by simp [slQ])
    slQ_isWeightedHomogeneous i (lam + slRoot m i) d hd (F k i lam ≫ E k i lam)
    (E k i (lam + slRoot m i) ≫ F k i (lam + slRoot m i)) rfl rfl 0
  have ht : ∀ t : Fin d, (0 : ℤ) + ((QuantumGroup.glCartan m).d i : ℤ) *
      (d - 1 - 2 * ((t : ℕ) : ℤ)) = -(2 * ((t : ℕ) : ℤ) + 1 - d) := fun t => by
    rw [glCartan_d]
    ring
  simp only [ht] at h
  obtain ⟨φ⟩ : Nonempty (braces k (F k i lam ≫ E k i lam) 0 ≅
      braces k (E k i (lam + slRoot m i) ≫ F k i (lam + slRoot m i)) 0 ⊞
        ⨁ fun t : Fin d => braces k (𝟙 _) (2 * ((t : ℕ) : ℤ) + 1 - d)) := h
  exact ⟨bracesComp k _ _ 0 0 ≪≫ φ ≪≫ biprod.mapIso (bracesComp k _ _ 0 0).symm (Iso.refl _)⟩

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- In a region `μ` with `μ_i = -d ≤ 0` the composite `F_i E_i 1_μ` is the direct sum of
`E_i F_i 1_μ` and of `d` shifted identities. -/
theorem categorifiedSl_F_comp_E (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (d : ℕ)
    (hd : (lam + slRoot m i) i = -d) :
    Nonempty (braces k (E k i (lam + slRoot m i)) 0 ≫ braces k (F k i (lam + slRoot m i)) 0 ≅
      braces k (F k i lam) 0 ≫ braces k (E k i lam) 0 ⊞
        ⨁ fun t : Fin d => braces k (𝟙 _) (2 * ((t : ℕ) : ℤ) + 1 - d)) := by
  have h := nonempty_iso_F_E (α := slRoot m) (h := slCoroot m) (Q := slQ k m)
    (c := slBubble k m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun a => by simp [slQ])
    slQ_isWeightedHomogeneous i (lam + slRoot m i) d hd
    (E k i (lam + slRoot m i) ≫ F k i (lam + slRoot m i)) (F k i lam ≫ E k i lam) rfl rfl 0
  have ht : ∀ t : Fin d, (0 : ℤ) + ((QuantumGroup.glCartan m).d i : ℤ) *
      (d - 1 - 2 * ((t : ℕ) : ℤ)) = -(2 * ((t : ℕ) : ℤ) + 1 - d) := fun t => by
    rw [glCartan_d]
    ring
  simp only [ht] at h
  obtain ⟨φ⟩ : Nonempty (braces k (E k i (lam + slRoot m i) ≫ F k i (lam + slRoot m i)) 0 ≅
      braces k (F k i lam ≫ E k i lam) 0 ⊞
        ⨁ fun t : Fin d => braces k (𝟙 _) (2 * ((t : ℕ) : ℤ) + 1 - d)) := h
  exact ⟨bracesComp k _ _ 0 0 ≪≫ φ ≪≫ biprod.mapIso (bracesComp k _ _ 0 0).symm (Iso.refl _)⟩

/-- `U_Q(sl_2)` does not split idempotents: between the weights `-2` and `2` the divided
square of `E` has no image. -/
theorem categorifiedSl_not_isIdempotentComplete :
    ¬ IsIdempotentComplete (object ℤ (m := 2) (fun _ => -2) ⟶ object ℤ fun _ => 2) :=
  SlTwoStates.not_isIdempotentComplete (slRoot 2) (slCoroot 2) (slQ ℤ 2) (slBubble ℤ 2) slRoot_two
    (fun _ _ => rfl) slQ_two (QuantumGroup.glCartan 2) (fun _ _ => rfl)
    (fun i => by simp [slQ]) slQ_isWeightedHomogeneous

open LaudaQueffelecRose in
/-- A linear 2-functor to the 2-category that the source presents that keeps weights, words and
shifts. -/
structure KeepsWords (Φ : StrictPseudofunctor (CategorifiedSl k m) (PresentedSl k m)) : Prop where
  map₂_smul_add {a b : CategorifiedSl k m} {f g : a ⟶ b} (r : k) (η θ : f ⟶ g) :
    Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ
  obj (lam : Fin (m - 1) → ℤ) :
    Φ.obj (object k lam) = FormalSums.of (Shifted.mk (PresentedBicategory.mk lam))
  map {a b : CategorifiedSl k m} (M : a ⟶ b) : ∃ e : M.ι ≃ (Φ.map M).ι, ∀ i,
    ((Φ.map M).X (e i)).hom.1 = (M.X i).hom.1 ∧ ((Φ.map M).X (e i)).shift = (M.X i).shift

open LaudaQueffelecRose in
/-- `U_Q(sl_m)` is isomorphic to the 2-category that the source presents, in which the bubbles of
degree zero are identities and the crossings are `Q`-cyclic. -/
theorem categorifiedSl_iso_presentedSl :
    ∃ Φ : StrictPseudofunctor (CategorifiedSl k m) (PresentedSl k m),
      Φ.IsIsomorphism ∧ KeepsWords k Φ :=
  ⟨completedFunctor k m, completedFunctor_isIsomorphism, completedFunctor_map₂_smul_add,
    fun _ => rfl, fun _ => ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩⟩

/-! ### The Karoubi envelope `U̇_Q(sl_m)` -/

/-- A weight as an object of `U̇_Q(sl_m)`. -/
abbrev udotObject (lam : Fin (m - 1) → ℤ) : UdotSl k m :=
  (Shifted.mk (weight k lam) : Shifted (SlDiagrams k m))

/-- The image of an idempotent on a 1-morphism of `U_Q(sl_m)`. -/
abbrev image {lam mu : Fin (m - 1) → ℤ} (M : object k lam ⟶ object k mu) (e : M ⟶ M)
    (he : e ≫ e = e) : udotObject k lam ⟶ udotObject k mu := ⟨M, e, he⟩

/-- The product `w` of divided powers `E_i^(a)`, written `(1, i, a)`, and `F_i^(a)`, written
`(-1, i, a)`, with the shift `{s}`. -/
abbrev divPow (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin (m - 1) → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) w = mu) (s : ℤ) :
    udotObject k lam ⟶ udotObject k mu :=
  U.divPowObj k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m) (QuantumGroup.glCartan m)
    (fun _ _ => rfl) (fun i => by simp [slQ]) slQ_isWeightedHomogeneous w lam mu hw (-s)

/-- The objects of `U̇_Q(sl_m)` are the weights. -/
theorem udotSl_objects :
    Function.Bijective (udotObject k : (Fin (m - 1) → ℤ) → UdotSl k m) :=
  categorifiedSl_objects k

/-- In `U̇_Q(sl_m)` all idempotents split. -/
theorem udotSl_isIdempotentComplete (a b : UdotSl k m) : IsIdempotentComplete (a ⟶ b) :=
  inferInstanceAs (IsIdempotentComplete (Idempotents.Karoubi _))

/-- The finite direct sums of 1-morphisms of `U̇_Q(sl_m)` exist. -/
theorem udotSl_hasFiniteBiproducts (a b : UdotSl k m) : HasFiniteBiproducts (a ⟶ b) :=
  inferInstanceAs (HasFiniteBiproducts (Idempotents.Karoubi _))

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- The 1-morphisms of `U̇_Q(sl_m)` are the images of idempotents, and a 1-morphism of `U_Q(sl_m)`
is the direct sum of the images of `e` and of `1 - e`. -/
theorem udotSl_image {lam mu : Fin (m - 1) → ℤ} :
    (∀ P : udotObject k lam ⟶ udotObject k mu, ∃ M e he, P = image k M e he) ∧
      ∀ (M : object k lam ⟶ object k mu) (e : M ⟶ M) (he : e ≫ e = e),
        Nonempty (image k M (𝟙 M) (Category.id_comp _) ≅
          image k M e he ⊞ image k M (𝟙 M - e) (Idempotents.idem_of_id_sub_idem e he)) :=
  ⟨fun P => ⟨P.X, P.p, P.idem, rfl⟩,
    fun M e he => ⟨(Idempotents.Karoubi.decomposition (⟨M, e, he⟩ : Idempotents.Karoubi _)).symm⟩⟩

/-- The 2-morphisms between 1-morphisms of `U_Q(sl_m)` are the same in `U̇_Q(sl_m)`. -/
theorem udotSl_fullyFaithful {lam mu : Fin (m - 1) → ℤ} (M N : object k lam ⟶ object k mu) :
    Function.Bijective fun φ : image k M (𝟙 M) (Category.id_comp _) ⟶
      image k N (𝟙 N) (Category.id_comp _) => (φ.f : M ⟶ N) :=
  ⟨fun _ _ h => Idempotents.Karoubi.Hom.ext h,
    fun φ => ⟨⟨φ, (Category.id_comp _).trans (Category.comp_id _)⟩, rfl⟩⟩

/-- In `U̇_Q(sl_2)` there is a 1-morphism that is no formal sum of shifted words. -/
theorem udotSl_new_oneMorphism :
    ∃ P : udotObject ℤ (m := 2) (fun _ => -2) ⟶ udotObject ℤ fun _ => 2,
      ∀ M, IsEmpty (P ≅ image ℤ M (𝟙 M) (Category.id_comp _)) := by
  by_contra hP
  push Not at hP
  refine categorifiedSl_not_isIdempotentComplete ⟨fun X p hp => ?_⟩
  obtain ⟨M, ⟨φ⟩⟩ := hP ⟨X, p, hp⟩
  exact ⟨M, φ.inv.f, φ.hom.f, congrArg Idempotents.Karoubi.Hom.f φ.inv_hom_id,
    congrArg Idempotents.Karoubi.Hom.f φ.hom_inv_id⟩

/-- Products of divided powers are composites. -/
theorem udotSl_divPow_comp (w w' : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu nu : Fin (m - 1) → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) w = mu)
    (hw' : mu + QuantumGroup.Udot.wtDiv (slRoot m) w' = nu)
    (hww : lam + QuantumGroup.Udot.wtDiv (slRoot m) (w' ++ w) = nu) (s t : ℤ) :
    Nonempty (divPow k w lam mu hw s ≫ divPow k w' mu nu hw' t ≅
      divPow k (w' ++ w) lam nu hww (s + t)) := by
  have h := nonempty_iso_divPowObj_comp (α := slRoot m) (h := slCoroot m) (Q := slQ k m)
    (c := slBubble k m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun i => by simp [slQ])
    slQ_isWeightedHomogeneous w w' lam mu nu hw hw' hww (-s) (-t)
  rw [← neg_add] at h
  exact h

/-- `E_i^(a) 1_λ` is the image of an idempotent on `E_i^a 1_λ {a(a-1)/2}`. -/
theorem udotSl_divPow (i : Fin (m - 1)) (a : ℕ) (lam mu : Fin (m - 1) → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, a)] = mu) (s : ℤ) :
    ∃ (x : weight k lam ⟶ weight k mu) (e : braces k x (a.choose 2 + s) ⟶ _) (he : e ≫ e = e),
      x.1 = List.replicate a (1, i) ∧ divPow k [(1, i, a)] lam mu hw s = image k _ e he := by
  have h : divShift (QuantumGroup.glCartan m) [(1, i, a)] + -s = -(a.choose 2 + s) := by
    simp [KacMoody.divShift, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm]
    ring
  have hP : ∀ t : ℤ, t = -(a.choose 2 + s) → ∀ (x : weight k lam ⟶ weight k mu) (e : x ⟶ x)
      (he : e ≫ e = e) (hd : e ∈ Grading.deg x x 0), ∃ (e' : braces k x (a.choose 2 + s) ⟶ _)
        (he' : e' ≫ e' = e'), Shifted.idemObj x t e he hd = image k _ e' he' := by
    rintro _ rfl x e he hd
    exact ⟨_, (Shifted.idemObj x _ e he hd).idem, rfl⟩
  obtain ⟨e, he, h'⟩ := hP _ h (U.word k (slRoot m) (slCoroot m) (slQ k m) (slBubble k m)
    [(1, i, a)] lam mu hw) _ (U.divIdem_comp_self k _ _ _ _ (fun i => by simp [slQ]) _ lam mu hw)
    (U.divIdem_mem_deg k _ _ _ _ (QuantumGroup.glCartan m) (fun _ _ => rfl)
      (fun i => by simp [slQ]) slQ_isWeightedHomogeneous _ lam mu hw)
  exact ⟨_, e, he, DividedPower.U_word_val_single k _ _ _ _ 1 i a lam mu hw, h'⟩

/-- The divided powers of `E_i` and `F_i` are adjoint up to shift. -/
theorem udotSl_adjunction (i : Fin (m - 1)) (a : ℕ) (lam mu : Fin (m - 1) → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, a)] = mu)
    (hw' : mu + QuantumGroup.Udot.wtDiv (slRoot m) [(-1, i, a)] = lam) (s : ℤ) :
    Nonempty (Bicategory.Adjunction (divPow k [(1, i, a)] lam mu hw s)
      (divPow k [(-1, i, a)] mu lam hw' (a * (lam i + a) - s))) :=
  nonempty_adjunction_divPowObj (α := slRoot m) (h := slCoroot m) (Q := slQ k m)
    (c := slBubble k m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun i => by simp [slQ])
    slQ_isWeightedHomogeneous i a lam mu hw hw' _ _ (by
      rw [glCartan_d, show slCoroot m i lam = lam i from rfl]
      ring)

/-- `E_i^a 1_λ` is the direct sum of the `E_i^(a) 1_λ` with the shifts of the quantum factorial of
`a`. -/
theorem udotSl_E_pow (i : Fin (m - 1)) (a : ℕ) (lam mu : Fin (m - 1) → ℤ)
    (hw' : lam + QuantumGroup.Udot.wtDiv (slRoot m) (List.replicate a (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, a)] = mu) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ),
      (∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ n j = ∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1), q ^ s) ∧
      Nonempty (divPow k (List.replicate a (1, i, 1)) lam mu hw' 0 ≅
        ⨁ fun j => divPow k [(1, i, a)] lam mu hw ((a.choose 2 : ℕ) - 2 * (n j : ℤ))) := by
  obtain ⟨ι, _, e, hc, hiso⟩ := DividedPower.U_divObj_replicate_E_iso k (slRoot m) (slCoroot m)
    (slQ k m) (slBubble k m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun i => by simp [slQ])
    slQ_isWeightedHomogeneous i a lam mu hw' hw
  refine ⟨ι, inferInstance, e, hc, ?_⟩
  have ht : ∀ j : ι, (2 * (e j : ℤ) - (a.choose 2 : ℕ)) * ((QuantumGroup.glCartan m).d i : ℤ) =
      -((a.choose 2 : ℕ) - 2 * (e j : ℤ)) := fun j => by rw [glCartan_d]; ring
  simp only [ht] at hiso
  exact hiso

/-- The splitter and the merger of thick strands have degree `-a b`: `E_i^(a+b) {s}` splits into
`E_i^(a) E_i^(b) {s - a b}`, and after dots of degree `2 a b` the merger of degree `-a b` inverts
it. -/
theorem udotSl_splitter (i : Fin (m - 1)) (a b : ℕ) (lam nu mu : Fin (m - 1) → ℤ)
    (hb : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, b)] = nu)
    (ha : nu + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, a)] = mu)
    (hab : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, a + b)] = mu) (s : ℤ) :
    let EE : ℤ → (udotObject k lam ⟶ udotObject k mu) := fun t =>
      divPow k [(1, i, b)] lam nu hb 0 ≫ divPow k [(1, i, a)] nu mu ha t
    ∃ (split : divPow k [(1, i, a + b)] lam mu hab s ⟶ EE (s - a * b))
      (dots : EE (s - a * b) ⟶ EE (s + a * b))
      (merge : EE (s + a * b) ⟶ divPow k [(1, i, a + b)] lam mu hab s),
      split ≫ dots ≫ merge = 𝟙 _ := by
  intro EE
  have hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, a), (1, i, b)] = mu := by
    rw [← ha, ← hb]
    simp [QuantumGroup.Udot.wtDiv]
    abel
  have h := exists_splitter_divPowObj (α := slRoot m) (h := slCoroot m) (Q := slQ k m)
    (c := slBubble k m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun i => by simp [slQ])
    slQ_isWeightedHomogeneous i a b lam mu hab hw (-s)
  rw [glCartan_d, one_mul, show -s + a * b = -(0 + (s - a * b)) by ring,
    show -s - a * b = -(0 + (s + a * b)) by ring] at h
  let PP : ℤ → (udotObject k lam ⟶ udotObject k mu) :=
    divPow k ([(1, i, a)] ++ [(1, i, b)]) lam mu hw
  obtain ⟨split, dots, merge, h⟩ : ∃ (split : divPow k [(1, i, a + b)] lam mu hab s ⟶
      PP (0 + (s - a * b))) (dots : PP (0 + (s - a * b)) ⟶ PP (0 + (s + a * b)))
      (merge : PP (0 + (s + a * b)) ⟶ divPow k [(1, i, a + b)] lam mu hab s),
      split ≫ dots ≫ merge = 𝟙 _ := h
  obtain ⟨e⟩ : Nonempty (EE (s - a * b) ≅ PP (0 + (s - a * b))) :=
    udotSl_divPow_comp k [(1, i, b)] [(1, i, a)] lam nu mu hb ha hw 0 (s - a * b)
  obtain ⟨e'⟩ : Nonempty (EE (s + a * b) ≅ PP (0 + (s + a * b))) :=
    udotSl_divPow_comp k [(1, i, b)] [(1, i, a)] lam nu mu hb ha hw 0 (s + a * b)
  exact ⟨split ≫ e.inv, e.hom ≫ dots ≫ e'.inv, e'.hom ≫ merge, by simpa using h⟩

/-- The crossing of the strands `r` and `r + 1` of `E_i^4 1_λ`, counted from `0` on the left. -/
abbrev crossingOn (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (r : ℕ) :
    PresentedBicategory.PreCell k (Letter (Fin (m - 1))) (LaudaQueffelecRose.UGen m) :=
  gen k (slRoot m) lam (List.replicate r (1, i)) (Gen.cross i i) (List.replicate (2 - r) (1, i))

/-- The dot on the strand `r` of `E_i^4 1_λ`, counted from `0` on the left. -/
abbrev dotOn (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (r : ℕ) :
    PresentedBicategory.PreCell k (Letter (Fin (m - 1))) (LaudaQueffelecRose.UGen m) :=
  gen k (slRoot m) lam (List.replicate r (1, i)) (Gen.dot i) (List.replicate (3 - r) (1, i))

/-- The diagram on `E_i^4 1_λ` in which all four strands cross and, above that, the strands `0`, `1`
and `2` carry three dots, two dots and one dot. -/
abbrev fourStrands (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    PresentedBicategory.PreCell k (Letter (Fin (m - 1))) (LaudaQueffelecRose.UGen m) :=
  crossingOn k i lam 0 * crossingOn k i lam 1 * crossingOn k i lam 2 * crossingOn k i lam 0 *
    crossingOn k i lam 1 * crossingOn k i lam 0 *
    (dotOn k i lam 0 ^ 3 * dotOn k i lam 1 ^ 2 * dotOn k i lam 2)

/-- The 2-morphism `φ` is the class of the combination `ρ` of diagrams. -/
def IsClassOf {lam mu : Fin (m - 1) → ℤ} {x y : weight k lam ⟶ weight k mu} (φ : x ⟶ y)
    (ρ : PresentedBicategory.PreCell k (Letter (Fin (m - 1))) (LaudaQueffelecRose.UGen m)) : Prop :=
  ∃ h, φ = PresentedBicategory.cell x y ρ h

/-- The idempotent of `E_i^(4) 1_λ`. -/
theorem udotSl_divPow_four (i : Fin (m - 1)) (lam mu : Fin (m - 1) → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, 4)] = mu) :
    IsClassOf k ((divPow k [(1, i, 4)] lam mu hw 0).p ⟨⟩ ⟨⟩).1 (fourStrands k i lam) := by
  have h : seqIdem (Ex := LeftGen (Fin (m - 1)) (Fin (m - 1) → ℤ)) k (slRoot m) lam [(1, i, 4)] [] =
      fourStrands k i lam := by
    simp [seqIdem, blockIdem, longCross, stairDots, strandCross, strandDot, plainWord,
      List.range_succ, mul_assoc, fourStrands, crossingOn, dotOn]
  refine ⟨?_, ?_⟩
  · rw [← h]
    exact seqIdem_mem_cells lam [(1, i, 4)] []
  · exact PresentedBicategory.cell_congr h

/-- Exchanging the nodes exchanges the variables. -/
theorem slQ_swap (i j : Fin (m - 1)) :
    slQ k m j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (slQ k m i j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [slQ]
  by_cases h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  · simp [slQ, hij, Ne.symm hij, h, h.symm, add_comm]
  · have h1 : ¬(j : ℕ) = i + 1 := fun e => h (Or.inl e)
    have h2 : ¬(i : ℕ) = j + 1 := fun e => h (Or.inr e)
    simp [slQ, slScalar, hij, Ne.symm hij, h1, h2]

/-- A monomial of `Q i j` is `u ^ (-a i j)` or has a lower power of `u`. -/
theorem slQ_support (i j : Fin (m - 1)) (hij : i ≠ j) (d : Fin 2 →₀ ℕ)
    (hd : d ∈ (slQ k m i j).support) :
    d = Finsupp.single 0 (-(QuantumGroup.glCartan m).cartan i j).toNat ∨
      d 0 < (-(QuantumGroup.glCartan m).cartan i j).toNat := by
  have ha : (QuantumGroup.glCartan m).cartan i j =
      if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then -1 else 0 := by
    simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
      CartanMatrix.A, hij, eq_comm]
  rw [slQ, if_neg hij] at hd
  rw [ha]
  split_ifs at hd ⊢ with h
  · rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h' | h' <;>
      rw [MvPolynomial.C_mul_X_eq_monomial] at h' <;>
      have := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset h') <;> simp [this]
  · have := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hd)
    simp [this]

/-- Over a field the classes in the split Grothendieck groups of `U̇_Q(sl_m)` satisfy the relations
of the quantum group: there is a homomorphism from the integral form of the idempotented quantum
group of `sl_m` that takes products of divided powers to their classes. -/
theorem udotSl_gamma (K : Type) [Field K] :
    ∃ γ : ∀ lam mu : Fin (m - 1) → ℤ,
        QuantumGroup.AUdot.Hom (QuantumGroup.glCartan m) (slRoot m) (slCoroot m) lam mu
          →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk (weight K lam)) :
          SplitGrothendieck (Shifted (SlDiagrams K m))) ⟶
            SplitGrothendieck.mk (Shifted.mk (weight K mu))),
      (∀ lam, γ lam lam (QuantumGroup.AUdot.one _ _ _ lam) = 𝟙 _) ∧
      (∀ lam mu nu x y, γ lam nu (QuantumGroup.AUdot.comp _ _ _ lam mu nu x y) =
        γ lam mu y ≫ γ mu nu x) ∧
      ∀ w lam mu hw, γ lam mu (QuantumGroup.AUdot.divWord _ _ _ w lam mu hw) =
        DividedPower.classOfObj (divPow K w lam mu hw 0) := by
  have hu : ∀ i j : Fin (m - 1), i ≠ j → IsUnit ((slQ K m i j).coeff
      (Finsupp.single 0 (-(QuantumGroup.glCartan m).cartan i j).toNat)) := fun i j hij => by
    rw [coeff_slQ hij]
    exact Units.isUnit _
  obtain ⟨γ, h₁, h₂, h₃⟩ := U.exists_linearMap_AUdot_of_free_of_serre (QuantumGroup.glCartan m)
    (slRoot m) (slCoroot m) (fun _ _ => rfl) K (slQ K m) (slBubble K m) (fun i => by simp [slQ])
    slQ_isWeightedHomogeneous
    (fun _ _ => U.free_laurent_hom_of_symm (QuantumGroup.glCartan m) (fun _ _ => rfl)
      (fun i => by simp [slQ]) slQ_isWeightedHomogeneous (fun i j => slQ_swap K j i) hu _ _)
    (fun e i j hij lam mu hw => U.sum_neg_one_pow_smul_divClass K (slRoot m) (slQ K m)
      (slCoroot m) (slBubble K m) (QuantumGroup.glCartan m) (fun _ _ => rfl)
      (fun i => by simp [slQ]) slQ_isWeightedHomogeneous (slQ_swap K) hu (slQ_support K) e i j hij
      lam mu hw)
  refine ⟨γ, h₁, h₂, fun w lam mu hw => (h₃ w lam mu hw).trans ?_⟩
  exact (DividedPower.U_divClass_eq_of_divObj K _ _ _ _ _ _ _ _ w lam mu hw)

/-- In `U̇_Q(sl_m)` scalars multiply the 2-morphism of `U_Q(sl_m)`, and whiskering is linear. -/
theorem udotSl_linear {a b c d : UdotSl k m} (P : a ⟶ b) {R R' : b ⟶ c} (T : c ⟶ d) (r : k)
    (φ : R ⟶ R') :
    (r • φ).f = r • φ.f ∧ P ◁ (r • φ) = r • (P ◁ φ) ∧ (r • φ) ▷ T = r • (φ ▷ T) := by
  let _ := (UdotSl k m).str.bicategoryLinear
  exact ⟨rfl, BicategoryLinear.whiskerLeft_smul P r φ, BicategoryLinear.smul_whiskerRight r φ T⟩

open LaudaQueffelecRose in
/-- A linear 2-functor to the Karoubi envelope of the 2-category that the source presents that keeps
weights, words and shifts. -/
structure UdotKeepsWords (Φ : StrictPseudofunctor (UdotSl k m) (PresentedUdot k m)) : Prop where
  map₂_smul_add {a b : UdotSl k m} {f g : a ⟶ b} (r : k) (η θ : f ⟶ g) :
    Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ
  obj (lam : Fin (m - 1) → ℤ) : Φ.obj (udotObject k lam) =
    (Shifted.mk (PresentedBicategory.mk lam) : Shifted (DiagramCategory k m))
  map {a b : UdotSl k m} (P : a ⟶ b) : ∃ e : P.X.ι ≃ (Φ.map P).X.ι, ∀ i,
    ((Φ.map P).X.X (e i)).hom.1 = (P.X.X i).hom.1 ∧
      ((Φ.map P).X.X (e i)).shift = (P.X.X i).shift

open LaudaQueffelecRose in
/-- `U̇_Q(sl_m)` is isomorphic to the Karoubi envelope of the 2-category that the source
presents. -/
theorem udotSl_iso_presentedUdot :
    ∃ Φ : StrictPseudofunctor (UdotSl k m) (PresentedUdot k m),
      Φ.IsIsomorphism ∧ UdotKeepsWords k Φ :=
  ⟨karoubiFunctor k m, karoubiFunctor_isIsomorphism, karoubiFunctor_map₂_smul_add,
    fun _ => rfl, fun _ => ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩⟩

end

end FoamCat.Sl2.QuantumSlSanity
