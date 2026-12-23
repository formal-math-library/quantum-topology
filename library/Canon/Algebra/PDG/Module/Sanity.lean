/-
Tests for p-DG modules, their homotopy category and their derived category.
-/
import Canon.Algebra.PDG.Basic.Sanity
import Canon.Algebra.PDG.Module
import Canon.Lemmas.PDG.Derived.Acyclic
import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Derived.QuasiIso
import Canon.Lemmas.PDG.Derived.Regular
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tests for p-DG modules

The homotopy and derived categories are given back for every `p` and `δ`, with instances at
`p = 3`, `δ = 2`.  At `p = 2`, `δ = 1` over `𝔽₂`: over the field the complex `𝔽₂ → 𝔽₂` is
contractible and `𝔽₂` is not; over `𝔽₂[ε]/ε²` with zero differential the module `𝔽₂[ε]` with
`∂ = ε` is zero in the derived category and not zero in the homotopy category.
-/

noncomputable section

open CategoryTheory

namespace PDG

namespace ModuleSanity

/-- The field with two elements. -/
abbrev K := ZMod 2

section Pieces

variable {V : Type} [AddCommGroup V] [_root_.Module K V] (P Q : Submodule K V)

/-- Two pieces, in the degrees `0` and `1`. -/
def pieces (i : ℤ) : Submodule K V :=
  if i = 0 then P else if i = 1 then Q else ⊥

/-- Two complementary pieces form a grading. -/
theorem isInternal_pieces (h : IsCompl P Q) : DirectSum.IsInternal (pieces P Q) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.2 fun i => ?_)
    (eq_top_iff.2 (h.sup_eq_top ▸ sup_le (le_iSup_of_le 0 ?_) (le_iSup_of_le 1 ?_)))
  · rcases eq_or_ne i 0 with rfl | h0
    · refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) (show Disjoint (pieces P Q 0) Q by
        simpa [pieces] using h.disjoint)
      simp only [pieces, hj, if_false]
      split_ifs <;> simp
    · rcases eq_or_ne i 1 with rfl | h1
      · refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) (show Disjoint (pieces P Q 1) P by
          simpa [pieces] using h.disjoint.symm)
        simp only [pieces, hj, if_false]
        split_ifs <;> simp
      · simp [pieces, h0, h1]
  · simp [pieces]
  · simp [pieces]

end Pieces

/-- `𝔽₂` as a p-DG algebra, in degree `0` with zero differential. -/
abbrev baseAlg : Alg K 2 1 where
  carrier := K
  grading := pieces ⊤ ⊥
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := Submodule.mem_top
          mul_mem := fun i j a b ha hb => by
            rcases eq_or_ne i 0 with rfl | hi
            · rcases eq_or_ne j 0 with rfl | hj
              · exact Submodule.mem_top
              · simp [pieces, hj] at hb
                simp [hb]
            · simp [pieces, hi] at ha
              simp [ha] }
      isInternal := isInternal_pieces _ _ isCompl_top_bot
      leibniz := fun a b => by simp
      map_mem := fun i a _ => zero_mem _
      pow_eq_zero := by simp }

/-- The product `𝔽₂ × 𝔽₂` with the first factor in degree `0` and the second in degree `1`. -/
def pairGrading : ℤ → Submodule K (K × K) :=
  pieces (LinearMap.range (LinearMap.inl K K K)) (LinearMap.range (LinearMap.inr K K K))

/-- Membership in the pieces of the pair. -/
theorem mem_pairGrading {i : ℤ} {x : K × K} :
    x ∈ pairGrading i ↔ (x.1 ≠ 0 → i = 0) ∧ (x.2 ≠ 0 → i = 1) := by
  obtain ⟨a, b⟩ := x
  rcases eq_or_ne i 0 with rfl | h0
  · simp [pairGrading, pieces]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · rcases eq_or_ne i 1 with rfl | h1
    · simp [pairGrading, pieces]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · simp [pairGrading, pieces, h0, h1]

/-- The pieces of the pair form a grading. -/
theorem isInternal_pairGrading : DirectSum.IsInternal pairGrading :=
  isInternal_pieces _ _ LinearMap.isCompl_range_inl_inr

/-- The differential `(a, b) ↦ (0, a)` of the pair. -/
def pairDif : (K × K) →ₗ[K] K × K :=
  LinearMap.prod 0 (LinearMap.fst K K K)

/-- The zero module over a p-DG algebra. -/
abbrev zeroMod (A : Alg K 2 1) : Mod A where
  carrier := PUnit
  grading _ := ⊥
  d := 0
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun _ => disjoint_bot_left) (Subsingleton.elim _ _)
  smul_mem _ _ _ _ _ _ := by simp
  map_mem _ _ _ := by simp
  leibniz _ _ := Subsingleton.elim _ _
  pow_eq_zero := Subsingleton.elim _ _

/-- The one-dimensional complex in degree `0`. -/
abbrev pointMod : Mod baseAlg where
  carrier := K
  isModule := inferInstanceAs (_root_.Module K K)
  isScalarTower := inferInstanceAs (IsScalarTower K K K)
  grading := pieces ⊤ ⊥
  d := 0
  isInternal := isInternal_pieces _ _ isCompl_top_bot
  smul_mem := baseAlg.isPDGAlgebra.graded.mul_mem
  map_mem _ _ _ := zero_mem _
  leibniz a m := (zero_add _).symm.trans (by simp [baseAlg])
  pow_eq_zero := by simp

/-- The complex `𝔽₂ → 𝔽₂` in degrees `0` and `1`. -/
abbrev pairMod : Mod baseAlg where
  carrier := K × K
  isModule := inferInstanceAs (_root_.Module K (K × K))
  isScalarTower := inferInstanceAs (IsScalarTower K K (K × K))
  grading := pairGrading
  d := pairDif
  isInternal := isInternal_pairGrading
  smul_mem i j a m ha hm := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [zero_add]
      exact (pairGrading j).smul_mem (a : K) hm
    · have ha0 : a = 0 := by
        simpa [baseAlg, pieces, hi] using ha
      subst ha0
      rw [zero_smul]
      exact zero_mem _
  map_mem i m hm := by
    rw [mem_pairGrading] at hm ⊢
    exact ⟨fun h => absurd rfl h, fun h => by simpa using hm.1 h⟩
  leibniz a m := by
    change pairDif ((a : K) • m) = (0 : K) • m + (a : K) • pairDif m
    rw [map_smul, zero_smul, zero_add]
  pow_eq_zero := LinearMap.ext fun x => by
    simp [pow_two, pairDif]

/-- Give-back. A 2-DG module has a differential of square zero. -/
theorem mod_two_sq {k : Type} [CommRing k] {δ : ℤ} {A : Alg k 2 δ} (M : Mod A) (m : M.carrier) :
    M.d (M.d m) = 0 := by
  have h := DFunLike.congr_fun M.pow_eq_zero m
  simpa [pow_two] using h

/-- Give-back. A 2-DG algebra has a differential of square zero. -/
theorem alg_two_sq {k : Type} [CommRing k] {δ : ℤ} (A : Alg k 2 δ) (a : A.carrier) :
    A.d (A.d a) = 0 := by
  have h := DFunLike.congr_fun A.isPDGAlgebra.pow_eq_zero a
  simpa [pow_two] using h

/-- Give-back. The differential of a bundled algebra kills `1`, obeys the Leibniz rule in the
order of the factors and raises the degree by `δ`, and degrees add under multiplication. -/
theorem alg_laws {k : Type} [CommRing k] {p : ℕ} {δ : ℤ} (A : Alg k p δ) :
    A.d 1 = 0 ∧ (∀ a b : A.carrier, A.d (a * b) = A.d a * b + a * A.d b) ∧
      (∀ (i : ℤ) (a : A.carrier), a ∈ A.grading i → A.d a ∈ A.grading (i + δ)) ∧
        ∀ (i j : ℤ) (a b : A.carrier),
          a ∈ A.grading i → b ∈ A.grading j → a * b ∈ A.grading (i + j) :=
  ⟨by simpa using A.isPDGAlgebra.leibniz 1 1, A.isPDGAlgebra.leibniz, A.isPDGAlgebra.map_mem,
    fun _ _ _ _ ha hb => A.isPDGAlgebra.graded.mul_mem ha hb⟩

/-- Non-example. The inclusion of `𝔽₂` onto the degree `0` piece of the pair is no morphism:
it does not commute with the differentials. -/
theorem not_exists_hom_inl :
    ¬ ∃ f : pointMod ⟶ pairMod, ∀ a : K, f.toLinearMap a = ((a, 0) : K × K) := fun ⟨f, hf⟩ => by
  have h : f.toLinearMap (pointMod.d (1 : K)) = pairMod.d (f.toLinearMap (1 : K)) := f.map_d (1 : K)
  rw [hf, hf] at h
  exact zero_ne_one (congrArg Prod.snd (show ((0, 0) : K × K) = (0, 1) from h))

/-- Non-example. The identity is no morphism from `𝔽₂` to its shift: it changes the degree. -/
theorem not_exists_hom_shift :
    ¬ ∃ f : pointMod ⟶ pointMod.shift 1, ∀ a : K, f.toLinearMap a = a := fun ⟨f, hf⟩ => by
  have h := f.map_mem 0 (1 : K) Submodule.mem_top
  rw [hf] at h
  simp [pointMod, Mod.shift, pieces] at h
  exact one_ne_zero (α := K) ((Submodule.mem_bot K).1 h)

/-- Value. In `M{3}` the degree `0` piece of `M` has degree `3`, and degree `-3` is empty. -/
theorem shift_grading :
    (pointMod.shift 3).grading 3 = ⊤ ∧ (pointMod.shift 3).grading (-3) = ⊥ :=
  ⟨by simp [pointMod, Mod.shift, pieces]; rfl, by simp [pointMod, Mod.shift, pieces]; rfl⟩

/-- Example. The polynomials over `𝔽_p` with `∂ X = X²` are the source's kind of p-DG algebra. -/
theorem exists_alg_map_ne_zero (p : ℕ) [Fact p.Prime] :
    ∃ A : Alg (ZMod p) p 2, A.d ≠ 0 :=
  ⟨{ carrier := MvPolynomial (Fin 1) (ZMod p)
     grading := BasicSanity.polyGrading (ZMod p)
     d := BasicSanity.polyDif (ZMod p)
     isPDGAlgebra := BasicSanity.isPDGAlgebra_polyDif (ZMod p) p },
    BasicSanity.polyDif_ne_zero (ZMod p)⟩

/-- Example. The projection of the pair onto its degree `0` part is a morphism, and not zero. -/
theorem exists_hom_pair_point :
    ∃ f : pairMod ⟶ pointMod, f.toLinearMap ((1 : K), (0 : K)) = (1 : K) :=
  ⟨⟨{ toFun := fun x : K × K => (x.1 : K)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl },
    fun i x hx => by
      change x.1 ∈ pieces ⊤ ⊥ i
      have := mem_pairGrading.1 hx
      unfold pieces
      split_ifs <;> simp_all,
    fun _ => rfl⟩, rfl⟩

/-- Example. At `δ = 2`, multiplication by `X^p` is a non-zero morphism of `𝔽_p[X]`, a module
with non-zero differential, to its shift by `-2p`, which has the same differential. -/
theorem exists_hom_shift_ne_zero (p : ℕ) [Fact p.Prime] :
    ∃ (A : Alg (ZMod p) p 2) (M : Mod A) (f : M ⟶ M.shift (-(2 * (p : ℤ)))),
      f.toLinearMap ≠ 0 ∧ M.d ≠ 0 ∧ ∀ m, (M.shift (-(2 * (p : ℤ)))).d m = M.d m := by
  let A : Alg (ZMod p) p 2 :=
    { carrier := MvPolynomial (Fin 1) (ZMod p)
      grading := BasicSanity.polyGrading (ZMod p)
      d := BasicSanity.polyDif (ZMod p)
      isPDGAlgebra := BasicSanity.isPDGAlgebra_polyDif (ZMod p) p }
  let c : MvPolynomial (Fin 1) (ZMod p) := MvPolynomial.monomial (Finsupp.single 0 p) 1
  have hc : c ∈ BasicSanity.polyGrading (ZMod p) (2 * (p : ℤ)) :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
      (MvPolynomial.isWeightedHomogeneous_monomial _ _ _
        (by simp [Finsupp.weight_single, mul_comm]))
  have hdc : BasicSanity.polyDif (ZMod p) c = 0 := by
    rw [BasicSanity.polyDif_monomial, CharP.cast_eq_zero, zero_mul, map_zero]
  refine ⟨A, Mod.regular A, ⟨LinearMap.mulRight A.carrier c, fun i m hm => ?_, fun m => ?_⟩,
    fun h => ?_, BasicSanity.polyDif_ne_zero (ZMod p), fun _ => rfl⟩
  · change ((show MvPolynomial (Fin 1) (ZMod p) from m) * c) ∈
      BasicSanity.polyGrading (ZMod p) (i - -(2 * (p : ℤ)))
    rw [sub_neg_eq_add]
    exact A.isPDGAlgebra.graded.mul_mem hm hc
  · let m' : MvPolynomial (Fin 1) (ZMod p) := m
    change BasicSanity.polyDif (ZMod p) m' * c = BasicSanity.polyDif (ZMod p) (m' * c)
    rw [BasicSanity.isLeibniz_polyDif (ZMod p) m' c, hdc, mul_zero, add_zero]
  · have e : (1 * c : MvPolynomial (Fin 1) (ZMod p)) = 0 :=
      congrFun (congrArg DFunLike.coe h) (1 : MvPolynomial (Fin 1) (ZMod p))
    simp [c] at e

/-- Value. The pair shifted by `3` has its two pieces in the degrees `3` and `4`, and the
differential from the first to the second unchanged. -/
theorem shift_pair :
    ((1 : K), (0 : K)) ∈ (pairMod.shift 3).grading 3 ∧
      ((0 : K), (1 : K)) ∈ (pairMod.shift 3).grading 4 ∧
        (pairMod.shift 3).d ((1 : K), (0 : K)) = ((0 : K), (1 : K)) :=
  ⟨mem_pairGrading.2 (by simp), mem_pairGrading.2 (by simp), rfl⟩

/-- Property. Two shifts are the shift by the sum. -/
theorem shift_shift_grading {k : Type} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} (M : Mod A)
    (s t i : ℤ) : ((M.shift s).shift t).grading i = (M.shift (t + s)).grading i :=
  congrArg M.grading (sub_sub i t s)

/-- The homotopy `(a, b) ↦ (b, 0)` of the pair. -/
def pairHomotopy : (K × K) →ₗ[K] K × K :=
  LinearMap.prod (LinearMap.snd K K K) 0

/-- Example. The identity of the pair is null-homotopic. -/
theorem isNullHomotopic_pair :
    IsNullHomotopic (R := K) (M := pairMod) (N := pairMod) fun m => m := by
  refine ⟨pairHomotopy, fun i m hm => ?_, fun m => ?_⟩
  · change m ∈ pairGrading i at hm
    show pairHomotopy m ∈ pairGrading (i - ((2 : ℤ) - 1) * 1)
    rw [mem_pairGrading] at hm ⊢
    exact ⟨fun h => by rw [hm.2 h]; rfl, fun h => absurd rfl h⟩
  · show m = ∑ i ∈ Finset.range 2, (pairDif ^ i) (pairHomotopy ((pairDif ^ (2 - 1 - i)) m))
    obtain ⟨a, b⟩ := (m : K × K)
    simp [Finset.sum_range_succ, pairDif, pairHomotopy]

/-- Non-example. The identity of `𝔽₂` is not null-homotopic. -/
theorem not_isNullHomotopic_point :
    ¬ IsNullHomotopic (R := K) (M := pointMod) (N := pointMod) fun m => m := fun ⟨h, _, he⟩ => by
  refine one_ne_zero (α := K) ((he (1 : K)).trans (Finset.sum_eq_zero fun i hi => ?_))
  rcases eq_or_ne i 0 with rfl | h0
  · show h ((pointMod.d ^ (2 - 1)) (1 : K)) = 0
    exact (congrArg h (LinearMap.zero_apply _)).trans (map_zero h)
  · have : i = 1 := by simp at hi; omega
    subst this
    rfl

/-- Non-example. A homotopy has to lower degrees: `a ↦ (0, a)` is not null-homotopic. -/
theorem not_isNullHomotopic_inr :
    ¬ IsNullHomotopic (R := K) (M := pointMod) (N := pairMod)
      fun a => ((0, (a : K)) : K × K) := fun ⟨h, hd, he⟩ => by
  have e : ((0, 1) : K × K) =
      ∑ i ∈ Finset.range 2, (pairDif ^ i) (h ((pointMod.d ^ (2 - 1 - i)) (1 : K))) := he (1 : K)
  have h1 := hd 0 (1 : K) Submodule.mem_top
  change h (1 : K) ∈ pairGrading (0 - ((2 : ℤ) - 1) * 1) at h1
  have hz : h (1 : K) = (0 : K × K) :=
    Prod.ext (by_contra fun h' => absurd ((mem_pairGrading.1 h1).1 h') (by norm_num))
      (by_contra fun h' => absurd ((mem_pairGrading.1 h1).2 h') (by norm_num))
  simp [Finset.sum_range_succ] at e
  rw [hz, map_zero] at e
  exact zero_ne_one (congrArg Prod.snd e).symm

/-- The piece of degree `i` of the string of length three: the coordinate `t` has degree `2 t`. -/
def stringGrading (i : ℤ) : Submodule (ZMod 3) (Fin 3 → ZMod 3) where
  carrier := {x | ∀ t : Fin 3, 2 * (t : ℤ) ≠ i → x t = 0}
  add_mem' ha hb t h := by simp [ha t h, hb t h]
  zero_mem' _ _ := rfl
  smul_mem' c x hx t h := by simp [hx t h]

/-- The pieces of the string form a grading. -/
theorem isInternal_stringGrading : DirectSum.IsInternal stringGrading := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.2 fun i => ?_)
    (eq_top_iff.2 fun x _ => ?_)
  · let other : Submodule (ZMod 3) (Fin 3 → ZMod 3) :=
      { carrier := {x | ∀ t : Fin 3, 2 * (t : ℤ) = i → x t = 0}
        add_mem' := fun ha hb t h => by simp [ha t h, hb t h]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c x hx t h => by simp [hx t h] }
    have hle : ∀ j, j ≠ i → stringGrading j ≤ other := fun j hj x hx => by
      intro t h
      exact hx t fun e => hj (e.symm.trans h)
    refine Disjoint.mono_right (iSup₂_le hle)
      (show Disjoint (stringGrading i) other from Submodule.disjoint_def.2 fun x hx hy => ?_)
    ext t
    by_cases h : 2 * (t : ℤ) = i
    exacts [hy t h, hx t h]
  · rw [← Finset.univ_sum_single x]
    exact Submodule.sum_mem _ fun t _ => Submodule.mem_iSup_of_mem (2 * (t : ℤ)) fun s h =>
      Pi.single_eq_of_ne (fun e : s = t => h (by rw [e])) _

/-- The differential `e₀ ↦ e₁ ↦ e₂ ↦ 0` of the string. -/
def stringDif : (Fin 3 → ZMod 3) →ₗ[ZMod 3] Fin 3 → ZMod 3 where
  toFun x := ![0, x 0, x 1]
  map_add' x y := by ext t; fin_cases t <;> simp
  map_smul' c x := by ext t; fin_cases t <;> simp

/-- The piece of degree `i` of `𝔽₃` with everything in degree `0`. -/
def threeGrading (i : ℤ) : Submodule (ZMod 3) (ZMod 3) :=
  if i = 0 then ⊤ else ⊥

/-- An element of the piece of degree `i` is zero unless `i = 0`. -/
theorem mem_threeGrading {i : ℤ} {c : ZMod 3} : c ∈ threeGrading i ↔ (i ≠ 0 → c = 0) := by
  unfold threeGrading
  split_ifs with h <;> simp [h]

/-- `𝔽₃` as a p-DG algebra with `p = 3` and a differential of degree `2`. -/
abbrev threeAlg : Alg (ZMod 3) 3 2 where
  carrier := ZMod 3
  grading := threeGrading
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := mem_threeGrading.2 fun h => absurd rfl h
          mul_mem := fun i j a b ha hb => mem_threeGrading.2 fun h => by
            rcases eq_or_ne i 0 with rfl | hi
            · rw [mem_threeGrading.1 hb (by simpa using h), mul_zero]
            · rw [mem_threeGrading.1 ha hi, zero_mul] }
      isInternal := by
        refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
          (iSupIndep_def.2 fun i => ?_)
          (eq_top_iff.2 (le_iSup_of_le 0 (by simp [threeGrading])))
        rcases eq_or_ne i 0 with rfl | hi
        · have : ⨆ j ≠ (0 : ℤ), threeGrading j = ⊥ := by
            simp only [iSup_eq_bot]
            intro j hj
            simp [threeGrading, hj]
          rw [this]
          exact disjoint_bot_right
        · simp [threeGrading, hi]
      leibniz := fun a b => by simp
      map_mem := fun i a _ => by simp
      pow_eq_zero := zero_pow three_ne_zero }

/-- The string `𝔽₃ → 𝔽₃ → 𝔽₃` in the degrees `0`, `2` and `4`. -/
abbrev stringMod : Mod threeAlg where
  carrier := Fin 3 → ZMod 3
  isModule := inferInstanceAs (_root_.Module (ZMod 3) (Fin 3 → ZMod 3))
  isScalarTower := inferInstanceAs (IsScalarTower (ZMod 3) (ZMod 3) (Fin 3 → ZMod 3))
  grading := stringGrading
  d := stringDif
  isInternal := isInternal_stringGrading
  smul_mem i j a m ha hm := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [zero_add]
      exact (stringGrading j).smul_mem (a : ZMod 3) hm
    · rw [show a = 0 from mem_threeGrading.1 ha hi, zero_smul]
      exact zero_mem _
  map_mem i m hm t h := by
    fin_cases t
    · rfl
    · exact hm 0 (by simp at h ⊢; omega)
    · exact hm 1 (by simp at h ⊢; omega)
  leibniz a m := by
    change stringDif ((a : ZMod 3) • m) = (0 : ZMod 3) • m + (a : ZMod 3) • stringDif m
    rw [map_smul, zero_smul, zero_add]
  pow_eq_zero := LinearMap.ext fun x => by
    ext t
    fin_cases t <;> simp [pow_succ, stringDif]

/-- Example. For `p = 3` the identity of the string of length three is null-homotopic, by the
homotopy of degree `-4` that takes `e₂` to `e₀`. -/
theorem isNullHomotopic_string :
    IsNullHomotopic (R := ZMod 3) (M := stringMod) (N := stringMod) fun m => m := by
  refine ⟨{ toFun := fun x => ![x 2, 0, 0]
            map_add' := fun x y => by ext t; fin_cases t <;> simp
            map_smul' := fun c x => by ext t; fin_cases t <;> simp },
    fun i m hm t h => ?_, fun m => ?_⟩
  · fin_cases t
    · exact hm 2 (by simp at h ⊢; omega)
    · rfl
    · rfl
  · ext t
    fin_cases t <;> simp [Finset.sum_range_succ, pow_succ, stringDif]

/-- The morphism to the zero module. -/
def toZero {A : Alg K 2 1} (M : Mod A) : M ⟶ zeroMod A :=
  ⟨0, fun _ _ _ => zero_mem _, fun _ => Subsingleton.elim _ _⟩

/-- The morphism from the zero module. -/
def fromZero {A : Alg K 2 1} (M : Mod A) : zeroMod A ⟶ M :=
  ⟨0, fun _ _ _ => zero_mem _, fun _ => by simp⟩

/-- A module with null-homotopic identity over `K` maps quasi-isomorphically to zero. -/
theorem isQuasiIso_toZero {A : Alg K 2 1} (M : Mod A)
    (h : IsNullHomotopic (R := K) (M := M) (N := M) fun m => m) : IsQuasiIso (toZero M) := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨0, fun _ _ _ => zero_mem _, fun _ => by simp,
    ⟨-g, fun i m hm => neg_mem (hg i m hm), fun m => ?_⟩,
    ⟨0, fun _ _ _ => zero_mem _, fun _ => Subsingleton.elim _ _⟩⟩
  simp only [LinearMap.zero_apply, zero_sub, LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (he m)

/-- Example. The pair maps quasi-isomorphically to zero. -/
theorem isQuasiIso_pair : IsQuasiIso (toZero pairMod) :=
  isQuasiIso_toZero _ isNullHomotopic_pair

/-- Non-example. `𝔽₂ → 0` and `0 → 𝔽₂` are no quasi-isomorphisms. -/
theorem not_isQuasiIso_point :
    ¬ IsQuasiIso (toZero pointMod) ∧ ¬ IsQuasiIso (fromZero pointMod) := by
  refine ⟨fun ⟨g, _, _, ⟨h, hd, he⟩, _⟩ => ?_, fun ⟨g, _, _, _, ⟨h, hd, he⟩⟩ => ?_⟩
  all_goals
    refine not_isNullHomotopic_point ⟨-h, fun i m hm => neg_mem (hd i m hm), fun m => ?_⟩
    have e := he m
    simp only [map_zero, toZero, fromZero, LinearMap.zero_apply, zero_sub] at e
    simp only [LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib, ← e, neg_neg]

/-- Example. An identity is a quasi-isomorphism. -/
theorem isQuasiIso_id {k : Type} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} (M : Mod A) :
    IsQuasiIso (𝟙 M) :=
  ⟨LinearMap.id, fun _ _ h => h, fun _ => rfl,
    ⟨0, fun _ _ _ => zero_mem _, fun m => by simp⟩,
    ⟨0, fun _ _ _ => zero_mem _, fun m => by simp⟩⟩

/-- The dual numbers over `𝔽₂`. -/
abbrev D := TrivSqZeroExt K K

/-- The scalars and the multiples of `ε` in the dual numbers form the pieces of a grading, in the
degrees `0` and `1`. -/
def dualGrading : ℤ → Submodule K D :=
  pieces (LinearMap.ker (TrivSqZeroExt.sndHom K K))
    (LinearMap.ker (TrivSqZeroExt.fstHom K K K).toLinearMap)

/-- Membership in the pieces of the dual numbers. -/
theorem mem_dualGrading {i : ℤ} {x : D} :
    x ∈ dualGrading i ↔ (x.fst ≠ 0 → i = 0) ∧ (x.snd ≠ 0 → i = 1) := by
  rcases eq_or_ne i 0 with rfl | h0
  · simp [dualGrading, pieces]
  · rcases eq_or_ne i 1 with rfl | h1
    · simp [dualGrading, pieces]
    · simp only [dualGrading, pieces, h0, h1, if_false, imp_false, not_not, Submodule.mem_bot]
      exact TrivSqZeroExt.ext_iff

/-- The pieces of the dual numbers form a grading. -/
theorem isInternal_dualGrading : DirectSum.IsInternal dualGrading := by
  refine isInternal_pieces _ _ (IsCompl.of_eq ?_ (eq_top_iff.2 fun x _ => ?_))
  · refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.1 hx
    exact (Submodule.mem_bot K).2 (TrivSqZeroExt.ext (by simpa using h₂) (by simpa using h₁))
  · rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
    exact Submodule.add_mem_sup (by simp) (by simp)

/-- The dual numbers as a p-DG algebra with zero differential. -/
abbrev dualAlg : Alg K 2 1 where
  carrier := D
  grading := dualGrading
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := mem_dualGrading.2 (by simp)
          mul_mem := fun i j a b ha hb => by
            rw [mem_dualGrading] at ha hb ⊢
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rw [TrivSqZeroExt.fst_mul] at h
              rw [ha.1 (left_ne_zero_of_mul h), hb.1 (right_ne_zero_of_mul h), add_zero]
            · rw [TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
                smul_eq_mul] at h
              rcases eq_or_ne ((a : D).fst * (b : D).snd) 0 with h' | h'
              · rw [h', zero_add] at h
                rw [ha.2 (left_ne_zero_of_mul h), hb.1 (right_ne_zero_of_mul h), add_zero]
              · rw [ha.1 (left_ne_zero_of_mul h'), hb.2 (right_ne_zero_of_mul h'), zero_add] }
      isInternal := isInternal_dualGrading
      leibniz := fun a b => by simp
      map_mem := fun i a _ => zero_mem _
      pow_eq_zero := by simp }

/-- The dual numbers with the differential `ε`. -/
abbrev twistMod : Mod dualAlg where
  carrier := D
  isModule := inferInstanceAs (_root_.Module D D)
  isScalarTower := inferInstanceAs (IsScalarTower K D D)
  grading := dualGrading
  d := LinearMap.mulLeft K DualNumber.eps
  isInternal := isInternal_dualGrading
  smul_mem := dualAlg.isPDGAlgebra.graded.mul_mem
  map_mem i m hm := by
    have h := dualAlg.isPDGAlgebra.graded.mul_mem
      (show (DualNumber.eps : D) ∈ dualGrading 1 from mem_dualGrading.2 (by simp)) hm
    rwa [add_comm] at h
  leibniz a m := by
    show DualNumber.eps * ((a : D) * m) = (0 : D) * m + (a : D) * (DualNumber.eps * m)
    ring
  pow_eq_zero := LinearMap.ext fun x => by
    simp [pow_two, ← mul_assoc]

/-- Over the ground field the identity of `twistMod` is null-homotopic. -/
theorem isNullHomotopic_twist :
    IsNullHomotopic (R := K) (M := twistMod) (N := twistMod) fun m => m := by
  refine ⟨(Algebra.linearMap K D).comp (TrivSqZeroExt.sndHom K K), fun i m hm => ?_, fun m => ?_⟩
  · show TrivSqZeroExt.inl (m : D).snd ∈ dualGrading (i - ((2 : ℤ) - 1) * 1)
    change (m : D) ∈ dualGrading i at hm
    rw [mem_dualGrading] at hm ⊢
    exact ⟨fun h => by rw [hm.2 (by simpa using h)]; rfl, fun h => absurd (by simp) h⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- Homotopic morphisms to and from zero make a module zero in the homotopy category. -/
theorem iso_zero_of_homotopic {A : Alg K 2 1} (M : Mod A)
    (h : IsNullHomotopic (R := A.carrier) (M := M) (N := M) fun m => m) :
    Nonempty ((Quotient.functor (homotopic A)).obj M ≅
      (Quotient.functor (homotopic A)).obj (zeroMod A)) := by
  obtain ⟨g, hg, he⟩ := h
  have h1 : homotopic A (toZero M ≫ fromZero M) (𝟙 M) :=
    ⟨-g, fun i m hm => neg_mem (hg i m hm), fun m => by
      simp only [LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib, ← he m]
      exact zero_sub m⟩
  refine ⟨⟨(Quotient.functor _).map (toZero M), (Quotient.functor _).map (fromZero M), ?_, ?_⟩⟩
  · exact (Functor.map_comp _ _ _).symm.trans
      ((CategoryTheory.Quotient.sound _ h1).trans (CategoryTheory.Functor.map_id _ _))
  · exact (Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (show fromZero M ≫ toZero M = 𝟙 (zeroMod A) from
        Mod.Hom.ext (LinearMap.ext fun (_ : PUnit) => Subsingleton.elim _ _))).trans
        (CategoryTheory.Functor.map_id _ _))

/-- Example. The pair is zero in the homotopy category. -/
theorem iso_zero_pair :
    Nonempty ((Quotient.functor (homotopic baseAlg)).obj pairMod ≅
      (Quotient.functor (homotopic baseAlg)).obj (zeroMod baseAlg)) :=
  iso_zero_of_homotopic pairMod isNullHomotopic_pair

/-- Example. A module with contractible underlying complex is zero in the derived category. -/
theorem iso_zero_twist : Nonempty (toDerived twistMod ≅ toDerived (zeroMod dualAlg)) :=
  ⟨Localization.Construction.wIso (W := quasiIso dualAlg)
    ((Quotient.functor (homotopic dualAlg)).map (toZero twistMod))
    ⟨toZero twistMod, isQuasiIso_toZero _ isNullHomotopic_twist, rfl⟩⟩

/-- Value. In the derived category `𝔽₂` still sits in degree `0`. -/
theorem toDerived_grading : (toDerived pointMod).as.obj.as.grading 0 = ⊤ :=
  show pieces (⊤ : Submodule K K) ⊥ 0 = ⊤ from if_pos rfl

/-- Cycles modulo boundaries. -/
def Cohomology {A : Alg K 2 1} (M : Mod A) : Type :=
  Quot fun x y : {x : M.carrier // M.d x = 0} => ∃ z, x.1 - y.1 = M.d z

/-- The map of a linear map that commutes with the differentials on cohomology. -/
def Cohomology.map {A : Alg K 2 1} {M N : Mod A} (f : M.carrier →ₗ[K] N.carrier)
    (hf : ∀ m, f (M.d m) = N.d (f m)) : Cohomology M → Cohomology N :=
  Quot.map (fun x => ⟨f x.1, by rw [← hf, x.2, map_zero]⟩) fun x y ⟨z, hz⟩ =>
    ⟨f z, by simp only [← map_sub, hz, hf]⟩

/-- Cohomology as a functor on the homotopy category. -/
def cohomologyFunctor (A : Alg K 2 1) : Quotient (homotopic A) ⥤ Type :=
  CategoryTheory.Quotient.lift (homotopic A)
    { obj := Cohomology
      map := fun f => TypeCat.ofHom (Cohomology.map (f.toLinearMap.restrictScalars K) f.map_d)
      map_id := fun M => by ext x; induction x using Quot.ind; rfl
      map_comp := fun f g => by ext x; induction x using Quot.ind; rfl }
    (fun M N f g ⟨h, _, he⟩ => by
      ext x
      induction x using Quot.ind with
      | _ x =>
        refine Quot.sound ⟨h x.1, ?_⟩
        refine (he x.1).trans ?_
        simp [Finset.sum_range_succ, x.2])

/-- Cohomology as a functor on the derived category. -/
def derivedCohomology (A : Alg K 2 1) : (quasiIso A).Localization ⥤ Type :=
  Localization.Construction.lift (cohomologyFunctor A) fun X Y φ ⟨f, ⟨g, _, hg, h₁, h₂⟩, hf⟩ => by
    subst hf
    show IsIso (TypeCat.ofHom (Cohomology.map (f.toLinearMap.restrictScalars K) f.map_d))
    refine (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨Cohomology.map g hg, fun (x : Cohomology X.as) => ?_, fun (x : Cohomology Y.as) => ?_⟩)
    · induction x using Quot.ind with
      | _ x =>
        obtain ⟨h, _, he⟩ := h₁
        refine Quot.sound ⟨h x.1, (he x.1).trans ?_⟩
        simp [Finset.sum_range_succ, x.2]
    · induction x using Quot.ind with
      | _ x =>
        obtain ⟨h, _, he⟩ := h₂
        refine Quot.sound ⟨h x.1, (he x.1).trans ?_⟩
        simp [Finset.sum_range_succ, x.2]

/-- Non-example. `𝔽₂` is not zero in the derived category. -/
theorem not_iso_zero_point :
    ¬ Nonempty (toDerived pointMod ≅ toDerived (zeroMod baseAlg)) := fun ⟨e⟩ => by
  have e' : Cohomology pointMod ≃ Cohomology (zeroMod baseAlg) :=
    ((derivedCohomology baseAlg).mapIso (X := toDerived pointMod) (Y := toDerived (zeroMod baseAlg))
      e).toEquiv
  have : Subsingleton (Cohomology (zeroMod baseAlg)) := ⟨fun a b => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b => exact congrArg (Quot.mk _) (Subtype.ext (Subsingleton.elim _ _))⟩
  have hs : Subsingleton (Cohomology pointMod) := e'.subsingleton
  let v : Cohomology pointMod → K := Quot.lift (fun x => x.1) fun x y ⟨z, hz⟩ =>
    sub_eq_zero.1 (hz.trans (LinearMap.zero_apply z))
  exact one_ne_zero (α := K) (congrArg v (hs.elim
    (Quot.mk _ ⟨(1 : K), LinearMap.zero_apply _⟩) (Quot.mk _ ⟨(0 : K), LinearMap.zero_apply _⟩)))

/-- The action of an element of the algebra on a module. -/
def smulOf {A : Alg K 2 1} (M : Mod A) (a : A.carrier) (m : M.carrier) : M.carrier :=
  a • m

/-- Morphisms commute with the action. -/
theorem map_smulOf {A : Alg K 2 1} {M N : Mod A} (f : M.carrier →ₗ[A.carrier] N.carrier)
    (a : A.carrier) (m : M.carrier) : f (smulOf M a m) = smulOf N a (f m) :=
  map_smul f a m

/-- Reduced cycles modulo boundaries, for modules over the dual numbers. -/
def Reduced (M : Mod dualAlg) : Type :=
  Quot fun x y : {x : M.carrier // ∃ w, M.d x = smulOf M (DualNumber.eps : D) w} =>
    ∃ z w, x.1 - y.1 = M.d z + smulOf M (DualNumber.eps : D) w

/-- The map of a morphism on reduced cohomology. -/
def Reduced.map {M N : Mod dualAlg} (f : M ⟶ N) : Reduced M → Reduced N :=
  Quot.map (fun x => ⟨f.toLinearMap x.1,
      x.2.elim fun w hw => ⟨f.toLinearMap w,
        (f.map_d x.1).symm.trans ((congrArg f.toLinearMap hw).trans (map_smulOf _ _ _))⟩⟩)
    fun _ _ ⟨z, w, h⟩ => ⟨f.toLinearMap z, f.toLinearMap w,
      (map_sub f.toLinearMap _ _).symm.trans ((congrArg f.toLinearMap h).trans
        ((map_add f.toLinearMap _ _).trans (congrArg₂ (· + ·) (f.map_d z) (map_smulOf _ _ _))))⟩

/-- Homotopic morphisms agree on reduced cohomology. -/
theorem Reduced.map_eq {M N : Mod dualAlg} {f g : M ⟶ N} (hfg : homotopic dualAlg f g) :
    Reduced.map f = Reduced.map g := by
  obtain ⟨h, _, he⟩ := hfg
  refine funext fun y => Quot.inductionOn y fun x => ?_
  obtain ⟨w, hw⟩ := x.2
  refine Quot.sound ⟨h x.1, h w, (he x.1).trans ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_zero,
    pow_one, pow_one, Module.End.one_apply, Module.End.one_apply, hw, map_smulOf]
  exact add_comm _ _

/-- The reduced cohomology as a functor on the homotopy category. -/
def reducedFunctor : Quotient (homotopic dualAlg) ⥤ Type :=
  CategoryTheory.Quotient.lift (homotopic dualAlg)
    { obj := Reduced
      map := fun f => TypeCat.ofHom (Reduced.map f)
      map_id := fun M => by ext x; induction x using Quot.ind; rfl
      map_comp := fun f g => by ext x; induction x using Quot.ind; rfl }
    fun M N f g hfg => congrArg TypeCat.ofHom (Reduced.map_eq hfg)

/-- Non-example. A module with contractible underlying complex need not be zero in the homotopy
category. -/
theorem not_iso_zero_twist :
    ¬ Nonempty ((Quotient.functor (homotopic dualAlg)).obj twistMod ≅
      (Quotient.functor (homotopic dualAlg)).obj (zeroMod dualAlg)) := fun ⟨e⟩ => by
  have e' : Reduced twistMod ≃ Reduced (zeroMod dualAlg) := (reducedFunctor.mapIso e).toEquiv
  have : Subsingleton (Reduced (zeroMod dualAlg)) := ⟨fun a b => by
    induction a using Quot.ind with
    | _ a => induction b using Quot.ind with
      | _ b => exact congrArg (Quot.mk _) (Subtype.ext (Subsingleton.elim _ _))⟩
  have hs : Subsingleton (Reduced twistMod) := e'.subsingleton
  let v : Reduced twistMod → K := Quot.lift (fun x => (x.1 : D).fst) fun x y ⟨z, w, h⟩ => by
    have := congrArg (TrivSqZeroExt.fst (R := K) (M := K)) h
    simp [smulOf] at this
    exact sub_eq_zero.1 this
  exact one_ne_zero (α := K) (congrArg v (hs.elim
    (Quot.mk _ ⟨(1 : D), (1 : D), rfl⟩) (Quot.mk _ ⟨(0 : D), 0, by simp [smulOf]⟩)))

/-! ## The categories at every `p` and `δ` -/

section General

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {M N P : Mod A}

/-- Give-back. Two morphisms agree in the homotopy category exactly when their difference is
`∑ ∂ⁱ h ∂^(p-1-i)` for an `A`-linear `h` of degree `-(p-1)δ`. -/
theorem map_eq_iff_exists_homotopy (f g : M ⟶ N) :
    (Quotient.functor (homotopic A)).map f = (Quotient.functor (homotopic A)).map g ↔
      ∃ h : M.carrier →ₗ[A.carrier] N.carrier,
        (∀ i, ∀ m ∈ M.grading i, h m ∈ N.grading (i - ((p : ℤ) - 1) * δ)) ∧
          ∀ m, f.toLinearMap m - g.toLinearMap m =
            ∑ i ∈ Finset.range p, (N.d ^ i) (h ((M.d ^ (p - 1 - i)) m)) :=
  functor_map_eq_iff f g

/-- Property. The null-homotopic morphisms form an ideal. -/
theorem isNullHomotopic_ideal (f g : M ⟶ N) (l : P ⟶ M) (r : N ⟶ P)
    (hf : IsNullHomotopic A.carrier (M := M) (N := N) fun m => f.toLinearMap m)
    (hg : IsNullHomotopic A.carrier (M := M) (N := N) fun m => g.toLinearMap m) :
    IsNullHomotopic A.carrier (M := M) (N := N) (fun m => f.toLinearMap m + g.toLinearMap m) ∧
      IsNullHomotopic A.carrier (M := P) (N := N) (fun m => f.toLinearMap (l.toLinearMap m)) ∧
        IsNullHomotopic A.carrier (M := M) (N := P) fun m => r.toLinearMap (f.toLinearMap m) :=
  ⟨hf.add hg, hf.comp_right l.toLinearMap l.map_mem l.map_d,
    hf.comp_left r.toLinearMap r.map_mem r.map_d⟩

/-- Property. Quasi-isomorphisms compose, and a morphism homotopic to one is one. -/
theorem isQuasiIso_comp_and_homotopic {f f' : M ⟶ N} {g : N ⟶ P} (hf : IsQuasiIso f)
    (hg : IsQuasiIso g) (h : homotopic A f' f) : IsQuasiIso (f ≫ g) ∧ IsQuasiIso f' := by
  refine ⟨hf.comp hg, ?_⟩
  obtain ⟨e, he, hed, hl, hr⟩ := hf
  refine ⟨e, he, hed, ?_, ?_⟩
  · exact (((IsNullHomotopic.base h).comp_left e he hed).congr fun m => map_sub e _ _).base_trans hl
  · exact (((IsNullHomotopic.base h).comp_right e he hed).congr fun n => rfl).base_trans hr

/-- Give-back. In the derived category quasi-isomorphisms become invertible, and a functor on the
homotopy category that inverts them factors through it in exactly one way. -/
theorem derivedCategory_universal {C : Type u} [Category.{u} C]
    (F : HomotopyCategory A ⥤ C)
    (hF : ∀ (X Y : Mod A) (f : X ⟶ Y), IsQuasiIso f →
      IsIso (F.map ((Quotient.functor (homotopic A)).map f))) :
    (∀ (X Y : Mod A) (f : X ⟶ Y), IsQuasiIso f →
      IsIso ((quasiIso A).Q.map ((Quotient.functor (homotopic A)).map f))) ∧
    ∃! G : DerivedCategory A ⥤ C, (quasiIso A).Q ⋙ G = F := by
  refine ⟨fun X Y f hf => Localization.inverts (derivedQ A) (quasiIso A) _ ⟨f, hf, rfl⟩, ?_⟩
  have h : (quasiIso A).IsInvertedBy F := by
    rintro X Y φ ⟨f, hf, rfl⟩
    exact hF _ _ f hf
  exact ⟨Localization.Construction.lift F h, Localization.Construction.fac F h, fun G hG =>
    Localization.Construction.uniq G _ (hG.trans (Localization.Construction.fac F h).symm)⟩

end General

/-- The scalars of `threeAlg` are the field. -/
theorem bijective_threeAlg : Function.Bijective (algebraMap (ZMod 3) threeAlg.carrier) :=
  ⟨fun _ _ h => h, fun c => ⟨c, rfl⟩⟩

/-- Value. For `p = 3` and `δ = 2` the identity of the string is zero in the homotopy category,
and so the zero map of the string is a quasi-isomorphism. -/
theorem string_zero :
    (toHomotopy threeAlg).map (𝟙 stringMod) = (toHomotopy threeAlg).map 0 ∧
      IsQuasiIso (0 : stringMod ⟶ stringMod) := by
  have h : homotopic threeAlg (𝟙 stringMod) 0 :=
    (Ground.isNullHomotopic bijective_threeAlg isNullHomotopic_string).congr fun m => by simp
  exact ⟨(functor_map_eq_iff _ _).2 h,
    (isQuasiIso_comp_and_homotopic (isQuasiIso_id _) (isQuasiIso_id _)
      (((functor_map_eq_iff _ _).1 ((functor_map_eq_iff _ _).2 h).symm))).2⟩

/-- Value. For `p = 3` and `δ = 2` the field is not zero in the derived category, and its zero
map is no quasi-isomorphism. -/
theorem threePoint_ne_zero :
    (quasiIso threeAlg).Q.map ((toHomotopy threeAlg).map (𝟙 (Mod.regular threeAlg))) ≠
        (quasiIso threeAlg).Q.map ((toHomotopy threeAlg).map 0) ∧
      ¬ IsQuasiIso (0 : Mod.regular threeAlg ⟶ Mod.regular threeAlg) := by
  have key : ¬ IsNullHomotopic (ZMod 3) (M := Mod.regular threeAlg) (N := Mod.regular threeAlg)
      fun m => m := fun ⟨g, _, he⟩ => by
    refine one_ne_zero (α := ZMod 3) ((he (1 : ZMod 3)).trans (Finset.sum_eq_zero fun i _ => ?_))
    have hd : (Mod.regular threeAlg).d = 0 := rfl
    rw [hd]
    rcases i with _ | i
    · exact map_zero g
    · simp [pow_succ]
  refine ⟨fun h => ?_, fun ⟨g, _, _, hl, _⟩ => key ((hl.neg).congr fun m => by simp)⟩
  have := Ground.isEquivalence_derivedQ bijective_threeAlg
  exact key ((IsNullHomotopic.base ((functor_map_eq_iff _ _).1
    ((derivedQ threeAlg).map_injective h))).congr fun m => by simp)

/-- Non-example. Over `𝔽_p[X]` with `∂ X = X²` the differential of a module is not linear over
the algebra. -/
theorem exists_not_linear_d (p : ℕ) [Fact p.Prime] :
    ∃ (A : Alg (ZMod p) p 2) (M : Mod A) (a : A.carrier) (m : M.carrier),
      M.d (a • m) ≠ a • M.d m := by
  let A : Alg (ZMod p) p 2 :=
    { carrier := MvPolynomial (Fin 1) (ZMod p)
      grading := BasicSanity.polyGrading (ZMod p)
      d := BasicSanity.polyDif (ZMod p)
      isPDGAlgebra := BasicSanity.isPDGAlgebra_polyDif (ZMod p) p }
  let x : MvPolynomial (Fin 1) (ZMod p) := MvPolynomial.monomial (Finsupp.single 0 1) 1
  refine ⟨A, Mod.regular A, x, (1 : MvPolynomial (Fin 1) (ZMod p)), fun h => ?_⟩
  have h1 : BasicSanity.polyDif (ZMod p) 1 = 0 := by
    simpa using BasicSanity.isLeibniz_polyDif (ZMod p) 1 1
  have e : BasicSanity.polyDif (ZMod p) (x * 1) = x * BasicSanity.polyDif (ZMod p) 1 := h
  rw [mul_one, h1, mul_zero, BasicSanity.polyDif_monomial] at e
  simp at e

/-- An element with differential one has a piece of degree `-δ` with differential one. -/
theorem exists_mem_grading_of_d_eq_one {k : Type} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}
    {b : A.carrier} (hb : A.d b = 1) : ∃ c ∈ A.grading (-δ), A.d c = 1 := by
  let dA := A.isPDGAlgebra.isInternal.chooseDecomposition
  refine ⟨DirectSum.decompose A.grading b (-δ), SetLike.coe_mem _, ?_⟩
  have key : ∀ x, A.d (DirectSum.decompose A.grading x (-δ)) =
      DirectSum.decompose A.grading (A.d x) 0 := fun x => by
    induction x using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | @homogeneous i x =>
      have hx := A.isPDGAlgebra.map_mem i x x.2
      rcases eq_or_ne i (-δ) with rfl | hi
      · rw [neg_add_cancel] at hx
        rw [DirectSum.decompose_of_mem_same _ x.2, DirectSum.decompose_of_mem_same _ hx]
      · rw [DirectSum.decompose_of_mem_ne _ x.2 hi, DirectSum.decompose_of_mem_ne _ hx (by omega),
          map_zero]
    | add x y hx hy => simp [hx, hy]
  rw [key, hb, DirectSum.decompose_of_mem_same _ A.isPDGAlgebra.graded.one_mem]

/-- Criterion. Every map of modules is a quasi-isomorphism exactly when the algebra is acyclic, and
when `1` is in the image of `∂^(p-1)`, or of `∂`. This rests on the Leibniz rule of each module. -/
theorem acyclic_tfae {k : Type} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {δ : ℤ}
    (A : Alg k p δ) :
    List.TFAE [∀ (M N : Mod A) (f : M ⟶ N), IsQuasiIso f,
      IsNullHomotopic k (M := .regular A) (N := .regular A) fun a => a,
      ∃ a, (A.d ^ (p - 1)) a = 1, ∃ b, A.d b = 1] := by
  tfae_have 1 → 2 := fun h => by
    obtain ⟨g, -, -, h, -⟩ := h (.regular A) (.regular A) 0
    exact h.neg.congr fun m => by simp
  tfae_have 2 → 3 := fun ⟨h, _, hh⟩ => by
    obtain ⟨e, he, he'⟩ : ∃ e : (Mod.regular A).carrier,
        (Mod.regular A).d e = 0 ∧ e = (1 : A.carrier) :=
      ⟨(1 : A.carrier), show A.d 1 = 0 by simpa using A.isPDGAlgebra.leibniz 1 1, rfl⟩
    refine ⟨h e, (Eq.trans ?_ (hh e).symm).trans he'⟩
    refine .trans (by rw [Nat.sub_self]; rfl) (Finset.sum_eq_single (p - 1) (fun i hi h' => ?_)
      fun h' => absurd (Finset.mem_range.2 (Nat.sub_lt hp.out.pos one_pos)) h').symm
    have hi := Finset.mem_range.1 hi
    rw [show p - 1 - i = p - 2 - i + 1 by omega, pow_succ, Module.End.mul_apply, he, map_zero,
      map_zero, map_zero]
  tfae_have 3 → 4 := fun ⟨a, ha⟩ => ⟨(A.d ^ (p - 2)) a, by
    rw [← ha, show p - 1 = p - 2 + 1 by have := hp.out.two_le; omega, pow_succ']; rfl⟩
  tfae_have 4 → 1 := fun ⟨b, hb⟩ M N f => by
    obtain ⟨c, hc, hc'⟩ := exists_mem_grading_of_d_eq_one hb
    exact ⟨0, fun _ _ _ => zero_mem _, fun _ => (map_zero M.d).symm,
      (isNullHomotopic_id_of_d_eq_one hc hc' M).neg.congr fun m => by simp,
      (isNullHomotopic_id_of_d_eq_one hc hc' N).neg.congr fun m => by simp⟩
  tfae_finish

open TensorProduct in
/-- Law. In characteristic `p` the `p`-th iterate of a derivation is a derivation. -/
theorem isLeibniz_pow {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {B : Type}
    [Ring B] [Algebra k B] {D : B →ₗ[k] B} (hD : IsLeibniz D) : IsLeibniz (D ^ p) := fun a b => by
  let DL : Module.End k (B ⊗[k] B) := D.rTensor B
  let DR : Module.End k (B ⊗[k] B) := D.lTensor B
  have hcomm : Commute DL DR := by ext; simp [DL, DR]
  have h1 : D ∘ₗ LinearMap.mul' k B = LinearMap.mul' k B ∘ₗ (DL + DR) := by
    ext a b
    simp [DL, DR, hD a b]
  have h2 := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h1 p) (a ⊗ₜ[k] b)
  have hadd : (DL + DR) ^ p = DR ^ p + DL ^ p := by
    rw [hcomm.add_pow, Finset.sum_range_succ, Finset.sum_eq_single 0]
    · simp
    · intro i hi h0
      obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self h0 (Finset.mem_range.1 hi)
      rw [hc, Nat.cast_mul, ← map_natCast (algebraMap k (Module.End k (B ⊗[k] B))) p,
        CharP.cast_eq_zero, map_zero, zero_mul, mul_zero]
    · exact fun h => absurd (Finset.mem_range.2 (Fact.out : p.Prime).pos) h
  have hl : DL ^ p = (D ^ p).rTensor B := LinearMap.rTensor_pow (M := B) D p
  have hr : DR ^ p = (D ^ p).lTensor B := LinearMap.lTensor_pow (M := B) D p
  rw [hadd, hl, hr] at h2
  simpa [add_comm] using h2

/-- Criterion. In characteristic `p` a graded derivation of degree `δ` whose `p`-th iterate kills
a set of generators gives a p-DG algebra. -/
theorem exists_alg_of_generators {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {δ : ℤ} {B : Type} [Ring B] [Algebra k B] (𝒜 : ℤ → Submodule k B)
    (hg : SetLike.GradedMonoid 𝒜) (hi : DirectSum.IsInternal 𝒜) {D : B →ₗ[k] B}
    (hD : IsLeibniz D) (hdeg : ∀ i, ∀ b ∈ 𝒜 i, D b ∈ 𝒜 (i + δ)) {s : Set B}
    (hs : Algebra.adjoin k s = ⊤) (h0 : ∀ b ∈ s, (D ^ p) b = 0) :
    ∃ (A : Alg k p δ) (e : A.carrier ≃ₐ[k] B), (∀ a, e (A.d a) = D (e a)) ∧
      ∀ i, (A.grading i).map e.toLinearMap = 𝒜 i := by
  have hp := isLeibniz_pow (p := p) hD
  have h : D ^ p = 0 := LinearMap.ext fun b => by
    induction (hs ▸ Algebra.mem_top : b ∈ Algebra.adjoin k s) using Algebra.adjoin_induction with
    | mem x hx => exact h0 x hx
    | algebraMap r =>
      have h1 : (D ^ p) 1 = 0 := by simpa using hp 1 1
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
      rfl
    | add x y _ _ hx hy =>
      rw [map_add, hx, hy]
      simp
    | mul x y _ _ hx hy =>
      rw [hp, hx, hy]
      simp
  exact ⟨{ carrier := B, grading := 𝒜, d := D, isPDGAlgebra := ⟨hg, hi, hD, hdeg, h⟩ },
    AlgEquiv.refl, fun _ => rfl, fun i => Submodule.map_id _⟩

/-- Non-example. On `3 × 3` matrices over `𝔽₂` the inner derivation of the nilpotent Jordan
block `J` is of no p-DG algebra with `p = 2`, as `J²` is not scalar. -/
theorem not_exists_alg_adjoint :
    ¬ ∃ (A : Alg (ZMod 2) 2 1) (e : A.carrier ≃ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2)),
      ∀ a, e (A.d a) = Matrix.single 0 1 1 * e a + Matrix.single 1 2 1 * e a -
        (e a * Matrix.single 0 1 1 + e a * Matrix.single 1 2 1) := fun ⟨A, e, h⟩ => by
  have h2 := alg_two_sq A (e.symm (Matrix.single 2 2 1))
  have h3 := congrArg (fun m : Matrix (Fin 3) (Fin 3) (ZMod 2) => m 0 2) (congrArg e h2)
  simp only [h, AlgEquiv.apply_symm_apply, map_zero] at h3
  revert h3
  decide

open MulOpposite in
/-- Example. The opposite algebra with the same differential is a p-DG algebra. -/
theorem exists_opposite {k : Type} [CommRing k] {p : ℕ} {δ : ℤ} (A : Alg k p δ) :
    ∃ (B : Alg k p δ) (e : B.carrier ≃ₐ[k] A.carrierᵐᵒᵖ),
      ∀ b, e (B.d b) = op (A.d (unop (e b))) := by
  let f : A.carrierᵐᵒᵖ ≃ₗ[k] A.carrier := (opLinearEquiv k).symm
  have hsum := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    A.isPDGAlgebra.isInternal
  let 𝒜 : ℤ → Submodule k A.carrierᵐᵒᵖ := fun i => (A.grading i).map f.symm.toLinearMap
  have hmem : ∀ {i : ℤ} {x : A.carrierᵐᵒᵖ}, x ∈ 𝒜 i ↔ unop x ∈ A.grading i := fun {i x} =>
    ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h => ⟨_, h, op_unop x⟩⟩
  refine ⟨{
      carrier := A.carrierᵐᵒᵖ
      grading := 𝒜
      d := f.symm.toLinearMap ∘ₗ A.d ∘ₗ f.toLinearMap
      isPDGAlgebra := ⟨
        { one_mem := hmem.2 A.isPDGAlgebra.graded.one_mem
          mul_mem := fun i j a b ha hb => hmem.2 ((add_comm j i) ▸
            A.isPDGAlgebra.graded.mul_mem (hmem.1 hb) (hmem.1 ha)) },
        DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
          (iSupIndep.map_orderIso (Submodule.orderIsoMapComap f.symm) hsum.1)
          (by simp only [𝒜, ← Submodule.map_iSup, hsum.2, Submodule.map_top]
              exact LinearMap.range_eq_top.2 f.symm.surjective),
        fun a b => ?_, fun i a ha => hmem.2 (A.isPDGAlgebra.map_mem i _ (hmem.1 ha)), ?_⟩ },
    AlgEquiv.refl, fun _ => rfl⟩
  · apply unop_injective
    simpa [f, add_comm] using A.isPDGAlgebra.leibniz (unop b) (unop a)
  · refine LinearMap.ext fun x => unop_injective ?_
    have : ∀ (j : ℕ), unop (((f.symm.toLinearMap ∘ₗ A.d ∘ₗ f.toLinearMap) ^ j) x) =
        (A.d ^ j) (unop x) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        rfl
    rw [this, A.isPDGAlgebra.pow_eq_zero]
    simp

/-- Example. A homogeneous two-sided ideal stable under the differential gives a quotient
p-DG algebra. -/
theorem exists_quotient {k : Type} [CommRing k] {p : ℕ} {δ : ℤ} (A : Alg k p δ)
    (I : Ideal A.carrier) [I.IsTwoSided] (hI : ∀ a ∈ I, A.d a ∈ I)
    (hh : ∀ a ∈ I, a ∈ ⨆ i, A.grading i ⊓ I.restrictScalars k) :
    ∃ (B : Alg k p δ) (π : A.carrier →ₐ[k] B.carrier),
      Function.Surjective π ∧ (∀ a, π a = 0 ↔ a ∈ I) ∧ (∀ a, π (A.d a) = B.d (π a)) ∧
        ∀ i, B.grading i = (A.grading i).map π.toLinearMap := by
  classical
  let π : A.carrier →ₐ[k] A.carrier ⧸ I := Ideal.Quotient.mkₐ k I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : ∀ a, π a = 0 ↔ a ∈ I := fun a => Ideal.Quotient.eq_zero_iff_mem
  have hker' : LinearMap.ker π.toLinearMap = I.restrictScalars k := Submodule.ext hker
  let d : A.carrier ⧸ I →ₗ[k] A.carrier ⧸ I :=
    ((I.restrictScalars k).liftQ (π.toLinearMap ∘ₗ A.d) fun a ha => (hker _).2 (hI a ha)) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap
  have hd : ∀ a, d (π a) = π (A.d a) := fun a => rfl
  have hdj : ∀ (j : ℕ) a, (d ^ j) (π a) = π ((A.d ^ j) a) := fun j => by
    induction j with
    | zero => exact fun a => rfl
    | succ j ih => exact fun a => by rw [pow_succ', pow_succ', Module.End.mul_apply, ih, hd]; rfl
  have hsum := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    A.isPDGAlgebra.isInternal
  have hind : iSupIndep fun i => (A.grading i).map π.toLinearMap := by
    refine iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun x hx hx' => ?_
    obtain ⟨a, ha, rfl⟩ := hx
    simp only [← Submodule.map_iSup] at hx'
    obtain ⟨b, hb, hab⟩ := hx'
    let _ := A.isPDGAlgebra.isInternal.chooseDecomposition
    have hm : a - b ∈ I := (hker _).1 (by
      rw [map_sub, sub_eq_zero]
      exact hab.symm)
    have hc : ∀ x ∈ ⨆ l, A.grading l ⊓ I.restrictScalars k,
        ((DirectSum.decompose A.grading x i : A.grading i) : A.carrier) ∈ I := fun x hx => by
      refine Submodule.iSup_induction _ (motive := fun x =>
        ((DirectSum.decompose A.grading x i : A.grading i) : A.carrier) ∈ I) hx
        (fun l y hy => ?_) (by simp) fun y z hy hz => by simpa using add_mem hy hz
      rcases eq_or_ne l i with rfl | hl
      · rw [DirectSum.decompose_of_mem_same _ hy.1]; exact hy.2
      · rw [DirectSum.decompose_of_mem_ne _ hy.1 hl]; exact zero_mem _
    have hb0 : ((DirectSum.decompose A.grading b i : A.grading i) : A.carrier) = 0 := by
      refine Submodule.iSup_induction _ (motive := fun x =>
        ((DirectSum.decompose A.grading x i : A.grading i) : A.carrier) = 0) hb (fun l y hy => ?_)
        (by simp) fun y z hy hz => by simp [hy, hz]
      rcases eq_or_ne l i with rfl | hl
      · simp only [ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hy
        simp [hy]
      · simp only [hl, ne_eq, not_false_eq_true, iSup_pos] at hy
        rw [DirectSum.decompose_of_mem_ne _ hy hl]
    have := hc _ (hh _ hm)
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
      DirectSum.decompose_of_mem_same _ ha, hb0, sub_zero] at this
    exact (hker a).2 this
  refine ⟨{
      carrier := A.carrier ⧸ I
      grading := fun i => (A.grading i).map π.toLinearMap
      d := d
      isPDGAlgebra := ⟨
        { one_mem := ⟨1, A.isPDGAlgebra.graded.one_mem, map_one π⟩
          mul_mem := ?_ },
        DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind
          (by rw [← Submodule.map_iSup, hsum.2, Submodule.map_top]
              exact LinearMap.range_eq_top.2 hπ),
        ?_, ?_, LinearMap.ext fun x => ?_⟩ },
    π, hπ, hker, fun a => (hd a).symm, fun _ => rfl⟩
  · rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, A.isPDGAlgebra.graded.mul_mem ha hb, map_mul π a b⟩
  · intro x y
    obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨b, rfl⟩ := hπ y
    rw [← map_mul, hd, hd, hd, A.isPDGAlgebra.leibniz, map_add, map_mul, map_mul]
  · rintro i _ ⟨a, ha, rfl⟩
    exact ⟨A.d a, A.isPDGAlgebra.map_mem i a ha, (hd a).symm⟩
  · obtain ⟨a, rfl⟩ := hπ x
    rw [hdj, A.isPDGAlgebra.pow_eq_zero]
    simp

end ModuleSanity

end PDG

end
