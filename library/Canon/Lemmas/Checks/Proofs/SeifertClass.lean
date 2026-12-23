/-
The class of a knot in the algebraic concordance group.
-/
import Canon.Knot.AlgebraicConcordanceGroup
import Canon.Knot.Trotter.Proofs
import Canon.Lemmas.AlgebraicConcordance.GroupMaps
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix
import Canon.Lemmas.Knot.HalfSolvable.AlgebraicallySlice
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.Knot.Solvable.Unknot
import Canon.Lemmas.LevineTristram.SeifertAlexander

/-!
# The class of a knot in the algebraic concordance group

Livingston's survey sends a knot to the class, in the algebraic concordance group, of the Seifert
form of any of its Seifert surfaces.

## Main results

* `Checks.SeifertClass.existsUnique_isClass`: all the Seifert forms of a knot have one class.
* `Checks.SeifertClass.IsClass.eq_zero_iff`: it is zero exactly if the knot is algebraically slice.
* `Checks.SeifertClass.IsClass.eq_zero`: it is zero for a knot that is concordant to the unknot.
-/

open LaurentPolynomial LinearMap.BilinForm Matrix Metric
open Knot.AlgebraicConcordanceGroup (mk)
open scoped Manifold

noncomputable section

namespace Checks.SeifertClass

/-- S-equivalent matrices have skew parts of the same determinant. -/
theorem det_sub_transpose_eq {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    {W : Matrix (Fin m) (Fin m) ℤ} (h : V.IsSEquivalent W) : (W - Wᵀ).det = (V - Vᵀ).det := by
  have key {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
      eval₂ (RingHom.id ℤ) 1 V.seifertAlexander = (V - Vᵀ).det := by
    rw [seifertAlexander, RingHom.map_det]
    congr 1
    ext i j
    simp [eval₂_T]
  obtain ⟨k, hk⟩ := h.exists_seifertAlexander_eq
  rw [← key, hk, map_mul, key, eval₂_T]
  simp

/-- A form that agrees with `V` on the vectors whose next to last coordinate is zero. -/
theorem isAlgebraicallyConcordant_enlarge {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {V : LinearMap.BilinForm ℤ M} {W : LinearMap.BilinForm ℤ N} (e : (M × ℤ × ℤ) ≃ₗ[ℤ] N)
    (h : ∀ x b x' b', W (e (x, 0, b)) (e (x', 0, b')) = V x x') :
    V.IsAlgebraicallyConcordant W := by
  let f : M × ℤ →ₗ[ℤ] M × N := (LinearMap.fst ℤ M ℤ).prod
    (e.toLinearMap ∘ₗ (LinearMap.fst ℤ M ℤ).prod (LinearMap.inr ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ M ℤ))
  let g : M × ℤ →ₗ[ℤ] M × N := LinearMap.inr ℤ M N ∘ₗ
    (e.toLinearMap ∘ₗ (LinearMap.fst ℤ M ℤ).prod (LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ M ℤ))
  have hf : Function.Injective f := fun p q hpq =>
    Prod.ext_iff.2 (by simpa [f] using congrArg Prod.snd hpq)
  have hg : Function.Injective g := fun p q hpq =>
    Prod.ext_iff.2 (by simpa [g] using congrArg Prod.snd hpq)
  refine ⟨LinearMap.range f, LinearMap.range g, ⟨?_, ?_⟩,
    ⟨(LinearEquiv.ofInjective f hf).symm ≪≫ₗ LinearEquiv.ofInjective g hg⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨⟨x, b⟩, rfl⟩ ⟨⟨y, a⟩, hy⟩
    have h1 : 0 = x := congrArg Prod.fst hy
    have h2 : y = x ∧ a = 0 ∧ 0 = b := by simpa [f, g] using congrArg Prod.snd hy
    rw [← h1, ← h2.2.2]
    exact map_zero f
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, z⟩ -
    obtain ⟨⟨y, a, b⟩, rfl⟩ := e.surjective z
    refine Submodule.mem_sup.2 ⟨f (x, b), ⟨_, rfl⟩, g (y - x, a), ⟨_, rfl⟩, ?_⟩
    simp [f, g, ← map_add]
  · rintro _ ⟨⟨x, b⟩, rfl⟩ _ ⟨⟨x', b'⟩, rfl⟩
    simp [f, h]

/-- The coordinates of `ℤ ^ (n + 2)`. -/
def coordEquiv (n : ℕ) : ((Fin n → ℤ) × ℤ × ℤ) ≃ₗ[ℤ] (Fin (n + 2) → ℤ) :=
  (LinearEquiv.refl ℤ _).prodCongr (LinearEquiv.finTwoArrow ℤ ℤ).symm ≪≫ₗ
    (AbstractSeifertForm.splitEquiv n 2).symm

/-- The value of a form with two more coordinates. -/
theorem toBilin'_coordEquiv {n : ℕ} (A : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ)
    (p q : (Fin n → ℤ) × ℤ × ℤ) :
    toBilin' (A.reindex finSumFinEquiv finSumFinEquiv) (coordEquiv n p) (coordEquiv n q) =
      Sum.elim p.1 ![p.2.1, p.2.2] ⬝ᵥ A *ᵥ Sum.elim q.1 ![q.2.1, q.2.2] := by
  have key (p : (Fin n → ℤ) × ℤ × ℤ) :
      coordEquiv n p ∘ finSumFinEquiv = Sum.elim p.1 ![p.2.1, p.2.2] := by
    ext (i | i)
    · simp [coordEquiv, AbstractSeifertForm.splitEquiv]
    · fin_cases i <;> simp [coordEquiv, AbstractSeifertForm.splitEquiv]
  rw [toBilin'_apply', reindex_apply, submatrix_mulVec_equiv, ← key p, ← key q,
    dotProduct_comp_equiv_symm, Equiv.symm_symm]

/-- A move of S-equivalence keeps the class. -/
theorem isAlgebraicallyConcordant_of_move {a b : Σ n, Matrix (Fin n) (Fin n) ℤ}
    (h : IsSEquivalent.Move a b) : (toBilin' a.2).IsAlgebraicallyConcordant (toBilin' b.2) := by
  cases h with
  | congr V P hP =>
    refine (IsAlgebraicallyConcordant.of_isometry (P.toLinearEquiv' (P.invertibleOfIsUnitDet hP))
      fun x y => ?_).symm
    change toBilin' V (P *ᵥ x) (P *ᵥ y) = toBilin' (Pᵀ * V * P) x y
    rw [toBilin'_apply', toBilin'_apply', ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x,
      vecMul_transpose]
  | column V ξ =>
    refine isAlgebraicallyConcordant_enlarge (coordEquiv _) fun x b x' b' => ?_
    rw [toBilin'_coordEquiv, toBilin'_apply', fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  | row V ξ =>
    refine isAlgebraicallyConcordant_enlarge (coordEquiv _) fun x b x' b' => ?_
    rw [toBilin'_coordEquiv, toBilin'_apply', fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The abstract Seifert form of a matrix with unimodular skew part. -/
def ofMatrix {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (hV : IsUnit (V - Vᵀ).det) :
    AbstractSeifertForm where
  rank := n
  form := toBilin' V
  isSeifertForm := ⟨n, Pi.basisFun ℤ (Fin n), by
    convert hV
    ext i j
    simp [toBilin'_single]⟩

/-- S-equivalent matrices have one class. -/
theorem mk_eq_of_isSEquivalent {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    {W : Matrix (Fin m) (Fin m) ℤ} (h : V.IsSEquivalent W) (hV : IsUnit (V - Vᵀ).det)
    (hW : IsUnit (W - Wᵀ).det) : mk (ofMatrix V hV) = mk (ofMatrix W hW) := by
  suffices key : ∀ a b : Σ n, Matrix (Fin n) (Fin n) ℤ, Relation.EqvGen IsSEquivalent.Move a b →
      ∀ (ha : IsUnit (a.2 - a.2ᵀ).det) (hb : IsUnit (b.2 - b.2ᵀ).det),
        mk (ofMatrix a.2 ha) = mk (ofMatrix b.2 hb) from key _ _ h hV hW
  intro a b hab
  induction hab with
  | rel a b h => exact fun ha hb => Quotient.sound (isAlgebraicallyConcordant_of_move h)
  | refl a => exact fun _ _ => rfl
  | symm a b _ ih => exact fun ha hb => (ih hb ha).symm
  | trans a b c hab _ ih₁ ih₂ =>
    exact fun ha hc => (ih₁ ha (det_sub_transpose_eq hab ▸ ha)).trans (ih₂ _ hc)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- `c` is **the class of the knot** `K`: the class of each of its Seifert forms. -/
def IsClass (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (c : Knot.AlgebraicConcordanceGroup) : Prop :=
  ∀ (n : ℕ) (V : Matrix (Fin n) (Fin n) ℤ) (hV : Knot.IsSphereSeifertMatrix K V),
    mk (ofMatrix V hV.isUnit_det_sub_transpose) = c

variable (K) in
/-- Every knot has one class. -/
theorem existsUnique_isClass : ∃! c, IsClass K c := by
  obtain ⟨n, V, hV⟩ := Knot.exists_isSphereSeifertMatrix_of_knot K
  exact ⟨_, fun m W hW => mk_eq_of_isSEquivalent (Knot.sEquivalent_of_isSphereSeifertMatrix_proved
    K K (Knot.Link.IsotopicB.refl K) W V hW hV) _ _, fun c hc => (hc n V hV).symm⟩

/-- The class of a form is zero exactly if the form is metabolic. -/
theorem mk_eq_zero_iff (U : AbstractSeifertForm) : mk U = 0 ↔ U.form.IsMetabolic :=
  (Knot.AlgebraicConcordanceGroup.mk_eq_zero_iff_hasMetaboliser U).trans
    (isMetabolic_iff_hasMetaboliser U.form (ratIncl _) ratIncl_injective exists_ratIncl_eq
      (ratForm U.form) (ratForm_ratIncl _)).symm

/-- The class of a knot is zero exactly if the knot is algebraically slice. -/
theorem IsClass.eq_zero_iff {c : Knot.AlgebraicConcordanceGroup} (hc : IsClass K c) :
    c = 0 ↔ Knot.IsAlgebraicallySlice K := by
  constructor
  · rintro rfl
    obtain ⟨n, V, hV⟩ := Knot.exists_isSphereSeifertMatrix_of_knot K
    have hm : (toBilin' V).IsMetabolic := (mk_eq_zero_iff _).1 (hc n V hV)
    obtain ⟨M₁, M₂, h, ⟨f⟩, h0⟩ := hm
    have hn := (Submodule.prodEquivOfIsCompl M₁ M₂ h).finrank_eq
    rw [Module.finrank_prod, ← f.finrank_eq, Module.finrank_fin_fun, ← two_mul] at hn
    obtain ⟨g, hg⟩ : ∃ g, Module.finrank ℤ M₁ = g := ⟨_, rfl⟩
    obtain rfl : 2 * g = n := hg ▸ hn
    exact ⟨g, V, hV, M₁, M₂, h, hg, fun x hx y hy =>
      (toBilin'_apply' V x y).symm.trans (h0 x hx y hy)⟩
  · rintro ⟨g, S, hS, M, N, h, hM, h0⟩
    have hn := (Submodule.prodEquivOfIsCompl M N h).finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, hM] at hn
    have hm : (toBilin' S).IsMetabolic :=
      ⟨M, N, h, ⟨LinearEquiv.ofFinrankEq _ _ (by omega)⟩, fun x hx y hy =>
        (toBilin'_apply' S x y).trans (h0 x hx y hy)⟩
    exact (hc _ S hS).symm.trans ((mk_eq_zero_iff _).2 hm)

/-- The class of a knot that is concordant to the unknot is zero. -/
theorem IsClass.eq_zero {c : Knot.AlgebraicConcordanceGroup} (hc : IsClass K c)
    (h : Knot.Concordant Knot.unknot.toSphere K) : c = 0 :=
  hc.eq_zero_iff.2 (Knot.IsSolvable.isAlgebraicallySlice (n := 0)
    ((Knot.isSolvable_unknot_toSphere 1).of_concordant h))

end Checks.SeifertClass
