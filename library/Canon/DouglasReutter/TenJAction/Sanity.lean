import Canon.DouglasReutter.CanonicalState.Sanity
import Canon.DouglasReutter.Invariant
import Canon.DouglasReutter.TenJAction
import Canon.Lemmas.CraneYetter.SimplexBoundary
import Canon.Lemmas.DouglasReutter.ConstLinePentagon
import Canon.Lemmas.DouglasReutter.LineStateSum
import Canon.Lemmas.DouglasReutter.SimplexBoundary
import Canon.Lemmas.Bicategory.GradedWords.Spherical
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the 10j action

The state sum evaluates the 10j action on bases and dual families.  On the boundary of the
5-simplex, for the state of the lines of degree zero and `r` times the identity matrices, the
action is `r ^ 30`, as there are six 4-simplices with five faces each; it vanishes when the
vectors of the negative spaces do.

The linear map `State.tenJAction` has these values on pure tensors, is the only linear map
with them, is homogeneous in the vector of one tetrahedron, and sends the canonical associated
state to `Z(Γ)`: `1` for the lines of one degree and `0` for a function that is no cocycle.  For a finite group of degrees the 2-category
of words is prefusion: over the complex numbers and the group of order two, for instance, the
values are attained.
-/

namespace DouglasReutter.TenJActionSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords
open CraneYetter.simplexBoundaryB
open scoped TensorProduct

universe w' w v u u₁

section Link

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- The 10j action of the canonical associated state that the state sum uses is the sum of the
values of the 10j action on the vectors of the chosen indices. -/
theorem action_eq_finsum_tenJProduct (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (oT : T.Orientation 4) {ι : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (e : ∀ κ, ι κ → Γ.AssocSpace true κ) (e' : ∀ κ, ι κ → Γ.AssocSpace false κ) :
    Γ.action h S oT e e' =
      ∑ᶠ c : ∀ κ, ι κ, Γ.tenJProduct h S oT (fun κ => e κ (c κ)) fun κ => e' κ (c κ) :=
  rfl

variable (Γ : State M T.complex.toPreAbstractSimplicialComplex) (oT : T.Orientation 4)
  (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} = 2)

/-- The 10j action sends the canonical associated state to the scalar `Z(Γ)` of the state sum. -/
theorem tenJAction_canonicalState :
    Γ.tenJAction h S oT hT (Γ.canonicalState h S) =
      Γ.canonicalValue h S oT fun t => (hT t).le :=
  CanonicalStateSanity.apply_canonicalState h S Γ oT _ _ (Γ.tenJAction_tprod h S oT hT)

/-- No other linear map has the values of the 10j action on pure tensors. -/
theorem tenJAction_unique
    (L : (PiTensorProduct k fun κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ) →ₗ[k] k)
    (hL : ∀ x y, L (PiTensorProduct.tprod k fun κ => x κ ⊗ₜ y κ) = Γ.tenJProduct h S oT x y) :
    L = Γ.tenJAction h S oT hT :=
  (State.existsUnique_tenJAction h S Γ oT hT).unique hL (Γ.tenJAction_tprod h S oT hT)

open scoped Classical in
/-- Where two 4-simplices lie on every tetrahedron, the product of the symbols is homogeneous in
the vector of one tetrahedron. -/
theorem tenJProduct_update_smul (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ)
    (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (r : k)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} = 2) :
    Γ.tenJProduct h S oT (Function.update x κ (r • x κ)) y =
      r * Γ.tenJProduct h S oT x y := by
  obtain ⟨L₁, L₂, hL⟩ := Γ.exists_linearMap_finprod_tenJ_update h S oT x y hT κ
  have e₁ : Γ.tenJProduct h S oT (Function.update x κ (r • x κ)) y = L₁ (r • x κ) * L₂ (y κ) := by
    simpa only [Function.update_eq_self, State.tenJProduct] using hL (r • x κ) (y κ)
  have e₂ : Γ.tenJProduct h S oT x y = L₁ (x κ) * L₂ (y κ) := by
    simpa only [Function.update_eq_self, State.tenJProduct] using hL (x κ) (y κ)
  rw [e₁, e₂, map_smul, smul_eq_mul, mul_assoc]

end Link

section Words

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type} [Field k] [IsAlgClosed k]
  (c : Bichar G k) (h : (semistrict c).IsPrefusion k)

/-- The complex of the boundary of the 5-simplex. -/
abbrev sphere :=
  (TriangulationB.simplexBoundaryB 4).complex.toPreAbstractSimplicialComplex

/-- On the boundary of the 5-simplex, for the lines of degree zero and `r` times the identity
matrices, the 10j action is `r ^ 30`, whatever the orientation. -/
theorem tenJProduct_smul_constVec (r : k) (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4) :
    (lineState c sphere fun _ => 0).tenJProduct h (pivotal c) oT
      (fun κ => r • constVec c 0 true κ) (fun κ => r • constVec c 0 false κ) = r ^ 30 := by
  rw [State.tenJProduct_eq_finprod_ite]
  refine (finprod_comp_equiv fourSimplexEquiv).symm.trans ?_
  rw [finprod_eq_prod_of_fintype]
  trans ∏ _a : Fin 6, r ^ 5
  · refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have := backTrace_pentagonPos_constVec c (0 : G) (fourSimplexEquiv a) h
      erw [this, c.map_zero_left]
      ring
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have := backTrace_pentagonNeg_constVec c (0 : G) (fourSimplexEquiv a) h
      erw [this, c.map_zero_left]
      ring
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- On the boundary of the 5-simplex, for the lines of one degree and the identity matrices, the
10j action is `1` for every bicharacter and either orientation: three 4-simplices have the sign
`+1` and three the sign `-1`. -/
theorem tenJProduct_constVec (g : G) (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4) :
    (lineState c sphere fun _ => g).tenJProduct h (pivotal c) oT
      (constVec c g true) (constVec c g false) = 1 := by
  rw [State.tenJProduct_eq_finprod_ite]
  refine Eq.trans (finprod_congr fun ξ => ?_)
    (simplexBoundaryB.finprod_crossing c oT (g := fun _ => g) fun _ => rfl)
  by_cases hξ : ∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
      (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1
  · refine (if_pos hξ).trans (Eq.trans ?_ (if_pos hξ).symm)
    have := backTrace_pentagonPos_constVec c g ξ h
    erw [this]
  · refine (if_neg hξ).trans (Eq.trans ?_ (if_neg hξ).symm)
    have := backTrace_pentagonNeg_constVec c g ξ h
    erw [this]

/-- The 10j action vanishes when the vectors of the negative associator state spaces do. -/
theorem tenJProduct_zero (g : sphere.OrdTriangle → G)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4)
    (x : ∀ κ, (lineState c sphere g).AssocSpace true κ) :
    (lineState c sphere g).tenJProduct h (pivotal c) oT x (fun _ => 0) = 0 := by
  rw [State.tenJProduct_eq_finprod_ite]
  refine (finprod_comp_equiv fourSimplexEquiv).symm.trans ?_
  rw [finprod_eq_prod_of_fintype]
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 6)) ?_
  split_ifs <;> simp only [map_zero, LinearMap.zero_apply]

/-- On the boundary of the 5-simplex two 4-simplices lie on every tetrahedron. -/
theorem card_cofaces_eq_two (t : (TriangulationB.simplexBoundaryB 4).Simplex 3) :
    Nat.card {s : (TriangulationB.simplexBoundaryB 4).Simplex 4 // t.1 ⊆ s.1} = 2 :=
  CraneYetter.natCard_cofaces_simplexBoundary t

/-- On the tensor product of `r` times the identity matrices tensored with themselves the linear
map is `r ^ 30`. -/
theorem tenJAction_smul_constVec (r : k)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4) :
    (lineState c sphere fun _ => 0).tenJAction h (pivotal c) oT card_cofaces_eq_two
      (PiTensorProduct.tprod k fun κ => (r • constVec c 0 true κ) ⊗ₜ (r • constVec c 0 false κ)) =
      r ^ 30 :=
  (State.tenJAction_tprod ..).trans (tenJProduct_smul_constVec c h r oT)

/-- It is `1` on the tensor product of the identity matrices, for every bicharacter and either
orientation. -/
theorem tenJAction_constVec (g : G)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4) :
    (lineState c sphere fun _ => g).tenJAction h (pivotal c) oT card_cofaces_eq_two
      (PiTensorProduct.tprod k fun κ => constVec c g true κ ⊗ₜ constVec c g false κ) = 1 :=
  (State.tenJAction_tprod ..).trans (tenJProduct_constVec c h g oT)

/-- On the tensor product of `r` times the identity matrices in the positive spaces with the
identity matrices in the negative ones it is `r ^ 15`: each of the fifteen tetrahedra gives its
vector of `V⁺` to one of its two 4-simplices only, the one that induces that orientation. -/
theorem tenJAction_smul_pos_constVec (r : k)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4) :
    (lineState c sphere fun _ => 0).tenJAction h (pivotal c) oT card_cofaces_eq_two
      (PiTensorProduct.tprod k fun κ => (r • constVec c 0 true κ) ⊗ₜ constVec c 0 false κ) =
      r ^ 15 := by
  classical
  let e : sphere.OrdTetrahedron ≃
      {p : Fin 6 × Fin 6 × Fin 6 × Fin 6 // p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2} :=
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩
      invFun := fun p => tet p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card sphere.OrdTetrahedron = 15 := by
    rw [Fintype.card_congr e]
    decide +kernel
  simp only [← TensorProduct.smul_tmul']
  rw [MultilinearMap.map_smul_univ, map_smul, tenJAction_constVec, Finset.prod_const,
    Finset.card_univ, hcard, smul_eq_mul, mul_one]

/-- It vanishes on a pure tensor whose vectors of the negative spaces are zero. -/
theorem tenJAction_zero (g : sphere.OrdTriangle → G)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4)
    (x : ∀ κ, (lineState c sphere g).AssocSpace true κ) :
    (lineState c sphere g).tenJAction h (pivotal c) oT card_cofaces_eq_two
      (PiTensorProduct.tprod k fun κ => x κ ⊗ₜ 0) = 0 :=
  (State.tenJAction_tprod ..).trans (tenJProduct_zero c h g oT x)

/-- On the canonical associated state it is `1` for the lines of one degree. -/
theorem tenJAction_canonicalState_const (g : G)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4) :
    (lineState c sphere fun _ => g).tenJAction h (pivotal c) oT card_cofaces_eq_two
      ((lineState c sphere fun _ => g).canonicalState h (pivotal c)) = 1 :=
  (tenJAction_canonicalState ..).trans (CanonicalStateSanity.canonicalValue_const c h g oT _)

/-- On the canonical associated state it is `0` for the lines of a function that is no cocycle. -/
theorem tenJAction_canonicalState_eq_zero (g : sphere.OrdTriangle → G)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4)
    (hg : ¬∀ κ : sphere.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2) :
    (lineState c sphere g).tenJAction h (pivotal c) oT card_cofaces_eq_two
      ((lineState c sphere g).canonicalState h (pivotal c)) = 0 :=
  (tenJAction_canonicalState ..).trans (CanonicalStateSanity.canonicalValue_eq_zero c h g oT _ hg)

/-- Example. The 2-category of words of sets graded by the group of order two over the complex
numbers is prefusion, and on the boundary of the 5-simplex its 10j action takes `2 ^ 15` on twice
the identity matrices in the positive spaces and `0` on zero vectors in the negative ones, so it
is a non-zero linear map. -/
theorem tenJAction_words_two :
    let h := isPrefusion (Bichar.trivial (ZMod 2) ℂ)
    let oT := TriangulationB.simplexBoundaryB.orientation 4
    let L := (lineState (Bichar.trivial (ZMod 2) ℂ) sphere fun _ => 0).tenJAction h
      (pivotal (Bichar.trivial (ZMod 2) ℂ)) oT card_cofaces_eq_two
    L (PiTensorProduct.tprod ℂ fun κ => ((2 : ℂ) • constVec _ 0 true κ) ⊗ₜ constVec _ 0 false κ) =
        2 ^ 15 ∧ L ≠ 0 := by
  intro h oT L
  have h2 := tenJAction_smul_pos_constVec (Bichar.trivial (ZMod 2) ℂ) h 2 oT
  refine ⟨h2, fun h0 => ?_⟩
  have h3 : L (PiTensorProduct.tprod ℂ fun κ =>
      ((2 : ℂ) • constVec _ 0 true κ) ⊗ₜ constVec _ 0 false κ) = 2 ^ 15 := h2
  rw [h0, LinearMap.zero_apply] at h3
  norm_num at h3

end Words

end DouglasReutter.TenJActionSanity
