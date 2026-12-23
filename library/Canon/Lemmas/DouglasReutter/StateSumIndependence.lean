import Canon.DouglasReutter.Invariant
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.CraneYetter.CofaceRoles
import Canon.Lemmas.CraneYetter.TraceDual
import Canon.Lemmas.LinearAlgebra.DualContraction

/-!
# The state sum of Douglas and Reutter does not depend on the bases, and is finite

The vectors of a tetrahedron enter the 10j symbols of an oriented triangulation with at most two
4-simplices on it either nowhere or in two symbols: the vector of `V⁺` linearly in one and the
vector of `V⁻` linearly in the other.  The sum over a basis and its dual family is then a
contraction of a bilinear form, and is the same for all bases.  The bases are exchanged one
tetrahedron at a time.  The states with values in a simplicial skeleton form a finite set,
since a skeleton has finitely many objects and finitely many 1-morphisms between them.

## Main results

* `DouglasReutter.State.exists_linearMap_finprod_tenJ_update`: the product of the 10j symbols is
  linear in the vectors of each tetrahedron.
* `DouglasReutter.State.action_eq_of_dual`: the action does not depend on bases and dual
  families.
* `DouglasReutter.stateSumWith_eq_stateSum`: the state sum is formed with any of them.
* `DouglasReutter.finite_isIn`: finitely many states have values in a skeleton.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex CraneYetter
open Function (update)
open scoped Classical

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- The five faces of an ordered 4-simplex are different tetrahedra. -/
theorem face_ne_face {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (ξ : K.OrdFourSimplex) :
    ξ.face0 ≠ ξ.face1 ∧ ξ.face0 ≠ ξ.face2 ∧ ξ.face0 ≠ ξ.face3 ∧ ξ.face0 ≠ ξ.face4 ∧
      ξ.face1 ≠ ξ.face2 ∧ ξ.face1 ≠ ξ.face3 ∧ ξ.face1 ≠ ξ.face4 ∧ ξ.face2 ≠ ξ.face3 ∧
      ξ.face2 ≠ ξ.face4 ∧ ξ.face3 ≠ ξ.face4 := by
  obtain ⟨⟨a, b, c, d, e⟩, hab, hbc, hcd, hde, hf⟩ := ξ
  simp only [OrdFourSimplex.face0, OrdFourSimplex.face1, OrdFourSimplex.face2,
    OrdFourSimplex.face3, OrdFourSimplex.face4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;>
    have hv := congrArg Subtype.val he <;> simp only [Prod.mk.injEq] at hv <;>
    simp [hab.ne', hbc.ne', hcd.ne', hde.ne'] at hv

namespace State

variable (Γ : State M T.complex.toPreAbstractSimplicialComplex) (oT : T.Orientation 4)

/-- The 10j symbol of a 4-simplex on vectors given at all tetrahedra: the factor of the 10j
action. -/
private noncomputable def factor (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ) : k :=
  if ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1 then
    Γ.tenJOfSign h S ξ true (x ξ.face0) (y ξ.face1) (x ξ.face2) (y ξ.face3) (x ξ.face4)
  else Γ.tenJOfSign h S ξ false (y ξ.face0) (x ξ.face1) (y ξ.face2) (x ξ.face3) (y ξ.face4)

variable {κ₀ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
  {ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex}
  (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ)

/-- A factor does not depend on the vectors of a tetrahedron that is no face. -/
private theorem factor_update_of_not_isFaceOf (hξ : ¬IsFaceOf κ₀ ξ) (v : Γ.AssocSpace true κ₀)
    (w : Γ.AssocSpace false κ₀) :
    factor h S Γ oT ξ (update x κ₀ v) (update y κ₀ w) = factor h S Γ oT ξ x y := by
  simp only [IsFaceOf, not_or] at hξ
  obtain ⟨h0, h1, h2, h3, h4⟩ := hξ
  simp only [factor, Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4]

/-- A factor is linear in the vector of `V⁺` at a face that carries a basis vector, and does
not see the vector of `V⁻` there. -/
private theorem exists_linearMap_factor_of_isBasisFace
    (hξ : IsBasisFace (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1) κ₀ ξ) :
    ∃ L : Γ.AssocSpace true κ₀ →ₗ[k] k, ∀ v w,
      factor h S Γ oT ξ (update x κ₀ v) (update y κ₀ w) = L v := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := face_ne_face ξ
  rcases hξ with ⟨hp, rfl | rfl | rfl⟩ | ⟨hp, rfl | rfl⟩
  · refine ⟨Γ.tenJOfSign h S ξ true (x ξ.face0) (y ξ.face1) (x ξ.face2) (y ξ.face3), fun v w => ?_⟩
    simp [factor, Function.update_of_ne, *]
  · refine ⟨((Γ.tenJOfSign h S ξ true (x ξ.face0) (y ξ.face1)).flip (y ξ.face3)).flip (x ξ.face4),
      fun v w => ?_⟩
    simp [factor, Function.update_of_ne, Ne.symm, *]
  · refine ⟨((((Γ.tenJOfSign h S ξ true).flip (y ξ.face1)).flip (x ξ.face2)).flip (y ξ.face3)).flip
      (x ξ.face4), fun v w => ?_⟩
    simp [factor, Function.update_of_ne, Ne.symm, *]
  · refine ⟨(((Γ.tenJOfSign h S ξ false (y ξ.face0)).flip (y ξ.face2)).flip (x ξ.face3)).flip
      (y ξ.face4),
      fun v w => ?_⟩
    simp [factor, Function.update_of_ne, Ne.symm, *]
  · refine ⟨(Γ.tenJOfSign h S ξ false (y ξ.face0) (x ξ.face1) (y ξ.face2)).flip (y ξ.face4),
      fun v w => ?_⟩
    simp [factor, Function.update_of_ne, Ne.symm, *]

/-- A factor is linear in the vector of `V⁻` at a face that carries a dual vector, and does
not see the vector of `V⁺` there. -/
private theorem exists_linearMap_factor_of_isDualFace
    (hξ : IsDualFace (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1) κ₀ ξ) :
    ∃ L : Γ.AssocSpace false κ₀ →ₗ[k] k, ∀ v w,
      factor h S Γ oT ξ (update x κ₀ v) (update y κ₀ w) = L w := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := face_ne_face ξ
  rcases hξ with ⟨hp, rfl | rfl⟩ | ⟨hp, rfl | rfl | rfl⟩
  · refine ⟨(Γ.tenJOfSign h S ξ true (x ξ.face0) (y ξ.face1) (x ξ.face2)).flip (x ξ.face4),
      fun v w => ?_⟩
    simp [factor, Function.update_of_ne, Ne.symm, *]
  · refine ⟨(((Γ.tenJOfSign h S ξ true (x ξ.face0)).flip (x ξ.face2)).flip (y ξ.face3)).flip
      (x ξ.face4),
      fun v w => ?_⟩
    simp [factor, Function.update_of_ne, Ne.symm, *]
  · refine ⟨((((Γ.tenJOfSign h S ξ false).flip (x ξ.face1)).flip (y ξ.face2)).flip (x ξ.face3)).flip
      (y ξ.face4), fun v w => ?_⟩
    simp [factor, Function.update_of_ne, Ne.symm, *]
  · refine ⟨((Γ.tenJOfSign h S ξ false (y ξ.face0) (x ξ.face1)).flip (x ξ.face3)).flip (y ξ.face4),
      fun v w => ?_⟩
    simp [factor, Function.update_of_ne, Ne.symm, *]
  · refine ⟨Γ.tenJOfSign h S ξ false (y ξ.face0) (x ξ.face1) (y ξ.face2) (x ξ.face3), fun v w => ?_⟩
    simp [factor, Function.update_of_ne, *]

/-- A family dual to a basis under the pairing, written as in the contraction lemma. -/
theorem eq_dualFamily_of_dual {κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    {ι : Type*} [DecidableEq ι] (e : Module.Basis ι k (Γ.AssocSpace true κ))
      (e' : ι → Γ.AssocSpace false κ)
    (hd : ∀ i j, Γ.pairing h S κ (e' i) (e j) = if i = j then 1 else 0) :
    e' = Γ.dualFamily h S κ e := by
  have := Γ.isPerfPair_pairing h S κ
  funext i
  refine (Γ.pairing h S κ).toPerfPair.injective
    (Eq.trans (e.ext fun j => ?_) (LinearEquiv.apply_symm_apply _ (e.coord i)).symm)
  refine (hd i j).trans ?_
  simp [Finsupp.single_apply, eq_comm]

/-- Where two 4-simplices on a tetrahedron induce opposite orientations on it and no others lie
on it, the product of the factors is a linear form in the vector of `V⁺` there times one in the
vector of `V⁻`. -/
private theorem exists_linearMap_finprod_factor_update
    {ξ₁ ξ₂ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex} (hne : ξ₁ ≠ ξ₂)
    (hb : IsBasisFace (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ₁.toFun i) ∧ oT.sign s = 1) κ₀ ξ₁)
    (hd : IsDualFace (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ₂.toFun i) ∧ oT.sign s = 1) κ₀ ξ₂)
    (hothers : ∀ ξ, ξ ≠ ξ₁ → ξ ≠ ξ₂ → ¬ IsFaceOf κ₀ ξ) :
    ∃ (L₁ : Γ.AssocSpace true κ₀ →ₗ[k] k) (L₂ : Γ.AssocSpace false κ₀ →ₗ[k] k), ∀ v w,
      ∏ᶠ ξ, factor h S Γ oT ξ (update x κ₀ v) (update y κ₀ w) = L₁ v * L₂ w := by
  classical
  obtain ⟨L₁, hL₁⟩ := exists_linearMap_factor_of_isBasisFace h S Γ oT x y hb
  obtain ⟨L₂, hL₂⟩ := exists_linearMap_factor_of_isDualFace h S Γ oT x y hd
  have := Fintype.ofEquiv (T.Simplex 4) ordFourSimplexEquiv
  let r : k := ∏ ξ ∈ (Finset.univ.erase ξ₁).erase ξ₂, factor h S Γ oT ξ x y
  refine ⟨L₁, r • L₂, fun v w => ?_⟩
  rw [finprod_eq_prod_of_fintype, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ξ₁),
    ← Finset.mul_prod_erase (Finset.univ.erase ξ₁) _
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ ξ₂⟩), hL₁, hL₂, LinearMap.smul_apply,
    smul_eq_mul, mul_comm r]
  refine congrArg (fun z => L₁ v * (L₂ w * z)) (Finset.prod_congr rfl fun ξ hξ => ?_)
  exact factor_update_of_not_isFaceOf h S Γ oT x y
    (hothers ξ (Finset.mem_erase.1 (Finset.mem_erase.1 hξ).2).1 (Finset.mem_erase.1 hξ).1) v w

/-- On a triangulation with two 4-simplices on every tetrahedron the product of the 10j symbols on
vectors given at the tetrahedra is, at every tetrahedron, a linear form in its vector of `V⁺` times
one in its vector of `V⁻`. -/
theorem exists_linearMap_finprod_tenJ_update
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} = 2)
    (κ₁ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    ∃ (L₁ : Γ.AssocSpace true κ₁ →ₗ[k] k) (L₂ : Γ.AssocSpace false κ₁ →ₗ[k] k), ∀ v w,
      ∏ᶠ ξ, Γ.tenJ h S oT ξ (Γ.assocVector (update x κ₁ v) (update y κ₁ w) _ ξ.face0)
        (Γ.assocVector (update x κ₁ v) (update y κ₁ w) _ ξ.face1)
        (Γ.assocVector (update x κ₁ v) (update y κ₁ w) _ ξ.face2)
        (Γ.assocVector (update x κ₁ v) (update y κ₁ w) _ ξ.face3)
        (Γ.assocVector (update x κ₁ v) (update y κ₁ w) _ ξ.face4) = L₁ v * L₂ w := by
  classical
  rcases forall_not_isFaceOf_or_exists_isBasisFace_isDualFace oT (fun t => (hT t).le) κ₁ with
    hnone | ⟨ξ₁, ξ₂, hne, hb, hd, hothers⟩
  · exfalso
    obtain ⟨t, rfl⟩ := ordTetrahedronEquiv.surjective κ₁
    obtain ⟨⟨s, hts⟩⟩ := (Nat.card_pos_iff.1 (by rw [hT t]; exact two_pos :
      0 < Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1})).1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (s.1 \ t.1).card = 1 by
      rw [Finset.card_sdiff_of_subset hts, s.2.2, t.2.2])
    have has : a ∈ s.1 ∧ a ∉ t.1 := Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)
    have hmem := has.1
    rw [← Finset.image_orderEmbOfFin_univ s.1 s.2.2, Finset.mem_image] at hmem
    obtain ⟨i, -, rfl⟩ := hmem
    refine hnone _ ((isFaceOf_ordFourSimplexEquiv_iff t s).2 ⟨i, Subtype.ext ?_⟩)
    change s.1.erase (s.1.orderEmbOfFin s.2.2 i) = t.1
    refine (Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.2
      ⟨ne_of_mem_of_not_mem hz has.2, hts hz⟩) ?_).symm
    rw [Finset.card_erase_of_mem has.1, s.2.2, t.2.2]
  · obtain ⟨L₁, L₂, key⟩ :=
      exists_linearMap_finprod_factor_update h S Γ oT x y hne hb hd hothers
    exact ⟨L₁, L₂, fun v w => (finprod_congr fun ξ => Γ.tenJ_assocVector h S oT ξ _ _).trans
      (key v w)⟩

/-- The sum over the vectors of one tetrahedron, those of the others held fixed, is the same
for all bases and their dual families. -/
private theorem sum_finprod_factor_update_eq
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) {n : ℕ}
    (e f : Module.Basis (Fin n) k (Γ.AssocSpace true κ₀)) (e' f' : Fin n → Γ.AssocSpace false κ₀)
    (he : ∀ i j, Γ.pairing h S κ₀ (e' i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, Γ.pairing h S κ₀ (f' i) (f j) = if i = j then 1 else 0) :
    ∑ i, ∏ᶠ ξ, factor h S Γ oT ξ (update x κ₀ (e i)) (update y κ₀ (e' i)) =
      ∑ i, ∏ᶠ ξ, factor h S Γ oT ξ (update x κ₀ (f i)) (update y κ₀ (f' i)) := by
  classical
  rcases forall_not_isFaceOf_or_exists_isBasisFace_isDualFace oT hT κ₀ with
    hnone | ⟨ξ₁, ξ₂, hne, hb, hd, hothers⟩
  · refine Finset.sum_congr rfl fun i _ => finprod_congr fun ξ => ?_
    rw [factor_update_of_not_isFaceOf h S Γ oT x y (hnone ξ),
      factor_update_of_not_isFaceOf h S Γ oT x y (hnone ξ)]
  · obtain ⟨L₁, L₂, key⟩ :=
      exists_linearMap_finprod_factor_update h S Γ oT x y hne hb hd hothers
    simp only [key]
    refine LinearMap.sum_basis_dual_eq (Γ.pairing h S κ₀).flip
      (LinearMap.mk₂ k (fun v w => L₁ v * L₂ w)
        (fun v v' w => by rw [map_add, add_mul])
        (fun a v w => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
        (fun v w w' => by rw [map_add, mul_add])
        (fun a v w => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))
      (fun w hw => ?_) e e' (fun i j => ?_) f f' (fun i j => ?_)
    · have := Γ.isPerfPair_pairing h S κ₀
      exact (Γ.pairing h S κ₀).toPerfPair.injective (LinearMap.ext fun v => by
        rw [map_zero]; exact hw v)
    · exact (he i j).trans (by simp [eq_comm])
    · exact (hf i j).trans (by simp [eq_comm])

/-- On a triangulation with at most two 4-simplices on every tetrahedron the 10j action of a
state is the same for all bases and dual families: it is the action of the canonical associated
state. -/
theorem action_eq_of_dual
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    {n : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → ℕ}
    (e f : ∀ κ, Module.Basis (Fin (n κ)) k (Γ.AssocSpace true κ))
    (e' f' : ∀ κ, Fin (n κ) → Γ.AssocSpace false κ)
    (he : ∀ κ i j, Γ.pairing h S κ (e' κ i) (e κ j) = if i = j then 1 else 0)
    (hf : ∀ κ i j, Γ.pairing h S κ (f' κ i) (f κ j) = if i = j then 1 else 0) :
    Γ.action h S oT (fun κ i => e κ i) e' = Γ.action h S oT (fun κ i => f κ i) f' := by
  classical
  have := finite_ordTetrahedron_of_finite T.complex.toPreAbstractSimplicialComplex
  have := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  -- the bases with those on the tetrahedra of `s` exchanged
  let g (s : Finset T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (κ) :=
    if κ ∈ s then f κ else e κ
  let g' (s : Finset T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (κ) :=
    if κ ∈ s then f' κ else e' κ
  have main : ∀ s, Γ.action h S oT (fun κ i => g s κ i) (g' s) =
      Γ.action h S oT (fun κ i => e κ i) e' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [g, g']
    | insert κ₀ s hκ₀ ih =>
      rw [← ih, State.action_eq_finsum_ite, State.action_eq_finsum_ite]
      change (∑ᶠ c : ∀ κ, Fin (n κ), ∏ᶠ ξ, factor h S Γ oT ξ
          (fun κ => g (insert κ₀ s) κ (c κ)) fun κ => g' (insert κ₀ s) κ (c κ)) =
        ∑ᶠ c : ∀ κ, Fin (n κ), ∏ᶠ ξ, factor h S Γ oT ξ
          (fun κ => g s κ (c κ)) fun κ => g' s κ (c κ)
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        ← (Equiv.piSplitAt κ₀ fun κ => Fin (n κ)).symm.sum_comp,
        ← (Equiv.piSplitAt κ₀ fun κ => Fin (n κ)).symm.sum_comp,
        Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun c _ => ?_
      -- the vectors away from `κ₀`
      let x₀ : ∀ κ, Γ.AssocSpace true κ := fun κ =>
        if hκ : κ = κ₀ then 0 else g s κ (c ⟨κ, hκ⟩)
      let y₀ : ∀ κ, Γ.AssocSpace false κ := fun κ =>
        if hκ : κ = κ₀ then 0 else g' s κ (c ⟨κ, hκ⟩)
      refine (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_finprod_factor_update_eq h S Γ
        oT x₀ y₀ hT (f κ₀) (e κ₀) (f' κ₀) (e' κ₀) (hf κ₀) (he κ₀))).trans
        (Finset.sum_congr rfl fun i _ => ?_)
      all_goals
        congr 1
        funext ξ
        congr 1 <;> funext κ <;> by_cases hκ : κ = κ₀
        all_goals try subst hκ
        all_goals simp [g, g', x₀, y₀, Equiv.piSplitAt, *]
        all_goals first
          | rfl
          | exact (Function.update_self ..).symm
          | exact Function.update_self ..
          | exact ((Function.update_of_ne hκ ..).trans (dif_neg hκ)).symm
          | exact (Function.update_of_ne hκ ..).trans (dif_neg hκ)
  have huniv := main Finset.univ
  simp only [g, g', Finset.mem_univ, if_true] at huniv
  exact huniv.symm

end State

/-- The state sum is formed with any bases of the positive associator state spaces and their
dual families. -/
theorem stateSumWith_eq_stateSum [CharZero k] (hS : S.IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (ω : Skeleton M)
    (oT : T.Orientation 4)
    (e : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ))
    (e' : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ)
    (hdual : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex) κ i j,
      Γ.pairing h S κ (e' Γ κ i) (e Γ κ j) = if i = j then 1 else 0) :
    stateSumWith h S ω oT e e' = stateSum h S hS hT ω oT :=
  finsum_congr fun Γ => congrArg _ <| Γ.1.action_eq_of_dual h S oT hT (e Γ.1)
    (fun κ => Γ.1.posBasis h κ) (e' Γ.1) _ (hdual Γ.1)
    fun κ i j => Γ.1.pairing_dualFamily h S κ (Γ.1.posBasis h κ) i j

omit [IsAlgClosed k] in
include h in
/-- A simplicial skeleton of a prefusion 2-category has finitely many objects. -/
theorem Skeleton.finite_obj (ω : Skeleton M) : ω.obj.Finite := by
  have := h.finite_simple
  let f : Quot (fun X Y : {X : B // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1)) → B :=
    Quot.lift (fun X => (ω.existsUnique_obj X.1 X.2).choose) fun X Y hXY => by
      obtain ⟨⟨hm, hY⟩, -⟩ := (ω.existsUnique_obj Y.1 Y.2).choose_spec
      exact ((ω.existsUnique_obj X.1 X.2).choose_spec.2 _
        ⟨hm, nonempty_equivalence_trans hXY hY⟩).symm
  refine (Set.finite_range f).subset fun Y hY => ⟨Quot.mk _ ⟨Y, ω.isSimple_of_mem hY⟩, ?_⟩
  exact ((ω.existsUnique_obj Y (ω.isSimple_of_mem hY)).choose_spec.2 Y
    ⟨hY, ⟨Bicategory.Equivalence.id Y⟩⟩).symm

omit [IsAlgClosed k] in
include h in
/-- A simplicial skeleton of a prefusion 2-category has finitely many 1-morphisms between any
three objects. -/
theorem Skeleton.finite_hom (ω : Skeleton M) (A X Y : B) : (ω.hom A X Y).Finite := by
  by_cases hne : (ω.hom A X Y).Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    obtain ⟨hA, hX, hY⟩ := ω.mem_obj_of_mem_hom hf₀
    have := (h.isFiniteSemisimpleCategory (M.tensorObj A X) Y).finite_simpleClasses
    let g : {x : Quotient (isIsomorphicSetoid (M.tensorObj A X ⟶ Y)) // Simple x.out} →
        (M.tensorObj A X ⟶ Y) := fun x => (ω.existsUnique_hom x.1.out hA hX hY x.2).choose
    refine (Set.finite_range g).subset fun f hf => ?_
    have := ω.simple_of_mem hf
    obtain ⟨i⟩ : Nonempty ((⟦f⟧ : Quotient (isIsomorphicSetoid _)).out ≅ f) :=
      Quotient.mk_out (s := isIsomorphicSetoid _) f
    exact ⟨⟨⟦f⟧, Simple.of_iso i⟩,
      ((ω.existsUnique_hom _ hA hX hY (Simple.of_iso i)).choose_spec.2 f ⟨hf, ⟨i⟩⟩).symm⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact Set.finite_empty

omit [IsAlgClosed k] in
include h in
/-- Finitely many states of a complex on finitely many vertices have values in a simplicial
skeleton of a prefusion 2-category. -/
theorem finite_isIn {V : Type*} [LinearOrder V] [Finite V] {K : PreAbstractSimplicialComplex V}
    (ω : Skeleton M) : Finite {Γ : State M K // Γ.IsIn ω} := by
  have : Finite K.OrdEdge := Finite.of_injective Subtype.val Subtype.val_injective
  have := finite_ordTriangle_of_finite K
  have := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  refine Finite.of_injective (β := Σ o : K.OrdEdge → ω.obj,
    ∀ t : K.OrdTriangle, ω.hom (o t.edge2).1 (o t.edge0).1 (o t.edge1).1)
    (fun Γ => ⟨fun a => ⟨Γ.1.obj a, Γ.2.1 a⟩, fun t => ⟨Γ.1.hom t, Γ.2.2 t⟩⟩) ?_
  rintro ⟨⟨o₁, m₁, s₁, s₁'⟩, i₁⟩ ⟨⟨o₂, m₂, s₂, s₂'⟩, i₂⟩ he
  simp only [Sigma.mk.injEq] at he
  obtain rfl : o₁ = o₂ := funext fun a => congrArg Subtype.val (congrFun he.1 a)
  obtain rfl : m₁ = m₂ := funext fun t => congrArg Subtype.val (congrFun (eq_of_heq he.2) t)
  rfl

end DouglasReutter
