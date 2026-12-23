import Canon.Bridge.Proofs.ShadowStateSum.Doubles
import Canon.Bridge.Proofs.ShadowStateSum.RowColouringSum
import Canon.Other.Proofs.Lemmas.Category.Modular.DimensionNonzero

/-!
# The weighted sum of a row with joints of two strands

The joints of two strands make the colours of the triangles of one region equal. The weighted sum
of the word becomes a sum over the colours of the regions: each region gives the dimension of its
colour to the number of its triangles less that of its joints of two strands, and these joints
close the blocks by maxima, and each triangle keeps the weight of its colour.

## Main definitions

* `Canon.ShadowRow.rowEnds`: the bundles of the joints of a row with some of two strands.
* `Canon.ShadowRow.equalPairVector`, `Canon.ShadowRow.equalPairFunctional`: the minimum and the
  maximum on two strands of equal colours.

## Main results

* `Canon.ShadowRow.sum_weight_mul_eval_word_regions`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle StateSum
open ChainMail (closeEnds closeRow closeEnds_smul_left closeEnds_smul_right)

universe v u w w' s z z' t r q

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- The minimum on two strands whose colours are equal. -/
def equalPairVector {x y : κ} (h : x = y) (d : Bool) :
    𝟙_ C ⟶ endsObject F [(x, d), (y, !d)] :=
  pairVector F (x, d) ≫ eqToHom (congrArg (fun z => endsObject F [(x, d), (z, !d)]) h)

/-- The maximum on two strands whose colours are equal. -/
def equalPairFunctional {x y : κ} (h : x = y) (d : Bool) :
    endsObject F [(x, d), (y, !d)] ⟶ 𝟙_ C :=
  eqToHom (congrArg (fun z => endsObject F [(x, d), (z, !d)]) h.symm) ≫ pairFunctional F (x, d)

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- The mirror of the minimum on two strands of equal colours is the maximum. -/
theorem mirrorFunctional_equalPairVector {x y : κ} (h : x = y) (d : Bool)
    (e : [(x, d), (y, !d)] = dualEnds [(x, d), (y, !d)]) :
    eqToHom (congrArg (endsObject F) e) ≫ mirrorFunctional F G (equalPairVector F h d) =
      equalPairFunctional F h d := by
  subst h
  refine Eq.trans (Eq.trans ?_ (mirrorFunctional_pairVector F G (x, d) e))
    (Category.id_comp _).symm
  exact congrArg (fun f => eqToHom _ ≫ mirrorFunctional F G f) (Category.comp_id _)

variable {k : Type s} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {β : Type t} (ends : β → List (TangleEnd κ))

omit [BraidedCategory C] [RibbonCategory C] in
/-- Scalars on the functionals come out of a closed row as their product. -/
theorem closeRow_smul (a : β → k) (φ : ∀ x, endsObject F (ends x) ⟶ 𝟙_ C) :
    ∀ L : List β, closeRow F ends (fun x => a x • φ x) L = (L.map a).prod • closeRow F ends φ L
  | [] => (one_smul k _).symm
  | x :: L => by
    rw [closeRow, closeRow_smul a φ L, closeEnds_smul_left, closeEnds_smul_right, smul_smul,
      List.map_cons, List.prod_cons]
    rfl

/-- Scalars on the functionals come out of a closed block as their product. -/
theorem endScalar_closeRow_smul [IsFiniteSemisimpleSpherical k C] (a : β → k)
    (φ : ∀ x, endsObject F (ends x) ⟶ 𝟙_ C) (L : List β)
    (f : 𝟙_ C ⟶ endsObject F (L.flatMap ends)) :
    endScalar k (f ≫ closeRow F ends (fun x => a x • φ x) L) =
      (L.map a).prod * endScalar k (f ≫ closeRow F ends φ L) := by
  rw [closeRow_smul, Linear.comp_smul, endScalar_smul]

end Ribbon

variable {k : Type s} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ a : SimpleClass C, HasScalarEnd_o k a.rep] [Fintype (SimpleClass C)]
  {σ₃ : Type z} [Fintype σ₃] [DecidableEq σ₃] {σ₂ : Type z'} [Fintype σ₂] [DecidableEq σ₂]
  {ν : Type t} [Fintype ν] {R : Type r} [Fintype R] {Q : Type q} [Fintype Q] [DecidableEq Q]
  (ends₃ : σ₃ → List (TangleEnd R)) (pair : σ₂ → R × R) (dir : σ₂ → Bool)
  (blockSides : ν → List ((σ₃ ⊕ σ₂) × Bool))

/-- The bundles of a row whose last joints have two strands in opposite directions. -/
def rowEnds : σ₃ ⊕ σ₂ → List (TangleEnd R) :=
  Sum.elim ends₃ fun c => [((pair c).1, dir c), ((pair c).2, !dir c)]

variable (block : ∀ w, SlicedTangle R (NoCoupon R) []
    ((blockSides w).flatMap (sideEnds (rowEnds ends₃ pair dir))))
  (region : R → Q) (hpair : ∀ c, region (pair c).1 = region (pair c).2)
  (φ : Q → SimpleClass C)

/-- The bundles for given colours of the regions. -/
abbrev regionEnds : σ₃ ⊕ σ₂ → List (TangleEnd C) :=
  newEnds (rowEnds ends₃ pair dir) fun e => (φ (region e)).rep

open Classical in
/-- Functionals and vectors on the joints of three or more strands, with the maximum and the
minimum on those of two, on the sides. -/
def regionFunctional (u : ∀ c, endsObject (fun X : C => X)
      (regionEnds ends₃ pair dir region φ (.inl c)) ⟶ 𝟙_ C)
    (f : ∀ c, 𝟙_ C ⟶ endsObject (fun X : C => X)
      (regionEnds ends₃ pair dir region φ (.inl c))) :=
  sideFunctional (fun X : C => X) (noCouponMap fun X : C => X)
    (regionEnds ends₃ pair dir region φ)
    (fun | .inl c => u c
         | .inr c => equalPairFunctional (fun X : C => X)
              (congrArg (fun Y => (φ Y).rep) (hpair c)) (dir c))
    (fun | .inl c => f c
         | .inr c => equalPairVector (fun X : C => X)
              (congrArg (fun Y => (φ Y).rep) (hpair c)) (dir c))

omit [Fintype (SimpleClass C)] in
/-- Two strands of one simple colour: a basis by the minimum, its dual by the maximum. -/
theorem exists_basis_equalPair.{n} [DecidableEq (SimpleClass C)] {x y : SimpleClass C} (h : x = y)
    (d : Bool) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∃ b : Module.Basis PUnit.{n + 1} k (𝟙_ C ⟶ endsObject (fun X : C => X) [(x.rep, d), (y.rep, !d)]),
      b .unit = equalPairVector (fun X : C => X) (congrArg SimpleClass.rep h) d ∧
        ∀ (_ : DecidableEq PUnit.{n + 1}) (i : PUnit.{n + 1}), traceDual b i = (qdim k x.rep)⁻¹ •
          equalPairFunctional (fun X : C => X) (congrArg SimpleClass.rep h) d := by
  subst h
  obtain ⟨b, hb, hb'⟩ := exists_basis_pair (k := k) x d
  refine ⟨b, hb.trans (Category.comp_id _).symm, fun inst i => ?_⟩
  obtain rfl : inst = instDecidableEqPUnit := Subsingleton.elim _ _
  cases i
  exact hb'.trans (congrArg (_ • ·) (Category.id_comp _).symm)

/-- The scalar that a side of a joint brings when two strands are closed by a maximum: the inverse
dimension on the first side. -/
def doubleFactor : (σ₃ ⊕ σ₂) × Bool → k
  | (.inr c, true) => (qdim k (φ (region (pair c).1)).rep)⁻¹
  | _ => 1

omit [Fintype (SimpleClass C)] [Fintype σ₃] [DecidableEq σ₃] [Fintype σ₂] [DecidableEq σ₂]
  [Fintype R] [Fintype Q] [DecidableEq Q] in
include hpair in
open Classical in
/-- Bases of all joints from bases of those of three or more strands. -/
theorem exists_rowBasis {ι₃ : σ₃ → Type w} [∀ c, Fintype (ι₃ c)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ c, Module.Basis (ι₃ c) k
        (𝟙_ C ⟶ endsObject (fun X : C => X) (regionEnds ends₃ pair dir region φ (.inl c)))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∃ (κ' : σ₃ ⊕ σ₂ → Type w) (_ : ∀ c, Fintype (κ' c))
      (b' : ∀ c, Module.Basis (κ' c) k
        (𝟙_ C ⟶ endsObject (fun X : C => X) (regionEnds ends₃ pair dir region φ c)))
      (e : (∀ c, κ' c) ≃ ∀ c, ι₃ c),
      ∀ p, sideFunctional (fun X : C => X) (noCouponMap fun X : C => X)
          (regionEnds ends₃ pair dir region φ)
          (fun c => traceDual (b' c) (p c)) (fun c => b' c (p c)) =
        fun x => doubleFactor (k := k) pair region φ x •
          regionFunctional ends₃ pair dir region hpair φ
            (fun c => traceDual (b c) (e p c)) (fun c => b c (e p c)) x := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  choose b₂ hb₂ hb₂' using fun c =>
    exists_basis_equalPair.{v, u, s, w} (k := k) (congrArg φ (hpair c)) (dir c)
  let _ : ∀ c, Fintype (Sum.elim ι₃ (fun _ : σ₂ => PUnit.{w + 1}) c) := fun
    | .inl c => inferInstanceAs (Fintype (ι₃ c))
    | .inr _ => inferInstanceAs (Fintype PUnit)
  refine ⟨Sum.elim ι₃ fun _ : σ₂ => PUnit.{w + 1}, inferInstance,
    (fun | .inl c => b c | .inr c => b₂ c),
    { toFun := fun p c => p (.inl c)
      invFun := fun p => fun | .inl c => p c | .inr _ => PUnit.unit
      left_inv := fun p => funext fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun _ => rfl }, fun p => funext fun x => ?_⟩
  obtain ⟨c | c, _ | _⟩ := x
  · exact (one_smul k _).symm
  · refine Eq.trans ?_ (one_smul k _).symm
    change traceDual (b c) (p (.inl c)) = traceDual (b c) (p (.inl c))
    rfl
  · refine Eq.trans ?_ (one_smul k _).symm
    exact congrArg (mirrorFunctional _ _) (hb₂ c)
  · exact hb₂' c _ _

omit [Fintype (SimpleClass C)] [∀ a : SimpleClass C, HasScalarEnd_o k a.rep] [DecidableEq σ₃] [DecidableEq σ₂] [Fintype R] [Fintype Q]
  [DecidableEq Q] in
/-- The factors of the sides of a whole row. -/
theorem prod_doubleFactor (hperm : (blockRow blockSides).Perm (capRow (σ₃ ⊕ σ₂))) :
    ∏ w, ((blockSides w).map (doubleFactor (k := k) pair region φ)).prod =
      ∏ c, (qdim k (φ (region (pair c).1)).rep)⁻¹ := by
  rw [← Finset.prod_map_toList]
  have hflat : ∀ {α β : Type _} (L : List α) (f : α → List β) (a : β → k),
      ((L.flatMap f).map a).prod = (L.map fun x => ((f x).map a).prod).prod := by
    intro α β L f a
    induction L with
    | nil => rfl
    | cons x L ih => simp [ih]
  rw [← hflat]
  refine ((hperm.map _).prod_eq).trans ?_
  rw [capRow, List.map_flatMap]
  simp [List.flatMap_def, List.prod_flatten, jointSides, doubleFactor, Finset.prod_map_toList,
    Fintype.prod_sum_type, Function.comp_def]

open Classical in
/-- The summand of a colouring of the triangles in the weighted sum of the row. -/
def closedSum (wt : R → SimpleClass C → k) (j : R → SimpleClass C) : k :=
  haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  (∏ e, qdim k (j e).rep) * (∏ e, wt e (j e)) *
    ∑ p : ∀ c, Fin (Module.finrank k (𝟙_ C ⟶ endsObject (fun X : C => X)
        (newEnds (rowEnds ends₃ pair dir) (fun e => (j e).rep) c))),
      ∏ w, endScalar k (X := 𝟙_ C)
        ((newBlock (rowEnds ends₃ pair dir) blockSides (fun e => (j e).rep) block w :
            SlicedTangle C (NoCoupon C) [] _).eval (fun X => X) (noCouponMap fun X : C => X) ≫
          closeRow (fun X => X) (sideEnds (newEnds (rowEnds ends₃ pair dir) fun e => (j e).rep))
            (sideFunctional (fun X => X) (noCouponMap fun X : C => X)
              (newEnds (rowEnds ends₃ pair dir) fun e => (j e).rep)
              (fun c => traceDual (Module.finBasis k _) (p c))
              (fun c => Module.finBasis k _ (p c))) (blockSides w))

open Classical in
/-- In a colouring constant on the regions the closed row is a sum over bases of the joints of
three or more strands. -/
theorem closedSum_region (wt : R → SimpleClass C → k) (hperm : (blockRow blockSides).Perm (capRow (σ₃ ⊕ σ₂)))
    {ι₃ : σ₃ → Type*} [∀ c, Fintype (ι₃ c)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ c, Module.Basis (ι₃ c) k
        (𝟙_ C ⟶ endsObject (fun X : C => X) (regionEnds ends₃ pair dir region φ (.inl c)))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    closedSum (k := k) ends₃ pair dir blockSides block wt (φ ∘ region) =
    (∏ Y, qdim k (φ Y).rep ^ (((Finset.univ.filter fun e => region e = Y).card : ℤ) -
        (Finset.univ.filter fun c => region (pair c).1 = Y).card)) *
      (∏ e, wt e (φ (region e))) *
      ∑ p : ∀ c, ι₃ c, ∏ w, endScalar k (X := 𝟙_ C)
        ((newBlock (rowEnds ends₃ pair dir) blockSides (fun e => (φ (region e)).rep) block w :
            SlicedTangle C (NoCoupon C) [] _).eval (fun X => X) (noCouponMap fun X : C => X) ≫
          closeRow (fun X => X) (sideEnds (regionEnds ends₃ pair dir region φ))
            (regionFunctional ends₃ pair dir region hpair φ
              (fun c => traceDual (b c) (p c)) (fun c => b c (p c))) (blockSides w)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := simple_unit k (C := C)
  let ends := rowEnds ends₃ pair dir
  have hS : sphericalDim k C ≠ 0 := sphericalDim_ne_zero_of_isModularCategory
  obtain ⟨κ', _, b', e, he⟩ := exists_rowBasis ends₃ pair dir region hpair φ b
  have hsame := (sum_qdim_mul_eval_word (k := k) (noCouponMap fun X : C => X) _ blockSides
      (newBlock ends blockSides (fun e => (φ (region e)).rep) block) hperm
      (fun c => Module.finBasis k _)).symm.trans
    (sum_qdim_mul_eval_word (k := k) (noCouponMap fun X : C => X) _ blockSides
      (newBlock ends blockSides (fun e => (φ (region e)).rep) block) hperm b')
  simp only [closedSum, Function.comp_apply]
  refine (congrArg (_ * ·) (mul_left_cancel₀ (pow_ne_zero _ hS) hsame)).trans ?_
  have hfac := prod_doubleFactor (k := k) pair blockSides region φ hperm
  rw [Finset.sum_congr rfl fun p _ => (Finset.prod_congr rfl fun w _ => by
    rw [he p]; exact endScalar_closeRow_smul _ _ _ _ _ _).trans
      (Finset.prod_mul_distrib.trans (congrArg (· * _) hfac)), ← Finset.mul_sum]
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) ((mul_right_comm _ _ _).trans (congrArg (· * _) ?_)) ?_
  · simp only [zpow_sub₀ (qdim_ne_zero (k := k) _ (id_nonzero (SimpleClass.rep _))),
      zpow_natCast, Finset.prod_div_distrib, ← Finset.prod_const]
    rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← Finset.prod_fiberwise Finset.univ region fun e => qdim k (φ (region e)).rep]
      refine Finset.prod_congr rfl fun Y _ => Finset.prod_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.1 he).2]
    · rw [← Finset.prod_fiberwise Finset.univ (fun c => region (pair c).1)
        fun c => (qdim k (φ (region (pair c).1)).rep)⁻¹]
      refine Finset.prod_congr rfl fun Y _ => ?_
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun c hc => ?_
      rw [(Finset.mem_filter.1 hc).2]
  · exact Fintype.sum_equiv e _ _ fun p => rfl

open Classical in
/-- **The weighted sum of a row with joints of two strands** as a sum over the colours of the
regions, when `region` identifies just the labels joined by them. -/
theorem sum_weight_mul_eval_word_regions (wt : R → SimpleClass C → k) (hsurj : Function.Surjective region)
    (hregion : ∀ e e', region e = region e' →
      Relation.EqvGen (fun a a' => ∃ c, pair c = (a, a')) e e')
    {m : ℕ} (ec : R → Fin m) (dc : σ₃ ⊕ σ₂ → Fin m)
    (hb : Function.Bijective (Sum.elim ec dc))
    (hperm : (blockRow blockSides).Perm (capRow (σ₃ ⊕ σ₂)))
    {ι : (Q → SimpleClass C) → σ₃ → Type*} [∀ φ c, Fintype (ι φ c)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ φ c, Module.Basis (ι φ c) k
        (𝟙_ C ⟶ endsObject (fun X : C => X) (regionEnds ends₃ pair dir region φ (.inl c)))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∑ f : Fin m → SimpleClass C, (∏ i, qdim k (f i).rep) * (∏ e, wt e (f (ec e))) *
        endScalar k (X := 𝟙_ C)
          ((word (newEnds (rowEnds ends₃ pair dir) ec) blockSides
              (newBlock (rowEnds ends₃ pair dir) blockSides ec block) dc hperm :
              SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
            (fun i => (f i).rep) (noCouponMap fun i => (f i).rep)) =
      sphericalDim k C ^ Fintype.card (σ₃ ⊕ σ₂) * ∑ φ : Q → SimpleClass C,
        (∏ Y, qdim k (φ Y).rep ^ (((Finset.univ.filter fun e => region e = Y).card : ℤ) -
            (Finset.univ.filter fun c => region (pair c).1 = Y).card)) *
          (∏ e, wt e (φ (region e))) *
          ∑ p : ∀ c, ι φ c, ∏ w, endScalar k (X := 𝟙_ C)
            ((newBlock (rowEnds ends₃ pair dir) blockSides (fun e => (φ (region e)).rep) block w :
                SlicedTangle C (NoCoupon C) [] _).eval (fun X => X) (noCouponMap fun X : C => X) ≫
              closeRow (fun X => X) (sideEnds (regionEnds ends₃ pair dir region φ))
                (regionFunctional ends₃ pair dir region hpair φ
                  (fun c => traceDual (b φ c) (p c)) (fun c => b φ c (p c))) (blockSides w)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := simple_unit k (C := C)
  refine (sum_weight_mul_eval_word (rowEnds ends₃ pair dir) blockSides block wt ec dc hb hperm
    (fun j c => Module.finBasis k _)).trans (congrArg _ ?_)
  have key := fun φ : Q → SimpleClass C =>
    closedSum_region ends₃ pair dir blockSides block region hpair φ wt hperm (b φ)
  refine Eq.trans (Finset.sum_congr rfl (g := closedSum (k := k) ends₃ pair dir blockSides block wt)
    fun j _ => by unfold closedSum; congr!) ?_
  symm
  refine Finset.sum_bij_ne_zero (fun φ _ _ => φ ∘ region) (fun _ _ _ => Finset.mem_univ _)
    (fun φ _ _ φ' _ _ e => funext fun Y => ?_) (fun j _ hj => ?_) (fun φ _ _ => (key φ).symm)
  · obtain ⟨a, rfl⟩ := hsurj Y
    exact congrFun e a
  · have hj' : ∀ c, j (pair c).1 = j (pair c).2 := fun c => by
      by_contra hne
      refine hj (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ => ?_))
      have := Fin.pos (p (.inr c))
      exact absurd this (not_lt.2 (le_of_eq (finrank_pair_of_ne hne (dir c))))
    have hconst : ∀ a a', Relation.EqvGen (fun a a' => ∃ c, pair c = (a, a')) a a' →
        j a = j a' := by
      intro a a' h
      induction h with
      | rel a a' h => obtain ⟨c, hc⟩ := h; simpa [hc] using hj' c
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have hfac : (fun Y => j (Function.surjInv hsurj Y)) ∘ region = j := funext fun e =>
      hconst _ _ (hregion _ _ (Function.surjInv_eq hsurj _))
    refine ⟨fun Y => j (Function.surjInv hsurj Y), Finset.mem_univ _, ?_, hfac⟩
    rw [← key, hfac]
    exact hj

end Canon.ShadowRow
