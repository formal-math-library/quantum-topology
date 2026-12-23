/-
Classical values of morphisms into a row: composites, juxtaposition and crossings.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.RowBrackets
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalStrands
import Canon.Bridge.Proofs.GilmerMasbaum.IntegralPaths

/-!
# Classical values of rows

At loop value `-2` the matrices of matchings for the alternating form of two letters are a functor,
so the value of a morphism into a labelled row, its tensor evaluated on the vectors of two
variables of the labels, multiplies over juxtaposition.  A crossing at `A = -1` is minus the
exchange of two letters, so it changes the value by a sign and exchanges the two labels.  On a
matching the value is the product of the brackets along the arcs.

## Main definitions

* `Canon.TL.mapHom`: the morphism with mapped coefficients;
* `Canon.TL.rowMatrix`: the matrix of a morphism at loop value `-2`;
* `Canon.TL.rowValue`: the value of a morphism into a labelled row.

## Main results

* `Canon.TL.rowValue_diagram`;
* `Canon.TL.rowValue_tensorHom`;
* `Canon.TL.rowValue_comp_crossing`.
-/

noncomputable section

open CategoryTheory Finset Matrix

namespace Canon

namespace TL

section Map

variable {R S : Type*} [CommRing R] [CommRing S] {δ : R} {δ' : S} {n m k n' m' : ℕ}

variable (δ') in
/-- The morphism with the coefficients mapped by a ring homomorphism. -/
def mapHom (φ : R →+* S) : (TLCat.of δ n ⟶ TLCat.of δ m) →+ (TLCat.of δ' n ⟶ TLCat.of δ' m) :=
  Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

theorem mapHom_diagram (φ : R →+* S) (D : PlanarMatching n m) :
    mapHom δ' φ (diagram δ D) = diagram δ' D := by
  refine (Finsupp.mapRange_single (hf := map_zero φ.toAddMonoidHom)).trans ?_
  simp [diagram]

theorem mapHom_smul (φ : R →+* S) (c : R) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    mapHom δ' φ (c • f) = φ c • mapHom δ' φ f :=
  Finsupp.mapRange_smul' (hf := map_zero φ.toAddMonoidHom) c (φ c) f fun x => map_mul φ c x

theorem mapHom_comp (φ : R →+* S) (hφ : φ δ = δ') (f : TLCat.of δ n ⟶ TLCat.of δ m)
    (g : TLCat.of δ m ⟶ TLCat.of δ k) :
    mapHom δ' φ (f ≫ g) = mapHom δ' φ f ≫ mapHom δ' φ g := by
  induction f using hom_induction with
  | h0 => simp
  | hadd f f' h h' => simp [Preadditive.add_comp, h, h']
  | hsingle D a =>
    induction g using hom_induction with
    | h0 => simp
    | hadd g g' h h' =>
      rw [Preadditive.comp_add, map_add, h, h', map_add, Preadditive.comp_add]
    | hsingle E b =>
      simp only [mapHom_smul, Linear.smul_comp, Linear.comp_smul, mapHom_diagram, diagram_comp,
        smul_smul, ← hφ, map_mul, map_pow]

theorem mapHom_tensorHom (φ : R →+* S) (f : TLCat.of δ n ⟶ TLCat.of δ m)
    (g : TLCat.of δ n' ⟶ TLCat.of δ m') :
    mapHom δ' φ (tensorHom δ f g) = tensorHom δ' (mapHom δ' φ f) (mapHom δ' φ g) := by
  induction f using hom_induction with
  | h0 => simp [tensorHom_eq]
  | hadd f f' h h' => simp [add_tensorHom, h, h']
  | hsingle D a =>
    induction g using hom_induction with
    | h0 => simp [tensorHom_eq]
    | hadd g g' h h' => simp [tensorHom_add, h, h']
    | hsingle E b =>
      simp [tensorHom_eq, mapHom_smul, tensorHomBilin_diagram, mapHom_diagram, smul_smul,
        mul_comm]

/-- An integral morphism is the image of one over the subring. -/
theorem exists_mapHom_eq {K : Type*} [Field K] {O : Subring K} {δO : O}
    {f : TLCat.of (δO : K) n ⟶ TLCat.of (δO : K) m}
    (hf : f ∈ integralHoms O (δO : K) n m) :
    ∃ f₀ : TLCat.of δO n ⟶ TLCat.of δO m, mapHom (δO : K) O.subtype f₀ = f := by
  induction hf using integralHoms_induction with
  | diag D => exact ⟨diagram δO D, mapHom_diagram _ D⟩
  | zero => exact ⟨0, map_zero _⟩
  | add f f' _ _ h h' =>
    obtain ⟨u, rfl⟩ := h
    obtain ⟨v, rfl⟩ := h'
    exact ⟨u + v, map_add _ u v⟩
  | smul c hc f _ h =>
    obtain ⟨u, rfl⟩ := h
    exact ⟨(⟨c, hc⟩ : O) • u, mapHom_smul _ _ u⟩

theorem mapHom_mem_integralHoms {K : Type*} [Field K] {O : Subring K} {δO : O}
    (f : TLCat.of δO n ⟶ TLCat.of δO m) :
    mapHom (δO : K) O.subtype f ∈ integralHoms O (δO : K) n m := by
  induction f using hom_induction with
  | h0 => simp
  | hadd f f' h h' => rw [map_add]; exact add_mem h h'
  | hsingle D a =>
    rw [mapHom_smul, mapHom_diagram]
    exact smul_mem_integralHoms a.2 (diagram_mem_integralHoms D)

end Map

/-! ### Matrices at loop value `-2` -/

section Value

variable {κ : Type*} [CommRing κ] {δ : κ} {n m k g : ℕ}

/-- The matrix of a morphism for the alternating form. -/
def rowMatrix : (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[κ] Matrix (Fin n → Fin 2) (Fin m → Fin 2) κ :=
  (basis δ n m).constr κ fun D => PlanarMatching.weightMatrix
    (fun x y => (skewForm : Matrix (Fin 2) (Fin 2) κ) x y) (fun x y => -skewForm x y) D

theorem rowMatrix_diagram (D : PlanarMatching n m) :
    rowMatrix (diagram δ D) = PlanarMatching.weightMatrix
      (fun x y => (skewForm : Matrix (Fin 2) (Fin 2) κ) x y) (fun x y => -skewForm x y) D := by
  rw [← basis_apply, rowMatrix, Module.Basis.constr_basis]

theorem loopValue_skewForm_eq :
    PlanarMatching.loopValue (fun x y => (skewForm : Matrix (Fin 2) (Fin 2) κ) x y)
      (fun x y => -skewForm x y) = -2 := by
  simp [PlanarMatching.loopValue, Fin.sum_univ_two, skewForm]
  norm_num

theorem rowMatrix_comp (hδ : δ = -2) (f : TLCat.of δ n ⟶ TLCat.of δ m)
    (f' : TLCat.of δ m ⟶ TLCat.of δ k) :
    rowMatrix (f ≫ f') = rowMatrix f * rowMatrix f' := by
  induction f using hom_induction with
  | h0 => simp
  | hadd u v h h' => simp [Preadditive.add_comp, h, h', Matrix.add_mul]
  | hsingle D a =>
    induction f' using hom_induction with
    | h0 => simp
    | hadd u v h h' => rw [Preadditive.comp_add, map_add, h, h', map_add, Matrix.mul_add]
    | hsingle E b =>
      simp only [Linear.smul_comp, Linear.comp_smul, diagram_comp, map_smul, rowMatrix_diagram,
        Matrix.smul_mul, Matrix.mul_smul,
        PlanarMatching.weightMatrix_comp (isSnakePair_skewForm κ), loopValue_skewForm_eq, hδ,
        smul_smul]

theorem rowMatrix_tensorHom {n' m' : ℕ} (f : TLCat.of δ n ⟶ TLCat.of δ m)
    (f' : TLCat.of δ n' ⟶ TLCat.of δ m') (s : Fin n → Fin 2) (s' : Fin n' → Fin 2)
    (t : Fin m → Fin 2) (t' : Fin m' → Fin 2) :
    rowMatrix (tensorHom δ f f') (Fin.append s s') (Fin.append t t') =
      rowMatrix f s t * rowMatrix f' s' t' := by
  induction f using hom_induction with
  | h0 => simp [tensorHom_eq]
  | hadd u v h h' => simp [add_tensorHom, h, h', add_mul]
  | hsingle D a =>
    induction f' using hom_induction with
    | h0 => simp [tensorHom_eq]
    | hadd u v h h' =>
      simp only [tensorHom_add, map_add, Matrix.add_apply, mul_add]
      rw [h, h']
    | hsingle E b =>
      simp only [tensorHom_eq, map_smul, LinearMap.smul_apply, tensorHomBilin_diagram,
        rowMatrix_diagram, Matrix.smul_apply, smul_eq_mul, PlanarMatching.weightMatrix_tensor]
      ring

/-- A cap and a cup with the identity exchange two letters. -/
theorem rowMatrix_one_add_e (i : Fin (n + 1)) :
    rowMatrix (𝟙 (TLCat.of δ (n + 2)) + diagram δ (PlanarMatching.capCup (n := n + 2) i)) = Matrix.of fun s t =>
      if s = t ∘ Equiv.swap (PlanarMatching.skipEquiv i (.inl 0))
        (PlanarMatching.skipEquiv i (.inl 1)) then 1 else 0 := by
  rw [map_add, ← diagram_id, rowMatrix_diagram, PlanarMatching.weightMatrix_id, rowMatrix_diagram,
    ← (PlanarMatching.capAt_comp_cupAt i).1]
  have hcomp := PlanarMatching.weightMatrix_comp (isSnakePair_skewForm κ)
    (PlanarMatching.capAt i) (PlanarMatching.cupAt i)
  rw [(PlanarMatching.capAt_comp_cupAt i).2, pow_zero, one_smul] at hcomp
  rw [← hcomp]
  ext s t
  obtain ⟨a₀, a₁, u, rfl⟩ : ∃ a b u, s = PlanarMatching.insertColours i a b u :=
    ⟨_, _, _, (PlanarMatching.insertColours_self i s).symm⟩
  obtain ⟨b₀, b₁, v, rfl⟩ : ∃ a b u, t = PlanarMatching.insertColours i a b u :=
    ⟨_, _, _, (PlanarMatching.insertColours_self i t).symm⟩
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    PlanarMatching.weightMatrix_capAt_mul, PlanarMatching.weightMatrix_insertCap,
    PlanarMatching.cupAt, PlanarMatching.weightMatrix_reflect, Matrix.transpose_apply,
    PlanarMatching.capAt, PlanarMatching.weightMatrix_insertCap, PlanarMatching.weightMatrix_id,
    Matrix.one_apply]
  simp only [PlanarMatching.insertColours_skip, Sum.elim_inl, Sum.elim_inr, cons_val_zero,
    cons_val_one]
  have hswap : PlanarMatching.insertColours i b₀ b₁ v ∘
      Equiv.swap (PlanarMatching.skipEquiv i (.inl 0)) (PlanarMatching.skipEquiv i (.inl 1)) =
        PlanarMatching.insertColours i b₁ b₀ v := by
    funext z
    obtain ⟨z, rfl⟩ := (PlanarMatching.skipEquiv i).surjective z
    rw [Function.comp_apply, (PlanarMatching.skipEquiv i).injective.swap_apply,
      PlanarMatching.insertColours_skip, PlanarMatching.insertColours_skip]
    rcases z with z | z
    · fin_cases z <;> simp
    · rw [Equiv.swap_apply_of_ne_of_ne] <;> simp
  have hext : ∀ (a b a' b' : Fin 2) (u u' : Fin n → Fin 2),
      PlanarMatching.insertColours i a b u = PlanarMatching.insertColours i a' b' u' ↔
        a = a' ∧ b = b' ∧ u = u' := by
    refine fun a b a' b' u u' => ⟨fun h => ⟨?_, ?_, funext fun j => ?_⟩, ?_⟩
    · simpa using congrFun h (PlanarMatching.skipEquiv i (.inl 0))
    · simpa using congrFun h (PlanarMatching.skipEquiv i (.inl 1))
    · simpa using congrFun h (PlanarMatching.skipEquiv i (.inr j))
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  rw [hswap]
  simp only [hext]
  by_cases huv : u = v
  · subst huv
    fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b₀ <;> fin_cases b₁ <;> simp [skewForm]
  · simp [huv, Ne.symm huv]

/-- The two variables of a label, by a letter. -/
def letterVar (j : Fin g) (l : Fin 2) : MvPolynomial (Fin g × Bool) κ :=
  if l = 0 then PlanarMatching.fstVar κ j else PlanarMatching.sndVar κ j

/-- The value of a morphism into a labelled row: its tensor on the vectors of the labels. -/
def rowValue (blk : Fin n → Fin g) :
    (TLCat.of δ 0 ⟶ TLCat.of δ n) →ₗ[κ] MvPolynomial (Fin g × Bool) κ where
  toFun f := ∑ t, rowMatrix f Fin.elim0 t • ∏ x, letterVar (blk x) (t x)
  map_add' f f' := by simp [add_smul, sum_add_distrib]
  map_smul' c f := by simp [smul_sum, smul_smul]

theorem rowValue_apply (blk : Fin n → Fin g) (f : TLCat.of δ 0 ⟶ TLCat.of δ n) :
    rowValue blk f = ∑ t, rowMatrix f Fin.elim0 t • ∏ x, letterVar (blk x) (t x) :=
  rfl

theorem prod_eq_prod_leftEnds {M : Type*} [CommMonoid M] (D : PlanarMatching 0 n) (F : Fin n → M) :
    ∏ x, F x = ∏ x ∈ PlanarMatching.leftEnds D, F x * F (PlanarMatching.rowMap D x) := by
  classical
  rw [prod_mul_distrib, ← prod_mul_prod_compl (PlanarMatching.leftEnds D) F]
  congr 1
  refine prod_nbij' (PlanarMatching.rowMap D) (PlanarMatching.rowMap D) (fun x hx => ?_)
    (fun x hx => ?_) (fun x _ => PlanarMatching.rowMap_rowMap D x)
    (fun x _ => PlanarMatching.rowMap_rowMap D x) fun x _ => by
      rw [PlanarMatching.rowMap_rowMap]
  · rw [mem_compl, PlanarMatching.mem_leftEnds] at hx
    rw [PlanarMatching.mem_leftEnds, PlanarMatching.rowMap_rowMap]
    exact (PlanarMatching.lt_rowMap_or_rowMap_lt D x).resolve_left hx
  · rw [PlanarMatching.mem_leftEnds] at hx
    rw [mem_compl, PlanarMatching.mem_leftEnds, PlanarMatching.rowMap_rowMap]
    exact hx.asymm

/-- The tensor of a matching of a row: the form along each arc. -/
theorem weightMatrix_row (D : PlanarMatching 0 n) (t : Fin n → Fin 2) :
    PlanarMatching.weightMatrix (fun x y => (skewForm : Matrix (Fin 2) (Fin 2) κ) x y)
        (fun x y => -skewForm x y) D Fin.elim0 t =
      ∏ x ∈ PlanarMatching.leftEnds D,
        (skewForm : Matrix (Fin 2) (Fin 2) κ) (t x) (t (PlanarMatching.rowMap D x)) := by
  rw [PlanarMatching.weightMatrix_apply, Fintype.prod_sum_type, univ_eq_empty, prod_empty,
    one_mul, prod_eq_prod_leftEnds D]
  refine prod_congr rfl fun x hx => ?_
  rw [PlanarMatching.mem_leftEnds, Fin.lt_def] at hx
  have := (PlanarMatching.rowMap D x).isLt
  simp only [PlanarMatching.pointFactor, PlanarMatching.partner_inr_eq,
    PlanarMatching.rowMap_rowMap, PlanarMatching.boundaryPosition_inr]
  rw [if_neg (by omega), if_pos (by omega), one_mul]
  rfl

/-- A sum over colourings of products over the arcs is a product of sums over pairs of letters. -/
theorem sum_prod_leftEnds {M : Type*} [CommSemiring M] (D : PlanarMatching 0 n)
    (F : Fin n → Fin 2 → Fin 2 → M) :
    ∑ t : Fin n → Fin 2, ∏ x ∈ PlanarMatching.leftEnds D,
        F x (t x) (t (PlanarMatching.rowMap D x)) =
      ∏ x ∈ PlanarMatching.leftEnds D, ∑ q : Fin 2 × Fin 2, F x q.1 q.2 := by
  classical
  set L := PlanarMatching.leftEnds D with hL
  have hmem : ∀ x, x ∉ L → PlanarMatching.rowMap D x ∈ L := fun x hx => by
    rw [hL, PlanarMatching.mem_leftEnds] at hx ⊢
    rw [PlanarMatching.rowMap_rowMap]
    exact (PlanarMatching.lt_rowMap_or_rowMap_lt D x).resolve_left hx
  let E : (Fin n → Fin 2) ≃ (L → Fin 2 × Fin 2) :=
    { toFun := fun t x => (t x, t (PlanarMatching.rowMap D x))
      invFun := fun P x => if hx : x ∈ L then (P ⟨x, hx⟩).1 else
        (P ⟨PlanarMatching.rowMap D x, hmem x hx⟩).2
      left_inv := fun t => funext fun x => by
        dsimp only
        split_ifs with hx
        · rfl
        · rw [PlanarMatching.rowMap_rowMap]
      right_inv := fun P => funext fun x => by
        have hn : PlanarMatching.rowMap D x ∉ L := by
          have hx : (x : Fin n) < PlanarMatching.rowMap D x := PlanarMatching.mem_leftEnds.1 x.2
          intro h
          have h' := PlanarMatching.mem_leftEnds.1 h
          rw [PlanarMatching.rowMap_rowMap] at h'
          exact hx.asymm h'
        refine Prod.ext (by simp [x.2]) ?_
        simp only [dif_neg hn]
        exact congrArg (fun y : L => (P y).2) (Subtype.ext (PlanarMatching.rowMap_rowMap D x)) }
  rw [← prod_coe_sort L, Fintype.prod_sum, ← E.sum_comp]
  exact sum_congr rfl fun t _ => (prod_coe_sort L _).symm

/-- The value of a matching is the product of the brackets along its arcs. -/
theorem rowValue_diagram (blk : Fin n → Fin g) (D : PlanarMatching 0 n) :
    rowValue blk (diagram δ D) = PlanarMatching.rowBracket κ blk D := by
  rw [rowValue_apply, rowMatrix_diagram, PlanarMatching.rowBracket]
  simp only [weightMatrix_row, MvPolynomial.smul_eq_C_mul, map_prod,
    prod_eq_prod_leftEnds D (fun x => letterVar (blk x) _), ← prod_mul_distrib]
  refine (sum_prod_leftEnds D fun x a b =>
    MvPolynomial.C ((skewForm : Matrix (Fin 2) (Fin 2) κ) a b) *
      (letterVar (blk x) a * letterVar (blk (PlanarMatching.rowMap D x)) b)).trans
    (prod_congr rfl fun x _ => ?_)
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, skewForm, letterVar, BracketMonomial.bracket]
  ring

/-- The value multiplies over juxtaposition. -/
theorem rowValue_tensorHom (blk : Fin n → Fin g) (blk' : Fin m → Fin g)
    (f : TLCat.of δ 0 ⟶ TLCat.of δ n) (f' : TLCat.of δ 0 ⟶ TLCat.of δ m) :
    rowValue (δ := δ) (Fin.append blk blk') (tensorHom δ f f') =
      rowValue blk f * rowValue blk' f' := by
  rw [rowValue_apply, rowValue_apply, rowValue_apply, sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Fin.appendEquiv n m).sum_comp]
  refine sum_congr rfl fun t _ => ?_
  have h := rowMatrix_tensorHom f f' Fin.elim0 Fin.elim0 t.1 t.2
  rw [show Fin.append (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 = Fin.elim0 from
    funext fun x => x.elim0] at h
  rw [smul_mul_smul_comm, ← h]
  congr 1
  rw [Fin.prod_univ_add]
  simp [Fin.appendEquiv]

/-- **A crossing at `A = -1`** changes the value by a sign and exchanges the two labels. -/
theorem rowValue_comp_crossing (hδ : δ = -2) {c c' : κ} (hc : c = -1) (hc' : c' = -1)
    (blk : Fin (n + 2) → Fin g) (i : Fin (n + 1)) (f : TLCat.of δ 0 ⟶ TLCat.of δ (n + 2)) :
    rowValue blk (f ≫ (c • 𝟙 (TLCat.of δ (n + 2)) +
        c' • diagram δ (PlanarMatching.capCup (n := n + 2) i))) =
      -rowValue (blk ∘ Equiv.swap (PlanarMatching.skipEquiv i (.inl 0))
        (PlanarMatching.skipEquiv i (.inl 1))) f := by
  subst c c'
  set σ := Equiv.swap (PlanarMatching.skipEquiv i (.inl 0)) (PlanarMatching.skipEquiv i (.inl 1))
  rw [neg_smul, neg_smul, one_smul, one_smul, ← neg_add, Preadditive.comp_neg, map_neg,
    rowValue_apply, rowValue_apply, rowMatrix_comp hδ, rowMatrix_one_add_e,
    ← (σ.arrowCongr (Equiv.refl (Fin 2))).sum_comp]
  refine congrArg Neg.neg (sum_congr rfl fun u _ => ?_)
  rw [Matrix.mul_apply, sum_eq_single u]
  · rw [Matrix.of_apply, if_pos, mul_one]
    · congr 1
      rw [← Equiv.prod_comp σ]
      simp
    · funext z
      simp [σ]
  · intro s _ hs
    rw [Matrix.of_apply, if_neg, mul_zero]
    rintro rfl
    exact hs (funext fun z => by simp [σ])
  · simp

end Value

end TL

end Canon

end
