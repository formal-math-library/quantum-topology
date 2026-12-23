/-
The composites of generators compared by the laws of the standard motions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.KeepFirst

/-!
# Words of generators

The composites of renumberings, products and units on the two sides of associativity, of the two
units and of the braiding, with the structure isomorphism put at the end. On the first coordinate
they are what they are at the planes that they act on; they keep the other coordinates.

## Main definitions

* `PlaneMultiplication.assocLeft`, `assocRight`, `unitLeftWord`, `unitRightWord`, `braidLeft`,
  `braidRight`.

## Main results

* `PlaneMultiplication.assocLeft_selOne`, `assocLeft_πTo_succ` and the other readings of coordinates.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A} {q r : ℕ}

theorem cons_rotateThree_symm {B : Type*} (a b c : B) (T : Fin r → B) (i : Fin (r + 3)) :
    (Fin.cons a (Fin.cons b (Fin.cons c T)) : Fin (r + 3) → B) ((rotateThree r).symm i) =
      (Fin.cons b (Fin.cons c (Fin.cons a T)) : Fin (r + 3) → B) i := by
  revert i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

theorem cons_swapFirst_symm {B : Type*} (a b : B) (T : Fin r → B) (i : Fin (r + 2)) :
    (Fin.cons a (Fin.cons b T) : Fin (r + 2) → B) ((swapFirst r).symm i) =
      (Fin.cons b (Fin.cons a T) : Fin (r + 2) → B) i := by
  revert i
  exact Fin.cases rfl (Fin.cases rfl fun _ => rfl)

theorem merge_cons [MonoidalCategory A] (a b : A) (T : Fin r → A) :
    (DiscTuple.merge A r).obj (Fin.cons a (Fin.cons b T)) = Fin.cons (a ⊗ b) T :=
  rfl

theorem addUnit_eq_cons [MonoidalCategory A] (T : Fin r → A) :
    (DiscTuple.addUnit A r).obj T = Fin.cons (𝟙_ A) T :=
  rfl

theorem rotateThree_keepFirst (ρ : Fin q → Fin r) :
    (rotateThree r).symm ∘ keepFirst (keepFirst (keepFirst ρ)) =
      keepFirst (keepFirst (keepFirst ρ)) ∘ (rotateThree q).symm :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem swapFirst_keepFirst (ρ : Fin q → Fin r) :
    (swapFirst r).symm ∘ keepFirst (keepFirst ρ) = keepFirst (keepFirst ρ) ∘ (swapFirst q).symm :=
  funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

namespace PlaneCoordinates

variable {l m n p : ℕ} {σ : Fin n → Fin m} {ρ : Fin l → Fin n} {σ' : Fin p → Fin m}
  {ρ' : Fin l → Fin p}

/-- Two ways of picking that pick the same agree. -/
theorem sel_sel_eq (hσ : Function.Injective σ) (hρ : Function.Injective ρ)
    (hσ' : Function.Injective σ') (hρ' : Function.Injective ρ') (e : σ ∘ ρ = σ' ∘ ρ')
    (x : Fin m → A) (y : Fin n → A) (y' : Fin p → A) (z : Fin l → A) (h : ∀ i, x (σ i) = y i)
    (k : ∀ i, y (ρ i) = z i) (h' : ∀ i, x (σ' i) = y' i) (k' : ∀ i, y' (ρ' i) = z i) :
    K.sel σ hσ x y h ≫ K.sel ρ hρ y z k = K.sel σ' hσ' x y' h' ≫ K.sel ρ' hρ' y' z k' :=
  K.hom_ext fun i => by
    rw [Category.assoc, Category.assoc, K.sel_π, K.sel_π, K.sel_πTo, K.sel_πTo]
    have e' : σ (ρ i) = σ' (ρ' i) := congrFun e i
    have : ∀ {a b : Fin m} (e : a = b) {c : A} (h₁ : x a = c) (h₂ : x b = c),
        K.πTo x a h₁ = K.πTo x b h₂ := by
      rintro a _ rfl c h₁ h₂
      rfl
    exact this e' _ _

end PlaneCoordinates

namespace PlaneMultiplication

variable [MonoidalCategory A] (O : PlaneMultiplication K)

section Definitions

variable (a b c : A) (T : Fin r → A)

/-- Two products from the left, then the associator. -/
def assocLeft :
    K.pt (r + 3) (Fin.cons a (Fin.cons b (Fin.cons c T))) ⟶
      K.pt (r + 1) (Fin.cons (a ⊗ (b ⊗ c)) T) :=
  O.fuseTo _ _ (merge_cons a b (Fin.cons c T)) ≫
    O.fuseTo _ _ (merge_cons (a ⊗ b) c T) ≫
      Elements.lift ((K.mult (r + 1)).map (DiscTuple.consIso (α_ a b c) T).hom)

/-- Two products from the right. -/
def assocRight :
    K.pt (r + 3) (Fin.cons a (Fin.cons b (Fin.cons c T))) ⟶
      K.pt (r + 1) (Fin.cons (a ⊗ (b ⊗ c)) T) :=
  K.sel _ (rotateThree r).symm.injective _ _ (cons_rotateThree_symm a b c T) ≫
    O.fuseTo _ _ (merge_cons b c (Fin.cons a T)) ≫
      K.sel _ (swapFirst r).symm.injective _ _ (cons_swapFirst_symm (b ⊗ c) a T) ≫
        O.fuseTo _ _ (merge_cons a (b ⊗ c) T)

/-- A unit put before the first disc and multiplied, then the left unitor. -/
def unitLeftWord : K.pt (r + 1) (Fin.cons a T) ⟶ K.pt (r + 1) (Fin.cons a T) :=
  O.dropTo _ _ (addUnit_eq_cons (Fin.cons a T)) ≫ O.fuseTo _ _ (merge_cons (𝟙_ A) a T) ≫
    Elements.lift ((K.mult (r + 1)).map (DiscTuple.consIso (λ_ a) T).hom)

/-- A unit put after the first disc and multiplied, then the right unitor. -/
def unitRightWord : K.pt (r + 1) (Fin.cons a T) ⟶ K.pt (r + 1) (Fin.cons a T) :=
  O.dropTo _ _ (addUnit_eq_cons (Fin.cons a T)) ≫
    K.sel _ (swapFirst r).symm.injective _ _ (cons_swapFirst_symm (𝟙_ A) a T) ≫
      O.fuseTo _ _ (merge_cons a (𝟙_ A) T) ≫
        Elements.lift ((K.mult (r + 1)).map (DiscTuple.consIso (ρ_ a) T).hom)

variable [BraidedCategory A]

/-- A product, then the braiding. -/
def braidLeft : K.pt (r + 2) (Fin.cons a (Fin.cons b T)) ⟶ K.pt (r + 1) (Fin.cons (b ⊗ a) T) :=
  O.fuseTo _ _ (merge_cons a b T) ≫
    Elements.lift ((K.mult (r + 1)).map (DiscTuple.consIso (β_ a b) T).hom)

omit [BraidedCategory A] in
/-- The product of the exchanged discs. -/
def braidRight : K.pt (r + 2) (Fin.cons a (Fin.cons b T)) ⟶ K.pt (r + 1) (Fin.cons (b ⊗ a) T) :=
  K.sel _ (swapFirst r).symm.injective _ _ (cons_swapFirst_symm a b T) ≫
    O.fuseTo _ _ (merge_cons b a T)

end Definitions

/-! ### The first coordinate -/

variable (a b c : A) (T : Fin r → A)

/-- Picking the first two planes among more. -/
theorem keepTwo_injective : Function.Injective
    (keepFirst (keepFirst (Fin.elim0 : Fin 0 → Fin r))) :=
  keepFirst_injective (keepFirst_injective elim0_injective)

/-- Picking the first three planes among more. -/
theorem keepThree_injective : Function.Injective
    (keepFirst (keepFirst (keepFirst (Fin.elim0 : Fin 0 → Fin r)))) :=
  keepFirst_injective keepTwo_injective

variable {T} in
/-- Two discs in the first one commute with picking among given further discs. -/
@[reassoc]
theorem fuseTo_keepFirst_cons {ρ : Fin q → Fin r} (hρ : Function.Injective ρ) (T' : Fin q → A)
    (h : ∀ i, T (ρ i) = T' i) :
    O.fuseTo (Fin.cons a (Fin.cons b T)) (Fin.cons (a ⊗ b) T) (merge_cons a b T) ≫
        K.sel (keepFirst ρ) (keepFirst_injective hρ) (Fin.cons (a ⊗ b) T) (Fin.cons (a ⊗ b) T')
          (cons_keepFirst (a ⊗ b) T ρ T' h) =
      K.sel (keepFirst (keepFirst ρ)) (keepFirst_injective (keepFirst_injective hρ))
          (Fin.cons a (Fin.cons b T)) (Fin.cons a (Fin.cons b T'))
          (cons_keepFirst a _ _ _ (cons_keepFirst b T ρ T' h)) ≫
        O.fuseTo (Fin.cons a (Fin.cons b T')) (Fin.cons (a ⊗ b) T') (merge_cons a b T') :=
  O.fuseTo_keepFirst hρ _ _ _ _

variable {T} in
/-- Forgetting the first disc commutes with picking among given further discs. -/
@[reassoc]
theorem dropTo_keepFirst_cons {ρ : Fin q → Fin r} (hρ : Function.Injective ρ) (T' : Fin q → A)
    (h : ∀ i, T (ρ i) = T' i) :
    O.dropTo T (Fin.cons (𝟙_ A) T) (addUnit_eq_cons T) ≫
        K.sel (keepFirst ρ) (keepFirst_injective hρ) (Fin.cons (𝟙_ A) T) (Fin.cons (𝟙_ A) T')
          (cons_keepFirst (𝟙_ A) T ρ T' h) =
      K.sel ρ hρ T T' h ≫ O.dropTo T' (Fin.cons (𝟙_ A) T') (addUnit_eq_cons T') :=
  O.dropTo_keepFirst hρ _ _ _ _

omit [MonoidalCategory A] in
variable {T} in
/-- Exchanging the first two commutes with picking among given further discs. -/
@[reassoc]
theorem swap_keepFirst_cons {ρ : Fin q → Fin r} (hρ : Function.Injective ρ) (T' : Fin q → A)
    (h : ∀ i, T (ρ i) = T' i) :
    K.sel _ (swapFirst r).symm.injective (Fin.cons a (Fin.cons b T)) (Fin.cons b (Fin.cons a T))
        (cons_swapFirst_symm a b T) ≫
        K.sel (keepFirst (keepFirst ρ)) (keepFirst_injective (keepFirst_injective hρ))
          (Fin.cons b (Fin.cons a T)) (Fin.cons b (Fin.cons a T'))
          (cons_keepFirst b _ _ _ (cons_keepFirst a T ρ T' h)) =
      K.sel (keepFirst (keepFirst ρ)) (keepFirst_injective (keepFirst_injective hρ))
          (Fin.cons a (Fin.cons b T)) (Fin.cons a (Fin.cons b T'))
          (cons_keepFirst a _ _ _ (cons_keepFirst b T ρ T' h)) ≫
        K.sel _ (swapFirst q).symm.injective _ _ (cons_swapFirst_symm a b T') :=
  PlaneCoordinates.sel_sel_eq _ _ _ _ (swapFirst_keepFirst ρ) _ _ _ _ _ _ _ _

omit [MonoidalCategory A] in
variable {T} in
/-- Rotating the first three commutes with picking among given further discs. -/
@[reassoc]
theorem rotate_keepFirst_cons {ρ : Fin q → Fin r} (hρ : Function.Injective ρ) (T' : Fin q → A)
    (h : ∀ i, T (ρ i) = T' i) :
    K.sel _ (rotateThree r).symm.injective (Fin.cons a (Fin.cons b (Fin.cons c T)))
        (Fin.cons b (Fin.cons c (Fin.cons a T))) (cons_rotateThree_symm a b c T) ≫
        K.sel (keepFirst (keepFirst (keepFirst ρ)))
          (keepFirst_injective (keepFirst_injective (keepFirst_injective hρ))) _
          (Fin.cons b (Fin.cons c (Fin.cons a T')))
          (cons_keepFirst b _ _ _ (cons_keepFirst c _ _ _ (cons_keepFirst a T ρ T' h))) =
      K.sel (keepFirst (keepFirst (keepFirst ρ)))
          (keepFirst_injective (keepFirst_injective (keepFirst_injective hρ)))
          (Fin.cons a (Fin.cons b (Fin.cons c T))) (Fin.cons a (Fin.cons b (Fin.cons c T')))
          (cons_keepFirst a _ _ _ (cons_keepFirst b _ _ _ (cons_keepFirst c T ρ T' h))) ≫
        K.sel _ (rotateThree q).symm.injective _ _ (cons_rotateThree_symm a b c T') :=
  PlaneCoordinates.sel_sel_eq _ _ _ _ (rotateThree_keepFirst ρ) _ _ _ _ _ _ _ _

/-- The first one plane. -/
abbrev selOne : K.pt (r + 1) (Fin.cons a T) ⟶ K.pt (0 + 1) (Fin.cons a Fin.elim0) :=
  K.sel _ (keepFirst_injective elim0_injective) _ _
    (cons_keepFirst a T Fin.elim0 Fin.elim0 fun i => i.elim0)

/-- The first two planes. -/
abbrev selTwo :
    K.pt (r + 2) (Fin.cons a (Fin.cons b T)) ⟶
      K.pt (0 + 2) (Fin.cons a (Fin.cons b Fin.elim0)) :=
  K.sel _ keepTwo_injective _ _ (cons_keepFirst a _ _ _
    (cons_keepFirst b T Fin.elim0 Fin.elim0 fun i => i.elim0))

/-- The first three planes. -/
abbrev selThree :
    K.pt (r + 3) (Fin.cons a (Fin.cons b (Fin.cons c T))) ⟶
      K.pt (0 + 3) (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))) :=
  K.sel _ keepThree_injective _ _ (cons_keepFirst a _ _ _ (cons_keepFirst b _ _ _
    (cons_keepFirst c T Fin.elim0 Fin.elim0 fun i => i.elim0)))

theorem assocLeft_selOne :
    O.assocLeft a b c T ≫ selOne (K := K) _ T =
      selThree (K := K) a b c T ≫ O.assocLeft a b c Fin.elim0 := by
  simp only [assocLeft, Category.assoc]
  rw [PlaneCoordinates.lift_consIso_sel, O.fuseTo_keepFirst_cons_assoc _ _ elim0_injective,
    O.fuseTo_keepFirst_cons_assoc _ _ (keepFirst_injective elim0_injective)]
  all_goals first | exact fun i => i.elim0 | exact cons_keepFirst _ _ _ _ fun i => i.elim0

theorem assocRight_selOne :
    O.assocRight a b c T ≫ selOne (K := K) _ T =
      selThree (K := K) a b c T ≫ O.assocRight a b c Fin.elim0 := by
  simp only [assocRight, Category.assoc]
  rw [O.fuseTo_keepFirst_cons _ _ elim0_injective, swap_keepFirst_cons_assoc _ _ elim0_injective,
    O.fuseTo_keepFirst_cons_assoc _ _ (keepFirst_injective elim0_injective),
    rotate_keepFirst_cons_assoc _ _ _ elim0_injective]
  all_goals first | exact fun i => i.elim0 | exact cons_keepFirst _ _ _ _ fun i => i.elim0

theorem unitLeftWord_selOne :
    O.unitLeftWord a T ≫ selOne (K := K) _ T =
      selOne (K := K) a T ≫ O.unitLeftWord a Fin.elim0 := by
  simp only [unitLeftWord, Category.assoc]
  rw [PlaneCoordinates.lift_consIso_sel, O.fuseTo_keepFirst_cons_assoc _ _ elim0_injective,
    O.dropTo_keepFirst_cons_assoc (keepFirst_injective elim0_injective)]
  all_goals exact fun i => i.elim0

theorem unitRightWord_selOne :
    O.unitRightWord a T ≫ selOne (K := K) _ T =
      selOne (K := K) a T ≫ O.unitRightWord a Fin.elim0 := by
  simp only [unitRightWord, Category.assoc]
  rw [PlaneCoordinates.lift_consIso_sel, O.fuseTo_keepFirst_cons_assoc _ _ elim0_injective,
    swap_keepFirst_cons_assoc _ _ elim0_injective,
    O.dropTo_keepFirst_cons_assoc (keepFirst_injective elim0_injective)]
  all_goals exact fun i => i.elim0

theorem braidRight_selOne :
    O.braidRight a b T ≫ selOne (K := K) _ T =
      selTwo (K := K) a b T ≫ O.braidRight a b Fin.elim0 := by
  simp only [braidRight, Category.assoc]
  rw [O.fuseTo_keepFirst_cons _ _ elim0_injective, swap_keepFirst_cons_assoc _ _ elim0_injective]
  all_goals exact fun i => i.elim0

theorem braidLeft_selOne [BraidedCategory A] :
    O.braidLeft a b T ≫ selOne (K := K) _ T =
      selTwo (K := K) a b T ≫ O.braidLeft a b Fin.elim0 := by
  simp only [braidLeft, Category.assoc]
  rw [PlaneCoordinates.lift_consIso_sel, O.fuseTo_keepFirst_cons_assoc _ _ elim0_injective]
  all_goals exact fun i => i.elim0

/-! ### The other coordinates -/

variable (i : Fin r) {x : A} (h : T i = x)

theorem assocLeft_πTo_succ :
    O.assocLeft a b c T ≫ K.πTo _ i.succ h =
      K.πTo (Fin.cons a (Fin.cons b (Fin.cons c T))) i.succ.succ.succ h := by
  simp only [assocLeft, Category.assoc]
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (K.lift_consIso_πTo_succ _ _ i h)).trans
    (O.fuseTo_πTo_succ _ _ _ i h))).trans (O.fuseTo_πTo_succ _ _ _ i.succ _)

theorem assocRight_πTo_succ :
    O.assocRight a b c T ≫ K.πTo _ i.succ h =
      K.πTo (Fin.cons a (Fin.cons b (Fin.cons c T))) i.succ.succ.succ h := by
  simp only [assocRight, Category.assoc]
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
    (O.fuseTo_πTo_succ _ _ _ i h)).trans (K.sel_πTo _ _ _ _ _ _))).trans
      (O.fuseTo_πTo_succ _ _ _ i.succ _))).trans (K.sel_πTo _ _ _ _ _ _)

theorem unitLeftWord_πTo_succ :
    O.unitLeftWord a T ≫ K.πTo _ i.succ h = K.πTo (Fin.cons a T) i.succ h := by
  simp only [unitLeftWord, Category.assoc]
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (K.lift_consIso_πTo_succ _ _ i h)).trans
    (O.fuseTo_πTo_succ _ _ _ i h))).trans (O.dropTo_πTo_succ _ _ _ i.succ _)

theorem unitRightWord_πTo_succ :
    O.unitRightWord a T ≫ K.πTo _ i.succ h = K.πTo (Fin.cons a T) i.succ h := by
  simp only [unitRightWord, Category.assoc]
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
    (K.lift_consIso_πTo_succ _ _ i h)).trans (O.fuseTo_πTo_succ _ _ _ i h))).trans
      (K.sel_πTo _ _ _ _ _ _))).trans (O.dropTo_πTo_succ _ _ _ i.succ _)

theorem braidRight_πTo_succ :
    O.braidRight a b T ≫ K.πTo _ i.succ h =
      K.πTo (Fin.cons a (Fin.cons b T)) i.succ.succ h := by
  simp only [braidRight, Category.assoc]
  exact (congrArg (_ ≫ ·) (O.fuseTo_πTo_succ _ _ _ i h)).trans (K.sel_πTo _ _ _ _ _ _)

theorem braidLeft_πTo_succ [BraidedCategory A] :
    O.braidLeft a b T ≫ K.πTo _ i.succ h =
      K.πTo (Fin.cons a (Fin.cons b T)) i.succ.succ h := by
  simp only [braidLeft, Category.assoc]
  exact (congrArg (_ ≫ ·) (K.lift_consIso_πTo_succ _ _ i h)).trans
    (O.fuseTo_πTo_succ _ _ _ i h)

end PlaneMultiplication

end FactorizationHomology.Bridge

end
