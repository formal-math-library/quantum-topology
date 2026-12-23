import Canon.CategoryTheory.Monoidal.DualPair
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CategoryTheory

open MonoidalCategory

section DualPairs

/-- The trivial `ℚ`-vector space, with a single element. -/
abbrev zeroModule :
    ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ PUnit

/-- The dual pair `(0, 0, 0, 0)` of `ModuleCat ℚ`: both objects and both structure maps vanish. -/
noncomputable def zeroDualPair :
    DualPair (ModuleCat.{0} ℚ) where
  left := zeroModule
  right := zeroModule
  exact :=
    { coevaluation' := 0
      evaluation' := 0
      coevaluation_evaluation' :=
        (ModuleCat.isZero_of_subsingleton zeroModule
          |>.of_iso (ρ_ _)).eq_of_src _ _
      evaluation_coevaluation' :=
        (ModuleCat.isZero_of_subsingleton zeroModule
          |>.of_iso (λ_ _)).eq_of_src _ _ }

/-- The dual pair `(𝟙_, 𝟙_, ρ, ρ⁻¹)` of `ModuleCat ℚ`, carried by the monoidal unit. -/
def unitDualPair :
    DualPair (ModuleCat.{0} ℚ) :=
  ⟨𝟙_ _, 𝟙_ _, inferInstance⟩

/-- No morphism of dual pairs goes from the zero pair to the unit pair. Compatibility with the
coevaluations, `c₂ = (y ⊗ x) ∘ c₁`, would force `ℚ → ℚ ⊗ ℚ` to vanish.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
theorem DualPair.isEmpty_hom_zeroDualPair_unitDualPair :
    IsEmpty (zeroDualPair ⟶ unitDualPair) := by
  refine ⟨fun m => ?_⟩
  have hcoev : (0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ _) ≫ _ = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv :=
    DualPair.Hom.coev m
  -- Compose back to `ℚ` and evaluate at `1`.
  have hone := congrArg (fun k => (k ≫ (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom).hom (1 : ℚ)) hcoev
  simp at hone
  exact (zero_ne_one (α := ℚ)) hone

/-- No morphism of dual pairs goes from the unit pair to the zero pair. Compatibility with the
evaluations, `e₂ ∘ (x ⊗ y) = e₁`, would force `ℚ ⊗ ℚ → ℚ` to vanish.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
theorem DualPair.isEmpty_hom_unitDualPair_zeroDualPair :
    IsEmpty (unitDualPair ⟶ zeroDualPair) := by
  refine ⟨fun m => ?_⟩
  have hev : _ ≫ (0 : _ ⟶ 𝟙_ (ModuleCat.{0} ℚ)) = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom :=
    DualPair.Hom.ev m
  -- Precompose with the inverse unitor and evaluate at `1`.
  have hone := congrArg (fun k => ((ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ k).hom (1 : ℚ)) hev
  simp at hone
  exact (zero_ne_one (α := ℚ)) hone

/-- In a dual pair `(X, Y, e, c)`, the object `X` has `Y` as a left dual in the sense of Mathlib's
`HasLeftDual X`. This agrees with Pstrągowski's convention, where `X` is called left dualizable.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
theorem DualPair.hasLeftDual_left {D : Type*} [Category D] [MonoidalCategory D]
    (Q : DualPair D) : Nonempty (HasLeftDual Q.left) :=
  Nonempty.intro ⟨Q.right⟩

end DualPairs

section Inhabitants

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- An object `V` with a right dual (Mathlib's `HasRightDual`) gives the dual pair
`(Vᘁ, V, ε, η)`, in which `Vᘁ` is left dualizable with left dual `V`.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
def DualPair.ofHasRightDual (V : D) [HasRightDual V] : DualPair D :=
  ⟨Vᘁ, V, inferInstance⟩

/-- The endomorphism of the dual pair `(Vᘁ, V)` given by an isomorphism `s : V ≅ V`. It is `s` on
`V`, and on `Vᘁ` it is the transpose of `s⁻¹`, i.e. the right adjoint mate `(s⁻¹)ᘁ`. The mate
identities yield `ε ∘ ((s⁻¹)ᘁ ⊗ s) = ε` and `(s ⊗ (s⁻¹)ᘁ) ∘ η = η`, the two conditions of
Def. 1.3 for a morphism of dual pairs.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
def DualPair.autOfIso (V : D) [HasRightDual V] (s : V ≅ V) :
    (DualPair.ofHasRightDual V).Hom (DualPair.ofHasRightDual V) where
  left := s.invᘁ
  right := s.hom
  ev := by
    have slide : (s.invᘁ ⊗ₘ s.hom) ≫ ε_ V Vᘁ = ε_ V Vᘁ := by
      rw [tensorHom_def', Category.assoc]
      rw [rightAdjointMate_comp_evaluation, whiskerLeft_hom_inv_assoc]
    exact slide
  coev := by
    have slide : η_ V Vᘁ ≫ (s.hom ⊗ₘ s.invᘁ) = η_ V Vᘁ := by
      rw [tensorHom_def', ← Category.assoc]
      rw [coevaluation_comp_rightAdjointMate, Category.assoc]
      rw [inv_hom_whiskerRight, Category.comp_id]
    exact slide

/-- The two-dimensional space `ℚ²`, seen in `Vect_ℚ = FGModuleCat ℚ`. -/
abbrev DualPair.planeRat :
    FGModuleCat ℚ :=
  FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The dual pair `((ℚ²)*, ℚ², e, c)` of `Vect_ℚ`, whose maps `e` and `c` are the usual evaluation
and coevaluation of a finite-dimensional space (`FGModuleCat.exactPairing` in Mathlib). This is an
instance of the source's example, Remark 1.2: the dualizable objects of `Vect_k` are exactly the
finite-dimensional spaces.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
noncomputable def DualPair.planeDualPair :
    DualPair (FGModuleCat ℚ) :=
  .ofHasRightDual DualPair.planeRat

/-- The left dual `Y = ℚ²` in `planeDualPair` is of dimension `2`, so the example has rank 2.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
theorem DualPair.finrank_planeDualPair_right : Module.finrank ℚ
    DualPair.planeDualPair.right = 2 :=
  show Module.finrank ℚ (Fin 2 → ℚ) = 2 from Module.finrank_fin_fun ℚ

/-- The isomorphism `(a, b) ↦ (b, a)` of `ℚ²` in `Vect_ℚ`, exchanging the coordinates. -/
def DualPair.swapIsoRat :
    DualPair.planeRat ≅ DualPair.planeRat :=
  (LinearEquiv.funCongrLeft ℚ ℚ
    (Equiv.swap (0 : Fin 2) 1)).toFGModuleCatIso

/-- Exchanging the coordinates of `ℚ²` induces an automorphism of the dual pair `((ℚ²)*, ℚ²)`: here
`y` is the swap and `x` is the transpose of the inverse swap, which exchanges the dual basis
vectors. It is a morphism of dual pairs (Def. 1.3) different from the identity, see
`DualPair.swapHom_right_ne_id`.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
noncomputable def DualPair.swapHom :
    DualPair.planeDualPair.Hom DualPair.planeDualPair :=
  DualPair.autOfIso
    DualPair.planeRat DualPair.swapIsoRat

/-- The `Y`-component of `swapHom` maps `(1, 0)` to `(0, 1)`; hence `swapHom` is not an identity.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
theorem DualPair.swapHom_right_ne_id :
    DualPair.swapHom.right ≠ 𝟙 DualPair.planeRat := by
  intro hid
  -- Compare the first coordinates of the images of `(1, 0)`.
  have hcoord := congrArg (fun k : DualPair.planeRat ⟶ DualPair.planeRat =>
    k.hom.hom ![(1 : ℚ), 0] 0) hid
  change LinearEquiv.funCongrLeft ℚ ℚ
      (Equiv.swap (0 : Fin 2) 1) ![(1 : ℚ), 0] 0 = ![(1 : ℚ), 0] 0 at hcoord
  rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.swap_apply_left] at hcoord
  simp at hcoord

end Inhabitants

namespace FreeDualPair

open FreeMonoidalCategory (of)

/-- The two objects of the generating dual pair of `Fd` are distinct: `X ≠ Y`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem dualPair_left_ne_right (ψ : Flavour) :
    (dualPair ψ).left ≠ (dualPair ψ).right := by
  intro h
  rcases h with ⟨⟩

/-- Bracketings matter for the objects of `Fd`, which are binary words and not lists:
`(X ⊗ Y) ⊗ X ≠ X ⊗ (Y ⊗ X)`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem tensor_assoc_ne :
    letI L := (dualPair .monoidal).left
    letI M := (dualPair .monoidal).right
    (L ⊗ M) ⊗ L ≠ L ⊗ (M ⊗ L) := by
  intro h
  rcases h with ⟨⟩

/-- The number of letters `X` minus the number of letters `Y` in a binary word. -/
def balance :
    FreeMonoidalCategory Letter → ℤ
  | .of .x => 1
  | .of .y => -1
  | .unit => 0
  | .tensor U V => balance U + balance V

/-- The source and the target of an expression have the same balance. -/
lemma balance_eq_of_expr {ψ : Flavour} {P Q : FreeMonoidalCategory Letter}
    (e : Expr ψ P Q) : balance P = balance Q := by
  induction e
  all_goals
    (try simp only [balance] at *) <;> omega

/-- The crossing weight of an expression in a commutative ring `S`: each braiding contributes the
product of the balances of the two words it exchanges, and each inverse braiding its negative. -/
def weight (S : Type) [CommRing S]
    {φ : Flavour} : {P Q : FreeMonoidalCategory Letter} → Expr φ P Q → S
  | _, _, .β_hom _ U V => (balance U * balance V : ℤ)
  | _, _, .β_inv _ U V => -(balance U * balance V : ℤ)
  | _, _, .comp s t => weight S s + weight S t
  | _, _, .whiskerLeft _ s => weight S s
  | _, _, .whiskerRight s _ => weight S s
  | _, _, .tensor s t => weight S s + weight S t
  | _, _, _ => 0

/-- Related expressions of `FreeDualPair φ` have equal crossing weights, provided that `2 = 0` in
`S` when `φ` is symmetric. Thus `ℤ` serves for `Fd` and `Fbd`, and `ZMod 2` for `Fsd`.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
theorem weight_eq_of_rel (S : Type) [CommRing S] {φ : Flavour}
    (htwo : φ = .symmetric → (2 : S) = 0) {P Q : FreeMonoidalCategory Letter}
    {p q : Expr φ P Q} (r : Rel p q) : weight S p = weight S q := by
  induction r with
  | refl => rfl
  | symm _ ih => exact Eq.symm ih
  | trans _ _ ihl ihr => exact Eq.trans ihl ihr
  | symmetry _ hs U V =>
    -- The double braiding has weight `2 * balance U * balance V`.
    simp only [weight]
    push_cast
    linear_combination ((balance U : S) * (balance V : S)) * htwo hs
  | β_naturality_left _ s => simp [weight, balance_eq_of_expr s, add_comm]
  | β_naturality_right _ _ s => simp [weight, balance_eq_of_expr s, add_comm]
  | _ =>
    simp only [weight, balance] at * <;>
      (try push_cast at *) <;>
      first | ring1 | simp_all

/-- The double braiding `β_{X,X} ≫ β_{X,X}` in `Fbd` differs from the identity, so `Fbd` is not
symmetric.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
theorem braided_braiding_comp_braiding_ne_id : letI L := (dualPair .braided).left;
    (β_ L L).hom ≫ (β_ L L).hom ≠ 𝟙 (L ⊗ L) := by
  intro heq
  have hclass : (⟦(Expr.β_hom (φ := .braided) (by decide) (of .x) (of .x)).comp
      (.β_hom (by decide) (of .x) (of .x))⟧ : Quotient (setoidExpr _ _ _)) = ⟦Expr.id _⟧ := heq
  have hweight := weight_eq_of_rel ℤ (φ := .braided) (by decide) (Quotient.exact hclass)
  simp [weight, balance] at hweight

/-- In `Fsd` the braiding `β_{X,X}` differs from the identity, since its crossing weight is `1`
modulo 2.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
theorem symmetric_braiding_ne_id : letI L := (dualPair .symmetric).left;
    (β_ L L).hom ≠ 𝟙 (L ⊗ L) := by
  intro heq
  have hclass : (⟦Expr.β_hom (φ := .symmetric) (by decide) (of .x) (of .x)⟧ :
      Quotient (setoidExpr _ _ _)) = ⟦Expr.id _⟧ := heq
  have hweight :=
    weight_eq_of_rel (ZMod 2) (φ := .symmetric) (fun _ => by decide) (Quotient.exact hclass)
  simp [weight, balance] at hweight
  exact absurd hweight (by decide)

/-- The peak height of a binary word: reading its letters from left to right, the maximum of
`#X − #Y` over all prefixes, including the empty one. -/
def peak :
    FreeMonoidalCategory Letter → ℤ
  | .of .x => 1
  | .of .y => 0
  | .unit => 0
  | .tensor U V => max (peak U) (balance U + peak V)

/-- Both the balance of a word and `0` are bounded above by its peak height. -/
lemma balance_le_peak_and_peak_nonneg
    (W : FreeMonoidalCategory Letter) : balance W ≤ peak W ∧ 0 ≤ peak W := by
  induction W with
  | unit => simp [balance, peak]
  | of l => cases l <;> simp [balance, peak]
  | tensor U V ihU ihV =>
    simp only [balance, peak, max_def]
    split_ifs <;> omega

/-- Along an expression of `Fd`, the peak height of the binary word never increases.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
lemma peak_le_of_expr {P Q : FreeMonoidalCategory Letter}
    (e : Expr .monoidal P Q) : peak Q ≤ peak P := by
  induction e with
  | id => exact le_refl _
  | comp _ _ ihl ihr => exact le_trans ihr ihl
  -- There are no braidings in the monoidal flavour.
  | β_hom hne => exact absurd rfl hne
  | β_inv hne => exact absurd rfl hne
  | l_inv U =>
    have hU := balance_le_peak_and_peak_nonneg U
    simp only [balance, peak, max_def] at *
    split_ifs at * <;> omega
  | ρ_inv U =>
    have hU := balance_le_peak_and_peak_nonneg U
    simp only [peak, max_def] at *
    split_ifs at * <;> omega
  | whiskerRight s W ih =>
    have hs := balance_eq_of_expr s
    simp only [peak, max_def] at *
    split_ifs at * <;> omega
  | tensor s t ihs iht =>
    have hs := balance_eq_of_expr s
    simp only [peak, max_def] at *
    split_ifs at * <;> omega
  | _ =>
    simp only [balance, peak, max_def] at *
    split_ifs at * <;> omega

/-- There is no expression `I ⟶ X ⊗ Y` in `Fd`. Apart from the constraint isomorphisms, the only
generators are `e : X ⊗ Y ⟶ I` and `c : I ⟶ Y ⊗ X`; neither their inverses nor a second pairing in
the opposite order are present. A free category with such surplus generators would fail this test.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem false_of_expr_unit_x_tensor_y
    (e : Expr .monoidal .unit ((of .x).tensor (of .y))) : False := by
  have hpeak := peak_le_of_expr e
  simp [peak, balance] at hpeak

/-- For the generating dual pair `(X, Y, e, c)` of `Fd`, the set of morphisms `I ⟶ X ⊗ Y` is empty.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem isEmpty_unit_hom_left_tensor_right : IsEmpty
    (𝟙_ (FreeDualPair .monoidal) ⟶ (dualPair .monoidal).left ⊗ (dualPair .monoidal).right) := by
  refine ⟨?_⟩
  rintro ⟨s⟩
  exact false_of_expr_unit_x_tensor_y s

/-- The integral crossing weight on morphisms of `Fbd`; by `weight_eq_of_rel` it does not depend on
the representing expression. -/
def crossingWeight
    {P Q : FreeDualPair .braided} : (P ⟶ Q) → ℤ :=
  Quotient.lift (s := setoidExpr .braided P Q)
    (weight ℤ)
    (fun _ _ hrel => weight_eq_of_rel ℤ (φ := .braided) (fun hs => Flavour.noConfusion hs) hrel)

/-- The crossing weight of the braiding `β_{X,X}` of `Fbd` is `+1`: it is the positive generating
crossing. Under the opposite sign convention one would find the reverse braiding `β_{X,X}⁻¹`, of
crossing weight `−1`, and this statement would fail.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
theorem crossingWeight_braiding_left_left : crossingWeight
    (β_ (dualPair .braided).left (dualPair .braided).left).hom = 1 := by
  rfl

/-- The trough depth of a binary word: the minimum of `#X − #Y` over all its prefixes, including
the empty one. -/
def trough :
    FreeMonoidalCategory Letter → ℤ
  | .of .x => 0
  | .of .y => -1
  | .unit => 0
  | .tensor U V => min (trough U) (balance U + trough V)

/-- For every word, both its balance and `0` are bounded below by the trough depth and above by the
peak height. -/
lemma trough_le_and_le_peak
    (W : FreeMonoidalCategory Letter) :
    (trough W ≤ balance W ∧ trough W ≤ 0) ∧
      (balance W ≤ peak W ∧ 0 ≤ peak W) := by
  refine ⟨?_, balance_le_peak_and_peak_nonneg W⟩
  induction W with
  | of l => cases l <;> simp [balance, trough]
  | unit => simp [balance, trough]
  | tensor U V ihU ihV =>
    simp only [balance, trough, min_def]
    split_ifs <;> omega

/-- Along an expression of `Fd` the trough depth never goes up: it is unchanged by
`e : X ⊗ Y ⟶ I` and by the constraints, while `c : I ⟶ Y ⊗ X` may only decrease it. -/
lemma trough_le_of_expr {P Q : FreeMonoidalCategory Letter}
    (e : Expr .monoidal P Q) : trough Q ≤ trough P := by
  induction e with
  | id => exact le_refl _
  | β_hom hne | β_inv hne => exact (hne rfl).elim
  | comp _ _ ihl ihr => exact le_trans ihr ihl
  | l_hom U | ρ_hom U =>
    have hU := (trough_le_and_le_peak U).1
    simp only [balance, trough, min_def] at *
    split_ifs at * <;> omega
  | whiskerRight s | tensor s =>
    have hs := balance_eq_of_expr s
    simp only [trough, min_def] at *
    split_ifs at * <;> omega
  | _ =>
    simp only [balance, trough, min_def] at *
    split_ifs at * <;> omega

/-- Which two-letter words are linked to the unit by an expression of `FreeDualPair ψ`? There is
one `I ⟶ l ⊗ m` only when `l ⊗ m` is `Y ⊗ X`, as for the generator `c`, and one `l ⊗ m ⟶ I` only
when `l ⊗ m` is `X ⊗ Y`, as for the generator `e`; if `ψ` has braidings, the swapped words occur
too. Hence the pair `(X, Y, e, c)` of `Fd` is one-sided. This is a test of
`CategoryTheory.FreeDualPair.Expr`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem nonempty_expr_unit_tensor_iff_and_nonempty_expr_tensor_unit_iff
    (ψ : Flavour) (l m : Letter) :
    (Nonempty (Expr ψ .unit ((of l).tensor (of m))) ↔
      (l = .y ∧ m = .x) ∨
        (ψ ≠ .monoidal ∧ l = .x ∧ m = .y)) ∧
    (Nonempty (Expr ψ ((of l).tensor (of m)) .unit) ↔
      (l = .x ∧ m = .y) ∨
        (ψ ≠ .monoidal ∧ l = .y ∧ m = .x)) := by
  constructor
  · constructor
    · rintro ⟨s⟩
      have hbal := balance_eq_of_expr s
      cases l <;> cases m <;> simp [balance] at hbal ⊢
      -- what is left is `I ⟶ X ⊗ Y`, which the peak height forbids in `Fd`
      rintro rfl
      have hle := peak_le_of_expr s
      simp [peak, balance] at hle
    · rintro (⟨rfl, rfl⟩ | ⟨hψ, rfl, rfl⟩)
      exacts [⟨.coev⟩, ⟨.comp .coev (.β_hom hψ _ _)⟩]
  · constructor
    · rintro ⟨s⟩
      have hbal := balance_eq_of_expr s
      cases l <;> cases m <;> simp [balance] at hbal ⊢
      -- what is left is `Y ⊗ X ⟶ I`, which the trough depth forbids in `Fd`
      rintro rfl
      have hle := trough_le_of_expr s
      simp [trough, balance] at hle
    · rintro (⟨rfl, rfl⟩ | ⟨hψ, rfl, rfl⟩)
      exacts [⟨.ev⟩, ⟨.comp (.β_hom hψ _ _) .ev⟩]

end FreeDualPair

section Agreement

/-- For a field `K`, Mathlib's `FGModuleCat K` is the category `Vect(K)`. Every object is a
finite-dimensional `K`-vector space and every such space occurs as an object; morphisms `M ⟶ N`
correspond bijectively to `K`-linear maps `M → N`, identities and composites being those of linear
maps. The monoidal unit is `K`, and `⊗` is the tensor product over `K`, on spaces as well as on
linear maps.
Catalogue: qt-def-category-of-finite-dimensional-vector-spaces. -/
theorem fgModuleCat_agreement
    (K : Type) [Field K] :
    (∀ M : FGModuleCat K, FiniteDimensional K M) ∧
    (∀ (M : Type) [AddCommGroup M] [Module K M]
      [FiniteDimensional K M], (FGModuleCat.of K M : Type) = M) ∧
    (∀ M N : FGModuleCat K,
      Function.Bijective fun k : M ⟶ N => k.hom.hom) ∧
    (∀ M : FGModuleCat K,
      (𝟙 M : M ⟶ M).hom.hom = LinearMap.id) ∧
    (∀ (L M N : FGModuleCat K) (s : L ⟶ M) (t : M ⟶ N),
      (s ≫ t).hom.hom = t.hom.hom ∘ₗ s.hom.hom) ∧
    ((𝟙_ (FGModuleCat K) : Type) = K) ∧
    (∀ M N : FGModuleCat K,
      ((M ⊗ N : FGModuleCat K) : Type) = TensorProduct K M N) ∧
    (∀ (M M' N N' : FGModuleCat K) (s : M ⟶ N) (t : M' ⟶ N'),
      (s ⊗ₘ t).hom.hom = TensorProduct.map s.hom.hom t.hom.hom) := by
  refine ⟨fun M => inferInstance, fun M _ _ _ => rfl, ?_,
    fun _ => rfl, fun _ _ _ _ _ => rfl, rfl,
    fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  intro M N
  constructor
  · intro p q hpq
    exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext hpq)
  · intro t
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom t), rfl⟩

/-- The convention that ⸢dualizable⸣ stands for left dualizable (Pstrągowski, Remark 2.2,
Def. 1.1). Mathlib's `HasLeftDual V` holds precisely when some object `W` carries maps
`ev : V ⊗ W ⟶ 𝟙_` and `coev : 𝟙_ ⟶ W ⊗ V` which satisfy, up to unitors, the triangle equations
`(ev ⊗ 1_V) ∘ α⁻¹ ∘ (1_V ⊗ coev) = 1_V` and `(1_W ⊗ ev) ∘ α ∘ (coev ⊗ 1_W) = 1_W`. Here `W` is the
left dual, `ev = ε_ W V` and `coev = η_ W V`.
Catalogue: qt-not-convention-dualizable-means-left-dualizable. -/
theorem hasLeftDual_agreement
    {D : Type*} [Category D] [MonoidalCategory D] (V : D) :
    Nonempty (HasLeftDual V) ↔
      ∃ (W : D) (ev : V ⊗ W ⟶ 𝟙_ D) (coev : 𝟙_ D ⟶ W ⊗ V),
        V ◁ coev ≫ (α_ V W V).inv ≫ ev ▷ V = (ρ_ V).hom ≫ (λ_ V).inv ∧
        coev ▷ W ≫ (α_ W V W).hom ≫ W ◁ ev = (λ_ W).hom ≫ (ρ_ W).inv := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d⟩
    exact ⟨d.leftDual, d.exact.evaluation', d.exact.coevaluation',
      d.exact.coevaluation_evaluation', d.exact.evaluation_coevaluation'⟩
  · rintro ⟨Z, ev, coev, hV, hZ⟩
    exact ⟨{ leftDual := Z, exact := ⟨coev, ev, hV, hZ⟩ }⟩

end Agreement

section Induced

variable {D : Type*} [Category D] [MonoidalCategory D] (Q : DualPair D)

/-- The induced functor takes the value `Q.left` on the letter `X`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_obj_left : Q.inducedFunctor.obj
    (FreeDualPair.dualPair .monoidal).left = Q.left :=
  rfl

/-- The induced functor takes the value `Q.right` on the letter `Y`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_obj_right : Q.inducedFunctor.obj
    (FreeDualPair.dualPair .monoidal).right = Q.right :=
  rfl

/-- The induced functor strictly preserves the unit object.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_obj_unit : Q.inducedFunctor.obj
    (𝟙_ (FreeDualPair .monoidal)) = 𝟙_ D :=
  rfl

/-- The induced functor strictly preserves tensor products of objects.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_obj_tensor
    (U V : FreeDualPair .monoidal) :
    Q.inducedFunctor.obj (U ⊗ V) = Q.inducedFunctor.obj U ⊗ Q.inducedFunctor.obj V :=
  rfl

/-- The image of the generator `e : X ⊗ Y ⟶ I` is the evaluation belonging to `Q`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_map_evaluation : Q.inducedFunctor.map
    (ε_ (FreeDualPair.dualPair .monoidal).right (FreeDualPair.dualPair .monoidal).left) =
      ε_ Q.right Q.left :=
  rfl

/-- The image of the generator `c : I ⟶ Y ⊗ X` is the coevaluation belonging to `Q`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_map_coevaluation : Q.inducedFunctor.map
    (η_ (FreeDualPair.dualPair .monoidal).right (FreeDualPair.dualPair .monoidal).left) =
      η_ Q.right Q.left :=
  rfl

/-- Associators of `Fd` are sent to associators of `D`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_map_associator
    (U V W : FreeDualPair .monoidal) :
    Q.inducedFunctor.map (α_ U V W).hom =
      (α_ (Q.inducedFunctor.obj U) (Q.inducedFunctor.obj V) (Q.inducedFunctor.obj W)).hom :=
  rfl

/-- Left unitors of `Fd` are sent to left unitors of `D`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_map_leftUnitor
    (U : FreeDualPair .monoidal) :
    Q.inducedFunctor.map (λ_ U).hom = (λ_ (Q.inducedFunctor.obj U)).hom :=
  rfl

/-- Right unitors of `Fd` are sent to right unitors of `D`.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_map_rightUnitor
    (U : FreeDualPair .monoidal) :
    Q.inducedFunctor.map (ρ_ U).hom = (ρ_ (Q.inducedFunctor.obj U)).hom :=
  rfl

/-- The induced functor strictly preserves tensor products of morphisms.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
theorem DualPair.inducedFunctor_map_tensorHom
    {U V U' V' : FreeDualPair .monoidal} (s : U ⟶ V) (t : U' ⟶ V') :
    Q.inducedFunctor.map (s ⊗ₘ t) =
      Q.inducedFunctor.map s ⊗ₘ Q.inducedFunctor.map t := by
  obtain ⟨p⟩ := s
  obtain ⟨q⟩ := t
  rfl

/-- When `D` is braided, the functor induced on `Fbd` sends braidings to braidings.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
theorem DualPair.inducedBraidedFunctor_map_braiding
    [BraidedCategory D] (U V : FreeDualPair .braided) :
    Q.inducedBraidedFunctor.map (β_ U V).hom =
      (β_ (Q.inducedBraidedFunctor.obj U) (Q.inducedBraidedFunctor.obj V)).hom :=
  rfl

/-- When `D` is symmetric, the functor induced on `Fsd` sends braidings to braidings.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
theorem DualPair.inducedSymmetricFunctor_map_braiding
    [SymmetricCategory D] (U V : FreeDualPair .symmetric) :
    Q.inducedSymmetricFunctor.map (β_ U V).hom =
      (β_ (Q.inducedSymmetricFunctor.obj U) (Q.inducedSymmetricFunctor.obj V)).hom :=
  rfl

/-- The functor induced on `Fsd` sends `e` and `c` to the evaluation and the coevaluation
belonging to `Q`.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
theorem DualPair.inducedSymmetricFunctor_map_generators
    [SymmetricCategory D] :
    Q.inducedSymmetricFunctor.map
        (ε_ (FreeDualPair.dualPair .symmetric).right (FreeDualPair.dualPair .symmetric).left) =
          ε_ Q.right Q.left ∧
      Q.inducedSymmetricFunctor.map
        (η_ (FreeDualPair.dualPair .symmetric).right (FreeDualPair.dualPair .symmetric).left) =
          η_ Q.right Q.left :=
  ⟨rfl, rfl⟩

end Induced

end CategoryTheory
