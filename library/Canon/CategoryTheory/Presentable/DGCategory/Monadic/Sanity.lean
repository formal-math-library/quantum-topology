import Canon.CategoryTheory.Monoidal.Symmetric.Lax.Sanity
import Canon.CategoryTheory.Presentable.DGCategory.Monadic
import Canon.CategoryTheory.Presentable.DGCategory.Monadic.Witnesses.ImageSquares
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.SquaresHomotopy
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.Subsingleton
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.VerticalIdentities

/-!
# Tests for the universal adjointable (∞,2)-category

* `exists_equivalence`, `exists_of_equivalence`: it is unique up to equivalence, and every
  Joyal–Reedy fibrant (∞,2)-category equivalent to it is one.
* `exists_poset`: a partially ordered set `Q` is its own universal adjointable (∞,2)-category for
  the class of identities.
* `exists_unit_counit`, `exists_triangle`: the reversed arrow of a 1-morphism `c` in `C` is left
  adjoint to `c`.
* `isEmpty_obj`: it has no objects if `S` has none.
-/

namespace ComplementaryLemmas.UniversalAdjointableTests

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SimplicialObject TwoCategory

variable {P : TwoCatPair.{u}} {hP : P.S.obj.IsJoyalReedyFibrant}

/-- A homotopy of maps may be followed by a map. -/
theorem homotopic_comp_right {J : Type} [SmallCategory J] {F G G' : J ⥤ SSet.{u}} {f g : F ⟶ G}
    (h : Homotopic f g) (r : G ⟶ G') : Homotopic (f ≫ r) (g ≫ r) := by
  induction h with
  | rel f g h =>
    obtain ⟨H, hH⟩ := h
    exact .rel _ _ ⟨H ≫ Functor.whiskerRight r _,
      fun j => ⟨congrArg (· ≫ r.app j) (hH j).1, congrArg (· ≫ r.app j) (hH j).2⟩⟩
  | refl f => exact .refl _
  | symm f g _ h => exact .symm _ _ h
  | trans f g k _ _ h h' => exact .trans _ _ _ h h'

/-- Uniqueness: two universal adjointable (∞,2)-categories of the same pair are equivalent, by a
functor that is compatible with the two units. -/
theorem exists_equivalence (U U' : UniversalAdjointable P hP) :
    ∃ (φ : U.obj.obj ⟶ U'.obj.obj) (ψ : U'.obj.obj ⟶ U.obj.obj),
      Homotopic (U.unit ≫ squares.map φ) U'.unit ∧
        Homotopic (J := SimplexCategoryᵒᵖ) (φ ≫ ψ) (𝟙 _) ∧
          Homotopic (J := SimplexCategoryᵒᵖ) (ψ ≫ φ) (𝟙 _) := by
  obtain ⟨φ, hφ⟩ := U.exists_map U'.obj U'.isJoyalReedyFibrant U'.unit
  obtain ⟨ψ, hψ⟩ := U'.exists_map U.obj U.isJoyalReedyFibrant U.unit
  refine ⟨φ, ψ, hφ, U.homotopic _ U.isJoyalReedyFibrant _ _ ?_,
    U'.homotopic _ U'.isJoyalReedyFibrant _ _ ?_⟩
  · rw [squares.map_comp, squares.map_id, Category.comp_id, ← Category.assoc]
    exact .trans _ _ _ (homotopic_comp_right hφ _) hψ
  · rw [squares.map_comp, squares.map_id, Category.comp_id, ← Category.assoc]
    exact .trans _ _ _ (homotopic_comp_right hψ _) hφ

/-- Invariance: a Joyal–Reedy fibrant (∞,2)-category that is equivalent to a universal adjointable
one is universal adjointable as well. -/
theorem exists_of_equivalence (U : UniversalAdjointable P hP) (T : InfinityTwoCat.{u})
    (hT : T.obj.IsJoyalReedyFibrant) (φ : U.obj.obj ⟶ T.obj) (ψ : T.obj ⟶ U.obj.obj)
    (hφ : Homotopic (J := SimplexCategoryᵒᵖ) (φ ≫ ψ) (𝟙 _))
    (hψ : Homotopic (J := SimplexCategoryᵒᵖ) (ψ ≫ φ) (𝟙 _)) :
    ∃ U' : UniversalAdjointable P hP, U'.obj = T := by
  refine ⟨⟨T, hT, U.unit ≫ squares.map φ, fun T' hT' v => ?_, fun T' hT' χ χ' h => ?_⟩, rfl⟩
  · obtain ⟨χ, hχ⟩ := U.exists_map T' hT' v
    refine ⟨ψ ≫ χ, .trans _ _ _ ?_ hχ⟩
    rw [Category.assoc, ← squares.map_comp, ← Category.assoc]
    refine .trans _ _ _ ((homotopic_comp_right hφ χ).squares.comp_left U.unit) ?_
    rw [Category.id_comp]
    exact .refl _
  · rw [Category.assoc, Category.assoc, ← squares.map_comp, ← squares.map_comp] at h
    have h₁ := (U.homotopic T' hT' _ _ h).comp_left ψ
    have h₂ (χ : T.obj ⟶ T'.obj) : Homotopic (J := SimplexCategoryᵒᵖ) (ψ ≫ φ ≫ χ) χ := by
      have := homotopic_comp_right hψ χ
      rwa [Category.assoc, Category.id_comp] at this
    exact .trans _ _ _ (.symm _ _ (h₂ χ)) (.trans _ _ _ h₁ (h₂ χ'))

section Poset

open SymmetricMonoidalLax.Sanity

variable (Q : Type u) [PartialOrder Q]

/-- A partially ordered set as an (∞,2)-category with the class of its identities. -/
def posetPair : TwoCatPair.{u} where
  S := ⟨levelwiseDiscrete (chains Q), isInfinityTwoCategory_levelwiseDiscrete_chains Q⟩
  adm := fun α : Fin (1 + 1) →o Q => α 0 = α 1
  adm_of_isInvertiblePoint α h := eq_of_isInvertiblePoint_chains Q α h
  adm_comp σ h h' := h.trans h'
  adm_of_vertexIso α β h h' := by
    have : α = β := eq_of_vertexIso_discrete h
    rwa [← this]

/-- Example: a partially ordered set `Q` is its own universal adjointable (∞,2)-category for the
class of identities. -/
theorem exists_poset : ∃ U : UniversalAdjointable (posetPair Q)
    (levelwiseDiscrete_isJoyalReedyFibrant (chains Q)), U.obj = (posetPair Q).S := by
  let r := pairSquaresIso (X := chains Q) (adm := (posetPair Q).adm) (fun _ => rfl)
    (fun α h => OrderHom.ext _ _ (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact h))
    (fun n x y h => OrderHom.ext _ _ (funext fun i =>
      congrArg (fun c : Fin (0 + 1) →o Q => c 0) (h i)))
  exact ⟨⟨(posetPair Q).S, levelwiseDiscrete_isJoyalReedyFibrant (chains Q),
    r.inv ≫ constantSquares (chains Q),
    fun T _ v => (exists_map_of_iso r v).imp fun φ h => (congrArg (Homotopic _) h).mp (.refl _),
    fun T _ φ ψ h => homotopic_of_iso r φ ψ h⟩, rfl⟩

end Poset

section Adjunction

variable (U : UniversalAdjointable P hP) {c : (P.S.obj _⦋1⦌) _⦋0⦌} (hc : P.adm c)

/-- The square in `S^R_C` with `c` as upper side, its reversed arrow as right side, and identities
as left and lower sides. -/
noncomputable def counitSquare : ((squares.obj U.obj.obj).obj (op ⦋1⦌, op ⦋1⦌)) _⦋0⦌ :=
  imageSquare (k := ⦋1⦌) (OrderHom.fst ⊓ OrderHom.snd) c
    (fun r s _ => adm_map P hc (gridIndex (OrderHom.fst ⊓ OrderHom.snd) r s)) U

/-- The square in `S^R_C` with `c` as lower side, its reversed arrow as left side, and identities as
upper and right sides. -/
noncomputable def unitSquare : ((squares.obj U.obj.obj).obj (op ⦋1⦌, op ⦋1⦌)) _⦋0⦌ :=
  imageSquare (k := ⦋1⦌) (OrderHom.fst ⊔ OrderHom.snd) c
    (fun r s _ => adm_map P hc (gridIndex (OrderHom.fst ⊔ OrderHom.snd) r s)) U

/-- Adjoints: there are 2-morphisms from `c` and then its reversed arrow `β` to the identity, and
from the identity to `β` and then `c`, as for a left adjoint `β` of `c`. -/
theorem exists_unit_counit :
    (∃ h h', IsComposite U.obj.obj (image U c) (reversed U hc) h ∧
      IsComposite U.obj.obj ((U.obj.obj.σ 0).app _ (imageObj U c 0))
        ((U.obj.obj.σ 0).app _ (imageObj U c 0)) h' ∧ HasCell U.obj.obj h h') ∧
    ∃ h h', IsComposite U.obj.obj ((U.obj.obj.σ 0).app _ (imageObj U c 1))
        ((U.obj.obj.σ 0).app _ (imageObj U c 1)) h ∧
      IsComposite U.obj.obj (reversed U hc) (image U c) h' ∧ HasCell U.obj.obj h h' := by
  have hs (r : ⦋1⦌ ⟶ ⦋0⦌) (s : ⦋1⦌ ⟶ ⦋1⦌) (h : s.toOrderHom 0 = s.toOrderHom 1) :=
    adm_map_of_eq P (gridIndex OrderHom.snd r s) h c
  have hf (r : ⦋1⦌ ⟶ ⦋1⦌) (s : ⦋1⦌ ⟶ ⦋0⦌) (_ : s.toOrderHom 0 = s.toOrderHom 1) :=
    adm_map P hc (gridIndex OrderHom.fst r s)
  have hi (m n : SimplexCategory) (i : Fin 2) (r : ⦋1⦌ ⟶ m) (s : ⦋1⦌ ⟶ n)
      (_ : s.toOrderHom 0 = s.toOrderHom 1) :=
    adm_map_of_eq P (gridIndex (OrderHom.const _ i) r s) rfl c
  constructor
  · have h := exists_hasCell (counitSquare U hc)
    unfold counitSquare at h
    rw [squareValue_map_imageSquare (g := OrderHom.snd) (hg := by ext i; fin_cases i <;> rfl)
        (hv' := hs),
      squareValue_map_imageSquare (g := OrderHom.fst) (hg := by ext i; fin_cases i <;> rfl)
        (hv' := hf),
      squareValue_map_imageSquare (g := OrderHom.const _ 0) (hg := by ext i; fin_cases i <;> rfl)
        (hv' := hi _ _ 0),
      squareValue_map_imageSquare (g := OrderHom.const _ 0) (hg := by ext i; fin_cases i <;> rfl)
        (hv' := hi _ _ 0), squareValue_const, squareValue_const] at h
    exact h
  · have h := exists_hasCell (unitSquare U hc)
    unfold unitSquare at h
    rw [squareValue_map_imageSquare (g := OrderHom.const _ 1) (hg := by ext i; fin_cases i <;> rfl)
        (hv' := hi _ _ 1),
      squareValue_map_imageSquare (g := OrderHom.const _ 1) (hg := by ext i; fin_cases i <;> rfl)
        (hv' := hi _ _ 1),
      squareValue_map_imageSquare (g := OrderHom.fst) (hg := by ext i; fin_cases i <;> rfl)
        (hv' := hf),
      squareValue_map_imageSquare (g := OrderHom.snd) (hg := by ext i; fin_cases i <;> rfl)
        (hv' := hs), squareValue_const, squareValue_const] at h
    exact h

/-- The map from a grid to `{0, 1}` with value `1` from the second diagonal on. -/
def diagonal (m n : ℕ) : Fin (m + 1) × Fin (n + 1) →o Fin 2 :=
  ⟨fun i => if 2 ≤ i.1.val + i.2.val then 1 else 0, fun i j h => by
    dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (h₁.trans (add_le_add h.1 h.2)) h₂
    · exact Fin.zero_le _
    · exact le_rfl⟩

/-- The triangle identities: side by side, the two squares make up the identity square of `c`, and
one above the other, that of its reversed arrow. -/
theorem exists_triangle :
    (∃ τ : ((squares.obj U.obj.obj).obj (op ⦋1⦌, op ⦋2⦌)) _⦋0⦌,
      subsquare τ (𝟙 _) (SimplexCategory.δ 2) = counitSquare U hc ∧
      subsquare τ (𝟙 _) (SimplexCategory.δ 0) = unitSquare U hc ∧
      subsquare τ (𝟙 _) (SimplexCategory.δ 1) =
        subsquare (horizontalSquare U c) (SimplexCategory.σ 0) (𝟙 _)) ∧
    ∃ τ : ((squares.obj U.obj.obj).obj (op ⦋2⦌, op ⦋1⦌)) _⦋0⦌,
      subsquare τ (SimplexCategory.δ 2) (𝟙 _) = unitSquare U hc ∧
      subsquare τ (SimplexCategory.δ 0) (𝟙 _) = counitSquare U hc ∧
      subsquare τ (SimplexCategory.δ 1) (𝟙 _) =
        subsquare (verticalSquare U hc) (𝟙 _) (SimplexCategory.σ 0) := by
  have hd (m n : ℕ) (r : ⦋1⦌ ⟶ ⦋m⦌) (s : ⦋1⦌ ⟶ ⦋n⦌) (_ : s.toOrderHom 0 = s.toOrderHom 1) :=
    adm_map P hc (gridIndex (diagonal m n) r s)
  have hs (r s : ⦋1⦌ ⟶ ⦋1⦌) (h : s.toOrderHom 0 = s.toOrderHom 1) :=
    adm_map_of_eq P (gridIndex OrderHom.snd r s) h c
  have hf (r s : ⦋1⦌ ⟶ ⦋1⦌) (_ : s.toOrderHom 0 = s.toOrderHom 1) :=
    adm_map P hc (gridIndex OrderHom.fst r s)
  refine ⟨⟨imageSquare (k := ⦋1⦌) (diagonal 1 2) c (hd 1 2) U, ?_, ?_, ?_⟩,
    imageSquare (k := ⦋1⦌) (diagonal 2 1) c (hd 2 1) U, ?_, ?_, ?_⟩
  · exact subsquare_imageSquare _ _ _ _ _ _ (by ext i; fin_cases i <;> rfl) _
  · exact subsquare_imageSquare _ _ _ _ _ _ (by ext i; fin_cases i <;> rfl) _
  · exact (subsquare_imageSquare _ _ _ _ _ _ (by ext i; fin_cases i <;> rfl) hs).trans
      (subsquare_imageSquare _ _ _ _ _ _ (by ext i; fin_cases i <;> rfl) hs).symm
  · exact subsquare_imageSquare _ _ _ _ _ _ (by ext i; fin_cases i <;> rfl) _
  · exact subsquare_imageSquare _ _ _ _ _ _ (by ext i; fin_cases i <;> rfl) _
  · exact (subsquare_imageSquare _ _ _ _ _ _ (by ext i; fin_cases i <;> rfl) hf).trans
      (subsquare_imageSquare _ _ _ _ _ _ (by ext i; fin_cases i <;> rfl) hf).symm

end Adjunction

/-- There are no squares in an (∞,2)-category without objects. -/
theorem isEmpty_pairSquares (S : SimplicialObject SSet.{u}) (adm : (S _⦋1⦌) _⦋0⦌ → Prop)
    (h : IsEmpty ((S _⦋0⦌) _⦋0⦌)) (d : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
    (k : SimplexCategoryᵒᵖ) : IsEmpty (((pairSquares S adm).obj d).obj k) := by
  obtain ⟨m, n⟩ := d
  refine ⟨fun σ => h.elim ((squareValue S
    ((GraySimplex.vertical m.unop n.unop 0 0).restrict (SimplexCategory.δ 0))).app (op ⦋0⦌) ?_)⟩
  exact (((pairSquares S adm).obj (m, n)).map (SimplexCategory.const ⦋0⦌ k.unop 0).op σ).1

/-- Value: if `S` has no objects, then neither has its universal adjointable (∞,2)-category. -/
theorem isEmpty_obj (P : TwoCatPair.{u}) (hP : P.S.obj.IsJoyalReedyFibrant)
    (h : IsEmpty ((P.S.obj _⦋0⦌) _⦋0⦌)) (U : UniversalAdjointable P hP) :
    IsEmpty ((U.obj.obj _⦋0⦌) _⦋0⦌) := by
  have hT : ∀ p q, Subsingleton (((discrete
      ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1})).obj p).obj q) :=
    fun _ _ => inferInstanceAs (Subsingleton PEmpty)
  have hE (d : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) (k : SimplexCategoryᵒᵖ) :
      IsEmpty ((((vertOpFunctor SSet.{u}).obj
        (pairSquares (twoOpFunctor.obj P.S.obj) P.adm)).obj d).obj k) :=
    isEmpty_pairSquares (twoOpFunctor.obj P.S.obj) P.adm h (SimplexCategory.rev.op.obj d.1, d.2) k
  obtain ⟨φ, -⟩ := U.exists_map ⟨_, isInfinityTwoCategory_of_subsingleton hT⟩
    (isJoyalReedyFibrant_of_subsingleton hT)
    { app d := { app k := TypeCat.ofHom fun σ => (hE d k).elim σ
                 naturality k k' f := by
                   ext σ
                   exact (hE d k).elim σ }
      naturality d d' f := by
        ext k σ
        exact (hE d k).elim σ }
  exact ⟨fun x => PEmpty.elim ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)⟩

end ComplementaryLemmas.UniversalAdjointableTests
