import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces
import Canon.FurtherTheorems.TangleHypothesis.Proofs.CrossDirections

/-!
# Invertible edges of products and of two-step families

An edge of a product of two complete Segal spaces is invertible as soon as its coordinates are.  So
when a multi-simplicial space is contractible where the index in the direction `t` vanishes, an
edge in another direction is invertible as soon as its restrictions to the edges in the direction
`t` are.

## Main results

* `FurtherTheorems.TangleHypothesis.isInvertibleEdge_of_lift`
* `FurtherTheorems.TangleHypothesis.isInvertibleEdge_of_edges`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (lift toUnit)

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismProgram.Powers
open Canon.MultiSimplicialSpace

/-- Points of a product with coordinates in the same components lie in the same component. -/
theorem π₀_mk_tensor_eq {X Y : SSet.{0}} {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    SSet.π₀.mk (X := X ⊗ Y) ((x, y) : X.obj (op ⦋0⦌) × Y.obj (op ⦋0⦌)) =
      SSet.π₀.mk (X := X ⊗ Y) ((x', y') : X.obj (op ⦋0⦌) × Y.obj (op ⦋0⦌)) := by
  have h₁ := congrArg (SSet.mapπ₀ (lift (𝟙 X) (SSet.const y))) hx
  have h₂ := congrArg (SSet.mapπ₀ (lift (SSet.const x') (𝟙 Y))) hy
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁ h₂
  have e : ∀ {A B : SSet.{0}} (b : B _⦋0⦌) (a : A _⦋0⦌),
      (SSet.const (X := A) b).app (op ⦋0⦌) a = b := fun b a => by simp
  refine (Eq.trans ?_ h₁).trans (Eq.trans ?_ (h₂.trans ?_))
  · exact congrArg SSet.π₀.mk (Prod.ext rfl (e y x).symm)
  · exact congrArg SSet.π₀.mk (Prod.ext (e x' y).symm (e y x'))
  · exact congrArg SSet.π₀.mk (Prod.ext (e x' y') rfl)

/-- When a simplicial space is a product of two complete Segal spaces, an edge is invertible as
soon as its coordinates are. -/
theorem isInvertibleEdge_of_lift {L L₁ L₂ : SimplicialSpace.{0}} (F₁ : L ⟶ L₁) (F₂ : L ⟶ L₂)
    (h₁ : L₁.IsCompleteSegalSpace) (h₂ : L₂.IsCompleteSegalSpace)
    (w : ∀ a, IsWeakEquivalence (lift (F₁.app a) (F₂.app a))) (f : (L _⦋1⦌) _⦋0⦌)
    (hf₁ : L₁.IsInvertibleEdge ((F₁.app (op ⦋1⦌)).app (op ⦋0⦌) f))
    (hf₂ : L₂.IsInvertibleEdge ((F₂.app (op ⦋1⦌)).app (op ⦋0⦌) f)) : L.IsInvertibleEdge f := by
  obtain ⟨z₁, hz₁⟩ := exists_π₀_eq_degeneracy h₁ hf₁
  obtain ⟨z₂, hz₂⟩ := exists_π₀_eq_degeneracy h₂ hf₂
  obtain ⟨z₁, rfl⟩ := z₁.mk_surjective
  obtain ⟨z₂, rfl⟩ := z₂.mk_surjective
  obtain ⟨c, hc⟩ := (canon_bijective_mapπ₀ (w (op ⦋0⦌))).2 (SSet.π₀.mk (X := L₁ _⦋0⦌ ⊗ L₂ _⦋0⦌)
    ((z₁, z₂) : (L₁ _⦋0⦌).obj (op ⦋0⦌) × (L₂ _⦋0⦌).obj (op ⦋0⦌)))
  obtain ⟨z, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have key : ∀ {L' : SimplicialSpace.{0}} (F : L ⟶ L') {z' : (L' _⦋0⦌) _⦋0⦌},
      SSet.π₀.mk ((F.app (op ⦋0⦌)).app (op ⦋0⦌) z) = SSet.π₀.mk z' →
      SSet.mapπ₀ (L'.degeneracy ⦋1⦌) (SSet.π₀.mk z') =
        SSet.π₀.mk ((F.app (op ⦋1⦌)).app (op ⦋0⦌) f) →
      SSet.π₀.mk ((F.app (op ⦋1⦌)).app (op ⦋0⦌) ((L.degeneracy ⦋1⦌).app (op ⦋0⦌) z)) =
        SSet.π₀.mk ((F.app (op ⦋1⦌)).app (op ⦋0⦌) f) := fun {L'} F {z'} e e' => by
    rw [← e', ← e, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) (op ⦋0⦌)) z)
  refine isInvertibleEdge_of_π₀_eq_degeneracy (z := z) ((canon_bijective_mapπ₀ (w (op ⦋1⦌))).1 ?_)
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  exact π₀_mk_tensor_eq
    (key F₁ (((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀
      (CartesianMonoidalCategory.fst (L₁ _⦋0⦌) (L₂ _⦋0⦌))) hc)).trans (SSet.mapπ₀_mk _ _)) hz₁)
    (key F₂ (((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀
      (CartesianMonoidalCategory.snd (L₁ _⦋0⦌) (L₂ _⦋0⦌))) hc)).trans (SSet.mapπ₀_mk _ _)) hz₂)

/-- In a Segal space with a contractible space of objects the simplices are the pairs of their
front and back parts. -/
theorem isWeakEquivalence_lift_front_back {Y : SimplicialSpace.{0}} (hY : Y.IsSegalSpace)
    (h₀ : IsWeakEquivalence (toUnit (Y _⦋0⦌))) (m l : ℕ) :
    IsWeakEquivalence (lift (Y.map (SimplicialSpace.frontIncl m l).op)
      (Y.map (SimplicialSpace.backIncl m l).op)) := by
  have := hY.isKan (op ⦋0⦌)
  have := hY.isKan (op ⦋m⦌)
  have := hY.isKan (op ⦋l⦌)
  exact isWeakEquivalence_lift_of_contractible h₀ (hY.segal m l)

variable {N : ℕ} {i t : Fin N}

/-- Restriction of one direction along a map of the index in another. -/
abbrev directionRestriction (Z : MultiSimplicialSpace.{0} N) (i : Fin N) {t : Fin N}
    (k : MultiSimplex N) {a b : SimplexCategory} (g : a ⟶ b) :
    Z.direction i ((directionFunctor t k).obj b) ⟶ Z.direction i ((directionFunctor t k).obj a) :=
  Functor.whiskerRight (NatTrans.op ((directionFunctor t k ⋙ directions i).map g)) Z

/-- Restrictions compose. -/
theorem directionRestriction_comp (Z : MultiSimplicialSpace.{0} N) (k : MultiSimplex N)
    {a b c : SimplexCategory} (g : a ⟶ b) (g' : b ⟶ c) :
    directionRestriction Z i (t := t) k (g ≫ g') =
      directionRestriction Z i k g' ≫ directionRestriction Z i k g := by
  rw [directionRestriction, Functor.map_comp]
  exact NatTrans.ext (funext fun _ => Z.map_comp _ _)

/-- Let the levels with a vanishing index in one direction be contractible.  An edge in another
direction is invertible as soon as its restrictions to the edges of the first are. -/
theorem isInvertibleEdge_of_edges {Z : MultiSimplicialSpace.{0} N} (h : t ≠ i)
    (hS : ∀ l, (Z.direction t l).IsSegalSpace)
    (h₀ : ∀ l : MultiSimplex N, l t = ⦋0⦌ → IsWeakEquivalence (toUnit (Z.obj (op l))))
    (hC : ∀ l, (Z.direction i l).IsCompleteSegalSpace) (k : MultiSimplex N) (n : ℕ)
    (f : ((Z.direction i ((directionFunctor t k).obj ⦋n⦌)) _⦋1⦌) _⦋0⦌)
    (hf : ∀ g : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌,
      (Z.direction i ((directionFunctor t k).obj ⦋1⦌)).IsInvertibleEdge
        (((directionRestriction Z i k g).app (op ⦋1⦌)).app (op ⦋0⦌) f)) :
    (Z.direction i ((directionFunctor t k).obj ⦋n⦌)).IsInvertibleEdge f := by
  induction n with
  | zero =>
    have key : ∀ a : SimplexCategoryᵒᵖ, Function.Bijective (SSet.mapπ₀
        (toUnit ((Z.direction i ((directionFunctor t k).obj ⦋0⦌)).obj a))) := fun a =>
      canon_bijective_mapπ₀
        (h₀ _ ((directionFunctor_obj_of_ne h _).trans (directionFunctor_obj_self _)))
    obtain ⟨c, -⟩ := (key (op ⦋0⦌)).2 (SSet.mapπ₀ (toUnit _) (SSet.π₀.mk f))
    obtain ⟨z, rfl⟩ := c.mk_surjective
    have hs : ∀ c d : SSet.π₀ (𝟙_ SSet.{0}), c = d := fun c d => by
      obtain ⟨x, rfl⟩ := c.mk_surjective
      obtain ⟨y, rfl⟩ := d.mk_surjective
      rfl
    exact isInvertibleEdge_of_π₀_eq_degeneracy (z := z) ((key (op ⦋1⦌)).1 (hs _ _))
  | succ n ih =>
    refine isInvertibleEdge_of_lift (directionRestriction Z i k (SimplicialSpace.frontIncl n 1))
      (directionRestriction Z i k (SimplicialSpace.backIncl n 1)) (hC _) (hC _) (fun a => ?_) f
      (ih _ fun g => ?_) (hf _)
    · let Y : SimplicialSpace.{0} :=
        ((directionFunctor t k ⋙ directions i).flip.obj a.unop).op ⋙ Z
      let e : Z.direction t ((directionFunctor i k).obj a.unop) ≅ Y :=
        Functor.isoWhiskerRight (NatIso.op (crossIso k h a.unop)) Z
      have hY : Y.IsSegalSpace := isSegalSpace_of_levelwise (hS _) (F := e.hom)
        (fun b => canon_isWeakEquivalence_of_isIso (e.hom.app b)) fun b => (hC _).isKan a
      exact isWeakEquivalence_lift_front_back hY
        (h₀ _ ((directionFunctor_obj_of_ne h _).trans (directionFunctor_obj_self _))) n 1
    · have := hf (g ≫ SimplicialSpace.frontIncl n 1)
      rw [directionRestriction_comp] at this
      exact this

end FurtherTheorems.TangleHypothesis
