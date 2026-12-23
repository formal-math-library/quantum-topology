import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.FurtherTheory.RightAdjointValue.Examples
import Canon.Lemmas.FurtherTheory.RightAdjointValue.Laws
import Canon.Lemmas.FurtherTheory.RightAdjointValue.NerveValues
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.EilenbergMacLaneSquares
import Canon.Lemmas.InfinityCat.RightAdjointValueBasic
import Canon.Lemmas.InfinityCat.RightAdjointValueNerve
import Canon.Lemmas.InfinityCat.TwoPointSpace
import Mathlib.Order.GaloisConnection.Basic

/-!
# Tests for values of a right adjoint at one object

For a monotone map `f` of preorders the values at `d` of a right adjoint of the map of nerves
are the greatest elements among the `p` with `f p ≤ d`.  So the upper adjoint of a Galois
connection gives the values, the identity has the value `d` at `d`, and a constant map to `1` in
`{0 < 1}` has no value at `0`.

For a functor of categories the values are the universal arrows: a right adjoint gives them, the
diagonal of finite sets has the value `4` alone at the pair of two-element sets, although every
arrow to this pair factors through an arrow out of the value at `8`.  In the infinity-category of
spaces the values along the map to the point are the contractible spaces.  A space `K(ZMod 2, 4)`,
whose mapping spaces are connected, has no value.  The values at every object are the same as a
right adjoint (Proposition 6.1.11), they are unique up to a contractible space of choices (6.1.9),
invariant under equivalence (6.1.7) and compatible with composition (6.1.8).
-/

namespace InfinityCat.RightAdjointValueAtSanity

universe u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

variable {P Q : Type u} [Preorder P] [Preorder Q] {f : P → Q} (hf : Monotone f) (d : Q)

/-- For a monotone map the values at `d` of a right adjoint are the greatest elements among the
`p` with `f p ≤ d`. -/
theorem isRightAdjointValueAt_nerveMap_iff (c : P) :
    IsRightAdjointValueAt (nerveMap hf.functor) (nerveEquiv.symm d) (nerveEquiv.symm c) ↔
      IsGreatest {p | f p ≤ d} c :=
  isRightAdjointValueAt_nerveMap_iff_isGreatest hf d c

/-- The upper adjoint of a Galois connection gives the values of the right adjoint. -/
theorem isRightAdjointValueAt_of_galoisConnection {g : Q → P} (h : GaloisConnection f g) :
    IsRightAdjointValueAt (nerveMap h.monotone_l.functor) (nerveEquiv.symm d)
      (nerveEquiv.symm (g d)) :=
  (isRightAdjointValueAt_nerveMap_iff _ d _).2 h.isGreatest_u

/-- In a partial order the value at `d` of a right adjoint of the identity is `d` alone. -/
theorem isRightAdjointValueAt_id_iff {R : Type u} [PartialOrder R] (a c : R) :
    IsRightAdjointValueAt (nerveMap (monotone_id (α := R)).functor) (nerveEquiv.symm a)
      (nerveEquiv.symm c) ↔ c = a :=
  (isRightAdjointValueAt_nerveMap_iff _ a c).trans
    ⟨fun h => le_antisymm h.1 (h.2 le_rfl), by rintro rfl; exact ⟨le_rfl, fun _ hp => hp⟩⟩

/-- The bottom of `{0 < 1}` is not the value at `1` of a right adjoint of the identity. -/
theorem not_isRightAdjointValueAt_id_fin_two :
    ¬ IsRightAdjointValueAt (nerveMap (monotone_id (α := Fin 2)).functor)
      (nerveEquiv.symm (1 : Fin 2)) (nerveEquiv.symm (0 : Fin 2)) :=
  fun h => absurd ((isRightAdjointValueAt_id_iff _ _).1 h) (by decide)

/-- The constant map to `1` in `{0 < 1}` has no right adjoint value at `0`. -/
theorem not_exists_isRightAdjointValueAt_const_one :
    ¬ ∃ c : Fin 2, IsRightAdjointValueAt
      (nerveMap (monotone_const (α := Fin 2) (c := (1 : Fin 2))).functor)
      (nerveEquiv.symm (0 : Fin 2)) (nerveEquiv.symm c) := by
  rintro ⟨c, h⟩
  have h1 : (1 : Fin 2) ≤ 0 := ((isRightAdjointValueAt_nerveMap_iff _ _ c).1 h).1
  exact absurd h1 (by decide)

section Category

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- For a functor of categories the values are the universal arrows from the functor to `d`. -/
theorem isRightAdjointValueAt_nerveMap_iff_bijective (F : C ⥤ D) (d : D) (c : C) :
    IsRightAdjointValueAt (nerveMap F) (nerveEquiv.symm d) (nerveEquiv.symm c) ↔
      ∃ ε : F.obj c ⟶ d, ∀ a, Function.Bijective fun g : a ⟶ c => F.map g ≫ ε :=
  FurtherTheory.RightAdjointValue.isRightAdjointValueAt_nerveMap_iff_bijective F d c

/-- A right adjoint of a functor of categories gives the values. -/
theorem isRightAdjointValueAt_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (d : D) :
    IsRightAdjointValueAt (nerveMap F) (nerveEquiv.symm d) (nerveEquiv.symm (G.obj d)) := by
  refine (isRightAdjointValueAt_nerveMap_iff_bijective F d _).2 ⟨adj.counit.app d, fun a => ?_⟩
  have h : (fun g : a ⟶ G.obj d => F.map g ≫ adj.counit.app d) = (adj.homEquiv a d).symm :=
    funext fun g => (adj.homEquiv_counit a d g).symm
  rw [h]
  exact (adj.homEquiv a d).symm.bijective

/-- A value represents the morphisms from the values of the functor to `d`. -/
theorem nonempty_equiv_of_isRightAdjointValueAt (F : C ⥤ D) (d : D) (c : C)
    (h : IsRightAdjointValueAt (nerveMap F) (nerveEquiv.symm d) (nerveEquiv.symm c)) (a : C) :
    Nonempty ((a ⟶ c) ≃ (F.obj a ⟶ d)) := by
  obtain ⟨ε, hε⟩ := (isRightAdjointValueAt_nerveMap_iff_bijective F d c).1 h
  exact ⟨Equiv.ofBijective _ (hε a)⟩

end Category

section FiniteSets

open FurtherTheory.RightAdjointValue

/-- The value at the pair of two-element sets of a right adjoint of the diagonal of finite sets is
the set with four elements alone. -/
theorem isRightAdjointValueAt_diag_iff (n : ℕ) :
    IsRightAdjointValueAt (nerveMap diag) (nerveEquiv.symm twoTwo)
      (nerveEquiv.symm (FintypeCat.Skeleton.mk n)) ↔ n = 4 := by
  constructor
  · intro h
    obtain ⟨e⟩ := nonempty_equiv_of_isRightAdjointValueAt _ _ _ h (FintypeCat.Skeleton.mk 1)
    let point : ∀ X : FintypeCat.Skeleton.{0},
        (FintypeCat.Skeleton.mk 1 ⟶ X) ≃ Fin X.len := fun X =>
      { toFun := fun g => (g ⟨⟨0, Nat.one_pos⟩⟩).down
        invFun := fun i _ => ⟨i⟩
        left_inv := fun g => funext fun x => by
          obtain rfl : x = ⟨⟨0, Nat.one_pos⟩⟩ :=
            ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
          rfl
        right_inv := fun _ => rfl }
    have := Fintype.card_congr (((point _).symm.trans e).trans ((point _).prodCongr (point _)))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  · rintro rfl
    refine (isRightAdjointValueAt_nerveMap_iff_bijective _ _ _).2 ⟨digits 4, fun a => ⟨?_,
      fun f => exists_factorisation le_rfl f⟩⟩
    intro g g' h
    funext x
    have h₁ : ((g x).down.val % 2 : ℕ) = (g' x).down.val % 2 :=
      congrArg (fun φ => (φ.1 x).down.val) h
    have h₂ : ((g x).down.val / 2 % 2 : ℕ) = (g' x).down.val / 2 % 2 :=
      congrArg (fun φ => (φ.2 x).down.val) h
    have b₁ : (g x).down.val < 4 := (g x).down.isLt
    have b₂ : (g' x).down.val < 4 := (g' x).down.isLt
    exact ULift.ext _ _ (Fin.ext (by omega))

/-- Eight elements are too many for the value, although every arrow to the pair factors through
them. -/
theorem not_isRightAdjointValueAt_diag_eight :
    ¬ IsRightAdjointValueAt (nerveMap diag) (nerveEquiv.symm twoTwo)
      (nerveEquiv.symm (FintypeCat.Skeleton.mk 8)) :=
  fun h => absurd ((isRightAdjointValueAt_diag_iff 8).1 h) (by decide)

end FiniteSets

section Spaces

/-- In spaces the contractible space with two points is a value along the map to the point. -/
theorem isRightAdjointValueAt_spaces_twoPointSpace :
    IsRightAdjointValueAt (SSet.stdSimplex.isTerminalObj₀.from SSet.infinityCategoryOfSpaces.{u})
      (stdSimplex.obj₀Equiv.symm 0) TwoPointSpace.space.{u} :=
  (isRightAdjointValueAt_iff_isHomTerminal SSet.stdSimplex.isTerminalObj₀ _ _ _).2
    TwoPointSpace.isHomTerminal_space

/-- In spaces a space with two components is not a value along the map to the point. -/
theorem not_isRightAdjointValueAt_spaces_twoComponents :
    ¬ IsRightAdjointValueAt
      (SSet.stdSimplex.isTerminalObj₀.from SSet.infinityCategoryOfSpaces.{u}) (stdSimplex.obj₀Equiv.symm 0)
      (CoherentNerve.vertexOf (EilenbergMacLaneSquares.stage (ULift.{u} (ZMod 2)) 0)) :=
  fun h => EilenbergMacLaneSquares.not_isHomTerminal_stage_zero
    ((isRightAdjointValueAt_iff_isHomTerminal SSet.stdSimplex.isTerminalObj₀ _ _ _).1 h)

/-- In spaces the value at the point of a right adjoint of the identity is determined up to
equivalence alone: the point and the contractible space with two points are different values. -/
theorem exists_two_values_id_spaces :
    ∃ x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌, x ≠ y ∧
      IsRightAdjointValueAt (𝟙 _) x x ∧ IsRightAdjointValueAt (𝟙 _) x y := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have hp := (isStronglyFinal_iff_isHomTerminal _).2 SSet.isHomTerminal_pt.{u}
  have hs := (isStronglyFinal_iff_isHomTerminal _).2 TwoPointSpace.isHomTerminal_space.{u}
  obtain ⟨e⟩ := hs.nonempty_edge SSet.pt.{u}
  exact ⟨SSet.pt.{u}, TwoPointSpace.space.{u}, TwoPointSpace.space_ne_pt.symm,
    isRightAdjointValueAt_id_self _, FurtherTheory.RightAdjointValue.of_isInvertibleEdge
      (isRightAdjointValueAt_id_self _) (hp.isInvertibleEdge hs e)⟩

/-- A space `K(ZMod 2, 4)` has connected mapping spaces and no value along the map to the point. -/
theorem not_isRightAdjointValueAt_fourCocycles
    (x : FoundationalLemmas.InfinityOperad.fourCocycles _⦋0⦌) :
    ¬ IsRightAdjointValueAt
      (SSet.stdSimplex.isTerminalObj₀.from FoundationalLemmas.InfinityOperad.fourCocycles)
      (stdSimplex.obj₀Equiv.symm 0) x :=
  fun h => FurtherTheory.RightAdjointValue.not_isHomTerminal_fourCocycles x
    ((isRightAdjointValueAt_iff_isHomTerminal SSet.stdSimplex.isTerminalObj₀ _ _ _).1 h)

end Spaces

section Laws

variable {A B C D : SSet.{u}} [Quasicategory A] [Quasicategory B] [Quasicategory C]
  [Quasicategory D] {F : C ⟶ D} {a : D _⦋0⦌}

/-- Two values are joined by an invertible edge. -/
theorem exists_isInvertibleEdge_of_values {c c' : C _⦋0⦌} (h : IsRightAdjointValueAt F a c)
    (h' : IsRightAdjointValueAt F a c') : ∃ e : Edge c c', IsInvertibleEdge e :=
  FurtherTheory.RightAdjointValue.exists_isInvertibleEdge h h'

/-- If there is a value, the terminal objects over `a` form a contractible space. -/
theorem trivialFibrations_toUnit_values {c : C _⦋0⦌} (h : IsRightAdjointValueAt F a c) :
    trivialFibrations (SemiCartesianMonoidalCategory.toUnit
      (SSet.fullSubcomplex (overObjects F a) (SSet.IsHomTerminal (overObjects F a)) : SSet.{u})) :=
  FurtherTheory.RightAdjointValue.trivialFibrations_toUnit_values h

/-- An object equivalent to a value is a value. -/
theorem isRightAdjointValueAt_of_isInvertibleEdge {c c' : C _⦋0⦌}
    (h : IsRightAdjointValueAt F a c) {e : Edge c c'} (he : IsInvertibleEdge e) :
    IsRightAdjointValueAt F a c' :=
  FurtherTheory.RightAdjointValue.of_isInvertibleEdge h he

/-- The values of a composite are the values of values. -/
theorem isRightAdjointValueAt_comp {f : A ⟶ B} {p : B ⟶ D} {e : B _⦋0⦌} {c : A _⦋0⦌}
    (hc : IsRightAdjointValueAt f e c) (he : IsRightAdjointValueAt p a e) :
    IsRightAdjointValueAt (f ≫ p) a c :=
  FurtherTheory.RightAdjointValue.comp hc he

/-- A functor of infinity-categories has a value at every object exactly when it has a right
adjoint (Proposition 6.1.11). -/
theorem forall_exists_isRightAdjointValueAt_iff {X Y : SSet.QCat.{u}} (G : X ⟶ Y) :
    (∀ y, ∃ x, IsRightAdjointValueAt G.hom y x) ↔
      ∃ R : Y ⟶ X, Nonempty (InfinityCat.Adjunction G R) := by
  have : Quasicategory X.obj := X.property
  have : Quasicategory Y.obj := Y.property
  constructor
  · intro h
    refine exists_adjunction_of_overObjects G fun y => ?_
    obtain ⟨x, v, hv, -⟩ := h y
    have := quasicategory_overObjects G.hom y
    exact ⟨v, (isStronglyFinal_iff_isHomTerminal v).2 hv⟩
  · rintro ⟨R, ⟨adj⟩⟩ y
    obtain ⟨v, hv⟩ := adj.exists_isStronglyFinal_overObjects y
    have := quasicategory_overObjects G.hom y
    exact ⟨_, v, (isStronglyFinal_iff_isHomTerminal v).1 hv, rfl⟩

end Laws

end

end InfinityCat.RightAdjointValueAtSanity
