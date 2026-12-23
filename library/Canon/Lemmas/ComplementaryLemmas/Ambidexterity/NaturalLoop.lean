import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.CocycleLoop

/-!
# A functor with a non-trivial automorphism

The projection of `K(A, 1)` to the point is a Kan fibration, and every element `a` of `A` gives an
automorphism of the identity functor of its fibre, which is trivial only for `a = 0`.

## Main results

* `ComplementaryLemmas.NaturalLoop.exists_fibration`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial HomotopicalAlgebra
  SSet SSet.modelCategoryQuillen

namespace ComplementaryLemmas.NaturalLoop

open cocycleSpace InfinityCat.TwoCells

attribute [local instance] homCategoryQCat

variable {A : Type u} [AddCommGroup A] {K : SSet.{u}}

/-- The function on the ends of the interval that is `a` at `1` and zero at `0`. -/
def height (a : A) : (Δ[1] : SSet.{u}) _⦋0⦌ → A := fun v => if v 0 = 1 then a else 0

/-- The homotopy from a map `g` to `K(A, 1)` to itself that turns around by `a`. -/
def turn (a : A) (g : K ⟶ cocycleSpace A 1) : K ⊗ Δ[1] ⟶ cocycleSpace A 1 :=
  cocycleSpace.lift (pullCochain (fst K Δ[1] ≫ g) gen +
    pullCochain (snd K Δ[1]) (coboundary (height a))) (by
      rw [← coboundaryHom_apply, _root_.map_add, coboundaryHom_apply, coboundaryHom_apply,
        coboundary_pullCochain_gen, coboundary_pullCochain, coboundary_coboundary, zero_add]
      rfl)

/-- The value of the homotopy on an edge. -/
theorem gen_turn (a : A) (g : K ⟶ cocycleSpace A 1) (s : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :
    gen ((turn a g).app _ s) = gen (g.app _ ((fst K Δ[1]).app _ s)) +
      coboundary (height a) ((snd K Δ[1]).app _ s) :=
  congrFun (pullCochain_lift _ _) s

/-- The homotopy starts and ends at `g`. -/
theorem lift_const_turn (a : A) (g : K ⟶ cocycleSpace A 1) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 K) (SSet.const v) ≫ turn a g = g := by
  refine cocycleSpace.hom_ext (funext fun s => (gen_turn a g _).trans ?_)
  have h : coboundary (height a) ((SSet.const v : K ⟶ Δ[1]).app _ s) = 0 := by
    refine (congrFun (coboundary_pullCochain (SSet.const v) (height a)) s).symm.trans ?_
    rw [coboundary, Fin.sum_univ_two]
    simp
  exact (congrArg (gen (g.app _ s) + ·) h).trans (add_zero _)

/-- If the faces of a 2-simplex of `K(A, 1)` agree, then the tautological cocycle vanishes on
them. -/
theorem gen_eq_zero_of_faces {t : (cocycleSpace A 1) _⦋2⦌} {e : (cocycleSpace A 1) _⦋1⦌}
    (h : ∀ i, (cocycleSpace A 1).δ i t = e) : gen e = 0 := by
  have ht := congrFun (coboundary_gen (A := A) (n := 1)) t
  rw [coboundary, Fin.sum_univ_three, h, h, h] at ht
  simpa using ht

/-- The value at a vertex is an edge on which the tautological cocycle is `a`. -/
theorem gen_component_turn (a : A) (g : K ⟶ cocycleSpace A 1) (k : K _⦋0⦌) :
    gen (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ turn a g)) = a := by
  have h₀ : gen (g.app _ (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k)) = 0 :=
    gen_eq_zero_of_faces (t := g.app _ (K.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op k)) fun i =>
      (δ_naturality_apply g i _).symm.trans (congrArg (g.app _)
        (ConcreteCategory.congr_hom (K.map_comp (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op _) k).symm)
  have h₁ : coboundary (height a) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = a := by
    rw [coboundary, Fin.sum_univ_two]
    have e₀ : height a ((Δ[1] : SSet.{u}).δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = a := if_pos rfl
    have e₁ : height a ((Δ[1] : SSet.{u}).δ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = 0 :=
      if_neg zero_ne_one
    rw [e₀, e₁]
    simp
  exact (gen_turn a g _).trans ((congrArg₂ (· + ·) h₀ h₁).trans (zero_add a))

/-- **There is a Kan fibration over the point in whose fibre the identity functor has a non-trivial
automorphism.** -/
theorem exists_fibration : ∃ (C : SSet.{u}) (q : C ⟶ Δ[0]) (_ : Fibration q) (_ : InnerFibration q),
    ∀ x, ∃ ζ : 𝟙 (fiberQCat q x) ⟶ 𝟙 (fiberQCat q x), IsIso ζ ∧ ζ ≠ 𝟙 _ := by
  let C : SSet.{u} := cocycleSpace (ULift.{u} ℤ) 1
  let q : C ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from C
  have : KanComplex C := cocycleSpace.kanComplex (ULift.{u} ℤ) 1
  have hq : Fibration q := (isFibrant_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 this
  have hq' : InnerFibration q :=
    (quasicategory_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance
  refine ⟨C, q, hq, hq', fun x => ?_⟩
  let g : fiber q x ⟶ C := pullback.fst q (SSet.const x)
  let H : fiber q x ⊗ Δ[1] ⟶ fiber q x := pullback.lift (turn ⟨1⟩ g)
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hH (v) : lift (𝟙 _) (SSet.const v) ≫ H = 𝟙 _ :=
    pullback.hom_ext (by
      rw [Category.assoc, pullback.lift_fst, lift_const_turn, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨twoCell (f := 𝟙 _) (g := 𝟙 _) H (hH _) (hH _), ?_, fun h => ?_⟩
  · have : KanComplex (fiber q x) :=
      (isFibrant_iff_of_isTerminal (pullback.snd q (SSet.const x)) stdSimplex.isTerminalObj₀).2
        ((modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.pullback_snd (P := J.rlp) _ _
          ((modelCategoryQuillen.fibration_iff _).1 hq)))
    exact isIso_twoCell _ _ _ fun k => InfinityCat.isInvertibleEdge_of_kanComplex _
  · obtain ⟨σ, h₂, h₀, h₁⟩ := (twoCell_comp_twoCell_iff (f := 𝟙 (fiberQCat q x)) (g := 𝟙 _)
      (k := 𝟙 _) H H H (hH _) (hH _) (hH _) (hH _) (hH _) (hH _)).1
        (by rw [h]; exact Category.comp_id _)
    let k : (fiber q x) _⦋0⦌ := yonedaEquiv (pullback.lift (yonedaEquiv.symm (0 : C _⦋0⦌)) (𝟙 _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
    have hσ : ∀ i, (fiber q x ◁ stdSimplex.δ i) ≫ σ = H := by
      intro i
      fin_cases i
      exacts [h₀, h₁, h₂]
    refine one_ne_zero (congrArg ULift.down ((gen_component_turn ⟨1⟩ g k).symm.trans
      (gen_eq_zero_of_faces (t := yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ ≫ g)) fun i => ?_)))
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv ?_
    have e : stdSimplex.δ i ≫ lift (SSet.const k) (𝟙 Δ[2]) =
        lift (SSet.const k) (𝟙 Δ[1]) ≫ (fiber q x ◁ stdSimplex.δ i) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [reassoc_of% e, reassoc_of% (hσ i), pullback.lift_fst]

end ComplementaryLemmas.NaturalLoop
