import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra

universe u

noncomputable section

namespace SSet.WideningAssociativeAlgebra

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

/-- `K = {0, 1}`: the discrete simplicial set on two points (in each degree the set `Bool`, every
face and degeneracy the identity). -/
abbrev boolK : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- Every edge of `X × K` is coCartesian over the projection `X × K → X`: a left horn in `X × K`
takes one value in `K` (every face of the horn meets its vertex `0`), so it extends over any
simplex of `X` by that constant value. -/
theorem isCocartesianEdge_fst (X : SSet.{u}) (e : (X ⊗ boolK.{u}) _⦋1⦌) :
    IsCocartesianEdge (fst X boolK.{u}) e := by
  intro n σ τ _ sq
  have hb : σ ≫ snd X boolK.{u} =
      const ((σ ≫ snd X boolK.{u}).app _ (horn.const n 0 0 (op ⦋0⦌))) := by
    apply horn.hom_ext
    intro j hj
    have hv : (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
        (horn.face 0 j hj) = horn.const n 0 0 (op ⦋0⦌) := by
      apply Subtype.ext
      ext i : 1
      fin_cases i
      exact Fin.succAbove_ne_zero_zero hj
    rw [← hv, NatTrans.naturality_apply]
    rfl
  refine ⟨⟨{ l := lift τ (const ((σ ≫ snd X boolK.{u}).app _ (horn.const n 0 0 (op ⦋0⦌)))),
              fac_left := ?_,
              fac_right := lift_fst _ _ }⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    exact sq.w.symm
  · rw [Category.assoc, lift_snd, comp_const]
    exact hb.symm

/-- The projection `N(Fin∗) × K → N(Fin∗)` is no ∞-operad: clause (3) of
`SSet.IsInfinityOperad` at `n = 2`, for the colours `(⟨1⟩, 0)` and `(⟨1⟩, 1)`, asks for a vertex
with edges to both, and no edge of `N(Fin∗) × K` changes its `K`-coordinate. -/
theorem not_isInfinityOperad_fst : ¬ IsInfinityOperad (fst finPointedNerve.{u} boolK.{u}) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x, e, -, he⟩ := h 2
    (fun i => ((finStarVertex 1, ULift.up (decide (i = 1))) :
      (finPointedNerve.{u} ⊗ boolK.{u}) _⦋0⦌)) (fun _ => rfl)
  have key : ∀ i : Fin 2, (x.2 : ULift.{u} Bool) = ULift.up (decide (i = 1)) := fun i => by
    rw [← (he i).1]
    exact congrArg Prod.snd (he i).2.1
  exact absurd (congrArg ULift.down ((key 0).symm.trans (key 1))) (by decide)

/-- The associative algebra `A = (assProj, 0) : N(Assoc^⊗) → N(Fin∗) × K`. -/
abbrev algebraZero : assNerve.{u} ⟶ finPointedNerve.{u} ⊗ boolK.{u} :=
  lift assProj (const (ULift.up false))

/-- `A = (assProj, 0)` is an associative algebra object (`SSet.IsAssociativeAlgebra`) of
`fst : N(Fin∗) × K → N(Fin∗)`: it lies over `N(Fin∗)`, and carries inert edges to edges over
inert maps, which are `fst`-coCartesian as every edge is. -/
theorem isAssociativeAlgebra_algebraZero :
    IsAssociativeAlgebra (fst finPointedNerve.{u} boolK.{u}) algebraZero.{u} :=
  ⟨lift_fst _ _, fun _ he => ⟨he.1, isCocartesianEdge_fst _ _⟩⟩

/-- The widening, both facts at one instance: `A = (assProj, 0)` is an associative algebra
object of `fst : N(Fin∗) × K → N(Fin∗)`, and `fst` is no ∞-operad, a fortiori no symmetric
monoidal ∞-category. -/
theorem isAssociativeAlgebra_fst_wider :
    IsAssociativeAlgebra (fst finPointedNerve.{u} boolK.{u}) algebraZero.{u} ∧
      ¬ IsInfinityOperad (fst finPointedNerve.{u} boolK.{u}) ∧
      ¬ IsSymmetricMonoidalInfinityCategory (fst finPointedNerve.{u} boolK.{u}) :=
  ⟨isAssociativeAlgebra_algebraZero, not_isInfinityOperad_fst,
    fun h => not_isInfinityOperad_fst h.2⟩

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` lying over `S`
(`F ≫ q = f`). -/
def vertexOfHom {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor named by the vertex `vertexOfHom F` of `Fun_S(A, C)` is `F` itself. -/
theorem toHom_vertexOfHom {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- `A = (assProj, 0)` is a vertex of `Alg_E₁(C)` (`SSet.algE₁`) for
`q = fst : N(Fin∗) × K → N(Fin∗)`. -/
def algebraZeroVertex : (algE₁ (fst finPointedNerve.{u} boolK.{u})) _⦋0⦌ :=
  ⟨vertexOfHom algebraZero (lift_fst _ _), fun f => by
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply]
    show IsAssociativeAlgebra _
      (relativeFunctorSpace.toHom (vertexOfHom algebraZero.{u} (lift_fst _ _)))
    rw [toHom_vertexOfHom]
    exact isAssociativeAlgebra_algebraZero⟩

/-- The printed case back: `𝟙 : N(Fin∗) → N(Fin∗)` (the commutative ∞-operad) is a symmetric
monoidal ∞-category, and `assProj : N(Assoc^⊗) → N(Fin∗)` is an associative algebra object in it. -/
theorem isAssociativeAlgebra_comm :
    IsSymmetricMonoidalInfinityCategory (𝟙 finPointedNerve.{u}) ∧
      IsAssociativeAlgebra (𝟙 finPointedNerve.{u}) assProj.{u} := by
  have hid : ∀ e : finPointedNerve.{u} _⦋1⦌, IsCocartesianEdge (𝟙 finPointedNerve.{u}) e :=
    fun _ _ _ τ _ sq =>
      ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩
  refine ⟨⟨⟨MorphismProperty.id_mem _ _, fun _ g hg => ⟨g, hg, rfl, hid g⟩⟩,
    MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, hid g⟩, ?_, ?_⟩,
    Category.comp_id _, fun _ he => ⟨he.1, hid _⟩⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa using h₀, by simp,
      fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl, hid _⟩⟩

end SSet.WideningAssociativeAlgebra
