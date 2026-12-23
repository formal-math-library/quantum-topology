import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Coherent transformations out of a diagram with parameters

A coherent transformation out of a diagram times a simplicial set of parameters is one into the
diagram of maps out of the parameters, naturally in the source and along changes of the
indices.

## Main definitions

* `CobordismProgram.Oriented.coherentCurry`: the isomorphism.

## Main results

* `CobordismProgram.Oriented.precomp_coherentCurry`, `reindex_coherentCurry`: it is natural.
* `CobordismProgram.Oriented.kanComplex_ihom_levels`,
  `isWeakEquivalence_toUnit_ihom`: maps out of the parameters keep Kan and contractible levels.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

universe u

noncomputable section

namespace CobordismProgram.Oriented

/-- The parameters moved to the left. -/
def paramShuffle (K A B : SSet.{u}) : K ⊗ (A ⊗ B) ≅ (A ⊗ K) ⊗ B where
  hom := lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)
  inv := lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _))
  hom_inv_id := by ext <;> rfl
  inv_hom_id := by ext <;> rfl

variable {D : Type} [SmallCategory D] {F F' G G' : D ⥤ SSet.{u}} {K K' L L' : SSet.{u}}

/-- Families out of a diagram with parameters as families into maps out of the parameters. -/
def familyCurry (F G : D ⥤ SSet.{u}) (K L : SSet.{u}) :
    CoherentFamily (F ⋙ tensorRight K) G L ≃ CoherentFamily F (G ⋙ ihom K) L :=
  Equiv.piCongrRight fun n ↦ Equiv.piCongrRight fun σ ↦
    { toFun := fun f ↦ MonoidalClosed.curry ((paramShuffle K (F.obj σ.left) _).hom ≫ f)
      invFun := fun g ↦ (paramShuffle K (F.obj σ.left) _).inv ≫ MonoidalClosed.uncurry g
      left_inv := fun f ↦ by simp
      right_inv := fun g ↦ by simp }

/-- Currying the parameters keeps and reflects commuting squares. -/
theorem curry_square_iff {A A' B B' X X' : SSet.{u}} (a : A ⟶ A') (b : B' ⟶ B) (g : X' ⟶ X)
    (f' : (A' ⊗ K) ⊗ B' ⟶ X') (f : (A ⊗ K) ⊗ B ⟶ X) :
    a ▷ B' ≫ MonoidalClosed.curry ((paramShuffle K A' B').hom ≫ f') ≫ (ihom K).map g =
        A ◁ b ≫ MonoidalClosed.curry ((paramShuffle K A B).hom ≫ f) ↔
      (a ▷ K) ▷ B' ≫ f' ≫ g = (A ⊗ K) ◁ b ≫ f := by
  rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_injective.eq_iff,
    ← cancel_epi (paramShuffle K A B').hom]
  constructor <;> intro h
  · exact Eq.trans rfl (h.trans rfl)
  · exact Eq.trans rfl (h.trans rfl)

/-- Coherence is kept and reflected. -/
theorem isCoherent_familyCurry_iff (φ : CoherentFamily (F ⋙ tensorRight K) G L) :
    (familyCurry F G K L φ).IsCoherent ↔ φ.IsCoherent :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun θ ↦ forall_congr' fun σ ↦
    curry_square_iff (F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))) _ _ _ _

/-- Currying commutes with changes of the parameters of the families. -/
theorem familyCurry_comap (κ : L' ⟶ L) (φ : CoherentFamily (F ⋙ tensorRight K) G L) :
    familyCurry F G K L' (φ.comap κ) = (familyCurry F G K L φ).comap κ := by
  funext n σ
  refine Eq.trans ?_ (MonoidalClosed.curry_natural_left (F.obj σ.left ◁ (Δ[n] ◁ κ))
    ((paramShuffle K (F.obj σ.left) _).hom ≫ φ n σ))
  rfl

/-- **Coherent transformations out of a diagram with parameters** are those into the diagram of
maps out of the parameters. -/
def coherentCurry (F G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    coherentNat (F ⋙ tensorRight K) G ≅ coherentNat F (G ⋙ ihom K) :=
  NatIso.ofComponents
    (fun Δ ↦ ((familyCurry F G K (SSet.stdSimplex.obj Δ.unop)).subtypeEquiv
      fun φ ↦ (isCoherent_familyCurry_iff φ).symm).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext (familyCurry_comap _ φ.1)

/-- The isomorphism is natural in the source. -/
theorem precomp_coherentCurry (α : F' ⟶ F) (G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    coherentNat.precomp (Functor.whiskerRight α (tensorRight K)) G ≫ (coherentCurry F' G K).hom =
      (coherentCurry F G K).hom ≫ coherentNat.precomp α (G ⋙ ihom K) := by
  refine SSet.hom_ext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext ?_
  funext n σ
  refine Eq.trans ?_ (MonoidalClosed.curry_natural_left (α.app σ.left ▷ _)
    ((paramShuffle K (F.obj σ.left) _).hom ≫ φ.1 n σ))
  rfl

/-- The isomorphism is natural in the indices. -/
theorem reindex_coherentCurry {D' : Type} [SmallCategory D'] (Φ : D' ⥤ D) (F G : D ⥤ SSet.{u})
    (K : SSet.{u}) :
    coherentNat.reindex Φ (F ⋙ tensorRight K) G ≫ (coherentCurry (Φ ⋙ F) (Φ ⋙ G) K).hom =
      (coherentCurry F G K).hom ≫ coherentNat.reindex Φ F (G ⋙ ihom K) :=
  rfl

/-- Maps out of parameters into Kan levels form Kan levels. -/
theorem kanComplex_ihom_levels (hG : ∀ d, SSet.KanComplex (G.obj d)) (K : SSet.{u}) (d : D) :
    SSet.KanComplex ((G ⋙ ihom K).obj d) :=
  have := hG d
  inferInstanceAs (SSet.KanComplex ((ihom K).obj (G.obj d)))

/-- Maps into a contractible Kan complex form a contractible space. -/
theorem isWeakEquivalence_toUnit_ihom {X : SSet.{0}} [SSet.KanComplex X]
    (h : HigherCat.IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit X)) (K : SSet.{0}) :
    HigherCat.IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit ((ihom K).obj X)) := by
  have hT : Limits.IsTerminal ((ihom K).obj (𝟙_ SSet.{0})) :=
    CartesianMonoidalCategory.isTerminalTensorUnit.isTerminalObj (ihom K) _
  have : IsIso (SemiCartesianMonoidalCategory.toUnit ((ihom K).obj (𝟙_ SSet.{0}))) :=
    ⟨⟨hT.from _, hT.hom_ext _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  rw [show SemiCartesianMonoidalCategory.toUnit ((ihom K).obj X) =
      (ihom K).map (SemiCartesianMonoidalCategory.toUnit X) ≫
        SemiCartesianMonoidalCategory.toUnit _ from CartesianMonoidalCategory.toUnit_unique _ _]
  exact ((Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_ihom_map K
    ((Bridge.isWeakEquivalence_iff _).2 h))).comp (isWeakEquivalence_of_isIso _)

end CobordismProgram.Oriented
