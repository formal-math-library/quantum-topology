import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Lemmas.SSet.CommaNerveCat
import Canon.Lemmas.SSet.CompactIso

/-!
# Limits and compact objects in the terminal infinity-category

In a terminal simplicial set every object is terminal and compact, and every diagram has a limit.

## Main results

* `ComplementaryLemmas.ProLeftAdjoint.isHomTerminal_of_isTerminal`
* `ComplementaryLemmas.ProLeftAdjoint.exists_isLimitCone_of_isTerminal`
* `ComplementaryLemmas.ProLeftAdjoint.isCardinalCompact_of_isTerminal`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits SimplicialCategory

namespace ComplementaryLemmas.ProLeftAdjoint

/-- A fibre product of terminal objects is terminal. -/
noncomputable def isTerminalPullback {A B C : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B)
    (hC : IsTerminal C) (f : A ⟶ C) (g : B ⟶ C) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Y => pullback.lift (hA.from Y) (hB.from Y) (hC.hom_ext _ _))
    fun _ _ => pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A product of terminal objects is terminal. -/
def isTerminalTensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun Y => lift (hA.from Y) (hB.from Y))
    fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- The functors to a terminal object form a terminal object. -/
def isTerminalFunctions (K : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal ((ihom K).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _))
    fun _ _ => uncurry_injective (hX.hom_ext _ _)

/-- A comma object of terminal objects is terminal. -/
noncomputable def isTerminalComma {E F B : SSet.{u}} (hE : IsTerminal E) (hF : IsTerminal F)
    (hB : IsTerminal B) (p : E ⟶ B) (q : F ⟶ B) : IsTerminal (comma p q) :=
  isTerminalPullback (isTerminalFunctions _ hB) (isTerminalTensor hE hF)
    (isTerminalTensor (isTerminalFunctions _ hB) (isTerminalFunctions _ hB)) _ _

/-- The inclusion of `K` in `Δ[1] × K` at the vertex `0` is a weak equivalence. -/
theorem isWeakEquivalence_start (K : SSet.{u}) :
    IsWeakEquivalence ((Δ[0] : SSet.{u}) ◁
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) : K ⟶ Δ[1] ⊗ K)) := by
  let H : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K)) ⊗ Δ[1] ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
    lift (fst _ _ ≫ fst _ _) (lift (lift (fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _) ≫
      InitialVertex.minMap) (fst _ _ ≫ snd _ _ ≫ snd _ _))
  have hs : (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫ Δ[0] ◁ snd Δ[1] K =
      𝟙 ((Δ[0] : SSet.{u}) ⊗ K) := by
    rw [← whiskerLeft_comp, lift_snd, whiskerLeft_id]
  refine isWeakEquivalence_of_simplicialHomotopyEquiv _ (Δ[0] ◁ snd _ _)
    (InfinityCat.homotopyOfCylinder (fst _ _) (by rw [ι₀_fst, hs]) (ι₁_fst _))
    (InfinityCat.homotopyOfCylinder H ?_ ?_)
  · have e : ι₀ ≫ lift (fst ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K)) Δ[1] ≫ snd _ _ ≫ fst _ _)
        (snd _ _) = lift (snd _ _ ≫ fst _ _) (const (stdSimplex.obj₀Equiv.symm 0)) := by
      ext <;> rfl
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ (by ext; rfl))
    simp only [H, Category.assoc, lift_snd, lift_fst, reassoc_of% e,
      CommaNerveCat.lift_const_zero_minMap]
    ext
    rfl
  · have e : ι₁ ≫ lift (fst ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K)) Δ[1] ≫ snd _ _ ≫ fst _ _)
        (snd _ _) = lift (snd _ _ ≫ fst _ _) (const (stdSimplex.obj₀Equiv.symm 1)) := by
      ext <;> rfl
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ (by ext; rfl))
    simp only [H, Category.assoc, lift_snd, lift_fst, reassoc_of% e,
      CommaNerveCat.lift_const_one_minMap, Category.id_comp]

variable {X : SSet.{u}} (hX : IsTerminal X)

include hX

/-- Every object of a terminal infinity-category is terminal in it. -/
theorem isHomTerminal_of_isTerminal (v : X _⦋0⦌) : IsHomTerminal X v := fun w => by
  have h : IsTerminal (homSpace X w v) :=
    isTerminalPullback (isTerminalFunctions _ hX) stdSimplex.isTerminalObj₀
      (isTerminalTensor hX hX) _ _
  have := isIso_of_isTerminal h (isTerminalTensorUnit) (toUnit (homSpace X w v))
  exact MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u}).rlp _

/-- In a terminal infinity-category every diagram has a limit, at any given object. -/
theorem exists_isLimitCone_of_isTerminal {K : SSet.{u}} (p : K ⟶ X) (x : X _⦋0⦌) :
    ∃ c : (coneSpace p) _⦋0⦌, IsLimitCone c ∧ coneApex c = x := by
  have h : IsTerminal (coneSpace p) :=
    isTerminalPullback (isTerminalFunctions _ (isTerminalFunctions _ hX)) hX
      (isTerminalTensor (isTerminalFunctions _ (isTerminalFunctions _ hX))
        (isTerminalFunctions _ (isTerminalFunctions _ hX))) _ _
  refine ⟨(h.from X).app _ x, isHomTerminal_of_isTerminal h _, ?_⟩
  exact congrArg (fun φ : X ⟶ X => φ.app _ x) (hX.hom_ext (h.from X ≫ pullback.snd _ _) (𝟙 X))

/-- A terminal infinity-category is filtered. -/
theorem isCardinalFiltered_of_isTerminal (κ : Cardinal.{w}) : IsCardinalFiltered κ X :=
  (isCardinalFiltered_point κ).of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso hX)

/-- Every object of a terminal infinity-category is compact. -/
theorem isCardinalCompact_of_isTerminal (κ : Cardinal.{w}) (x : X _⦋0⦌) :
    IsCardinalCompact κ x := by
  intro K _ p c _ _
  have hE := isTerminalFunctions (Δ[1] : SSet.{u}) hX
  have hP := isTerminalTensor (isTerminalFunctions (Δ[0] : SSet.{u}) hX)
    (isTerminalFunctions (Δ[0] : SSet.{u}) hX)
  have : IsIso (lift (X.evVertex 0) (X.evVertex 1)) := isIso_of_isTerminal hE hP _
  have : IsIso (comma.toProd (const (X := Δ[0]) x) (coconeHomotopy c)) :=
    inferInstanceAs (IsIso (pullback.snd _ _))
  have h := (isWeakEquivalence_start K).of_iso_comp_iso
    (asIso (pullback.snd (comma.toProd (const (X := Δ[0]) x) (coconeHomotopy c))
      (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))))
    (asIso (comma.toProd (const (X := Δ[0]) x) (coconeHomotopy c))).symm
  have e : pullback.fst (comma.toProd (const (X := Δ[0]) x) (coconeHomotopy c))
      (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) = _ :=
    (IsIso.eq_comp_inv _).2 pullback.condition
  rw [e, Category.assoc]
  exact h

end ComplementaryLemmas.ProLeftAdjoint
