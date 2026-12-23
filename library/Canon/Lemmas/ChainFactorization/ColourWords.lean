import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.ChainFactorization.WordValues

/-!
# Morphisms of words of colours

## Main definitions and results

* `ChainFactorization.ModuleWord.letter`: the words with one letter.
* `ChainFactorization.ModuleWord.exists_keep`: each letter of a word is kept by an inert morphism to
  the word with this letter alone.
* `ChainFactorization.ModuleWord.pair`: the word `𝔞𝔪`, with its projection to the algebra colour and
  the action.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace ChainFactorization.ModuleWord

/-- A morphism of words over an inert map that multiplies nothing is inert. -/
theorem isInertEdgeOver_mk₁ {w w' : ModuleWord.{u}} (f : w ⟶ w')
    (hf : FinPtd.IsInert (ModuleFamily.indexFunctor.map f.hom))
    (i : Fin w'.obj.points.1 → Fin w.obj.points.1) (hi : ∀ j, f.hom.1.1.fibre j = [i j]) :
    IsInertEdgeOver ModuleWord.proj (ComposableArrows.mk₁ f : (nerve ModuleWord.{u}) _⦋1⦌) := by
  refine ⟨?_, (isCoCartesianEdge_nerveMap_mk₁_iff
    (ModuleFamily.IsWord.ι ⋙ ModuleFamily.indexFunctor) f).2 fun z g u hu => ?_⟩
  · exact (congrArg NFin.IsInertEdge
      (nerveMap_app_mk₁ (F := ModuleFamily.IsWord.ι ⋙ ModuleFamily.indexFunctor) f)).mpr hf
  · obtain ⟨k, ⟨hk, hk'⟩, huk⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff ModuleFamily.indexFunctor
      f.hom).1 (ModuleFamily.isCoCartesianEdge_of_fibre_singleton f.hom i hi) g.hom u hu
    exact ⟨ObjectProperty.homMk k, ⟨hk, ObjectProperty.hom_ext _ hk'⟩, fun k₁ hk₁ =>
      ObjectProperty.hom_ext _ (huk k₁.hom ⟨hk₁.1, congrArg (·.hom) hk₁.2⟩)⟩

/-- The word with one letter: the module colour if `S` is everything and the algebra colour if it is
empty. -/
def letter (S : Set (Fin 1)) : ModuleWord.{u} :=
  ⟨⟨1, leftModuleOperad.Pair.mk 1 S, id⟩, Function.bijective_id⟩

/-- The word with the module colour. -/
theorem letter_univ : letter.{u} Set.univ = ModuleWord.module :=
  ObjectProperty.FullSubcategory.ext (congrArg (fun i : Fin 1 → Fin 1 =>
    (⟨1, leftModuleOperad.Pair.mk 1 Set.univ, i⟩ : ModuleFamily.{u}))
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- The letter of the word with one letter. -/
theorem isModuleAt_letter (S : Set (Fin 1)) (a : Fin 1) :
    (letter.{u} S).obj.IsModuleAt a ↔ a ∈ S :=
  ⟨fun ⟨_, hi, h⟩ => h ▸ hi, fun h => ⟨a, h, rfl⟩⟩

/-- At a word with one letter `letterTensor` is one of the two families. -/
theorem letterTensor_letter {L : Type u} [Preorder L] [OrderBot L] (S : Set (Fin 1))
    (U : JoinFam (BelowPair L)) (φ : BelowPair L →o L) (h₁ : (0 : Fin 1) ∈ S → ∀ x, φ x = x.1.2)
    (h₂ : (0 : Fin 1) ∉ S → ∀ x, φ x = x.1.1) :
    (letterTensor L).obj ((letter S).obj, U) = (JoinFam.mapMonotone φ).obj U := by
  refine JoinFam.ext_memOr (m := U.card) (one_mul _) rfl ⊥ fun j => ?_
  have hj : (j : ℕ) < 1 * U.card := (one_mul U.card).symm ▸ j.2
  have e : (⟨j, hj⟩ : Fin (1 * U.card)) = finProdFinEquiv ((0 : Fin 1), j) :=
    Fin.ext (by simp [finProdFinEquiv])
  refine (dif_pos hj).trans (Eq.trans ?_ (dif_pos j.2).symm)
  refine (congrArg ((letterTensor L).obj ((letter S).obj, U)).mem e).trans ?_
  by_cases h : (0 : Fin 1) ∈ S
  · exact (letterTensor_module _ U ((isModuleAt_letter S 0).2 h) j).trans (h₁ h _).symm
  · exact (letterTensor_algebra _ U (fun h' => h ((isModuleAt_letter S 0).1 h')) j).trans
      (h₂ h _).symm

open Classical in
/-- Each letter of a word is kept by an inert morphism to the word with this letter alone. -/
theorem exists_keep (w : ModuleWord.{u}) (a : Fin w.obj.card) :
    ∃ (S : Set (Fin 1)) (f : w ⟶ letter S), ((0 : Fin 1) ∈ S ↔ w.obj.IsModuleAt a) ∧
      (∀ b, f.hom.1.2 b = some (0 : Fin 1) ↔ b = a) ∧
      ∃ i : Fin 1 → Fin w.obj.points.1, ∀ j, f.hom.1.1.fibre j = [i j] := by
  obtain ⟨i, rfl⟩ := w.property.2 a
  have hf : ∀ b, (if b = w.obj.index i then some (0 : Fin 1) else none) = some (0 : Fin 1) ↔
      b = w.obj.index i := fun b => by
    split_ifs with h <;> simp [h]
  refine ⟨{_j | i ∈ w.obj.points.2}, ObjectProperty.homMk
      ⟨(⟨_, ModuleFamily.isHom_keep w.obj.points i⟩,
    fun k => if k = w.obj.index i then some (0 : Fin 1) else none), fun k => ?_⟩,
      ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, hj, e⟩ => w.property.1 e ▸ hj⟩, hf, fun _ => i, fun _ => rfl⟩
  change (if w.obj.index k = w.obj.index i then some (0 : Fin 1) else none) =
    (if k = i then some _ else none).map _
  by_cases h : k = i
  · rw [if_pos h, if_pos (congrArg _ h)]
    rfl
  · rw [if_neg h, if_neg fun e => h (w.property.1 e)]
    rfl

/-- The word `𝔞𝔪`. -/
def pair : ModuleWord.{u} :=
  ⟨⟨2, leftModuleOperad.Pair.mk 2 {1}, id⟩, Function.bijective_id⟩

/-- The action `𝔞𝔪 ⟶ 𝔪`. -/
def act : pair.{u} ⟶ letter Set.univ :=
  ObjectProperty.homMk ⟨(⟨_, ModuleFamily.isHom_act⟩, fun _ => some (0 : Fin 1)), fun _ => rfl⟩

/-- The projection `𝔞𝔪 ⟶ 𝔞`. -/
def toAlgebra : pair.{u} ⟶ letter ∅ :=
  ObjectProperty.homMk ⟨(⟨_, ModuleFamily.isHom_toAlgebra⟩,
      (fun a => if a = 0 then some (0 : Fin 1) else none : Fin 2 → Option (Fin 1))),
    show ∀ _ : Fin 2, _ from Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩

/-- The projection keeps the algebra colour. -/
theorem toAlgebra_eq_some (k : Fin 2) :
    toAlgebra.{u}.hom.1.2 k = some (0 : Fin 1) ↔ k = (0 : Fin 2) := by
  change (if k = (0 : Fin 2) then some (0 : Fin 1) else none) = some (0 : Fin 1) ↔ _
  split_ifs with h <;> simp [h]

/-- A map to one point that hits it once is inert. -/
theorem isInert_of_forall_iff {m : ℕ} {f : FinPtd.of.{u} m ⟶ FinPtd.of.{u} 1} {a : Fin m}
    (hf : ∀ b : Fin m, (f : Fin m → Option (Fin 1)) b = some (0 : Fin 1) ↔ b = a) :
    FinPtd.IsInert f := fun (j : Fin 1) => by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨a, (hf a).2 rfl, fun b hb => (hf b).1 hb⟩

end ChainFactorization.ModuleWord
