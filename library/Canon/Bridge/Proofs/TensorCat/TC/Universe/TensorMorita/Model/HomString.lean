import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellFunctorEnds

/-!
# Strings of icons under restriction

The string of an icon between morphisms of level diagrams restricts, along a map of subsets and a
map of points, to that of the restricted icon.

See more: Lack, *Icons*.
-/

universe w

noncomputable section

open CategoryTheory

namespace Canon.LevelCondition

variable {k : Type w} [Field k] {C : LevelCondition k} {m m' : ℕ} {P Q : Type} [Preorder P]
  [Preorder Q]

/-- Equal icons between equal strings give equal morphisms of strings. -/
theorem heq_stringIncl_map_congr {R : Type} [Preorder R] {V V' : R → C.Obj m P} (hV : V = V')
    {x y : C.StringsWith V} {x' y' : C.StringsWith V'} (hx : HEq x x') (hy : HEq y y')
    {η : x ⟶ y} {η' : x' ⟶ y'} (h : HEq η η') :
    HEq ((C.stringIncl V).map η) ((C.stringIncl V').map η') := by
  subst hV
  cases eq_of_heq hx
  cases eq_of_heq hy
  cases eq_of_heq h
  rfl

/-- The restriction of the string of an icon is the string of the restricted icon. -/
theorem restrictStrings_homString_map {L L' : C.Obj m P} {F G : LevelHom L.1 L'.1} (η : F ⟶ G)
    (φ : ColourMap m' m) (f : Q →o P) :
    HEq ((restrictStrings φ f OrderHom.id).map ((homString L L').map η))
      ((homString (L.pullback φ f) (L'.pullback φ f)).map
        ((LevelHom.pullbackFunctor φ f).map η)) := by
  have hV : (fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).pullback φ f) =
      ![L.pullback φ f, L'.pullback φ f] := by
    funext β
    fin_cases β <;> rfl
  have hW : (fun β : Fin 2 ↦ (((![L, L'] : Fin 2 → C.Obj m P) β).pullback φ f).1) =
      fun β ↦ ((![L.pullback φ f, L'.pullback φ f] : Fin 2 → C.Obj m' Q) β).1 :=
    congrArg (fun V β ↦ (V β).1) hV
  have hx : ∀ F : LevelHom L.1 L'.1, HEq
      ((LevelString.ofHom (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).1) F).pullback
        φ f OrderHom.id)
      (LevelString.ofHom
        (W := fun β : Fin 2 ↦ ((![L.pullback φ f, L'.pullback φ f] : Fin 2 → C.Obj m' Q) β).1)
        (F.pullback φ f)) := fun F ↦
    (heq_of_eq (LevelString.ofHom_pullback _ φ f)).trans (LevelString.heq_ofHom hW HEq.rfl)
  exact heq_stringIncl_map_congr hV (hx F) (hx G) (LevelString.heq_of_app hW (hx F) (hx G)
    fun {β γ} h ↦ by
      fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide))
      all_goals exact HEq.rfl)

/-- Strings of equal icons between equal morphisms are equal. -/
theorem homString_map_congr {L₀ L₁ L₀' L₁' : C.Obj m P} (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {F G : LevelHom L₀.1 L₁.1} {F' G' : LevelHom L₀'.1 L₁'.1} (hF : HEq F F') (hG : HEq G G')
    {η : F ⟶ G} {η' : F' ⟶ G'} (hη : HEq η η') :
    HEq ((homString L₀ L₁).map η) ((homString L₀' L₁').map η') := by
  subst h₀ h₁
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hη
  rfl

end Canon.LevelCondition

end
