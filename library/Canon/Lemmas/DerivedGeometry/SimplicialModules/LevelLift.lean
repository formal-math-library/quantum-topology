import Canon.DerivedGeometry.DG.OperatorCategory
import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearRegroup
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensor

/-!
# The coCartesian lift at one level

Along a map of algebras and a pointed map a tuple of semifree modules maps to the tuple of the
tensor products of the base changes over the fibres, and maps out of the tuple factor through it
in exactly one way.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.IsLevelLift`: the universal property.
* `DerivedGeometry.ModuleTuple.tensorHom`, `isLevelLift_tensorHom`.
* `DerivedGeometry.ModuleTuple.exists_levelLift`: the lifts.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleTuple

variable {k : Type v} [CommRing k] {X Y : ModuleTuple.{u} k}

/-- Maps out of the source that factor on algebras and positions factor in exactly one way. -/
def IsLevelLift (ε : X ⟶ Y) : Prop :=
  ∀ (Z : ModuleTuple.{u} k) (ψ : Y.alg ⟶ Z.alg) (β : Y.index ⟶ Z.index) (h : X ⟶ Z),
    h.algHom = ε.algHom ≫ ψ → h.indexHom = ε.indexHom ≫ β →
      ∃! χ : Y ⟶ Z, χ.algHom = ψ ∧ χ.indexHom = β ∧ ε ≫ χ = h

variable {A B : CommDGAlgCat.{u} k} (φ : A ⟶ B) {n : FinPtd.{u}}
  (P : Fin n.card → SemifreeModule A.obj) {m : FinPtd.{u}} (α : n ⟶ m)

/-- The tuple of the tensor products over the fibres. -/
noncomputable abbrev tensorTupleObj : ModuleTuple.{u} k :=
  ⟨B, m, fun j => (semifreeTensor φ.hom P (fibre α j)).toDGModule⟩

/-- The map to the tuple of the tensor products. -/
noncomputable def tensorHom :
    (⟨A, n, fun a => (P a).toDGModule⟩ : ModuleTuple.{u} k) ⟶ tensorTupleObj φ P α :=
  ⟨φ, α, fun j => semifreeTensorMap φ.hom P (fibre α j)⟩

/-- The value of the universal map on a tuple of generators is the generator. -/
theorem tensorMap_value (j : Fin m.card) (b : Gens P (fibre α j)) :
    (semifreeTensorMap φ.hom P (fibre α j)).value (genTuple (M := P) b) =
      (semifreeTensor φ.hom P (fibre α j)).gen b :=
  DGModule.Homog.ext (sum_degree_genTuple (M := P) (S := fibre α j) b)
    (semifreeTensorMap_genTuple _ _ _ b)

/-- The tensor products are a lift. -/
theorem isLevelLift_tensorHom : IsLevelLift (tensorHom φ P α) := by
  intro Z ψ β h h₁ h₂
  obtain ⟨a, γ, F⟩ := h
  obtain rfl : a = φ ≫ ψ := h₁
  obtain rfl : γ = α ≫ β := h₂
  let f₀ : ∀ j, MultilinearMap φ.hom (fun a => (P a).toDGModule) (fibre α j)
      (semifreeTensor φ.hom P (fibre α j)).toDGModule := fun j => semifreeTensorMap φ.hom P _
  choose G hG huniq using fun l => existsUnique_comp_eq (ψ := ψ.hom) (M₀ := P)
    (Y := fun j => semifreeTensor φ.hom P (fibre α j)) f₀ (fun j => Equiv.refl _)
    (tensorMap_value φ P α) (isPreimage_fibre α β l) (F l)
  refine ⟨⟨ψ, β, G⟩, ⟨rfl, rfl, ?_⟩, ?_⟩
  · refine Hom.ext rfl rfl fun l x => ?_
    have := congrArg (fun K : MultilinearMap _ _ _ _ => K.toFun x) (hG l)
    exact this
  · rintro ⟨ψ', β', G'⟩ ⟨hψ, hβ, hcomp⟩
    obtain rfl : ψ' = ψ := hψ
    obtain rfl : β' = β := hβ
    have : G' = G := funext fun l => huniq l (G' l) (MultilinearMap.ext fun x => by
      have := congrArg (fun K : Hom _ _ => (K.maps l).toFun x) hcomp
      exact this)
    subst this
    rfl

/-- A tuple of semifree modules has lifts along any map of algebras and any pointed map, with
semifree values. -/
theorem exists_levelLift (X : ModuleTuple.{u} k)
    (hX : ∀ a, ∃ P : SemifreeModule X.alg.obj, X.obj a = P.toDGModule) {B : CommDGAlgCat.{u} k}
    (φ : X.alg ⟶ B) {m : FinPtd.{u}} (α : X.index ⟶ m) :
    ∃ (N : Fin m.card → SemifreeModule B.obj)
      (ε : X ⟶ ⟨B, m, fun j => (N j).toDGModule⟩),
      ε.algHom = φ ∧ ε.indexHom = α ∧ IsLevelLift ε := by
  obtain ⟨A, n, M⟩ := X
  change A ⟶ B at φ
  change n ⟶ m at α
  choose P hP using show ∀ a : Fin n.card, ∃ P : SemifreeModule A.obj, M a = P.toDGModule from hX
  clear hX
  obtain rfl : M = fun a => (P a).toDGModule := funext hP
  exact ⟨_, tensorHom φ P α, rfl, rfl, isLevelLift_tensorHom φ P α⟩

end DerivedGeometry.ModuleTuple
