/-
Still squares of members as relations between the morphisms of one family and their cells.
-/
import Canon.FusionFieldTheory.Proofs.Extension.StillBoundary
import Canon.FusionFieldTheory.Proofs.Extension.ExchangeTransfer
import Canon.FusionFieldTheory.Proofs.Extension.EquivalenceArrows
import Canon.FusionFieldTheory.Proofs.Extension.RowHead

/-!
# Still squares as selections

At a pinned square of members whose columns stand still and with one boundary at all four corners,
two different arrows pass exactly when they pass from the value on the lower row to the value on
the upper row after the cell of the square. At an invertible boundary and an idle lower value
every value is the boundary beside one cell followed by the idle value. So two adjacent still
squares with idle outer rows pass two different arrows exactly from the identity to the cell of
the first followed by this cell and from this cell to the cell of the second.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_iff_selection`, `hasTwoCells_iff_selection_back`:
  **the two selections.**
* `FusionFieldTheory.Extension.RowMembers.hasSquareTwoCells_iff_of_still`: **still squares.**
* `FusionFieldTheory.Extension.RowMembers.hasTwoCells_of_sides`: **two adjacent sides.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Read

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C) {e a : LabelBicat hC oneLabel} {P : e ⟶ a}

/-- At an invertible boundary a value is the boundary beside one cell followed by an invertible
one. -/
theorem exists_whiskerLeft_comp_eq (hP : IsInvertible P) {f g : a ⟶ a} (lo : P ≫ f ⟶ P) [IsIso lo]
    (up : P ≫ g ⟶ P) : ∃ v : g ⟶ f, P ◁ v ≫ lo = up := by
  let J : P ≫ g ⟶ P ≫ f := up ≫ inv lo
  have hJ : J ≫ lo = up := by simp [J]
  obtain ⟨P', ⟨η⟩, ⟨ε⟩⟩ := hP
  obtain ⟨v, hv⟩ := ((Bicategory.precompEquivalenceOfIso η ε a).fullyFaithfulFunctor.map_bijective
    g f).2 J
  exact ⟨v, (congrArg (· ≫ lo) hv).trans hJ⟩

/-- Two different arrows from an idle value to a cell followed by a value are a selection from the
identity. -/
theorem hasTwoCells_iff_selection (hP : IsInvertible P) {f g : a ⟶ a} (lo : P ≫ f ⟶ P) [IsIso lo]
    {up : P ≫ g ⟶ P} {v : g ⟶ f} (hv : P ◁ v ≫ lo = up) (k : f ⟶ g) :
    HasTwoCells hA hs ht lo (P ◁ k ≫ up) ↔ HasTwoCells hA hs ht (𝟙 f) (k ≫ v) := by
  rw [← hv, ← hasTwoCells_whiskerLeft_iff hs ht hP (𝟙 f) (k ≫ v),
    ← hasTwoCells_conj_iff hs ht (Iso.refl (P ≫ f)) (asIso lo) (P ◁ 𝟙 f) (P ◁ (k ≫ v))]
  simp [Bicategory.whiskerLeft_comp]

/-- Two different arrows from a value to a cell followed by an idle value are a selection back. -/
theorem hasTwoCells_iff_selection_back (hP : IsInvertible P) {f g : a ⟶ a} (lo : P ≫ f ⟶ P)
    [IsIso lo] {up : P ≫ g ⟶ P} {v : g ⟶ f} (hv : P ◁ v ≫ lo = up) (k : g ⟶ f) :
    HasTwoCells hA hs ht up (P ◁ k ≫ lo) ↔ HasTwoCells hA hs ht v k := by
  rw [← hv, ← hasTwoCells_whiskerLeft_iff hs ht hP v k,
    ← hasTwoCells_conj_iff hs ht (Iso.refl (P ≫ g)) (asIso lo) (P ◁ v) (P ◁ k)]
  simp

end Read

namespace RowMembers

variable {F F' : Local.Diagram 1} {Z : Local.Diagram 2}
  {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {φ : forgetLast ⋙ F ⟶ Z} (D : RowMembers φ 1)
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hF : Canon.IsInjectivelyFibrant Z)
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _) {e a : LabelBicat hZ oneLabel}

/-- **Still squares.** Where the transports along both columns are identities and all four corners
have one boundary, two different arrows pass exactly from the value on the lower row to the value
on the upper row after the cell. -/
theorem hasSquareTwoCells_iff_of_still {c : (D.Pins 1 1) _⦋0⦌}
    (hue : markOf (pinnedMark _) u = e.mark)
    (hstill : ∀ (v : Fin 2) (P : e ⟶ a) (ω : P ≅ P),
      D.IsTransport hW hu hZ hF ((D.squareColumn v).app (op ⦋0⦌) c) ω → ω = Iso.refl P)
    {f g : a ⟶ a}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = g.edge)
    {P : e ⟶ a} {lo : P ≫ f ⟶ P} {up : P ≫ g ⟶ P}
    (hlo : IsRowValue W u ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) c) lo)
    (hup : IsRowValue W u ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c) up) :
    D.HasSquareTwoCells (hA := hA) hW hu hF hs ht c e ↔
      HasTwoCells hA hs ht lo (P ◁ (HoPoint.edgeHom (p := f.point) (q := g.point)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) hf hg : f ⟶ g) ≫ up) := by
  obtain ⟨S⟩ := D.exists_squareValues hW hu hF c hue
  rw [D.hasSquareTwoCells_iff hW hu hF hs ht S]
  obtain ⟨⟨mx⟩, ⟨my⟩, f', g', hf', hg', P₀, Q₀, P₁, Q₁, lo', up', hlo', hup', ω, η, hω, hη⟩ := S
  obtain ⟨ma⟩ := a
  obtain ⟨E, hs₁, ht₁⟩ := f'
  obtain ⟨E', hs₂, ht₂⟩ := f
  obtain rfl : E = E' := hf'.symm.trans hf
  obtain rfl : mx = ma := hs₁.symm.trans hs₂
  obtain rfl : my = mx := ht₁.symm.trans ht₂
  obtain ⟨G, hs₃, ht₃⟩ := g'
  obtain ⟨G', hs₄, ht₄⟩ := g
  obtain rfl : G = G' := hg'.symm.trans hg
  obtain rfl : P₀ = P := hlo'.isBoundary.1.eq hlo.isBoundary.1
  obtain rfl : Q₀ = P₀ := hlo'.isBoundary.2.eq hlo.isBoundary.2
  obtain rfl : P₁ = Q₀ := hup'.isBoundary.1.eq hup.isBoundary.1
  obtain rfl : Q₁ = P₁ := hup'.isBoundary.2.eq hup.isBoundary.2
  obtain rfl : lo' = lo := hlo'.unique hlo
  obtain rfl : up' = up := hup'.unique hup
  obtain rfl := hstill 0 _ ω hω
  obtain rfl := hstill 1 _ η hη
  show HasTwoCells hA hs ht _ _ ↔ _
  simp only [Iso.refl_inv, Iso.refl_hom, Category.comp_id, Bicategory.id_whiskerRight,
    Category.id_comp]

variable {W₀ : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ Z} {q : F ⟶ F'}

/-- **Two adjacent sides.** Let two still squares share their middle row and have idle outer rows,
read on curves where these stand still, at an invertible boundary. If the value on the middle row
is the boundary beside a cell followed by the idle value, two different arrows passing across both
pass from the identity to the cell of the first followed by this cell and from this cell to the
cell of the second. -/
theorem hasTwoCells_of_sides (hW₀ : Functor.whiskerLeft joinIndex q ≫ W₀ = W)
    (hue : markOf (pinnedMark _) u = e.mark) {z z' : (D.Pins 1 1) _⦋0⦌}
    (hz : D.HasSquareTwoCells (hA := hA) hW hu hF hs ht z e)
    (hz' : D.HasSquareTwoCells (hA := hA) hW hu hF hs ht z' e)
    (hstill : ∀ (v : Fin 2) (P : e ⟶ a) (ω : P ≅ P),
      D.IsTransport hW hu hZ hF ((D.squareColumn v).app (op ⦋0⦌) z) ω → ω = Iso.refl P)
    (hstill' : ∀ (v : Fin 2) (P : e ⟶ a) (ω : P ≅ P),
      D.IsTransport hW hu hZ hF ((D.squareColumn v).app (op ⦋0⦌) z') ω → ω = Iso.refl P)
    {κ₀ : (F'.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌} {κ : (F'.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌}
    (hlow : (q.app _).app (op ⦋0⦌) ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z) =
      cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀)
    (hmid : (q.app _).app (op ⦋0⦌) ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) z) = κ)
    (hmid' : (q.app _).app (op ⦋0⦌) ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z') = κ)
    (htop : (q.app _).app (op ⦋0⦌) ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) z') =
      cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀)
    {f g : a ⟶ a}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = g.edge)
    (hg' : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = g.edge)
    (hf' : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = f.edge)
    {P : e ⟶ a} (hP : IsInvertible P) {lo : P ≫ f ⟶ P} [IsIso lo] {mid : P ≫ g ⟶ P}
    (hlo : IsRowValue W₀ u (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀) lo)
    (hup : IsRowValue W₀ u κ mid) {v : g ⟶ f} (hv : P ◁ v ≫ lo = mid) :
    HasTwoCells hA hs ht (𝟙 f) ((HoPoint.edgeHom (p := f.point) (q := g.point)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) hf hg : f ⟶ g) ≫ v) ∧
      HasTwoCells hA hs ht v (HoPoint.edgeHom (p := g.point) (q := f.point)
          ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z') hg' hf' : g ⟶ f) := by
  subst hW₀
  have up' := fun {κ : (F.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌} {κ' : (F'.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌}
      (h : (q.app _).app (op ⦋0⦌) κ = κ') {r : a ⟶ a} {V : P ≫ r ⟶ P}
      (hV : IsRowValue W₀ u κ' V) ↦ (isRowValue_whiskerLeft_iff q W₀ (κ := κ)).2 (h.symm ▸ hV)
  exact ⟨(hasTwoCells_iff_selection hs ht hP lo hv _).1 ((D.hasSquareTwoCells_iff_of_still hW hu hF
      hs ht hue hstill hf hg (up' hlow hlo) (up' hmid hup)).1 hz),
    (hasTwoCells_iff_selection_back hs ht hP lo hv _).1 ((D.hasSquareTwoCells_iff_of_still hW hu hF
      hs ht hue hstill' hg' hf' (up' hmid' hup) (up' htop hlo)).1 hz')⟩

end RowMembers

end FusionFieldTheory.Extension
