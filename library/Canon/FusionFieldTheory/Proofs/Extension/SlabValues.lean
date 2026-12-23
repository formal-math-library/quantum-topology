/-
The pasted values of the pair from values read on the squares of its two boxes.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.Exchange
import Canon.FusionFieldTheory.Proofs.Extension.BirthRowValues
import Canon.FusionFieldTheory.Proofs.Extension.MemberComponents
import Canon.FusionFieldTheory.Proofs.Extension.ReadSquares
import Canon.FusionFieldTheory.Proofs.Extension.SquareValues

/-!
# The values on the slabs of a pair

Let the configuration of a cancelling pair be the value of members with curves as rows, its three
regular boxes being joined to degenerate members. Read the values on the rows of pinned squares
over the corner and over the upper left box at fixed cells, moved along the transports of their
columns, so that the idle rows have the values of identities. Moving the readings along the outer
columns of the two slabs reads all rows of the slabs, and the values on the two composite rows are
pastings of one pair of values on the edges of the middle simplex.

## Main definitions

* `FusionFieldTheory.Extension.RowMembers.IsReadSquare`: values read on the rows of a square.

## Main results

* `FusionFieldTheory.Extension.RowMembers.hasSquareTwoCells_iff_of_readSquare`: the values read
  compute two different arrows across a square.
* `FusionFieldTheory.Extension.RowMembers.exists_isReadSquare_lower`, `exists_isReadSquare_upper`:
  readings at which an idle row has the value of an identity.
* `FusionFieldTheory.Extension.RowMembers.hasPastedValues_of_readSquares`: **the pasted values**.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap)
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {Fd : Local.Diagram 1} {φ : forgetLast ⋙ Fd ⟶ Z} (D : RowMembers φ 1)
  {W : joinIndex ⋙ Fd ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hF : Canon.IsInjectivelyFibrant Z) {e a b : LabelBicat hZ oneLabel}

/-- The values on the rows of a pinned square, read at fixed cells moved along its columns. -/
def IsReadSquare (z : (D.Pins 1 1) _⦋0⦌) {R₀ R₁ : a ⟶ b} {Fa : e ⟶ a} {Fb : e ⟶ b}
    (v₀ : Fa ≫ R₀ ⟶ Fb) (v₁ : Fa ≫ R₁ ⟶ Fb) : Prop :=
  ∃ (P₀ P₁ : e ⟶ a) (Q₀ Q₁ : e ⟶ b) (r₀ : Fa ≅ P₀) (r₁ : Fa ≅ P₁) (s₀ : Fb ≅ Q₀) (s₁ : Fb ≅ Q₁),
    D.IsReadColumn hW hu hF ((D.squareColumn 0).app (op ⦋0⦌) z) r₀ r₁ ∧
      D.IsReadColumn hW hu hF ((D.squareColumn 1).app (op ⦋0⦌) z) s₀ s₁ ∧
      D.IsReadRow W u ((D.squareRow 0).app (op ⦋0⦌) z) r₀ s₀ v₀ ∧
      D.IsReadRow W u ((D.squareRow 1).app (op ⦋0⦌) z) r₁ s₁ v₁

/-- **A row between two readings** has an arrow and a value read. -/
theorem exists_arr_isReadRow (hW : IsStrictBoundary φ W 1 h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (z : (D.Pins 1 0) _⦋0⦌) {Fa P : e ⟶ a}
    {Fb Q : e ⟶ b} {r : Fa ≅ P} {s : Fb ≅ Q}
    (hr : D.IsReadBoundary W u ((D.rowVertex 0).app (op ⦋0⦌) z) r)
    (hs : D.IsReadBoundary W u ((D.rowVertex 1).app (op ⦋0⦌) z) s) :
    ∃ (R : a ⟶ b) (v : Fa ≫ R ⟶ Fb), D.IsReadRow W u z r s v := by
  have ha := hr.mark.2
  have hb := hs.mark.2
  rw [(D.rowVertex_apply _ z).2] at ha hb
  let R : a ⟶ b := ⟨(pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) z,
    (congrArg (fun θ ↦ markOf (pinnedMark _) (levelMap θ
      ((pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) z))) (by decide)).trans ha,
    (congrArg (fun θ ↦ markOf (pinnedMark _) (levelMap θ
      ((pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) z))) (by decide)).trans hb⟩
  obtain ⟨v, hv⟩ := D.exists_isReadRow (R := R) hW hu rfl hr hs
  exact ⟨R, v, hv⟩

/-- Equal vertices in the faces of two pinned members. -/
theorem const_face_eq {a' b' a'' b'' : ℕ} {z : (D.Pins a' b') _⦋0⦌} {z' : (D.Pins a'' b'') _⦋0⦌}
    {a₁ b₁ : ℕ} {θ : ⦋a₁⦌ ⟶ ⦋a'⦌} {θ' : ⦋b₁⦌ ⟶ ⦋b'⦌} {ψ : ⦋a₁⦌ ⟶ ⦋a''⦌} {ψ' : ⦋b₁⦌ ⟶ ⦋b''⦌}
    (h : (D.pinMap θ θ').app (op ⦋0⦌) z = (D.pinMap ψ ψ').app (op ⦋0⦌) z') {i : Fin (a₁ + 1)}
    {j : Fin (b₁ + 1)} {p : Fin (a' + 1)} {q : Fin (b' + 1)} {p' : Fin (a'' + 1)}
    {q' : Fin (b'' + 1)} (hp : θ.toOrderHom i = p) (hq : θ'.toOrderHom j = q)
    (hp' : ψ.toOrderHom i = p') (hq' : ψ'.toOrderHom j = q') :
    (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋a'⦌ p) (SimplexCategory.const ⦋0⦌ ⦋b'⦌ q)).app
        (op ⦋0⦌) z =
      (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋a''⦌ p') (SimplexCategory.const ⦋0⦌ ⦋b''⦌ q')).app
        (op ⦋0⦌) z' := by
  have h' := congrArg (fun w ↦ (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋a₁⦌ i)
    (SimplexCategory.const ⦋0⦌ ⦋b₁⦌ j)).app (op ⦋0⦌) w) h
  simpa only [pinMap_pinMap_apply, SimplexCategory.const_comp, hp, hq, hp', hq'] using h'

/-- Boundaries at the two ends of a pinned row between given marks. -/
theorem exists_isReadBoundary (hW : IsStrictBoundary φ W 1 h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (hue : markOf (pinnedMark _) u = e.mark)
    {z : (D.Pins 1 0) _⦋0⦌} {R : a ⟶ b}
    (hR : (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) z = R.edge) :
    ∃ (P : e ⟶ a) (Q : e ⟶ b),
      D.IsReadBoundary W u ((D.rowVertex 0).app (op ⦋0⦌) z) (Iso.refl P) ∧
        D.IsReadBoundary W u ((D.rowVertex 1).app (op ⦋0⦌) z) (Iso.refl Q) := by
  have hx : ∀ v, imageAt (pinnedι _) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌)
      ((D.rowVertex v).app (op ⦋0⦌) z)) = (curveCells φ 1 0 0).app (op ⦋0⦌)
        ((D.curve 0).app (op ⦋0⦌) ((D.rowVertex v).app (op ⦋0⦌) z)) := fun v ↦
    congrArg (fun k ↦ k.app (op ⦋0⦌) ((D.rowVertex v).app (op ⦋0⦌) z)) (D.fst_pinnedι 0)
  obtain ⟨-, h₂, -, h₄⟩ := D.isBoundary_rowVertex hR
  obtain ⟨P, hP⟩ := exists_isBoundary (a := a) hW hu hue (hx 0)
    ((congrArg (markOf _) h₂.symm).trans R.start_eq)
  obtain ⟨Q, hQ⟩ := exists_isBoundary (a := b) hW hu hue (hx 1)
    ((congrArg (markOf _) h₄.symm).trans R.end_eq)
  exact ⟨P, Q, hP, hQ⟩

/-- The ends of the rows of a square are the ends of its columns. -/
theorem rowVertex_squareRow (v j : Fin 2) (z : (D.Pins 1 1) _⦋0⦌) :
    (D.rowVertex v).app (op ⦋0⦌) ((D.squareRow j).app (op ⦋0⦌) z) =
      (D.colEnd j).app (op ⦋0⦌) ((D.squareColumn v).app (op ⦋0⦌) z) :=
  (congrArg (fun k ↦ k.app (op ⦋0⦌) z) (D.squareColumn_colEnd v j)).symm

/-- A value moved by the comparison of a boundary with another one is that of an identity. -/
theorem read_idle {B : Type*} [Bicategory B] {e a : B} {R : a ⟶ a} {P Q : e ⟶ a} (i : R ≅ 𝟙 a)
    (V : P ≫ R ⟶ Q) [IsIso V] :
    ∃ r : Q ≅ P, r.hom ▷ R ≫ V ≫ (Iso.refl Q).inv = Q ◁ i.hom ≫ (ρ_ Q).hom := by
  refine ⟨(asIso V).symm ≪≫ Bicategory.whiskerLeftIso P i ≪≫ ρ_ P, ?_⟩
  rw [← cancel_mono (inv V), ← cancel_mono (P ◁ i.hom), ← cancel_mono (ρ_ P).hom]
  have h := Bicategory.whisker_exchange
    (((asIso V).symm ≪≫ Bicategory.whiskerLeftIso P i ≪≫ ρ_ P).hom) i.hom
  simp only [Iso.refl_inv, Category.comp_id, Category.assoc, IsIso.hom_inv_id]
  rw [← reassoc_of% h]
  simp

/-- **Readings of a square with idle lower row**: at suitable cells the value read on it is that
of an identity. -/
theorem exists_isReadSquare_lower (hue : markOf (pinnedMark _) u = e.mark)
    (z : (D.Pins 1 1) _⦋0⦌) {R₀ R₁ : a ⟶ a}
    (h₀' : (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) ((D.squareRow 0).app (op ⦋0⦌) z) =
      R₀.edge)
    (h₁' : (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) ((D.squareRow 1).app (op ⦋0⦌) z) =
      R₁.edge)
    (i₀ : R₀ ≅ 𝟙 a)
    (hV : ∀ {P Q : e ⟶ a} (V : P ≫ R₀ ⟶ Q),
      IsRowValue W u ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z) V → IsIso V) :
    ∃ (F : e ⟶ a) (vU : F ≫ R₁ ⟶ F),
      D.IsReadSquare hW hu hF z (F ◁ i₀.hom ≫ (ρ_ F).hom) vU := by
  obtain ⟨P, Q, hP, hQ⟩ := D.exists_isReadBoundary hW hu hue h₀'
  obtain ⟨v, -, V, hV₀, -⟩ := D.exists_isReadRow hW hu h₀' hP hQ
  have := hV V hV₀
  obtain ⟨r, hr⟩ := read_idle i₀ V
  rw [rowVertex_squareRow] at hP hQ
  obtain ⟨P', r', hP', hc⟩ := IsReadBoundary.exists_above D hW hu (hF := hF) _ (r := r) hP
  obtain ⟨Q', t, hQ', hc'⟩ := IsReadBoundary.exists_above D hW hu (hF := hF) _ hQ
  rw [← rowVertex_squareRow] at hP' hQ'
  obtain ⟨w, hw⟩ := D.exists_isReadRow hW hu h₁' hP' hQ'
  exact ⟨Q, w, P, P', Q, Q', r, r', Iso.refl Q, t, hc, hc', ⟨h₀', V, hV₀, hr.symm⟩, hw⟩

/-- **Readings of a square with idle upper row**: at suitable cells the value read on it is that
of an identity. -/
theorem exists_isReadSquare_upper (hue : markOf (pinnedMark _) u = e.mark)
    (z : (D.Pins 1 1) _⦋0⦌) {R₀ R₁ : b ⟶ b}
    (h₀' : (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) ((D.squareRow 0).app (op ⦋0⦌) z) =
      R₀.edge)
    (h₁' : (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) ((D.squareRow 1).app (op ⦋0⦌) z) =
      R₁.edge)
    (j₁ : R₁ ≅ 𝟙 b)
    (hV : ∀ {P Q : e ⟶ b} (V : P ≫ R₁ ⟶ Q),
      IsRowValue W u ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) z) V → IsIso V) :
    ∃ (G : e ⟶ b) (vK : G ≫ R₀ ⟶ G),
      D.IsReadSquare hW hu hF z vK (G ◁ j₁.hom ≫ (ρ_ G).hom) := by
  obtain ⟨P, Q, hP, hQ⟩ := D.exists_isReadBoundary hW hu hue h₁'
  obtain ⟨v, -, V, hV₁, -⟩ := D.exists_isReadRow hW hu h₁' hP hQ
  have := hV V hV₁
  obtain ⟨r, hr⟩ := read_idle j₁ V
  rw [rowVertex_squareRow] at hP hQ
  obtain ⟨P', r', hP', hc⟩ := IsReadBoundary.exists_below D hW hu (hF := hF) _ (r' := r) hP
  obtain ⟨Q', t, hQ', hc'⟩ := IsReadBoundary.exists_below D hW hu (hF := hF) _ hQ
  rw [← rowVertex_squareRow] at hP' hQ'
  obtain ⟨w, hw⟩ := D.exists_isReadRow hW hu h₀' hP' hQ'
  exact ⟨Q, w, P', P, Q', Q, r', r, t, Iso.refl Q, hc, hc', hw, ⟨h₁', V, hV₁, hr.symm⟩⟩

section TwoCells

variable {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {σ τ : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ σ = 𝟙 _) (ht : i ≫ τ = 𝟙 _)

/-- **The values read compute two different arrows** across a pinned square of members. -/
theorem hasSquareTwoCells_iff_of_readSquare {z : (D.Pins 1 1) _⦋0⦌} {R₀ R₁ : a ⟶ b}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = R₀.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = R₁.edge)
    {Fa : e ⟶ a} {Fb : e ⟶ b} {v₀ : Fa ≫ R₀ ⟶ Fb} {v₁ : Fa ≫ R₁ ⟶ Fb}
    (h : D.IsReadSquare hW hu hF z v₀ v₁) :
    D.HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ↔
      HasTwoCells hA hs ht v₀ (Fa ◁ (HoPoint.edgeHom (p := R₀.point) (q := R₁.point)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) hf hg : R₀ ⟶ R₁) ≫ v₁) := by
  obtain ⟨P, P', Q, Q', r, r', t, t', ⟨ω, hω, rfl⟩, ⟨η, hη, rfl⟩, ⟨-, V₀, hV₀, rfl⟩,
    ⟨-, V₁, hV₁, rfl⟩⟩ := h
  rw [D.hasSquareTwoCells_iff hW hu hF hs ht
    ⟨a, b, R₀, R₁, hf, hg, P, Q, P', Q', V₀, V₁, hV₀, hV₁, ω, η, hω, hη⟩]
  refine Iff.trans (hasTwoCells_conj_iff hs ht (Bicategory.whiskerRightIso (r ≪≫ ω).symm R₀)
    (t ≪≫ η).symm _ _).symm (Iff.of_eq (congrArg₂ (HasTwoCells hA hs ht) ?_ ?_))
  · simp
  · rw [Bicategory.whisker_exchange_assoc]
    simp [← Bicategory.whisker_exchange_assoc]

end TwoCells

variable (y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌)
  (s : (mapSpace (Local.part Local.pairRegion).toDiagram D.members) _⦋0⦌)

/-- The member of a face of a pinned member over a face of the configuration. -/
theorem pinMap_snd_cellValue {a' b' a'' b'' : ℕ} {α : ⦋a'⦌ ⟶ ⦋3⦌} {β : ⦋b'⦌ ⟶ ⦋2⦌} {hm}
    {z : (D.Pins a' b') _⦋0⦌}
    (hz : (pullback.snd _ _ : D.Pins a' b' ⟶ _).app (op ⦋0⦌) z = cellValue s α β hm)
    (θ : ⦋a''⦌ ⟶ ⦋a'⦌) (θ' : ⦋b''⦌ ⟶ ⦋b'⦌) {α' : ⦋a''⦌ ⟶ ⦋3⦌} {β' : ⦋b''⦌ ⟶ ⦋2⦌}
    (hα : θ ≫ α = α') (hβ : θ' ≫ β = β') {hm'} :
    (pullback.snd _ _ : D.Pins a'' b'' ⟶ _).app (op ⦋0⦌) ((D.pinMap θ θ').app (op ⦋0⦌) z) =
      cellValue s α' β' hm' := by
  subst hα hβ
  rw [snd_pinMap_app, hz]
  exact map_cellValue s θ θ'

/-- The cell of a pinned square with renamed ends. -/
theorem eqToHom_comp_cell_comp_eqToHom {A B : levelPoint (pinned (diagramCells Z)) 1}
    (κ : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).Cell A B)
    (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌) (hκ : HoPoint.arrow κ = HoArrow.ofEdge k)
    {p q : a ⟶ b} (hp : A = p.edge) (hq : B = q.edge)
    (hs : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = p.edge)
    (ht : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = q.edge) :
    (HoPoint.edgeHom (p := p.point) (q := q.point) k hs ht : p ⟶ q) =
      eqToHom (congrArg HoPoint.mk hp.symm) ≫ κ ≫ eqToHom (congrArg HoPoint.mk hq) := by
  subst hp hq
  rw [eqToHom_refl, eqToHom_refl]
  exact HoPoint.arrow_injective (p := p.point) (q := q.point)
    ((HoPoint.arrow_edgeHom _ _ _).trans (hκ.symm.trans (congrArg HoPoint.arrow
      ((Category.id_comp _).trans (Category.comp_id _)).symm)))

set_option maxHeartbeats 1000000 in
/-- **The pasted values.** When a pair is the value of members with curves as rows, with its
regular boxes joined to degenerate ones, values read on the rows of pinned squares over the corner
and over the upper left box, those of identities on the idle rows, are pastings of one pair of
values on the edges of every middle simplex whose long box is a triangle identity. -/
theorem hasPastedValues_of_readSquares
    (hy : (mapSpace.postcomp _ D.value).app (op ⦋0⦌) s = y)
    (hA₀ : ∃ d₀, SSet.π₀.mk (cellValue s (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem (by decide) (by decide))) = SSet.π₀.mk
      ((D.members.map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀))
    (hB₀ : ∃ d₀, SSet.π₀.mk (cellValue s (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))) = SSet.π₀.mk
      ((D.members.map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀))
    (hR₀ : ∃ d₀, SSet.π₀.mk (cellValue s (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem (by decide) (by decide))) = SSet.π₀.mk
      ((D.members.map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀))
    (F : e ⟶ a) (G : e ⟶ b) {f₀ f₁ : a ⟶ a} {g₀ g₁ : b ⟶ b} (i₀ : f₀ ≅ 𝟙 a) (j₁ : g₁ ≅ 𝟙 b)
    {Ku K : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌} (zu zK : (D.Pins 1 1) _⦋0⦌)
    (hzu : (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) zu = Ku)
    (hzu' : (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) zu =
      cellValue s (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem (by decide) (by decide)))
    (hzK : (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) zK = K)
    (hzK' : (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) zK =
      cellValue s (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (SimplexCategory.δ (0 : Fin 3))
        (pairFace_mem (by decide) (by decide)))
    {vU : F ≫ f₁ ⟶ F} {vK : G ≫ g₀ ⟶ G}
    (hU : D.IsReadSquare hW hu hF zu (F ◁ i₀.hom ≫ (ρ_ F).hom) vU)
    (hK : D.IsReadSquare hW hu hF zK vK (G ◁ j₁.hom ≫ (ρ_ G).hom)) :
    HasPastedValues y hZ F G i₀ j₁ Ku K vU vK := by
  intro L f g i₀₁ i₁₂ i₂₃ e₀₂ e₁₃ P Q A _ B _ R eP eQ hL k l Θ hk hl hΘ hk₀ hk₁ hl₀ hl₁ hkKu hlK
    hΘ₂ hΘ₀ hA hB hR key
  obtain ⟨dA, hdA⟩ := hA₀
  obtain ⟨dB, hdB⟩ := hB₀
  obtain ⟨dR, hdR⟩ := hR₀
  subst hy
  -- the pinned members over the slabs, the grid and the middle simplex
  obtain ⟨zk, hzk, hzk'⟩ := D.exists_pins (a := 2) (b := 1) (k := k)
    (g := cellValue s (SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide))
      (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem (by decide) (by decide))) hk
  obtain ⟨zl, hzl, hzl'⟩ := D.exists_pins (a := 2) (b := 1) (k := l)
    (g := cellValue s (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
      (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))) hl
  obtain ⟨zΘ, hzΘ, hzΘ'⟩ := D.exists_pins (a := 1) (b := 2) (k := Θ)
    (g := cellValue s (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
      (pairFace_mem (by decide) (by decide))) hΘ
  obtain ⟨zL, hzL, hzL'⟩ := D.exists_pins (a := 3) (b := 0) (k := L)
    (g := cellValue s (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      (pairFace_mem (by decide) (by decide))) hL
  have face₁ : ∀ {a' a'' b' : ℕ} (θ : ⦋a''⦌ ⟶ ⦋a'⦌) (z : (D.Pins a' b') _⦋0⦌),
      (pullback.fst _ _ : D.Pins a'' b' ⟶ _).app (op ⦋0⦌)
          ((D.pinMap θ (𝟙 ⦋b'⦌)).app (op ⦋0⦌) z) =
        faceAt θ ((pullback.fst _ _ : D.Pins a' b' ⟶ _).app (op ⦋0⦌) z) := fun θ z ↦ by
    rw [fst_pinMap_app]
    simp only [rowAt, op_id, CategoryTheory.Functor.map_id]
    rfl
  have row₁ : ∀ {a' b' b'' : ℕ} (θ' : ⦋b''⦌ ⟶ ⦋b'⦌) (z : (D.Pins a' b') _⦋0⦌),
      (pullback.fst _ _ : D.Pins a' b'' ⟶ _).app (op ⦋0⦌)
          ((D.pinMap (𝟙 ⦋a'⦌) θ').app (op ⦋0⦌) z) =
        rowAt θ' ((pullback.fst _ _ : D.Pins a' b' ⟶ _).app (op ⦋0⦌) z) := fun θ' z ↦ by
    rw [fst_pinMap_app]
    simp only [faceAt, op_id, CategoryTheory.Functor.map_id]
    rfl
  -- the six identifications of their faces
  have eU : zu = (D.pinMap (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zk :=
    D.pins_ext (by rw [face₁, hzk, hzu, hkKu]) (hzu'.trans (D.pinMap_snd_cellValue s hzk'
      (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) (by decide) (Category.id_comp _)).symm)
  have eK : zK = (D.pinMap (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zl :=
    D.pins_ext (by rw [face₁, hzl, hzK, hlK]) (hzK'.trans (D.pinMap_snd_cellValue s hzl'
      (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) (by decide) (Category.id_comp _)).symm)
  have ek : (D.pinMap (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) zk =
      (D.pinMap (SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide))
        (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL :=
    D.pins_ext (by
      rw [row₁, face₁, hzk, hzL]
      exact hk₁.trans (congrArg (levelMap · L) (by decide)))
      ((D.pinMap_snd_cellValue s hzk' (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (Category.id_comp _) (β' := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (by decide)
        (hm' := pairFace_mem (by decide) (by decide))).trans
        (D.pinMap_snd_cellValue s hzL' _ (𝟙 ⦋0⦌) (Category.comp_id _) (Category.id_comp _)).symm)
  have el : (D.pinMap (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) zl =
      (D.pinMap (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
        (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL :=
    D.pins_ext (by
      rw [row₁, face₁, hzl, hzL]
      exact hl₀.trans (congrArg (levelMap · L) (by decide)))
      ((D.pinMap_snd_cellValue s hzl' (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (Category.id_comp _) (β' := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (by decide)
        (hm' := pairFace_mem (by decide) (by decide))).trans
        (D.pinMap_snd_cellValue s hzL' _ (𝟙 ⦋0⦌) (Category.comp_id _) (Category.id_comp _)).symm)
  have eΘ₂ : (D.pinMap (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3))).app (op ⦋0⦌) zΘ =
      (D.pinMap (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zk :=
    D.pins_ext (by rw [row₁, face₁, hzΘ, hzk, hΘ₂])
      ((D.pinMap_snd_cellValue s hzΘ' (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3)) (Category.id_comp _)
        (Category.comp_id _) (hm' := pairFace_mem (by decide) (by decide))).trans
        (D.pinMap_snd_cellValue s hzk' (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) (by decide)
          (Category.id_comp _)).symm)
  have eΘ₀ : (D.pinMap (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3))).app (op ⦋0⦌) zΘ =
      (D.pinMap (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zl :=
    D.pins_ext (by rw [row₁, face₁, hzΘ, hzl, hΘ₀])
      ((D.pinMap_snd_cellValue s hzΘ' (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3)) (Category.id_comp _)
        (Category.comp_id _) (hm' := pairFace_mem (by decide) (by decide))).trans
        (D.pinMap_snd_cellValue s hzl' (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) (by decide)
          (Category.id_comp _)).symm)
  -- the readings at the four vertices of the middle simplex and at the four outer ones
  obtain ⟨P₁, F₁, P₂, F₃, r₁, r₁', r₂, r₃, hc₁, hc₂, hU₀, hU₁⟩ := hU
  obtain ⟨G₀, Q₀, G₂, Q₁, s₀, s₀', s₂, s₁', hc₀, hc₂', hK₀, hK₁⟩ := hK
  subst eU eK
  obtain ⟨bP₁, bP₂⟩ := hU₀.isReadBoundary
  obtain ⟨bF₁, bF₃⟩ := hU₁.isReadBoundary
  obtain ⟨bG₀, bG₂⟩ := hK₀.isReadBoundary
  obtain ⟨bQ₀, bQ₁⟩ := hK₁.isReadBoundary
  simp only [rowVertex, squareRow, pinMap_pinMap_apply, Category.id_comp,
    Category.comp_id, SimplexCategory.const_comp] at bP₁ bP₂ bF₁ bF₃ bG₀ bG₂ bQ₀ bQ₁
  simp only [squareRow, squareColumn, pinMap_pinMap_apply, Category.id_comp, Category.comp_id,
    SimplexCategory.const_comp] at hc₁ hc₂ hc₀ hc₂' hU₀ hU₁ hK₀ hK₁
  replace bP₁ : D.IsReadBoundary W u ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) zk) r₁ := bP₁
  replace bP₂ : D.IsReadBoundary W u ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) zk) r₂ := bP₂
  replace bF₁ : D.IsReadBoundary W u ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) zk) r₁' := bF₁
  replace bF₃ : D.IsReadBoundary W u ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) zk) r₃ := bF₃
  replace bG₀ : D.IsReadBoundary W u ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) zl) s₀ := bG₀
  replace bG₂ : D.IsReadBoundary W u ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) zl) s₂ := bG₂
  replace bQ₀ : D.IsReadBoundary W u ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) zl) s₀' := bQ₀
  replace bQ₁ : D.IsReadBoundary W u ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) zl) s₁' := bQ₁
  -- vertices of the middle simplex
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  have vk : ∀ (i : Fin 3) (p : Fin 4),
      (SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide)).toOrderHom i = p →
      (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app
          (op ⦋0⦌) zk =
        (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ p) (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL := fun i p hp ↦
    (D.const_face_eq ek (i := i) (j := 0) (p := i) (q := 1) (p' := p) (q' := 0) rfl rfl hp
      rfl).trans (by rw [hid])
  have vl : ∀ (i : Fin 3) (p : Fin 4),
      (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide)).toOrderHom i = p →
      (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app
          (op ⦋0⦌) zl =
        (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ p) (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL := fun i p hp ↦
    (D.const_face_eq el (i := i) (j := 0) (p := i) (q := 0) (p' := p) (q' := 0) rfl rfl hp
      rfl).trans (by rw [hid])
  have bL₁ := bF₁
  rw [vk 1 1 rfl] at bL₁
  have bL₂ := bG₂
  rw [vl 1 2 rfl] at bL₂
  have bL₀ := bG₀
  rw [vl 0 0 rfl] at bL₀
  have bL₃ := bF₃
  rw [vk 2 3 rfl] at bL₃
  -- the two outer vertices
  obtain ⟨P₀, r₀, bP₀, hc₀'⟩ := IsReadBoundary.exists_below D hW hu (hF := hF)
    ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zk) (r' := s₀) (by
      simp only [colEnd, pinMap_pinMap_apply, Category.id_comp, Category.comp_id]
      rw [vk 0 0 rfl]; exact bL₀)
  obtain ⟨Q₂, t₂, bQ₂, hc₃⟩ := IsReadBoundary.exists_above D hW hu (hF := hF)
    ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zl) (r := r₃) (by
      simp only [colEnd, pinMap_pinMap_apply, Category.id_comp, Category.comp_id]
      rw [vl 2 3 rfl]; exact bL₃)
  simp only [colEnd, pinMap_pinMap_apply, Category.id_comp, Category.comp_id] at bP₀ bQ₂
  -- the seven rows
  have vtx : ∀ {a' b' : ℕ} (θ : ⦋1⦌ ⟶ ⦋a'⦌) (θ' : ⦋0⦌ ⟶ ⦋b'⦌) (v : Fin 2)
      (z : (D.Pins a' b') _⦋0⦌),
      (D.rowVertex v).app (op ⦋0⦌) ((D.pinMap θ θ').app (op ⦋0⦌) z) =
        (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋a'⦌ (θ.toOrderHom v)) θ').app (op ⦋0⦌) z :=
    fun θ θ' v z ↦ by rw [pinMap_pinMap_apply, SimplexCategory.const_comp, Category.id_comp]
  obtain ⟨el₁, wl, hwl⟩ := D.exists_arr_isReadRow hW hu
    ((D.pinMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL)
    (r := s₀) (s := r₁') (by rw [vtx]; exact bL₀) (by rw [vtx]; exact bL₁)
  obtain ⟨er, wr, hwr⟩ := D.exists_arr_isReadRow hW hu
    ((D.pinMap (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL)
    (r := r₁') (s := s₂) (by rw [vtx]; exact bL₁) (by rw [vtx]; exact bL₂)
  obtain ⟨el₂, wl', hwl'⟩ := D.exists_arr_isReadRow hW hu
    ((D.pinMap (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL)
    (r := s₂) (s := r₃) (by rw [vtx]; exact bL₂) (by rw [vtx]; exact bL₃)
  obtain ⟨ep, wp, hwp⟩ := D.exists_arr_isReadRow hW hu
    ((D.pinMap (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) zk)
    (r := r₀) (s := r₁) (by rw [vtx]; exact bP₀) (by rw [vtx]; exact bP₁)
  obtain ⟨ep', wp', hwp'⟩ := D.exists_arr_isReadRow hW hu
    ((D.pinMap (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) zk)
    (r := r₀) (s := r₂) (by rw [vtx]; exact bP₀) (by rw [vtx]; exact bP₂)
  obtain ⟨eq₁, wq, hwq⟩ := D.exists_arr_isReadRow hW hu
    ((D.pinMap (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) zl)
    (r := s₁') (s := t₂) (by rw [vtx]; exact bQ₁) (by rw [vtx]; exact bQ₂)
  obtain ⟨eq₂, wq', hwq'⟩ := D.exists_arr_isReadRow hW hu
    ((D.pinMap (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) zl)
    (r := s₀') (s := t₂) (by rw [vtx]; exact bQ₀) (by rw [vtx]; exact bQ₂)
  -- their arrows are the edges
  have edgeL : ∀ {i j : Fin 4} (hij : i ≤ j) {E : levelPoint (pinned (diagramCells Z)) 1},
      (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌)
        ((D.pinMap (SimplexCategory.mkOfLe i j hij) (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL) = E →
      edgeOf _ L i j = E := by
    intro i j hij E h
    rw [← h, face₁, hzL]
    exact congrArg (levelMap · L) (by simp [sup_of_le_right hij])
  have edgeP : ∀ {i j : Fin 3} (hij : i ≤ j) (θ : ⦋1⦌ ⟶ ⦋2⦌),
      SimplexCategory.mkOfLe (n := 2) i (i ⊔ j) le_sup_left = θ →
      ∀ {E : levelPoint (pinned (diagramCells Z)) 1},
      (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌)
        ((D.pinMap θ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) zk) = E →
      edgeOf _ P i j = E := by
    intro i j _ θ hθ E h
    have e := congrArg (fun w ↦ (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) w)
      (D.pinMap_pinMap_apply (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) θ (𝟙 ⦋0⦌) zk)
    simp only [face₁, row₁, hzk, hk₀, Category.comp_id, Category.id_comp] at e
    exact (congrArg (levelMap · P) hθ).trans (e.trans h)
  have edgeQ : ∀ {i j : Fin 3} (hij : i ≤ j) (θ : ⦋1⦌ ⟶ ⦋2⦌),
      SimplexCategory.mkOfLe (n := 2) i (i ⊔ j) le_sup_left = θ →
      ∀ {E : levelPoint (pinned (diagramCells Z)) 1},
      (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌)
        ((D.pinMap θ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) zl) = E →
      edgeOf _ Q i j = E := by
    intro i j _ θ hθ E h
    have e := congrArg (fun w ↦ (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) w)
      (D.pinMap_pinMap_apply (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) θ (𝟙 ⦋0⦌) zl)
    simp only [face₁, row₁, hzl, hl₁, Category.comp_id, Category.id_comp] at e
    exact (congrArg (levelMap · Q) hθ).trans (e.trans h)
  have hel : edgeOf _ L 0 1 = el₁.edge := edgeL (by decide) hwl.1
  have her : edgeOf _ L 1 2 = er.edge := edgeL (by decide) hwr.1
  have hel' : edgeOf _ L 2 3 = el₂.edge := edgeL (by decide) hwl'.1
  have hep : edgeOf _ P 0 1 = ep.edge := edgeP (by decide) _ (by decide) hwp.1
  have hep' : edgeOf _ P 0 2 = ep'.edge := edgeP (by decide) _ (by decide) hwp'.1
  have heq : edgeOf _ Q 1 2 = eq₁.edge := edgeQ (by decide) _ (by decide) hwq.1
  have heq' : edgeOf _ Q 0 2 = eq₂.edge := edgeQ (by decide) _ (by decide) hwq'.1
  -- the rows of the middle simplex as rows of the slabs
  have rowk : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) (θ' : ⦋1⦌ ⟶ ⦋3⦌),
      θ ≫ SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide) = θ' →
      (D.pinMap θ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) zk =
        (D.pinMap θ' (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL := fun θ θ' h ↦ by
    have e := congrArg (fun w ↦ (D.pinMap θ (𝟙 ⦋0⦌)).app (op ⦋0⦌) w) ek
    simpa only [pinMap_pinMap_apply, Category.comp_id, Category.id_comp, h] using e
  have rowl : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) (θ' : ⦋1⦌ ⟶ ⦋3⦌),
      θ ≫ SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide) = θ' →
      (D.pinMap θ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) zl =
        (D.pinMap θ' (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL := fun θ θ' h ↦ by
    have e := congrArg (fun w ↦ (D.pinMap θ (𝟙 ⦋0⦌)).app (op ⦋0⦌) w) el
    simpa only [pinMap_pinMap_apply, Category.comp_id, Category.id_comp, h] using e
  rw [rowk _ (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (by decide)] at hU₁
  rw [rowl _ (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (by decide)] at hK₀
  refine exists_pastedValues_of_rows (h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))) i₀ j₁ i₀₁ i₁₂ i₂₃ e₀₂ e₁₃ A B R eP eQ key hel her hel'
    hep hep' heq heq' _ rfl _ rfl _ rfl wl wr wl' wp wq (vp' := wp') (vq' := wq') ?_ ?_ ?_ ?_ ?_ ?_
    ?_
  · refine IsReadRow.comp D hW hu ((D.pinMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3
      (by decide) (by decide)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL) ?_ _ _ _ ?_ ?_ ?_ (r₀ := r₁') (r₁ := s₂)
      (r₂ := r₃) (vf := wr) (vg := wl')
    · rw [face₁, hzL]; exact congrArg (levelMap · L) (by decide)
    all_goals rw [pinMap_pinMap_apply, Category.id_comp]
    · rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.mkOfLeComp (n := 3) 1 2 3
        (by decide) (by decide) = SimplexCategory.mkOfLe 1 2 (by decide) by decide]
      exact hwr
    · rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.mkOfLeComp (n := 3) 1 2 3
        (by decide) (by decide) = SimplexCategory.mkOfLe 2 3 (by decide) by decide]
      exact hwl'
    · rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.mkOfLeComp (n := 3) 1 2 3
        (by decide) (by decide) = SimplexCategory.mkOfLe 1 3 (by decide) by decide]
      exact hU₁
  · refine IsReadRow.comp D hW hu ((D.pinMap (SimplexCategory.mkOfLeComp (n := 3) 0 1 2
      (by decide) (by decide)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) zL) ?_ _ _ _ ?_ ?_ ?_ (r₀ := s₀) (r₁ := r₁')
      (r₂ := s₂) (vf := wl) (vg := wr)
    · rw [face₁, hzL]; exact congrArg (levelMap · L) (by decide)
    all_goals rw [pinMap_pinMap_apply, Category.id_comp]
    · rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.mkOfLeComp (n := 3) 0 1 2
        (by decide) (by decide) = SimplexCategory.mkOfLe 0 1 (by decide) by decide]
      exact hwl
    · rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.mkOfLeComp (n := 3) 0 1 2
        (by decide) (by decide) = SimplexCategory.mkOfLe 1 2 (by decide) by decide]
      exact hwr
    · rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.mkOfLeComp (n := 3) 0 1 2
        (by decide) (by decide) = SimplexCategory.mkOfLe 0 2 (by decide) by decide]
      exact hK₀
  · refine IsReadRow.comp D hW hu ((D.pinMap (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app
      (op ⦋0⦌) zk) ?_ _ _ _ ?_ ?_ ?_ (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) (vf := wp)
      (vg := F ◁ i₀.hom ≫ (ρ_ F).hom)
    · rw [row₁, hzk, hk₀]
    all_goals rw [pinMap_pinMap_apply, Category.comp_id, Category.id_comp]
    exacts [hwp, hU₀, hwp']
  · refine IsReadRow.comp D hW hu ((D.pinMap (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app
      (op ⦋0⦌) zl) ?_ _ _ _ ?_ ?_ ?_ (r₀ := s₀') (r₁ := s₁') (r₂ := t₂)
      (vf := G ◁ j₁.hom ≫ (ρ_ G).hom) (vg := wq)
    · rw [row₁, hzl, hl₁]
    all_goals rw [pinMap_pinMap_apply, Category.comp_id, Category.id_comp]
    exacts [hK₁, hwq, hwq']
  · -- the square left of the middle simplex
    have hs' : edgeSource (pinned (diagramCells Z) _⦋1⦌)
        (faceAt (SimplexCategory.δ (2 : Fin 3)) k) =
        ep.edge := (congrArg HoArrow.src hA).symm.trans hep
    have ht' : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
        (faceAt (SimplexCategory.δ (2 : Fin 3)) k) =
        el₁.edge := (congrArg HoArrow.tgt hA).symm.trans hel
    rw [← eqToHom_comp_cell_comp_eqToHom A _ hA hep hel hs' ht']
    have hf : (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌)
        ((D.pinMap (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zk) =
        faceAt (SimplexCategory.δ (2 : Fin 3)) k := by rw [face₁, hzk]
    refine (IsReadRow.square D hW hu (hF := hF)
      ((D.pinMap (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zk) dA
      ((congrArg SSet.π₀.mk (D.pinMap_snd_cellValue s hzk' (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)
        (by decide) (Category.id_comp _))).trans hdA) (r₀ := r₀) (r₁ := s₀) (s₀ := r₁) (s₁ := r₁')
      ?_ ?_ (by rw [hf]; exact hs') (by rw [hf]; exact ht') (v₁ := wl) ?_ ?_).trans ?_
    · simp only [squareColumn, pinMap_pinMap_apply, Category.id_comp, SimplexCategory.const_comp]
      exact hc₀'
    · simp only [squareColumn, pinMap_pinMap_apply, Category.id_comp, SimplexCategory.const_comp]
      exact hc₁
    · simp only [squareRow, pinMap_pinMap_apply, Category.id_comp, Category.comp_id]
      exact hwp
    · simp only [squareRow, pinMap_pinMap_apply, Category.id_comp, Category.comp_id]
      rw [rowk _ (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) (by decide)]
      exact hwl
    · simp only [hf]
  · -- the square right of the middle simplex
    have hs' : edgeSource (pinned (diagramCells Z) _⦋1⦌)
        (faceAt (SimplexCategory.δ (0 : Fin 3)) l) =
        el₂.edge := (congrArg HoArrow.src hB).symm.trans hel'
    have ht' : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
        (faceAt (SimplexCategory.δ (0 : Fin 3)) l) =
        eq₁.edge := (congrArg HoArrow.tgt hB).symm.trans heq
    rw [← eqToHom_comp_cell_comp_eqToHom B _ hB hel' heq hs' ht']
    have hf : (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌)
        ((D.pinMap (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zl) =
        faceAt (SimplexCategory.δ (0 : Fin 3)) l := by rw [face₁, hzl]
    refine (IsReadRow.square D hW hu (hF := hF)
      ((D.pinMap (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zl) dB
      ((congrArg SSet.π₀.mk (D.pinMap_snd_cellValue s hzl' (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)
        (by decide) (Category.id_comp _))).trans hdB) (r₀ := s₂) (r₁ := s₁') (s₀ := r₃) (s₁ := t₂)
      ?_ ?_ (by rw [hf]; exact hs') (by rw [hf]; exact ht') (v₁ := wq) ?_ ?_).trans ?_
    · simp only [squareColumn, pinMap_pinMap_apply, Category.id_comp, SimplexCategory.const_comp]
      exact hc₂'
    · simp only [squareColumn, pinMap_pinMap_apply, Category.id_comp, SimplexCategory.const_comp]
      exact hc₃
    · simp only [squareRow, pinMap_pinMap_apply, Category.id_comp, Category.comp_id]
      rw [rowl _ (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide)]
      exact hwl'
    · simp only [squareRow, pinMap_pinMap_apply, Category.id_comp, Category.comp_id]
      exact hwq
    · simp only [hf]
  · -- the long square
    have hs' : edgeSource (pinned (diagramCells Z) _⦋1⦌) (rowAt (SimplexCategory.δ (1 : Fin 3)) Θ) =
        ep'.edge := (congrArg HoArrow.src hR).symm.trans hep'
    have ht' : edgeTarget (pinned (diagramCells Z) _⦋1⦌) (rowAt (SimplexCategory.δ (1 : Fin 3)) Θ) =
        eq₂.edge := (congrArg HoArrow.tgt hR).symm.trans heq'
    rw [← eqToHom_comp_cell_comp_eqToHom R _ hR hep' heq' hs' ht']
    have hf : (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌)
        ((D.pinMap (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌) zΘ) =
        rowAt (SimplexCategory.δ (1 : Fin 3)) Θ := by rw [row₁, hzΘ]
    -- its columns are those of the two slabs
    have colk : ∀ (v : Fin 2) (θ : ⦋0⦌ ⟶ ⦋2⦌),
        SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.δ (1 : Fin 3) = θ →
        (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (2 : Fin 3))).app (op ⦋0⦌)
            ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋2⦌)).app (op ⦋0⦌) zΘ) =
          (D.pinMap θ (𝟙 ⦋1⦌)).app (op ⦋0⦌) zk := fun v θ h ↦ by
      have e := congrArg (fun w ↦ (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)).app
        (op ⦋0⦌) w) eΘ₂
      simpa only [pinMap_pinMap_apply, Category.comp_id, Category.id_comp, h] using e
    have coll : ∀ (v : Fin 2) (θ : ⦋0⦌ ⟶ ⦋2⦌),
        SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.δ (1 : Fin 3) = θ →
        (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 3))).app (op ⦋0⦌)
            ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋2⦌)).app (op ⦋0⦌) zΘ) =
          (D.pinMap θ (𝟙 ⦋1⦌)).app (op ⦋0⦌) zl := fun v θ h ↦ by
      have e := congrArg (fun w ↦ (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)).app
        (op ⦋0⦌) w) eΘ₀
      simpa only [pinMap_pinMap_apply, Category.comp_id, Category.id_comp, h] using e
    have endk : ∀ (v : Fin 2) (i : Fin 3),
        SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.δ (1 : Fin 3) =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ i →
        (D.colEnd 0).app (op ⦋0⦌) ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌)
            ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋2⦌)).app (op ⦋0⦌) zΘ)) =
          (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app
            (op ⦋0⦌) zk := fun v i h ↦ by
      have e := congrArg (fun w ↦ (D.colEnd 0).app (op ⦋0⦌) w) (colk v _ h)
      simp only [colEnd, pinMap_pinMap_apply, Category.comp_id, Category.id_comp] at e ⊢
      rwa [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (2 : Fin 3) by decide]
    have endl : ∀ (v : Fin 2) (i : Fin 3),
        SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.δ (1 : Fin 3) =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ i →
        (D.colEnd 1).app (op ⦋0⦌) ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌)
            ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋2⦌)).app (op ⦋0⦌) zΘ)) =
          (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app
            (op ⦋0⦌) zl := fun v i h ↦ by
      have e := congrArg (fun w ↦ (D.colEnd 1).app (op ⦋0⦌) w) (coll v _ h)
      simp only [colEnd, pinMap_pinMap_apply, Category.comp_id, Category.id_comp] at e ⊢
      rwa [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (0 : Fin 3) by decide]
    have hcol₀ := IsReadColumn.comp D hW hu (hF := hF)
      (c := (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋2⦌)).app (op ⦋0⦌) zΘ)
      (r₀ := r₀) (r₁ := s₀) (r₂ := s₀') (by rw [colk 0 _ rfl]; exact hc₀')
      (by rw [coll 0 _ rfl]; exact hc₀) (by rw [endk 0 0 (by decide)]; exact bP₀)
      (by rw [endl 0 0 (by decide)]; exact bQ₀)
    have hcol₁ := IsReadColumn.comp D hW hu (hF := hF)
      (c := (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋2⦌)).app (op ⦋0⦌) zΘ)
      (r₀ := r₂) (r₁ := r₃) (r₂ := t₂) (by rw [colk 1 _ rfl]; exact hc₂)
      (by rw [coll 1 _ rfl]; exact hc₃) (by rw [endk 1 2 (by decide)]; exact bP₂)
      (by rw [endl 1 2 (by decide)]; exact bQ₂)
    simp only [pinMap_pinMap_apply, Category.comp_id, Category.id_comp] at hcol₀ hcol₁
    refine (IsReadRow.square D hW hu (hF := hF)
      ((D.pinMap (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌) zΘ) dR
      ((congrArg SSet.π₀.mk (D.pinMap_snd_cellValue s hzΘ' (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))
        (Category.id_comp _) (Category.comp_id _))).trans hdR) (r₀ := r₀) (r₁ := s₀') (s₀ := r₂)
      (s₁ := t₂)
      ?_ ?_ (by rw [hf]; exact hs') (by rw [hf]; exact ht') (v₁ := wq') ?_ ?_).trans ?_
    · simp only [squareColumn, pinMap_pinMap_apply, Category.id_comp, Category.comp_id]
      exact hcol₀
    · simp only [squareColumn, pinMap_pinMap_apply, Category.id_comp, Category.comp_id]
      exact hcol₁
    · have e := congrArg (fun w ↦ (D.squareRow 0).app (op ⦋0⦌) w) eΘ₂
      simp only [squareRow, pinMap_pinMap_apply, Category.id_comp, Category.comp_id] at e ⊢
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (2 : Fin 3) by decide, e]
      exact hwp'
    · have e := congrArg (fun w ↦ (D.squareRow 1).app (op ⦋0⦌) w) eΘ₀
      simp only [squareRow, pinMap_pinMap_apply, Category.id_comp, Category.comp_id] at e ⊢
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (0 : Fin 3) by decide, e]
      exact hwq'
    · simp only [hf]

end FusionFieldTheory.Extension.RowMembers
