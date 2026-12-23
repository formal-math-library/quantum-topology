/-
The values on the rows of pinned squares of members, read at fixed boundaries.
-/
import Canon.FusionFieldTheory.Proofs.Extension.PinnedPoints
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting
import Canon.FusionFieldTheory.Proofs.Extension.TransportSquare

/-!
# Values read at fixed boundaries

Let members have curves as rows. Isomorphisms of fixed cells with the boundaries at the ends of a
pinned row read its value at the fixed cells. When the readings at the upper ends of the columns
of a pinned square are those at the lower ends followed by the transports, the values read on its
two rows agree along the square if its member is joined to a degenerate one; the value read on a
row cut in two is the pasting of those read on its parts.

## Main definitions

* `FusionFieldTheory.Extension.RowMembers.IsReadBoundary`: a boundary read at a fixed cell.
* `FusionFieldTheory.Extension.RowMembers.IsReadRow`: the value read on a row.
* `FusionFieldTheory.Extension.RowMembers.IsReadColumn`: readings moved along transports.

## Main results

* `FusionFieldTheory.Extension.RowMembers.IsReadRow.square`: **values read agree along squares**.
* `FusionFieldTheory.Extension.RowMembers.IsReadRow.comp`: **values read are pasted**.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M} {m : ℕ}
  (D : RowMembers φ m)

/-- A face of a face of a pinned member. -/
theorem pinMap_pinMap_apply {a b a' b' a'' b'' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌)
    (ψ : ⦋a''⦌ ⟶ ⦋a'⦌) (ψ' : ⦋b''⦌ ⟶ ⦋b'⦌) (z : (D.Pins a b) _⦋0⦌) :
    (D.pinMap ψ ψ').app (op ⦋0⦌) ((D.pinMap θ θ').app (op ⦋0⦌) z) =
      (D.pinMap (ψ ≫ θ) (ψ' ≫ θ')).app (op ⦋0⦌) z :=
  congrArg (fun k ↦ k.app (op ⦋0⦌) z) (D.pinMap_comp θ θ' ψ ψ')

/-- A vertex of a pinned row. -/
abbrev rowVertex (v : Fin 2) : D.Pins 1 0 ⟶ D.Pins 0 0 :=
  D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)

/-- The curve and the pin of a vertex of a pinned row. -/
theorem rowVertex_apply (v : Fin 2) (z : (D.Pins 1 0) _⦋0⦌) :
    (D.curve 0).app (op ⦋0⦌) ((D.rowVertex v).app (op ⦋0⦌) z) =
        cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) ((D.curve 1).app (op ⦋0⦌) z) ∧
      (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) ((D.rowVertex v).app (op ⦋0⦌) z) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
          ((pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) z) := by
  refine ⟨D.curve_pinMap _ z, (D.fst_pinMap_app _ _ z).trans ?_⟩
  simp only [rowAt, op_id, CategoryTheory.Functor.map_id]
  rfl

section Reading

variable {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M m)) 0}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b c : LabelBicat hM m}

variable (W u) in
/-- A boundary at a pinned vertex, read at a fixed cell by an isomorphism. -/
def IsReadBoundary (z : (D.Pins 0 0) _⦋0⦌) {Fa P : e ⟶ a} (_r : Fa ≅ P) : Prop :=
  IsBoundary W u ((D.curve 0).app (op ⦋0⦌) z)
    ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) z) P.edge

variable (W u) in
/-- The value on a pinned row, read at fixed cells. -/
def IsReadRow (z : (D.Pins 1 0) _⦋0⦌) {R : a ⟶ b} {Fa P : e ⟶ a} {Fb Q : e ⟶ b} (r : Fa ≅ P)
    (s : Fb ≅ Q) (v : Fa ≫ R ⟶ Fb) : Prop :=
  (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) z = R.edge ∧
    ∃ V : P ≫ R ⟶ Q, IsRowValue W u ((D.curve 1).app (op ⦋0⦌) z) V ∧
      v = r.hom ▷ R ≫ V ≫ s.inv

/-- The boundaries of the value on a pinned row are those at its vertices. -/
theorem isBoundary_rowVertex {z : (D.Pins 1 0) _⦋0⦌} {R : a ⟶ b}
    (hR : (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) z = R.edge) :
    cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ((D.curve 1).app (op ⦋0⦌) z) =
        (D.curve 0).app (op ⦋0⦌) ((D.rowVertex 0).app (op ⦋0⦌) z) ∧
      startOf R.edge = (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌)
        ((D.rowVertex 0).app (op ⦋0⦌) z) ∧
      cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ((D.curve 1).app (op ⦋0⦌) z) =
        (D.curve 0).app (op ⦋0⦌) ((D.rowVertex 1).app (op ⦋0⦌) z) ∧
      endOf R.edge = (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌)
        ((D.rowVertex 1).app (op ⦋0⦌) z) := by
  refine ⟨(D.rowVertex_apply 0 z).1.symm, ?_, (D.rowVertex_apply 1 z).1.symm, ?_⟩ <;>
    rw [(D.rowVertex_apply _ z).2, hR] <;> exact congrArg (levelMap · R.edge) (by decide)

/-- **Values read exist** between readings at the vertices of a row. -/
theorem exists_isReadRow (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {z : (D.Pins 1 0) _⦋0⦌} {R : a ⟶ b}
    (hR : (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) z = R.edge) {Fa P : e ⟶ a}
    {Fb Q : e ⟶ b} {r : Fa ≅ P} {s : Fb ≅ Q}
    (hr : D.IsReadBoundary W u ((D.rowVertex 0).app (op ⦋0⦌) z) r)
    (hs : D.IsReadBoundary W u ((D.rowVertex 1).app (op ⦋0⦌) z) s) :
    ∃ v : Fa ≫ R ⟶ Fb, D.IsReadRow W u z r s v := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := D.isBoundary_rowVertex hR
  obtain ⟨V, hV⟩ := exists_isRowValue (R := R) (Fa := P) (Fb := Q)
    (κ := (D.curve 1).app (op ⦋0⦌) z) hW hu
    ((congrArg (mapPoint _) hR).symm.trans
      (congrArg (fun k ↦ k.app (op ⦋0⦌) z) (D.fst_pinnedι 1)))
    (by rw [h₁, h₂]; exact hr) (by rw [h₃, h₄]; exact hs)
  exact ⟨_, hR, V, hV, rfl⟩

/-- The value read on a row has its readings at the vertices. -/
theorem IsReadRow.isReadBoundary {z : (D.Pins 1 0) _⦋0⦌} {R : a ⟶ b} {Fa P : e ⟶ a}
    {Fb Q : e ⟶ b} {r : Fa ≅ P} {s : Fb ≅ Q} {v : Fa ≫ R ⟶ Fb}
    (h : D.IsReadRow W u z r s v) :
    D.IsReadBoundary W u ((D.rowVertex 0).app (op ⦋0⦌) z) r ∧
      D.IsReadBoundary W u ((D.rowVertex 1).app (op ⦋0⦌) z) s := by
  obtain ⟨hR, V, hV, -⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := D.isBoundary_rowVertex hR
  obtain ⟨hP, hQ⟩ := hV.isBoundary
  rw [h₁, h₂] at hP
  rw [h₃, h₄] at hQ
  exact ⟨hP, hQ⟩

variable (hW : IsStrictBoundary φ W m h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  {hF : Canon.IsInjectivelyFibrant M}

variable (hF) in
/-- Readings at the ends of a pinned column, the upper being the lower one followed by the
transport along the column. -/
def IsReadColumn (c : (D.Pins 0 1) _⦋0⦌) {Fa P P' : e ⟶ a} (r : Fa ≅ P) (r' : Fa ≅ P') :
    Prop :=
  ∃ ω : P ≅ P', D.IsTransport hW hu hM hF c ω ∧ r' = r ≪≫ ω

/-- The marks of the two ends of a pinned column agree. -/
theorem markOf_colEnd (c : (D.Pins 0 1) _⦋0⦌) (i j : Fin 2) :
    markOf (pinnedMark _) ((D.colEnd i ≫ pullback.fst _ _).app (op ⦋0⦌) c) =
      markOf (pinnedMark _) ((D.colEnd j ≫ pullback.fst _ _).app (op ⦋0⦌) c) := by
  have h : ∀ i : Fin 2, (D.colEnd i ≫ pullback.fst _ _).app (op ⦋0⦌) c =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
        ((pullback.fst _ _ : D.Pins 0 1 ⟶ _).app (op ⦋0⦌) c) := fun i ↦
    (D.fst_pinMap_app _ _ c).trans (congrArg (rowAt _) (by
      simp only [faceAt, op_id, CategoryTheory.Functor.map_id]
      rfl))
  rw [h, h]
  exact markOf_column _ i j

/-- The mark of a reading. -/
theorem IsReadBoundary.mark {z : (D.Pins 0 0) _⦋0⦌} {Fa P : e ⟶ a} {r : Fa ≅ P}
    (h : D.IsReadBoundary W u z r) :
    markOf (pinnedMark _) u = e.mark ∧
      markOf (pinnedMark _) ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) z) = a.mark := by
  have hc : ∀ v : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) P.edge =
      (![u, (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) z] :
        Fin 2 → levelPoint (pinned (labelCells M m)) 0) v := fun v ↦
    (h.column v).trans (degenerateColumn_zero _)
  refine ⟨?_, ?_⟩
  · refine (congrArg (markOf _) (hc 0)).symm.trans (Eq.trans ?_ P.start_eq)
    exact congrArg (fun θ ↦ markOf (pinnedMark _) (levelMap θ P.edge)) (by decide)
  · refine (congrArg (markOf _) (hc 1)).symm.trans (Eq.trans ?_ P.end_eq)
    exact congrArg (fun θ ↦ markOf (pinnedMark _) (levelMap θ P.edge)) (by decide)

/-- **Readings move up** along pinned columns. -/
theorem IsReadBoundary.exists_above (c : (D.Pins 0 1) _⦋0⦌) {Fa P : e ⟶ a} {r : Fa ≅ P}
    (h : D.IsReadBoundary W u ((D.colEnd 0).app (op ⦋0⦌) c) r) :
    ∃ (P' : e ⟶ a) (r' : Fa ≅ P'),
      D.IsReadBoundary W u ((D.colEnd 1).app (op ⦋0⦌) c) r' ∧
        D.IsReadColumn hW hu hF c r r' := by
  obtain ⟨P', hP'⟩ := exists_isBoundary (a := a) (e := e) hW hu h.mark.1
    (congrArg (fun k ↦ k.app (op ⦋0⦌) ((D.colEnd 1).app (op ⦋0⦌) c)) (D.fst_pinnedι 0))
    ((D.markOf_colEnd c 1 0).trans h.mark.2)
  obtain ⟨ω, hω⟩ := D.exists_isTransport hW hu hM hF c (P := P) (P' := P') h hP'
  exact ⟨P', r ≪≫ ω, hP', ω, hω, rfl⟩

/-- **Readings move down** along pinned columns. -/
theorem IsReadBoundary.exists_below (c : (D.Pins 0 1) _⦋0⦌) {Fa P' : e ⟶ a} {r' : Fa ≅ P'}
    (h : D.IsReadBoundary W u ((D.colEnd 1).app (op ⦋0⦌) c) r') :
    ∃ (P : e ⟶ a) (r : Fa ≅ P),
      D.IsReadBoundary W u ((D.colEnd 0).app (op ⦋0⦌) c) r ∧
        D.IsReadColumn hW hu hF c r r' := by
  obtain ⟨P, hP⟩ := exists_isBoundary (a := a) (e := e) hW hu h.mark.1
    (congrArg (fun k ↦ k.app (op ⦋0⦌) ((D.colEnd 0).app (op ⦋0⦌) c)) (D.fst_pinnedι 0))
    ((D.markOf_colEnd c 0 1).trans h.mark.2)
  obtain ⟨ω, hω⟩ := D.exists_isTransport hW hu hM hF c (P := P) (P' := P') hP h
  exact ⟨P, r' ≪≫ ω.symm, hP, ω, hω, by simp⟩

/-- A transport between readings at the ends of a pinned column. -/
theorem exists_isTransport_of_read (hF : Canon.IsInjectivelyFibrant M) (c : (D.Pins 0 1) _⦋0⦌)
    {Fa P P' : e ⟶ a} {r : Fa ≅ P}
    {r' : Fa ≅ P'} (h : D.IsReadBoundary W u ((D.colEnd 0).app (op ⦋0⦌) c) r)
    (h' : D.IsReadBoundary W u ((D.colEnd 1).app (op ⦋0⦌) c) r') :
    ∃ ω : P ≅ P', D.IsTransport hW hu hM hF c ω :=
  D.exists_isTransport hW hu hM hF c h h'

/-- A reading along the long side of a column of two intervals is the composite of those along
its parts. -/
theorem IsReadColumn.comp {c : (D.Pins 0 2) _⦋0⦌} {Fa P₀ P₁ P₂ : e ⟶ a} {r₀ : Fa ≅ P₀}
    {r₁ : Fa ≅ P₁} {r₂ : Fa ≅ P₂}
    (h₀ : D.IsReadColumn hW hu hF
      ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (2 : Fin 3))).app (op ⦋0⦌) c) r₀ r₁)
    (h₁ : D.IsReadColumn hW hu hF
      ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 3))).app (op ⦋0⦌) c) r₁ r₂)
    (hP₀ : D.IsReadBoundary W u ((D.colEnd 0).app (op ⦋0⦌)
      ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌) c)) r₀)
    (hP₂ : D.IsReadBoundary W u ((D.colEnd 1).app (op ⦋0⦌)
      ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌) c)) r₂) :
    D.IsReadColumn hW hu hF
      ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌) c) r₀ r₂ := by
  obtain ⟨ω₀, hω₀, rfl⟩ := h₀
  obtain ⟨ω₁, hω₁, rfl⟩ := h₁
  obtain ⟨ω₂, hω₂⟩ := D.exists_isTransport_of_read hW hu hF _ hP₀ hP₂
  refine ⟨ω₂, hω₂, ?_⟩
  rw [IsTransport.comp D hW hu hM hω₀ hω₁ hω₂, Iso.trans_assoc]

/-- **Values read agree along squares** whose members are joined to degenerate ones. -/
theorem IsReadRow.square (z : (D.Pins 1 1) _⦋0⦌)
    (d₀ : (D.members.obj (Local.Index.mk m (cellIndex 1 0))) _⦋0⦌)
    (hz : SSet.π₀.mk ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = SSet.π₀.mk
      ((D.members.map (cellMap m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀))
    {R₀ R₁ : a ⟶ b} {Fa P₀ P₁ : e ⟶ a} {Fb Q₀ Q₁ : e ⟶ b} {r₀ : Fa ≅ P₀} {r₁ : Fa ≅ P₁}
    {s₀ : Fb ≅ Q₀} {s₁ : Fb ≅ Q₁}
    (hr : D.IsReadColumn hW hu hF ((D.squareColumn 0).app (op ⦋0⦌) z) r₀ r₁)
    (hs : D.IsReadColumn hW hu hF ((D.squareColumn 1).app (op ⦋0⦌) z) s₀ s₁)
    (hR₀ : edgeSource (pinned (labelCells M m) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = R₀.edge)
    (hR₁ : edgeTarget (pinned (labelCells M m) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = R₁.edge)
    {v₀ : Fa ≫ R₀ ⟶ Fb} {v₁ : Fa ≫ R₁ ⟶ Fb}
    (h₀ : D.IsReadRow W u ((D.squareRow 0).app (op ⦋0⦌) z) r₀ s₀ v₀)
    (h₁ : D.IsReadRow W u ((D.squareRow 1).app (op ⦋0⦌) z) r₁ s₁ v₁) :
    v₀ = Fa ◁ (HoPoint.edgeHom (p := R₀.point) (q := R₁.point)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) hR₀ hR₁ : R₀ ⟶ R₁) ≫ v₁ := by
  obtain ⟨ωa, hωa, rfl⟩ := hr
  obtain ⟨ωb, hωb, rfl⟩ := hs
  obtain ⟨-, V₀, hV₀, rfl⟩ := h₀
  obtain ⟨-, V₁, hV₁, rfl⟩ := h₁
  have e := D.value_square hW hu hM hF z d₀ hz hR₀ hR₁ hV₀ hV₁ hωa hωb
  rw [← Iso.eq_comp_inv] at e
  rw [e, Iso.trans_hom, Iso.trans_inv, Bicategory.whisker_exchange_assoc]
  simp

/-- The values of a pasting, read at fixed cells. -/
theorem read_pasting {B : Type*} [Bicategory B] {e a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    {l : a ⟶ c} {Fa P₀ : e ⟶ a} {Fb P₁ : e ⟶ b} {Fc P₂ : e ⟶ c} (r₀ : Fa ≅ P₀) (r₁ : Fb ≅ P₁)
    (r₂ : Fc ≅ P₂) (k : l ⟶ f ≫ g) (Vf : P₀ ≫ f ⟶ P₁) (Vg : P₁ ≫ g ⟶ P₂) :
    r₀.hom ▷ l ≫ (P₀ ◁ k ≫ (α_ P₀ f g).inv ≫ Vf ▷ g ≫ Vg) ≫ r₂.inv =
      Fa ◁ k ≫ (α_ Fa f g).inv ≫ (r₀.hom ▷ f ≫ Vf ≫ r₁.inv) ▷ g ≫
        (r₁.hom ▷ g ≫ Vg ≫ r₂.inv) := by
  rw [Category.assoc, ← Bicategory.whisker_exchange_assoc]
  simp

/-- **Values read are pasted** on a row cut in two. -/
theorem IsReadRow.comp (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (z : (D.Pins 2 0) _⦋0⦌)
    {f : a ⟶ b} {g : b ⟶ c} {l : a ⟶ c} {P : levelPoint (pinned (labelCells M m)) 2}
    (hP : (pullback.fst _ _ : D.Pins 2 0 ⟶ _).app (op ⦋0⦌) z = P)
    (hf : edgeOf _ P 0 1 = f.edge) (hg : edgeOf _ P 1 2 = g.edge) (hl : edgeOf _ P 0 2 = l.edge)
    {Fa P₀ : e ⟶ a} {Fb P₁ : e ⟶ b} {Fc P₂ : e ⟶ c} {r₀ : Fa ≅ P₀} {r₁ : Fb ≅ P₁}
    {r₂ : Fc ≅ P₂} {vf : Fa ≫ f ⟶ Fb} {vg : Fb ≫ g ⟶ Fc} {vl : Fa ≫ l ⟶ Fc}
    (hvf : D.IsReadRow W u
      ((D.pinMap (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) z) r₀ r₁ vf)
    (hvg : D.IsReadRow W u
      ((D.pinMap (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) z) r₁ r₂ vg)
    (hvl : D.IsReadRow W u
      ((D.pinMap (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) z) r₀ r₂ vl) :
    vl = Fa ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ Fa f g).inv ≫ vf ▷ g ≫ vg := by
  obtain ⟨-, Vf, hVf, rfl⟩ := hvf
  obtain ⟨-, Vg, hVg, rfl⟩ := hvg
  obtain ⟨-, Vl, hVl, rfl⟩ := hvl
  rw [D.curve_pinMap] at hVf hVg hVl
  rw [IsRowValue.comp hW hu ((congrArg (mapPoint _) hP).symm.trans
    (congrArg (fun k ↦ k.app (op ⦋0⦌) z) (D.fst_pinnedι 2))) hf hg hl hVf hVg hVl]
  exact read_pasting r₀ r₁ r₂ _ Vf Vg

end Reading

end FusionFieldTheory.Extension.RowMembers
