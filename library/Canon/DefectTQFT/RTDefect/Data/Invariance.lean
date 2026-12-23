/-
Labels of points that no symmetry of the sphere around the point changes.
-/
import Canon.BraidRep.Basic
import Canon.DefectTQFT.RTDefect.Data.Turns
import Canon.DefectTQFT.RTDefect.PointLabels
import Canon.Published3.Braid.ClosedBraidLongitude

/-!
# Invariant states

The neighbourhood of a point of a defect has no preferred parametrisation.  So the point is labelled
by a state of the sphere around it that no symmetry of this sphere changes.

All punctures of a drawn sphere lie on its equator.  Cut at the right end this is one row: first the
lower punctures from the right to the left and then the upper ones from the left to the right.  A
state becomes a morphism from the unit to the product of this row.  A symmetry moves the punctures
of the row like the strands of a braid and turns them, and it carries walls to walls.

## Main definitions

* `DefectTQFT.RTDefect.PointLabel.IsInvariant`: states that no symmetry changes.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid
open Published3 (closedBraidLongitude.strand)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Row

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {Z : B}

/-- The product of morphisms from a row of objects to `Z`. -/
def colourUpper {m : ℕ} {Y : Fin m → B} : (∀ i, Y i ⟶ Z) → (orderedTensor Y ⟶ tensorPow Z m) :=
  Nat.rec
    (motive := fun m => ∀ Y : Fin m → B, (∀ i, Y i ⟶ Z) → (orderedTensor Y ⟶ tensorPow Z m))
    (fun _ _ => 𝟙 _) (fun _ colour _ z => z 0 ⊗ₘ colour _ fun i => z i.succ) m Y

/-- A morphism from a lower row, whose objects are bent up to the left, one after the other from the
left on, so that the object `i` ends in `Z` by `c i`. -/
def bendLower {n m N : ℕ} (h : n + m = N) {X : Fin n → B} (c : ∀ i, 𝟙_ B ⟶ Z ⊗ X i) :
    (orderedTensor X ⟶ tensorPow Z m) → (𝟙_ B ⟶ tensorPow Z N) :=
  Nat.rec
    (motive := fun n => ∀ m, n + m = N → ∀ X : Fin n → B, (∀ i, 𝟙_ B ⟶ Z ⊗ X i) →
      (orderedTensor X ⟶ tensorPow Z m) → (𝟙_ B ⟶ tensorPow Z N))
    (fun _ h _ _ f => f ≫ eqToHom (by rw [← h, Nat.zero_add]))
    (fun _ bend m h _ c f => bend (m + 1) (by omega) _ (fun i => c i.succ)
      ((λ_ _).inv ≫ c 0 ▷ _ ≫ (α_ _ _ _).hom ≫ Z ◁ f)) n m h X c

end Row

section Symmetry

/-- The punctures of a lower and an upper row. -/
abbrev Puncture (marks : Bool → List ℕ) : Type :=
  Σ b, Fin (marks b).length

/-- Their number. -/
abbrev size (marks : Bool → List ℕ) : ℕ :=
  (marks false).length + (marks true).length

variable {marks : Bool → List ℕ} (around : ∀ b, Fin (marks b).length → List ℕ)
  (back : ∀ b, Fin (marks b).length → ℕ)

/-- The place of a puncture on the equator, which is cut at its right end. -/
def place : Puncture marks → Fin (size marks)
  | ⟨false, i⟩ => Fin.castAdd _ i.rev
  | ⟨true, i⟩ => Fin.natAdd _ i

/-- The way from a point behind the equator to the wall `m` at a puncture, compared with the
straight way to the puncture, in the free group of the loops around the punctures.  To a wall in
front of the equator it leads around the left end of the row, and full turns go around the
puncture. -/
def way (q : Puncture marks) (m : ℤ) : FreeGroup (Fin (size marks)) :=
  let T : ℤ := (around q.1 q.2).length
  (if m % T < back q.1 q.2 then 1 else
    (((List.finRange _).take (if q.1 then place q else place q + 1)).map FreeGroup.of).prod) *
      FreeGroup.of (place q) ^ (if q.1 then -(m / T) else m / T)

variable {L : Fin 4 → Type u} (S : StratifiedComplex L 1)

/-- The wall `m` at `q` and the wall `m'` at `q'` are the two ends of a piece.  The walls at a
puncture are counted from the tangent vector on, again and again. -/
def IsJoined (q q' : Puncture marks) (m m' : ℤ) : Prop :=
  let wall (q : Puncture marks) (m : ℤ) : Option ℕ :=
    (around q.1 q.2)[(m % (around q.1 q.2).length).toNat]?
  ∃ l u u', wall q m = some u ∧ wall q' m' = some u' ∧ IsPiece S {v | ∃ b, v ∈ marks b} l ∧
    [(marks q.1)[q.2], u] <+: l ∧ [(marks q'.1)[q'.2], u'] <+: l.reverse

variable {X Y : Type v} (strand : ∀ b, Fin (marks b).length → X ⊕ Y)

/-- The braid `β` moves the punctures by `π` and turns them by `r` walls in a **symmetry** of the
decorated sphere: lines and walls at the punctures remain, and every piece of wall is carried to a
piece of wall, along the same way on the sphere without the punctures. -/
def IsSymmetry (β : BraidGroup (size marks)) (π : Equiv.Perm (Puncture marks))
    (r : Puncture marks → ℤ) : Prop :=
  (∀ q, (π q).1 = q.1 ∧ strand (π q).1 (π q).2 = strand q.1 q.2 ∧
    place (π q) = BraidGroup.toPerm _ β (place q)) ∧
  ∀ q q' m m', IsJoined around S q q' m m' →
    IsJoined around S (π q) (π q') (m + r q) (m' + r q') ∧
    (artinRepresentation _ β ((way around back q m)⁻¹ * way around back q' m'))⁻¹ *
      (closedBraidLongitude.strand β (place q) * (way around back (π q) (m + r q))⁻¹ *
        way around back (π q') (m' + r q') * (closedBraidLongitude.strand β (place q'))⁻¹) ∈
      Subgroup.normalClosure {((List.finRange (size marks)).map FreeGroup.of).prod}

/-- The wall with the face `t` passes the puncture `q` or ends there. -/
def IsOn (q : Puncture marks) (t : Finset ℕ) : Prop :=
  ∃ v ∈ t, Relation.ReflTransGen (fun u v => S.label {v} = S.label t ∧
    S.label {u, v} = S.label t) (marks q.1)[q.2] v

/-- Walls with the same label pass like punctures in the same order if both are closed, and also if
both end at lines.  So every symmetry of the decorated sphere can be moved along the walls until it
keeps the punctures.  Which punctures a wall passes is a matter of the drawing, and every decorated
sphere can be drawn in this way (`DefectTQFT.RTDefect.exists_hasLikeWalls`). -/
def HasLikeWalls : Prop :=
  let own (t : Finset ℕ) (q : Puncture marks) : Prop := IsOn S q t ∧ (strand q.1 q.2).isRight
  ∀ t t' w, S.label t = some ⟨2, w⟩ → S.label t' = some ⟨2, w⟩ →
    ((∀ q, IsOn S q t → own t q) ↔ ∀ q, IsOn S q t' → own t' q) →
      ∃ e : Equiv.Perm (Puncture marks), ∀ q, own t q → own t' (e q) ∧
        (e q).1 = q.1 ∧ strand (e q).1 (e q).2 = strand q.1 q.2 ∧ ∀ q' m m', own t q' →
          IsJoined around S q q' m m' → IsJoined around S (e q) (e q') m m'

end Symmetry

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back}

/-- A state of the sphere around a point is **invariant** if no symmetry of the sphere changes it.

These are the invariant states of the source, whatever strands meet the point.  Let `H_f` be what
remains of the ball on the sphere without its image under an embedding `f` into itself.  Over an
algebraically closed field a label is invariant exactly if the value of `H_f` in the
Reshetikhin–Turaev theory fixes its state for every `f`.  This is proved for the ribbonisations of
`H_f` (`DefectTQFT.RTDefect.PointLabel.isInvariant_iff_forall_isRest`) and for the maps that they
give on the state space of the sphere with its walls
(`DefectTQFT.RTDefect.PointLabel.isInvariant_iff_forall_comp`).

The neighbourhood of the point can be parametrised in many ways, and a symmetry leads from one to
another.  It acts on states by the braid of the punctures and by the turns of the strands there.
The morphisms `c` and `z` end equal strands alike in copies of one object `Z`, so that the braid
group acts on the row.  For this the sphere is drawn with like walls, as every decorated sphere can
be (`DefectTQFT.RTDefect.exists_hasLikeWalls`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.25
See more: cmrss-reshetikhin-turaev-tqfts p.17
Convention: Σ is drawn with like walls, as every Σ can be; if its regions have several categories, Z is the theory of their product. -/
def PointLabel.IsInvariant (x : PointLabel h)
    (_ : HasLikeWalls d.around d.sphere d.strand) : Prop :=
  ∀ β π r, IsSymmetry d.around back d.sphere d.strand β π r →
    ∀ ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj,
      (∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) →
        ∀ (Z : (regionProduct E d.regions).carrier) (c : ∀ X : StrandLabel P E _, 𝟙_ _ ⟶ Z ⊗ X.obj)
          (z : ∀ X : StrandLabel P E _, X.obj ⟶ Z),
          bendLower rfl (fun i => c (d.strand false i) ≫ Z ◁ (ρ false i).inv)
              (x.hom ≫ colourUpper fun i => (ρ true i).hom ≫ z (d.strand true i)) ≫
                (rep Z (size d.marks) β).hom =
            bendLower rfl (fun i => c (d.strand false i))
              (x.hom ≫ colourUpper fun i => z (d.strand true i))

end DefectTQFT.RTDefect

end
