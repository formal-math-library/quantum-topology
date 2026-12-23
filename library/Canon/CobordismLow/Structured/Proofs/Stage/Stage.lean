import Canon.CobordismLow.Structured.Proofs.Stage.Chains
import Canon.CobordismLow.Structured.Proofs.Stage.Images
import Canon.CobordismLow.Structured.Proofs.Stage.Insertion
import Canon.CobordismLow.Structured.Proofs.Stage.Marks
import Canon.CobordismLow.Structured.Proofs.Stage.Segal

/-!
# Stage locality

Let an insertion system make every simplex marked by `V` the deletion of one satisfying `G`, and
let `Y` be a subdiagram whose simplices satisfy `G` with the largest mark.  When the images of
the marked simplices in `Y` are cut out locally and the marks valid on each simplex have a
contractible nerve, `Y` includes locally in the simplices marked near each parameter.

## Main definitions

* `CobordismLow.Local.IsSpanMonotone Y i`: membership in `Y` passes to smaller faces, measured by
  the span in the direction `i`.

## Main results

* `CobordismLow.Local.isLocal_imageSub`: the Segal criterion for the images in `Y`.
* `CobordismLow.Local.isLocal_le_locallyMarked`: locality of the stage.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.Local

variable {N : ℕ} {X : Diagram N} {P : Type}

/-- Membership in a subdiagram of the images of a simplex passes to maps with fewer labels, a
smaller span in the direction `i` and fewer vertices in the other directions. -/
def IsSpanMonotone (Y : Sub X) (i : Fin N) : Prop :=
  ∀ {r : ℕ} {k : Fin N → SimplexCategory} {d d' : Index N} {L : SimplexCategoryᵒᵖ}
    (σ : (X.obj (Index.mk r k)).obj L) (f : Index.mk r k ⟶ d) (g : Index.mk r k ⟶ d'),
    labels f ⊆ labels g → vertexMap g i 0 ≤ vertexMap f i 0 →
      vertexMap f i (Fin.last _) ≤ vertexMap g i (Fin.last _) →
        (∀ j, j ≠ i → (face f).1 j ⊆ (face g).1 j) →
          Y.Mem ((X.map g).app L σ) → Y.Mem ((X.map f).app L σ)

variable [PartialOrder P] {G : Marking X P} {L : SimplexCategoryᵒᵖ}

omit [PartialOrder P] in
/-- When a marked simplex maps into `Y` along every map whose span in the direction `i` is a unit
interval, its images in `Y` are cut out locally. -/
theorem isLocal_imageSub {Y : Sub X} {i : Fin N} (hY : IsSpanMonotone Y i)
    (hunit : ∀ {r : ℕ} {k : Fin N → SimplexCategory} {d : Index N}
      {σ : (X.obj (Index.mk r k)).obj L} {S : P}, G.Holds σ S → ∀ f : Index.mk r k ⟶ d,
        (vertexMap f i (Fin.last _)).val ≤ (vertexMap f i 0).val + 1 →
          Y.Mem ((X.map f).app L σ))
    (x : Marked G L) : IsLocal (imageSub (subMarking Y) x).ι := by
  obtain ⟨⟨r, k⟩, σ, S, hσ⟩ := x
  exact isLocal_of_unitIntervals (r := r) (k := k.unop) _ i
    (fun f g h₁ h₂ h₃ h₄ h ↦ hY σ f g h₁ h₂ h₃ h₄ h) fun f hf ↦ hunit hσ f hf

variable {V : StableMarking X P} (I : InsertionSystem G V) (pl : Pullbacks X) (Y : Sub X)
  (top : P) (htop : ∀ S : P, S ≤ top)
  (hYG : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L},
    Y.Mem y → G.Holds y top)
  (hseg : ∀ (L : SimplexCategoryᵒᵖ) (x : Marked G L), IsLocal (imageSub (subMarking Y) x).ι)

include hseg in
/-- The marked arrows with image in `Y` include locally in all of them. -/
theorem isLocal_barIncl_sub :
    IsLocal (diagonal.map (barIncl (G := G) (R := subMarking Y) (R' := allMarking)
      fun _ ↦ trivial)) :=
  isLocal_of_degrees _ fun L ↦ isLocal_barDegree_incl (R := allMarking) (R' := subMarking Y)
    (fun _ ↦ trivial) (fun _ _ ↦ trivial) (fun h ↦ h) L (hseg L)

include htop hYG in
/-- The marked arrows with image in `Y` and the largest mark include locally in those with image
in `Y`. -/
theorem isLocal_barIncl_top :
    IsLocal (diagonal.map (barIncl (G := G) (R := topMarking Y top) (R' := subMarking Y)
      fun h ↦ h.1)) := by
  refine (isLocal_barToImage (G := G) (R := subMarking Y) (Y := Y) (fun h ↦ h) top htop hYG
    fun h ↦ h).of_comp_right ?_
  rw [← Functor.map_comp]
  exact isLocal_barToImage (G := G) (R := topMarking Y top) (Y := Y) (fun h ↦ h.1) top htop hYG
    fun h ↦ ⟨h, rfl⟩

include I htop hYG hseg in
/-- The simplices of `Y` with the largest mark include locally in the marked points. -/
theorem isLocal_imageToPoints :
    IsLocal (diagonal.map (imageToPoints (V := V) (Y := Y) top fun h ↦ I.holds (hYG h))) := by
  refine (isLocal_barToImage (G := G) (R := topMarking Y top) (Y := Y) (fun h ↦ h.1) top htop
    hYG fun h ↦ ⟨h, rfl⟩).of_comp_left ?_
  rw [← Functor.map_comp, ← barIncl_barToPoints (R := topMarking Y top) (R' := allMarking)
    top (fun h ↦ h.1) (fun h ↦ I.holds (hYG h)) (fun h ↦ h.2) (fun _ ↦ trivial) I.holds]
  have e : barIncl (G := G) (R := topMarking Y top) (R' := allMarking) (fun _ ↦ trivial) =
      barIncl (R := topMarking Y top) (R' := subMarking Y) (fun h ↦ h.1) ≫
        barIncl (fun _ ↦ trivial) := rfl
  rw [e, Functor.map_comp, Functor.map_comp]
  exact ((isLocal_barIncl_top Y top htop hYG).comp (isLocal_barIncl_sub Y hseg)).comp
    (isLocal_diagonal_map_of_levelwise _ fun L d ↦ I.isWeakEquivalence_toPoint L d)

variable (hpull : ∀ {d : Index N} {m n : ℕ}
  (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n)) {σ : (X.obj d) _⦋n⦌} {S : P},
  V.Holds σ S → V.Holds (pl.pull u σ) S)

include I hYG hpull in
/-- The simplices of `Y` are marked near each parameter, by the largest mark. -/
theorem le_locallyMarked_of_top : Y ≤ locallyMarked V pl :=
  fun _ _ _ h ↦ le_locallyMarked V pl hpull (I.holds (hYG h))

include htop hseg in
/-- Stage locality: `Y` includes locally in the simplices marked near each parameter. -/
theorem isLocal_le_locallyMarked
    (hcontr : ∀ {d : Index N} {n : ℕ} (σ : (X.obj d) _⦋n⦌) (S : P), V.Holds σ S →
      Canon.IsContractibleSSet (nerve {S : P // V.Holds σ S})) :
    IsLocal (Sub.homOfLE (le_locallyMarked_of_top I pl Y top hYG hpull)) := by
  have e : Sub.homOfLE (le_locallyMarked_of_top I pl Y top hYG hpull) =
      (degreesIso Y.toDiagram).inv ≫
        diagonal.map (imageToPoints (V := V) top fun h ↦ I.holds (hYG h)) ≫
          pointsToMarks V ≫ markToLocally V pl hpull := rfl
  rw [e]
  exact (isLocal_of_isIso _).comp ((isLocal_imageToPoints I Y top htop hYG hseg).comp
    ((isLocal_of_isIso (pointsToMarks V)).comp (isLocal_of_levelwise fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1
        (isWeakEquivalence_markToLocally V pl hpull hcontr d))))

end CobordismLow.Local
