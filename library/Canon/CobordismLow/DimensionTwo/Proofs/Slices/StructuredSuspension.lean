/-
Products of coloured curves with an interval, with structures from a map of colours.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CoverPoints
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Suspension
import Canon.CobordismLow.Structured.Proofs.Frames.Pairing

/-!
# Products of coloured curves with structures

A map of colours to a space of points with an action of the orthogonal group of the plane gives
the products of coloured curves with the interval fields of classes: at a point the class of the
point of its colour and of the frame of the product in a fixed direction.

## Main definitions

* `CobordismLow.Slices.structuredProduct`: the product of one family.
* `CobordismLow.Slices.structuredSuspension`: the products as a map of diagrams.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism

noncomputable section

namespace CobordismLow.Slices

variable {m m' : ℕ} {k k' : Fin 2 → ℕ} {a a' : SimplexCategory} {Y P : Type} [TopologicalSpace Y]
  [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) P]

/-- A family of coloured curves with the one direction `b` in place of its colours. -/
def directed (b : Directions)
    (σ : StructuredFamily (fieldStructure (colouredFrameType Y)) m
      (fun j : Fin 1 ↦ k j.castSucc) a) :
    StructuredFamily (fieldStructure (colouredFrameType Directions)) m
      (fun j : Fin 1 ↦ k j.castSucc) a :=
  Opens.mapValue (D := colouredFrameType Y) (E := colouredFrameType Directions)
    ⟨fun v ↦ (v.1, b), continuous_fst.prodMk continuous_const⟩ σ fun p ↦
      ⟨((σ.str : TangentField _ σ.family.total).isAdmissible p).1, trivial⟩

/-- The product of a family of coloured curves with the interval, with the classes of the points
of the colours and of the frames in the direction `b`. -/
def structuredProduct (e : C(Y, P)) (b : Directions)
    (σ : StructuredFamily (fieldStructure (colouredFrameType Y)) m
      (fun j : Fin 1 ↦ k j.castSucc) a) :
    StructuredFamily (fieldStructure (structureClassType 2 P)) m k a :=
  let φ : Framing (suspBordism σ.family : BordismFamily 2 m k a.len).total :=
    suspFraming (directed b σ)
  let colour := fun p : (suspBordism σ.family : BordismFamily 2 m k a.len).total ↦
    e (Opens.value (D := colouredFrameType Y) σ (suspBase σ.family p)).2
  ⟨suspBordism σ.family, ({
    value := fun p ↦ Quotient.mk (structureClassSetoid P) (colour p, φ.vec p)
    continuous_value := continuous_quotient_mk'.comp ((e.continuous.comp (continuous_snd.comp
      ((σ.str : TangentField (colouredFrameType Y) σ.family.total).continuous_value.comp
        ((continuous_dropPoint.comp continuous_subtype_val).subtype_mk _)))).prodMk
          φ.continuous_vec)
    isAdmissible := fun p _ v h ↦ by
      obtain ⟨g, -, rfl⟩ := Quotient.exact h
      exact ⟨(φ.changeBy (ContinuousMap.const _ g)).linearIndependent p,
        (span_range_frameSMul _ _).trans (φ.span_eq p)⟩ } :
      TangentField (structureClassType 2 P) _)⟩

/-- Products commute with reindexing. -/
theorem structuredProduct_reindex (e : C(Y, P)) (b : Directions)
    (σ : StructuredFamily (fieldStructure (colouredFrameType Y)) m
      (fun j : Fin 1 ↦ k j.castSucc) a')
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ a') :
    (structuredProduct e b (σ.reindex φ (fun j ↦ g j.castSucc) f) :
        StructuredFamily _ m' k' a) =
      (structuredProduct e b σ).reindex φ g f := by
  have h : (suspFamily (directed b (σ.reindex φ (fun j ↦ g j.castSucc) f)) :
      StructuredFamily _ m' k' a) = (suspFamily (directed b σ)).reindex φ g f :=
    (congrArg suspFamily (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl :
      directed b (σ.reindex φ (fun j ↦ g j.castSucc) f) =
        (directed b σ).reindex φ (fun j ↦ g j.castSucc) f)).trans
          (suspFamily_reindex (directed b σ) φ g f)
  exact StructuredFamily.eq_of_value_eq (congrArg Sigma.fst h :) fun _ _ _ ↦ rfl

/-- **The structured products**, as a map of diagrams on the indices in two directions. -/
def structuredSuspension (e : C(Y, P)) (b : Directions) :
    colouredFields Y ⟶ Opens.fieldBord (structureClassType 2 P) where
  app d :=
    { app := fun L ↦ ↾fun σ ↦ structuredProduct (k := fun i ↦ (d.2.unop i).len) (a := L.unop)
        e b σ
      naturality := fun L L' f ↦ by
        ext σ
        exact structuredProduct_reindex (k := fun i ↦ (d.2.unop i).len) (a' := L.unop) e b σ
          some (fun _ ↦ OrderHom.id) f.unop }
  naturality d d' u := by
    ext L σ
    refine Eq.trans ?_ (Opens.fieldBord_map_apply u _).symm
    refine (congrArg (structuredProduct (k := fun i ↦ (d'.2.unop i).len) (a := L.unop) e b)
      (Opens.fieldBord_map_apply (forgetLast.map u) σ)).trans ?_
    exact structuredProduct_reindex (k := fun i ↦ (d.2.unop i).len) e b σ _
      (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)

end CobordismLow.Slices
