import Canon.CobordismLow.Structured.Proofs.Frames.MapPointFamily
import Canon.CobordismLow.Structured.Proofs.Opens.Deform
import Canon.CobordismLow.Structured.Proofs.Opens.Embed
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Fields of classes over part of a space

For a subspace of a space with an action of the orthogonal group that the group keeps, the classes
of its points and vectors are a subspace of the classes of all points and vectors.  So bordisms
with fields of classes over it are the bordisms with fields of classes all over it, and a
deformation defined only on the subspace already gives weak equivalences between subdiagrams
given by where the classes lie.

## Main definitions

* `CobordismLow.classesOver A`: the classes of points in `A`.
* `CobordismLow.inclPoint A`: the inclusion of `A`.

## Main results

* `CobordismLow.isEmbedding_mapPoint_inclPoint`: classes of `A` are a subspace of all classes.
* `CobordismLow.isWeakEquivalence_homOfLE_classesOver`: deforming inside `B` into `A`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open scoped unitInterval

noncomputable section

namespace CobordismLow

variable {n : ℕ} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- The action on an invariant subspace is continuous. -/
instance continuousSMul_subMulAction (A : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P) :
    ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) A :=
  IsInducing.subtypeVal.continuousSMul continuous_id fun {_ _} => rfl

/-- A class is over an invariant set when the points representing it are in the set. -/
def classesOver (A : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P)
    (x : (structureClassType n P).Value) : Prop :=
  Quotient.liftOn x (fun z => z.1 ∈ A) fun _ _ ⟨g, h, _⟩ => propext
    ⟨fun hz => h ▸ A.smul_mem g hz, fun hz => (A.smul_mem_iff' g).1 (h.symm ▸ hz)⟩

/-- The inclusion of an invariant subspace. -/
def inclPoint (A : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P) : C(A, P) :=
  ⟨Subtype.val, continuous_subtype_val⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] in
/-- The inclusion is equivariant. -/
theorem inclPoint_smul (A : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (x : A) : inclPoint A (g • x) = g • inclPoint A x :=
  rfl

variable (A : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P)

/-- The classes coming from an invariant subspace are over it. -/
theorem classesOver_mapPoint (x : (structureClassType n A).Value) :
    classesOver A (mapPoint (inclPoint A) (inclPoint_smul A) x) := by
  induction x using Quotient.inductionOn with | _ z =>
  exact z.1.2

/-- Every class over an invariant subspace comes from it. -/
theorem mem_range_mapPoint_inclPoint (y : (structureClassType n P).Value)
    (h : classesOver A y) : y ∈ range (mapPoint (inclPoint A) (inclPoint_smul A)) := by
  induction y using Quotient.inductionOn with | _ z =>
  exact ⟨Quotient.mk _ (⟨z.1, h⟩, z.2), rfl⟩

/-- The classes of an invariant subspace form a subspace of all classes. -/
theorem isEmbedding_mapPoint_inclPoint :
    IsEmbedding (mapPoint (n := n) (inclPoint A) (inclPoint_smul A)) := by
  have hinj : Function.Injective (mapPoint (n := n) (inclPoint A) (inclPoint_smul A)) :=
    mapPoint_injective (inclPoint_smul A) Subtype.val_injective
  refine ⟨⟨le_antisymm (mapPoint (inclPoint A) (inclPoint_smul A)).continuous.le_induced
    fun U hU => ?_⟩, hinj⟩
  obtain ⟨O, hO, hOU⟩ := ((IsInducing.subtypeVal (t := (A : Set P))).prodMap
    (IsInducing.id (X := Fin n → Canon.Bordism.Ambient n))).isOpen_iff.1
    (hU.preimage continuous_quotient_mk')
  refine ⟨Quotient.mk (structureClassSetoid P) '' O, isOpenQuotientMap_class.isOpenMap O hO, ?_⟩
  ext x
  induction x using Quotient.inductionOn with | _ z =>
  constructor
  · rintro ⟨o, ho, hoz⟩
    obtain ⟨g, h₁, -⟩ := Quotient.exact hoz
    have hoA : o.1 ∈ A := (A.smul_mem_iff' g).1 (h₁.symm ▸ z.1.2)
    have hU' : ((⟨o.1, hoA⟩, o.2) : A × (Fin n → Canon.Bordism.Ambient n)) ∈
        Quotient.mk (structureClassSetoid A) ⁻¹' U := hOU ▸ ho
    have heq : mapPoint (inclPoint A) (inclPoint_smul A) (Quotient.mk _ (⟨o.1, hoA⟩, o.2)) =
        mapPoint (inclPoint A) (inclPoint_smul A) (Quotient.mk _ z) := hoz
    exact hinj heq ▸ hU'
  · intro hz
    have hz' : z ∈ Prod.map Subtype.val id ⁻¹' O := hOU.symm ▸ hz
    exact ⟨_, hz', rfl⟩

/-- A value is admissible when its class in the whole space is. -/
theorem isAdmissible_of_mapPoint (W : Submodule ℝ (Canon.Bordism.Ambient n))
    (x : (structureClassType n A).Value)
    (h : (structureClassType n P).IsAdmissible W (mapPoint (inclPoint A) (inclPoint_smul A) x)) :
    (structureClassType n A).IsAdmissible W x := by
  intro u w e
  exact h u.1 w (congrArg (mapPoint (inclPoint A) (inclPoint_smul A)) e)

variable {A}

variable {B : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P}

/-- **Deformations inside a part.** If an invariant subspace `B` deforms equivariantly into an
invariant subspace `A` of it, keeping `A`, then the bordisms with classes over `A` include by a
weak equivalence in those with classes over `B`, at every index. -/
theorem isWeakEquivalence_homOfLE_classesOver (hAB : ∀ p, p ∈ A → p ∈ B) (L : C(I × B, B))
    (hL : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) x, L (t, g • x) = g • L (t, x))
    (h₀ : ∀ x, L (0, x) = x) (h₁ : ∀ x, (L (1, x)).1 ∈ A)
    (hA : ∀ t (x : B), x.1 ∈ A → (L (t, x)).1 ∈ A) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (Opens.valueSub_mono
      (D := structureClassType n P) (P := classesOver A) (Q := classesOver B)
      fun y hy => by
        induction y using Quotient.inductionOn with | _ z =>
        exact hAB _ hy)).app d) := by
  let ι := mapPoint (n := n) (inclPoint B) (inclPoint_smul B)
  have hadm := isAdmissible_mapPoint (n := n) (inclPoint B) (inclPoint_smul B)
  have hv : ∀ t W x, (structureClassType n B).IsAdmissible W x →
      (structureClassType n B).IsAdmissible W (Opens.atTime (mapPointFamily L hL) t x) :=
    fun t W x h => isAdmissible_mapPoint (n := n) _ (hL t) W x h
  have hwe := Opens.isWeakEquivalence_homOfLE_valueSub (D := structureClassType n B)
    (P := fun x => classesOver A (ι x)) (Q := fun x => classesOver B (ι x))
    (fun x _ => classesOver_mapPoint B x) (mapPointFamily L hL) hv
    (fun x => Quotient.inductionOn x fun z =>
      congrArg (Quotient.mk _) (Prod.ext (h₀ z.1) rfl))
    (fun x _ => Quotient.inductionOn x fun z => h₁ z.1)
    (fun t x => Quotient.inductionOn x fun z hz => hA t z.1 hz)
    (fun t x _ => classesOver_mapPoint B _) d
  have hlow : ∀ y, classesOver A y → classesOver B y := fun y hy => by
    induction y using Quotient.inductionOn with | _ z =>
    exact hAB _ hy
  have hiA := Opens.isIso_restrictMap_fieldBordMap ι hadm (classesOver A)
    (isEmbedding_mapPoint_inclPoint B) (isAdmissible_of_mapPoint B)
    fun y hy => mem_range_mapPoint_inclPoint B y (hlow y hy)
  have hiB := Opens.isIso_restrictMap_fieldBordMap ι hadm (classesOver B)
    (isEmbedding_mapPoint_inclPoint B) (isAdmissible_of_mapPoint B)
    fun y hy => mem_range_mapPoint_inclPoint B y hy
  have hsq := congrArg (fun φ => φ.app d) (Local.Sub.homOfLE_restrictMap
    (Opens.fieldBordMap ι hadm) (Opens.mapsInto_fieldBordMap ι hadm (classesOver A))
    (Opens.mapsInto_fieldBordMap ι hadm (classesOver B))
    (Opens.valueSub_mono fun x _ => classesOver_mapPoint B x) (Opens.valueSub_mono hlow))
  simp only [NatTrans.comp_app] at hsq
  rw [← IsIso.inv_comp_eq] at hsq
  rw [← hsq]
  exact (isWeakEquivalence_of_isIso _).comp (hwe.comp (isWeakEquivalence_of_isIso _))

end CobordismLow
