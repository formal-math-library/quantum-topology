/-
Extensions with colimit cocones on operadic nerves are symmetric monoidal.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionInvariance
import Canon.HomologyTheories.Proofs.Monoidal.PushCriterion
import Canon.HomologyTheories.Proofs.Monoidal.TransformationInverted

/-!
# Extensions with colimit cocones are symmetric monoidal

Let a map out of an operadic nerve have a section with colimit cocones, for all maps of pointed
finite sets, on the vertices with a property over every vertex, and let it send the coCartesian
edges between these vertices to coCartesian edges.  If every push is the last component of a
transformation with coCartesian components whose two diagrams have values with the property and
are cofinal over both ends, the map is a symmetric monoidal functor.

See more: Lurie, *Higher algebra*, the proof of Theorem 5.5.2.5.

## Main results

* `HomologyTheories.isSymMonFunctor_of_pushDiagrams`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve
open InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension (PartialSection sliceCocone vertexValue vertexObj slice)

namespace HomologyTheories

noncomputable section

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The map of the nerve of the category of families to the operadic nerve. -/
abbrev familyNerve : nerve (Fam U hC) ⟶ OperadicNerve U hC :=
  CoherentNerve.ofNerve (Fam U hC)

/-- A diagram of families continued by a greatest element *is cofinal* on the vertices with a
property when its chains continued by the greatest element make a cofinal map into these vertices
over the last family. -/
def IsCofinalDiagram (P : (OperadicNerve U hC) _⦋0⦌ → Prop) {T : Type (u + 1)} [Preorder T]
    (G : WithTop T ⥤ Fam U hC) : Prop :=
  (∀ t : T, P (vertex (G.obj (t : WithTop T)))) ∧
    ∃ ρ : nerve T ⟶ (slice P (vertex (G.obj ⊤)) : SSet.{u + 1}), SSet.IsCofinal ρ ∧
      ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (ρ.app m t).1.1 =
        familyNerve.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ G)

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {P : (OperadicNerve U hC) _⦋0⦌ → Prop}

/-- The vertex of a family as the image of its chain of length zero. -/
theorem familyNerve_app_mk₀ (X : Fam U hC) :
    (familyNerve (U := U) (hC := hC)).app (op ⦋0⦌) (ComposableArrows.mk₀ X) = vertex X :=
  CoherentNerve.vertex_ext rfl

/-- A map out of an operadic nerve with colimit cocones on the vertices with a property, which
is monoidal on these vertices, is a symmetric monoidal functor when every push is the last
component of a transformation with coCartesian components between cofinal diagrams. -/
theorem isSymMonFunctor_of_pushDiagrams (hq : IsSymmetricMonoidal q)
    (hempty : ∃ S₀ : C, IsEmpty (U.obj S₀) ∧ ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (hsum : ∀ A B : C, ∃ (S : C) (inl : A ⟶ S) (inr : B ⟶ S),
      IsBinaryDisjointUnion U A B S inl inr)
    (b : OperadicNerve U hC ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = proj U hC)
    (hcol : ∀ (x : (OperadicNerve U hC) _⦋0⦌) (c : SegalGamma)
      (h : vertexObj (proj U hC ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := P) (sectionOfMap _ hb) x h)
        (vertexValue _ (sectionOfMap _ hb) x h))
    (hdisks : ∀ (A B : Fam U hC) (f : A ⟶ B), P (vertex A) → P (vertex B) →
      IsCoCartesianEdge (proj U hC) (edge f) →
        IsCoCartesianEdge q ((b ≫ elementsToTotal q).app _ (edge f)))
    (hpush : ∀ (X : Fam U hC) (l : ℕ) (α : Fin X.1 → Option (Fin l)) (Y : Fin l → C)
      (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)
      (hY : ∀ j, IsDisjointUnion U (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j)
        (inc j)),
      ∃ (T : Type (u + 1)) (_ : Preorder T) (G₀ G₁ : WithTop T ⥤ Fam U hC) (η : G₀ ⟶ G₁),
        edge (η.app ⊤) = edge (Fam.pushHom X α Y inc hY) ∧
        (∀ t : T, IsCoCartesianEdge (proj U hC) (edge (η.app (t : WithTop T)))) ∧
        IsCofinalDiagram P G₀ ∧ IsCofinalDiagram P G₁) :
    IsSymMonFunctor (proj U hC) q (b ≫ elementsToTotal q) := by
  have hgq : (b ≫ elementsToTotal q) ≫ q = proj U hC :=
    (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).trans
        ((congrArg (b ≫ ·) (elementsToRelativeNerve_base (I := FinPtd.{u + 1}) (p := q))).symm.trans
          ((Category.assoc _ _ _).symm.trans hb)))
  let Φ := sectionOfMap _ hb
  have hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (b ≫ elementsToRelativeNerve q) (Φ.toMap ≫ (segalReindexIso (straighten q)).hom) := by
    have := quasicategory_relativeNerve_finPtd (straighten q) fun _ =>
      quasicategory_straightenObj hq.isCoCartesianFibration _
    have := innerFibration_of_quasicategory_nerve (relativeNerveBase (straighten q))
    have e : mapOfSection Φ = b ≫ elementsToRelativeNerve q := mapOfSection_sectionOfMap _ hb
    exact e.symm ▸ AreNaturallyEquivalentOver.refl_of_quasicategory _ _
  refine isSymMonFunctor_of_push hq hempty hsum hgq hg
    fun X l α Y inc hY c k => ?_
  obtain ⟨T, _, G₀, G₁, η, hη, hcc, ⟨hG₀, ρ₀, hρ₀, hρ₀N⟩, hG₁, ρ₁, hρ₁, hρ₁N⟩ :=
    hpush X l α Y inc hY
  have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
    quasicategory_straightenObj hq.isCoCartesianFibration _
  refine isEquivalenceEdge_val_of_transformation (proj U hC ≫ toSegalNerve) (P := P) Φ
    (familyNerve (U := U) (hC := hC)) η (e := edge (Fam.pushHom X α Y inc hY)) hη k
    (fun x k => hcol x c k)
    (fun t => (congrArg P (familyNerve_app_mk₀ (U := U) (hC := hC) _)).mpr (hG₀ t))
    (fun t => (congrArg P (familyNerve_app_mk₀ (U := U) (hC := hC) _)).mpr (hG₁ t)) ?_
    (ρ₀ := ρ₀) hρ₀ hρ₀N (ρ₁ := ρ₁) hρ₁ hρ₁N
  rintro t _ rfl k'
  exact isEquivalenceEdge_val_of_isCoCartesianEdge hq hg
    (hdisks _ _ (η.app (t : WithTop T)) (hG₀ t) (hG₁ t) (hcc t)) k'

end

end HomologyTheories
