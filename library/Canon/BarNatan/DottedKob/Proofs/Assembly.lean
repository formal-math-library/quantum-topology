/-
Khovanov homology over an arbitrary ground ring: the relations and the planar algebra.
-/
import Canon.BarNatan.CanopolyMorphism
import Canon.BarNatan.DotlKob
import Canon.BarNatan.DotlOperation
import Canon.BarNatan.FourTubeRelation
import Canon.BarNatan.PlanarMorphism
import Canon.BarNatan.SphereRelation
import Canon.BarNatan.TorusRelation
import Canon.Lemmas.BarNatan.DottedInvariance
import Canon.Lemmas.BarNatan.DottedKhovanov
import Canon.Lemmas.BarNatan.DottedUngradedMorphism

/-!
# Khovanov homology over any ground ring: the relations and the planar algebra

Two clauses of the theorem on dotted cobordisms: the relations `S`, `T` and `4Tu` hold there, so
that `Cob³/l` maps to dotted cobordisms, and the complexes of tangles form a morphism of planar
algebras.
-/

open CategoryTheory ChangeOfRings

namespace BarNatan

/-- The graded complexes and the images of the brackets over `Cob³•/l` each descend to a morphism
of planar algebras from the oriented tangles. -/
theorem exists_isTangleMorphism_dotted (R : Type) [CommRing R] :
    (∃ (B : PlanarAlgebraB fun k => Skeleton (KomH (Mat_ (ShiftedDotted R k))))
        (Φ : ∀ s, OrientedTangle s → Skeleton (KomH (Mat_ (ShiftedDotted R s.length))))
        (B₁ : PlanarAlgebraB fun k => Skeleton (KomH (Mat_ (Cob3Dotl R k))))
        (Φ₁ : ∀ s, OrientedTangle s → Skeleton (KomH (Mat_ (Cob3Dotl R s.length)))),
      (∀ {d ks k} (D : PlanarArcDiagram (Fin d) ks k),
        (∀ Ω, B.op D (fun i => toSkeleton (C := KomH (Mat_ (ShiftedDotted R (ks i)))) ⟨Ω i⟩) =
          toSkeleton ⟨D.dottedComplexOp Ω⟩) ∧
        ∀ Ω, B₁.op D (fun i => toSkeleton (C := KomH (Mat_ (Cob3Dotl R (ks i)))) ⟨Ω i⟩) =
          toSkeleton ⟨D.dotlComplexOp Ω⟩) ∧
      (∀ (s : List Bool) (T : OrientedTangleDiagram s) (lo : LinearOrder (Fin T.numCrossings))
          (so : LinearOrder (Fin T.numCrossings → Bool)),
        let x : OrientedTangle s := Quot.mk _ T
        Φ s x = toSkeleton ⟨dottedKhovanovComplex R T lo so⟩ ∧
          Φ₁ s x = toSkeleton ⟨(toKobDotl R s.length).obj (khovanovBracket T lo so)⟩) ∧
      B.IsTangleMorphism Φ ∧ B₁.IsTangleMorphism Φ₁) := by
  obtain ⟨B, Φ, C, B', hop, hΦ, h⟩ := exists_planarAlgebra_morphism_dottedKhovanovComplex R
  obtain ⟨B₁, Φ₁, C₁, B₁', hop₁, hΦ₁, h₁⟩ := exists_planarAlgebra_morphism_dottedBracketComplex R
  refine ⟨B, Φ, B₁, Φ₁, fun {d ks k} D => ⟨hop D, fun Ω => (hop₁ D Ω).trans ?_⟩,
    fun s T lo so => ⟨hΦ s T lo so, (hΦ₁ s T lo so).2⟩, ⟨C, B', h⟩, C₁, B₁', h₁⟩
  have e : D.toArcDiagram.dotlOp D.planar = D.toArcDiagram.dotCobLift R D.planar :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f =>
      heq_of_eq (D.toArcDiagram.dotlMap_eq_dotCobLift_map R D.planar f)
  exact congrArg (fun G => toSkeleton (C := KomH (Mat_ (Cob3Dotl R k))) ⟨complexOperation G Ω⟩)
    e.symm

/-- Formal combinations of cobordisms that are related by `S`, by `T` or by `4Tu` have the same
class over dotted cobordisms. -/
theorem lift_toDotl_map_eq_of_rel (R : Type) [CommRing R] (k : ℕ) (O O' : Free ℤ (Cob3 k))
    (f g : O ⟶ O') (h : sphereRel (O := O) (O' := O') f g ∨ torusRel (O := O) (O' := O') f g ∨
      fourTubeRel (O := O) (O' := O') f g) :
    (Free.lift ℤ (Cob3.toDotl R k)).map f = (Free.lift ℤ (Cob3.toDotl R k)).map g := by
  rw [← sub_eq_zero, ← Functor.map_sub]
  have key : ∀ {S : Set (O ⟶ O')} {x : O ⟶ O'}, x ∈ AddSubgroup.closure S →
      S ⊆ localGen (k := k) O O' →
        (Free.lift ℤ (Cob3.toDotl R k)).map x = 0 := by
    intro S x hx hS
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact Cob3.lift_toDotl_eq_zero_of_mem_localGen R (hS hy)
    | zero => exact Functor.map_zero _ _ _
    | add y z _ _ hy hz => rw [Functor.map_add, hy, hz, add_zero]
    | neg y _ hy => rw [Functor.map_neg, hy, neg_zero]
  rcases h with h | h | h <;> refine key h ?_
  · exact fun y hy => Or.inl hy
  · exact fun y hy => Or.inr (Or.inl hy)
  · rintro y ⟨D, rfl⟩
    refine Or.inr (Or.inr ⟨D, ?_⟩)
    simp [fourTuTerms, sub_eq_add_neg, add_assoc]
    abel

/-- The functor to dotted cobordisms sends the class of a cobordism to its class there. -/
theorem toCob3l_comp_toDotted (R : Type) [CommRing R] (k : ℕ) :
    Cob3.toCob3l k ⋙ Cob3l.toDotted R k = Cob3.toDotl R k :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
    exact (Cob3l.toDotted_map_toCob3l R f).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The functors from `Cob³/l` to `Cob³•/l` form a morphism of canopolies. -/
theorem isCanopolyMorphism_toDotted (R : Type) [CommRing R] :
    IsCanopolyMorphism fun k => Cob3l.toDotted R k := fun D =>
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (D.toArcDiagram.dotlMap_toDotted_map R D.planar f).symm.trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end BarNatan
