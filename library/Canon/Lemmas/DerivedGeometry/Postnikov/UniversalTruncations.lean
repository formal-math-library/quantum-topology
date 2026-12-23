import Canon.Lemmas.DerivedGeometry.Postnikov.AlgebraTowers
import Canon.Lemmas.DerivedGeometry.Postnikov.Whitehead
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.ReflectionCriterion
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.LanglandsSpectral.LS.Laft.SphereClassEdges

/-!
# Truncations of animated algebras

The inclusion of the `n`-truncated animated algebras in all of them has a left adjoint.  A map to an
`n`-truncated algebra is the `n`-truncation, that is, bijective on the homotopy groups up to degree
`n`, exactly when it is universal among the maps to `n`-truncated algebras.

## Main results

* `DerivedGeometry.exists_truncationAdjunction`: the truncation functor.
* `DerivedGeometry.isTruncationEdge_iff_isUniversalArrow`: truncations are the universal maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open LanglandsSpectral

namespace DerivedGeometry

open animatedAlgebras

variable {k : Type u} [CommRing k]

variable {n : ℕ} {A B : (animatedAlgebras k) _⦋0⦌} {e : Edge A B}

/-- Truncations are isomorphisms on the classes of maps from spheres of dimension up to `n`. -/
theorem isTruncationEdge_iff_classesIso :
    IsTruncationEdge n e.edge ↔ IsTruncated n B ∧ ∀ i ≤ n, ClassesIso i e.edge := by
  refine and_congr (by rw [e.tgt_eq]) ⟨fun h i hi => (classesIso_iff_bijective i e.edge
    (bijective_piZeroChain_map e.edge _ (h 0 n.zero_le))).2 (h i hi), fun h i hi =>
      bijective_homotopyGroupMap_of_bijective_sphereClasses i e.edge _ (h i hi).bijective⟩

/-- Between `n`-truncated algebras, invertibility is read on the classes of maps from spheres of
dimension up to `n`. -/
theorem isInvertibleEdge_of_isTruncated (hA : IsTruncated n A) (hB : IsTruncated n B)
    (h : ∀ i ≤ n, ClassesIso i e.edge) : InfinityCat.IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  refine (isInvertibleEdge_iff_edge e).2 (isInvertibleEdge_of_bijective_homotopyGroups _ fun i =>
    bijective_homotopyGroupMap_of_bijective_sphereClasses i e.edge _ (ClassesIso.bijective ?_))
  obtain hi | hi := le_or_gt i n
  · exact h i hi
  · exact classesIso_of_subsingleton i e (h 0 n.zero_le) (hA i hi) (hB i hi)

/-- The components of a family of maps along an edge of the parameters. -/
theorem component_whiskerLeft_yonedaEquiv_symm {X Y T : SSet.{u}} (Ψ : X ⊗ T ⟶ Y) (e : T _⦋1⦌)
    (x : X _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ (X ◁ SSet.yonedaEquiv.symm e) ≫ Ψ) =
      Ψ.app _ (X.σ 0 x, e) := by
  rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
  exact congrArg (Ψ.app _) (Prod.ext (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => X.map θ.op x)
    (Subsingleton.elim _ _)) (SSet.yonedaEquiv.apply_symm_apply _))

variable (k n) in
/-- The inclusion of the truncated algebras has a left adjoint, whose unit consists of
truncations. -/
theorem exists_truncationAdjunction :
    ∃ (F : (⟨animatedAlgebras k, animatedAlgebras.quasicategory k⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨truncated n, have := animatedAlgebras.quasicategory k; quasicategory_fullSubcomplex _⟩)
      (adj : Adjunction F (ObjectProperty.homMk (truncated n).ι)),
      IsInvertibleTransformation adj.counit ∧
        ∀ A, IsTruncationEdge n (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ adj.unit)) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (truncated (k := k) n : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  obtain ⟨Ψ, hΨ⟩ := exists_postnikovTowers.{u} k
  obtain ⟨h₀, h⟩ := hΨ n
  let η : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k :=
    (animatedAlgebras k ◁ SSet.yonedaEquiv.symm (towerEdge n)) ≫ Ψ
  have hη (A : (animatedAlgebras k) _⦋0⦌) :
      IsTruncationEdge n (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ η)) := by
    rw [component_whiskerLeft_yonedaEquiv_symm]
    exact h A
  obtain ⟨F, adj, hu, hF⟩ := exists_adjunction_fullSubcomplex_of_conservative
    (C := ⟨animatedAlgebras k, animatedAlgebras.quasicategory k⟩) (P := {A | IsTruncated n A})
    η h₀ (fun A => (δ_zero_component η A) ▸ (hη A).1)
    (fun i : {i // i ≤ n} => classesNerve i.1)
    (fun A i => (classesIso_iff_isInvertibleEdge i.1 _).1
      (((isTruncationEdge_iff_classesIso (e := Edge.mk' _)).1 (hη A)).2 i.1 i.2))
    (fun A B e hA hB h => isInvertibleEdge_of_isTruncated hA hB fun i hi =>
      (classesIso_iff_isInvertibleEdge i e).2 (h ⟨i, hi⟩))
  exact ⟨F, adj, hF, fun A => hu ▸ hη A⟩

open Truncated.HomotopyCategory in
/-- In a triangle whose first side is an isomorphism on classes, the other sides are together. -/
theorem classesIso_iff_of_compStruct {i : ℕ} {A B C : (animatedAlgebras k) _⦋0⦌} {a : Edge A B}
    {b : Edge B C} {c : Edge A C} (s : Edge.CompStruct a b c) (ha : ClassesIso i a.edge) :
    ClassesIso i b.edge ↔ ClassesIso i c.edge := by
  simp only [classesIso_iff_isInvertibleEdge, isInvertibleEdge_iff_edge,
    SSet.isInvertibleEdge_iff_isIso_homMk] at ha ⊢
  rw [← homMk_comp_homMk (s.map (classesNerve i)).toTruncated]
  exact (isIso_comp_left_iff _ _).symm

/-- **Truncations are universal.** An arrow to an `n`-truncated algebra is the `n`-truncation
exactly when it is a universal arrow to the `n`-truncated algebras. -/
theorem isTruncationEdge_iff_isUniversalArrow
    {B : ((truncated n : (animatedAlgebras k).Subcomplex) : SSet.{u + 1}) _⦋0⦌}
    {e : Edge A ((truncated n).ι.app _ B)} :
    IsTruncationEdge n e.edge ↔ IsUniversalArrow (truncated n).ι e := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (truncated (k := k) n : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  obtain ⟨F, adj, -, h⟩ := exists_truncationAdjunction k n
  obtain ⟨u, hu, hu'⟩ := adj.isUnitTransformation.2.2 A
  have hC := (isTruncationEdge_iff_classesIso.1 ((hu ▸ h A : IsTruncationEdge n u.edge)))
  have hB : IsTruncated n B.1 := (vertex_mem_fullSubcomplex_iff _).1 B.2
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨g, ⟨s⟩⟩ := hu'.exists_compStruct e
    refine hu'.of_isInvertibleEdge g (isInvertibleEdge_of_map_fullSubcomplex_ι
      (isInvertibleEdge_of_isTruncated hC.1 hB fun i hi => ?_)) s
    exact (classesIso_iff_of_compStruct s (hC.2 i hi)).2
      ((isTruncationEdge_iff_classesIso.1 he).2 i hi)
  · obtain ⟨g, hg, w⟩ := hu'.exists_iso he
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 w
    exact isTruncationEdge_iff_classesIso.2 ⟨hB, fun i hi =>
      (classesIso_iff_of_compStruct s (hC.2 i hi)).1 (classesIso_of_isInvertibleEdge i _
        (((isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 hg)).map _))⟩

end DerivedGeometry
