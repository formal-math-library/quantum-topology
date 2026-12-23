import Canon.Lemmas.DerivedGeometry.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteEdges
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.NerveDiscreteCofan

/-!
# Discrete animated algebras and the maps between them

An animated algebra with vanishing homotopy in positive degrees is, up to an invertible map, the
discrete animated algebra of an ordinary algebra, and maps between these are the maps of algebras.

## Main results

* `DerivedGeometry.exists_edge_ofAlgebraFunctor_of_isTruncated`: truncated algebras.
* `DerivedGeometry.exists_homMk_eq_discreteEdge`: maps of discrete algebras.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The discrete animated algebra of an algebra. -/
abbrev discreteVertex (R : CommAlgCat.{u} k) : (animatedAlgebras k) _⦋0⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)

/-- An algebra without homotopy in positive degrees is, up to an invertible map, discrete. -/
theorem exists_edge_ofAlgebraFunctor_of_isTruncated {A : (animatedAlgebras k) _⦋0⦌}
    (hA : animatedAlgebras.IsTruncated 0 A) :
    ∃ (R : CommAlgCat.{u} k) (e : Edge (discreteVertex R) A), IsInvertibleEdge e := by
  have h : A ∈ discreteAnimatedObjects k :=
    (mem_discreteAnimatedObjects_iff k A).2
      ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1 A.2,
        (animatedAlgebras.isTruncated_zero_iff A).1 hA⟩
  have h' : A ∈ (InfinityCat.fullSubcomplex _ (discreteAnimatedObjects k)).obj (op ⦋0⦌) :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 h
  rw [← essentialImage_ofAlgebraFunctor] at h'
  obtain ⟨c, e, he⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 h'
  obtain ⟨R, rfl⟩ : ∃ R, c = nerveEquiv.symm R := ⟨_, (nerveEquiv.symm_apply_apply c).symm⟩
  exact ⟨R, e, he⟩

/-- A map between discrete algebras is the map of a map of algebras, up to homotopy. -/
theorem exists_homMk_eq_discreteEdge {R S : CommAlgCat.{u} k}
    (e : Edge (discreteVertex R) (discreteVertex S)) :
    ∃ φ : R ⟶ S, Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
        (discreteEdge φ).toTruncated =
      Truncated.HomotopyCategory.homMk e.toTruncated := by
  have := animatedAlgebras.quasicategory k
  have hfull := full_nerveClasses (animatedAlgebras.isEquivalence_ofAlgebraToDiscrete k)
  obtain ⟨φ, hφ⟩ := hfull.map_surjective
      (X := R) (Y := S) (Truncated.HomotopyCategory.homMk e.toTruncated)
  exact ⟨φ, hφ⟩

open animatedAlgebras (IsTruncated homotopyGroup)

/-- Discrete algebras have no homotopy in positive degrees. -/
theorem isTruncated_discreteVertex (R : CommAlgCat.{u} k) : IsTruncated 0 (discreteVertex R) :=
  fun n hn ↦ by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
    exact DiscreteValues.subsingleton_homotopyGroup n (m := op ⦋0⦌) (nerveEquiv.symm R) 0

/-- Along a flat edge a vanishing homotopy group stays zero. -/
theorem subsingleton_homotopyGroup_of_isFlat {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b)
    (he : animatedAlgebras.IsFlat e.edge) (n : ℕ)
    (ha : Subsingleton (homotopyGroup n a (0 : Fin 1))) :
    Subsingleton (homotopyGroup n b (0 : Fin 1)) := by
  have hv := animatedAlgebras.subsingleton_homotopyGroup_map_iff n
    (SimplexCategory.δ (1 : Fin 2)).op e.edge 0
  have hw := animatedAlgebras.subsingleton_homotopyGroup_map_iff n
    (SimplexCategory.δ (0 : Fin 2)).op e.edge 0
  rw [show (animatedAlgebras k).map (SimplexCategory.δ (1 : Fin 2)).op e.edge = a from e.src_eq]
    at hv
  rw [show (animatedAlgebras k).map (SimplexCategory.δ (0 : Fin 2)).op e.edge = b from e.tgt_eq]
    at hw
  rw [hw]
  have hsub := hv.1 ha
  let φ := ((animatedAlgebras.piZeroChain e.edge).map
    (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom
  let := φ.toAlgebra
  let := Module.compHom (homotopyGroup n e.edge (1 : Fin 2)) φ
  have : IsScalarTower ((animatedAlgebras.piZeroChain e.edge).obj (0 : Fin 2))
      ((animatedAlgebras.piZeroChain e.edge).obj (1 : Fin 2))
      (homotopyGroup n e.edge (1 : Fin 2)) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Subsingleton (homotopyGroup n e.edge (0 : Fin 2)) := hsub
  have h := (he.2 n).equiv.toEquiv.subsingleton_congr
  exact h.1 inferInstance

/-- Flat maps keep homotopy in positive degrees zero. -/
theorem isTruncated_of_isFlat {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b)
    (he : animatedAlgebras.IsFlat e.edge) (ha : IsTruncated 0 a) : IsTruncated 0 b := fun n hn ↦
  subsingleton_homotopyGroup_of_isFlat e he n (ha n hn)

/-- An invertible map has an invertible map in the other direction as inverse. -/
theorem exists_inverse_edge {X : SSet.{u + 1}} [Quasicategory X] {x y : X _⦋0⦌} {e : Edge x y}
    (he : IsInvertibleEdge e) : ∃ e' : Edge y x, IsInvertibleEdge e' ∧
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj X) e.toTruncated ≫
          Truncated.HomotopyCategory.homMk (V := (truncation 2).obj X) e'.toTruncated = 𝟙 _ := by
  have hiso := (CoreKan.isInvertibleEdge_iff_isIso e).1 he
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq
    (inv (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj X) e.toTruncated))
  refine ⟨e', (CoreKan.isInvertibleEdge_iff_isIso e').2 ?_, ?_⟩
  · rw [he']; infer_instance
  · rw [he', IsIso.hom_inv_id]

/-- An algebra that a smooth map reaches from the ground ring is, up to an invertible map, a discrete
smooth one. -/
theorem exists_edge_ofAlgebraFunctor_of_isSmoothOverBase {A : (animatedAlgebras k) _⦋0⦌}
    (hA : ∃ e : Edge (animatedAlgebras.ofAlgebra (k := k) k) A, animatedAlgebras.IsSmooth e.edge) :
    ∃ (R : CommAlgCat.{u} k) (e : Edge (discreteVertex R) A),
      IsInvertibleEdge e ∧ Algebra.Smooth k R := by
  obtain ⟨e₀, he₀⟩ := hA
  obtain ⟨R, e, he⟩ := exists_edge_ofAlgebraFunctor_of_isTruncated
    (isTruncated_of_isFlat e₀ he₀.1 (isTruncated_discreteVertex (CommAlgCat.of k k)))
  have := animatedAlgebras.quasicategory k
  obtain ⟨e', he', -⟩ := exists_inverse_edge he
  obtain ⟨e₁, he₁⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
      e₀.toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
        e'.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e₀ e' e₁).2 he₁.symm
  have h₁ : animatedAlgebras.IsSmooth e₁.edge :=
    animatedAlgebras.IsSmooth.comp t he₀
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ he')
  exact ⟨R, e, he, RingHom.smooth_algebraMap.1
    (DiscreteValues.algebraMap_of_piZeroMap RingHom.Smooth.respectsIso (A := R) e₁ h₁.2)⟩

/-- The map of discrete algebras of a smooth map of algebras is smooth. -/
theorem isSmooth_discreteEdge {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : φ.hom.toRingHom.Smooth) : animatedAlgebras.IsSmooth (discreteEdge φ).edge :=
  ⟨⟨(DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Flat.respectsIso).2 hφ.flat,
      DiscreteValues.isSemilinearBaseChange_discreteEdge φ⟩,
    (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Smooth.respectsIso).2 hφ⟩

end DerivedGeometry
