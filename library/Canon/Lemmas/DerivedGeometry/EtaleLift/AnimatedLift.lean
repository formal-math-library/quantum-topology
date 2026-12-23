import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardModel
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Étale edges of animated algebras

When passing from dg algebras to animated algebras is an equivalence, every étale algebra over
`π₀ A` is `π₀` of an étale edge out of `A` that is coCartesian for `π₀`, and every étale edge is
coCartesian.

* `DerivedGeometry.animatedAlgebras.exists_etale_edge`: existence.
* `DerivedGeometry.animatedAlgebras.isCoCartesianEdge_of_isEtale`: étale edges are coCartesian.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet InfinityCat CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- A ring isomorphism between targets that commutes with maps of algebras is one of algebras. -/
theorem exists_iso_of_ringEquiv {X Y Z : CommAlgCat.{u} k} (f : X ⟶ Y) (φ : X ⟶ Z) (r : Y ≃+* Z)
    (h : ∀ x, r (f.hom x) = φ.hom x) : ∃ i : Y ≅ Z, f ≫ i.hom = φ :=
  ⟨CommAlgCat.isoMk (AlgEquiv.ofRingEquiv (f := r) fun c => by
      rw [← f.hom.commutes c, h, φ.hom.commutes c]),
    CommAlgCat.hom_ext (AlgHom.ext h)⟩

variable [Algebra ℚ k]

/-- `H₀` of a semifree algebra is `π₀` of its animated algebra. -/
def vertexPiZeroEquiv (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    R.1.homologyZero ≃+*
      (nerveEquiv (C := CommAlgCat.{u} k)
        ((piZero k).app _ ((toAnimated k).app _ (algebraVertex R))) : CommAlgCat.{u} k) :=
  piZeroEquiv (algebraVertex R) (0 : Fin 1)

theorem vertexPiZeroEquiv_zeroCycleClass (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (a : zeroCycles R.1) :
    vertexPiZeroEquiv R (zeroCycleClass R.1 a) = piZeroClass (algebraVertex R) (0 : Fin 1) a :=
  piZeroEquiv_zeroCycleClass (algebraVertex R) (0 : Fin 1) a

variable {R E : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [Algebra ℚ k] in
/-- `π₀` along the edge of a map takes the component of a cycle to that of its image. -/
theorem homEquiv_piZeroClass_algebraEdge (F : R.1 ⟶ E.1) (a : zeroCycles R.1) :
    (nerve.homEquiv (((algebraEdge F).map (toAnimated k)).map (piZero k))).hom
        (piZeroClass (algebraVertex R) (0 : Fin 1) a) =
      piZeroClass (algebraVertex E) (0 : Fin 1) (zeroCyclesMap F a) := by
  have h := piZeroChain_map_piZeroClass (algebraEdge F).edge (i := (0 : Fin 2)) (j := 1)
    (Fin.zero_le 1) a
  rw [simplexMap_algebraEdge] at h
  exact h

/-- `π₀` of the edge of a map of semifree algebras is the map on `H₀`. -/
theorem homEquiv_algebraEdge_toAnimated (F : R.1 ⟶ E.1) (c : R.1.homologyZero) :
    (nerve.homEquiv (((algebraEdge F).map (toAnimated k)).map (piZero k))).hom
        (vertexPiZeroEquiv R c) = vertexPiZeroEquiv E (homologyZeroMap F c) := by
  obtain ⟨a, rfl⟩ := zeroCycleClass_surjective c
  rw [homologyZeroMap_zeroCycleClass]
  exact ((congrArg _ (vertexPiZeroEquiv_zeroCycleClass R a)).trans
    (homEquiv_piZeroClass_algebraEdge F a)).trans (vertexPiZeroEquiv_zeroCycleClass E _).symm

/-- A presentation of `B₀` as `H₀` of an extension identifies it with `π₀` along the edge. -/
theorem exists_iso_algebraEdge (F : R.1 ⟶ E.1) {B₀ : CommAlgCat.{u} k}
    (ψ : nerveEquiv ((piZero k).app _ ((toAnimated k).app _ (algebraVertex R))) ⟶ B₀)
    (e₀ : B₀ ≃+* E.1.homologyZero)
    (he₀ : ∀ c, e₀ (ψ.hom (vertexPiZeroEquiv R c)) = homologyZeroMap F c) :
    ∃ i : nerveEquiv ((piZero k).app _ ((toAnimated k).app _ (algebraVertex E))) ≅ B₀,
      nerve.homEquiv (((algebraEdge F).map (toAnimated k)).map (piZero k)) ≫ i.hom = ψ := by
  refine exists_iso_of_ringEquiv _ ψ ((vertexPiZeroEquiv E).symm.trans e₀.symm) fun x => ?_
  obtain ⟨c, rfl⟩ := (vertexPiZeroEquiv R).surjective x
  rw [homEquiv_algebraEdge_toAnimated, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, ← he₀,
    RingEquiv.symm_apply_apply]

/-- The edge of a flat map is étale when the map below it is. -/
theorem isEtale_algebraEdge {F : R.1 ⟶ E.1} (hF : IsFlatMap F)
    (h : (nerve.homEquiv
      (((algebraEdge F).map (toAnimated k)).map (piZero k))).hom.toRingHom.Etale) :
    IsEtale ((algebraEdge F).map (toAnimated k)).edge := by
  refine ⟨(isFlat_toAnimated_iff (algebraEdge F).edge).2 ?_,
    (homEquiv_map_piZero_iff RingHom.Etale.respectsIso _).1 h⟩
  rwa [simplexMap_algebraEdge]

/-- An étale algebra over `π₀` of the animated algebra of a semifree algebra is `π₀` of an étale
coCartesian edge out of it. -/
theorem exists_etale_algebraEdge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) {B₀ : CommAlgCat.{u} k}
    (ψ : nerveEquiv ((piZero k).app _ ((toAnimated k).app _ (algebraVertex R))) ⟶ B₀)
    (hψ : ψ.hom.toRingHom.Etale) :
    ∃ (E : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (e : Edge ((toAnimated k).app _ (algebraVertex R)) ((toAnimated k).app _ (algebraVertex E)))
      (i : nerveEquiv ((piZero k).app _ ((toAnimated k).app _ (algebraVertex E))) ≅ B₀),
      IsEtale e.edge ∧ IsCoCartesianEdge (piZero k) e.edge ∧
        nerve.homEquiv (e.map (piZero k)) ≫ i.hom = ψ := by
  obtain ⟨n, f, E, F, e₀, he₀, hflat, P, t, ht⟩ := exists_standard_model
    (ψ.hom.toRingHom.comp (vertexPiZeroEquiv R).toRingHom)
    (RingHom.Etale.respectsIso.2 _ _ hψ)
  obtain ⟨E', rfl⟩ : ∃ E' : {R : CommDGAlgCat.{u} k // IsSemifree R}, E'.1 = E :=
    ⟨⟨E, P.isSemifree R.2⟩, rfl⟩
  obtain ⟨i, hi⟩ := exists_iso_algebraEdge (R := R) (E := E') F ψ e₀ fun c => he₀ c
  refine ⟨E', _, i, isEtale_algebraEdge (E := E') hflat ?_, ?_, hi⟩
  · rw [(Iso.eq_comp_inv i).2 hi]
    exact RingHom.Etale.respectsIso.1 _ (CommAlgCat.algEquivOfIso i.symm).toRingEquiv hψ
  · have hc : IsCoCartesianEdge (dgAlgebraPiZero k) (algebraEdge (R := R) (S := E') F).edge :=
      SquareExtension.isCoCartesianEdge (R := R) (E := E') P ht
    exact isCoCartesianEdge_toAnimated_app hT hc

/-- **Every étale algebra over `π₀ A` is `π₀` of an étale coCartesian edge out of `A`.** -/
theorem exists_etale_edge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k) _⦋0⦌) {B₀ : CommAlgCat.{u} k}
    (φ : nerveEquiv ((piZero k).app _ A) ⟶ B₀) (hφ : φ.hom.toRingHom.Etale) :
    ∃ (B : (animatedAlgebras k) _⦋0⦌) (e : Edge A B) (i : nerveEquiv ((piZero k).app _ B) ≅ B₀),
      IsEtale e.edge ∧ IsCoCartesianEdge (piZero k) e.edge ∧
        nerve.homEquiv (e.map (piZero k)) ≫ i.hom = φ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨G, ε, hε, -⟩ := exists_edge_toAnimated hT
  obtain ⟨R, hR⟩ : ∃ R, G.app _ A = algebraVertex R :=
    ⟨_, CoherentNerve.eq_vertexOf_obj (G.app _ A)⟩
  obtain ⟨I⟩ := (hε A).nonempty_invStruct
  obtain ⟨j, hj⟩ : ∃ j : Edge A ((toAnimated k).app _ (algebraVertex R)),
      InfinityCat.IsInvertibleEdge j := by
    rw [← hR]
    exact ⟨I.inv, ε A, ε A, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  have hji : IsIso (nerve.homEquiv (j.map (piZero k))) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (hj.map _)
  obtain ⟨E, e, i, he, hec, hi⟩ := exists_etale_algebraEdge hT R
    (inv (nerve.homEquiv (j.map (piZero k))) ≫ φ)
    (RingHom.Etale.respectsIso.2 _
      (CommAlgCat.algEquivOfIso (asIso (nerve.homEquiv (j.map (piZero k)))).symm).toRingEquiv hφ)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (animatedAlgebras k)) j.toTruncated ≫
      homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff j e c).2 hc.symm
  refine ⟨_, c, i, (isEtale_of_isInvertibleEdge j hj).comp s he, ?_, ?_⟩
  · have hp := innerFibration_of_quasicategory_nerve (piZero k)
    rw [← s.d₁]
    refine IsCoCartesianEdge.long_of_triangle hp s.simplex ?_ ?_
    · rw [s.d₂]
      exact isCoCartesianEdge_of_isInvertibleEdge hp j
        ((InfinityCat.isInvertibleEdge_iff_edge _).1 hj)
    · rw [s.d₀]
      exact hec
  · rw [← nerve.homEquiv_comp (s.map (piZero k)), Category.assoc, hi, IsIso.hom_inv_id_assoc]

/-- **Étale edges are coCartesian for `π₀`.** -/
theorem isCoCartesianEdge_of_isEtale (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A B : (animatedAlgebras k) _⦋0⦌} {e : Edge A B} (he : IsEtale e.edge) :
    IsCoCartesianEdge (piZero k) e.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨B₁, e₁, i, he₁, hc₁, hi⟩ := exists_etale_edge hT A (nerve.homEquiv (e.map (piZero k)))
    ((homEquiv_map_piZero_iff RingHom.Etale.respectsIso e).2 he.2)
  obtain ⟨r, hr, ⟨s⟩⟩ := hc₁.exists_comp_eq e i.hom hi
  have hb : Function.Bijective (piZeroMap r.edge) := by
    refine (bijective_homEquiv_map_piZero_iff r).1 ?_
    rw [show nerve.homEquiv (r.map (piZero k)) = i.hom from hr]
    exact ConcreteCategory.bijective_of_isIso i.hom
  have hp := innerFibration_of_quasicategory_nerve (piZero k)
  rw [← s.d₁]
  refine IsCoCartesianEdge.long_of_triangle hp s.simplex (by rw [s.d₂]; exact hc₁) ?_
  rw [s.d₀]
  exact isCoCartesianEdge_of_isInvertibleEdge hp r ((InfinityCat.isInvertibleEdge_iff_edge _).1
    (isInvertibleEdge_of_isEtale hT r (isEtale_of_compStruct s he₁ he hb) hb))

end DerivedGeometry.animatedAlgebras

end
