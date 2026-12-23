import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedMaps
import Canon.Lemmas.DerivedGeometry.FlatDescent.LocalisationFlat
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Localisation

/-!
# Localisations of animated algebras are smooth

When semifree algebras model animated algebras, every element of `π₀` of an animated algebra is
inverted universally by a smooth map that is coCartesian over `π₀`.

## Main results

* `DerivedGeometry.exists_smooth_localisation`: localisations of animated algebras.
* `DerivedGeometry.InvertsUniversally.smooth`: universal inversion is smooth.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map that inverts an element universally is smooth. -/
theorem InvertsUniversally.smooth {A B : CommAlgCat.{u} k} {f : A ⟶ B} {x : A}
    (h : InvertsUniversally f x) : f.hom.toRingHom.Smooth := by
  let L : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away x)
  let φ : A ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away x))
  have hφ : InvertsUniversally φ x := by
    refine existsUnique_of_isLocalization_away (IsScalarTower.toAlgHom k A (Localization.Away x))
      ?_ (𝟙 A) (𝟙 L) φ ((Category.id_comp _).trans (Category.comp_id _).symm)
    exact (show (IsScalarTower.toAlgHom k A (Localization.Away x)).toRingHom.toAlgebra =
      (inferInstance : Algebra A (Localization.Away x)) from Algebra.algebra_ext _ _ fun _ ↦ rfl) ▸
      (inferInstance : IsLocalization.Away x (Localization.Away x))
  obtain ⟨a, b, ha, hab, hba⟩ := h.exists_isIso hφ
  have hs : φ.hom.toRingHom.Smooth := by
    have := Algebra.Smooth.of_isLocalization_Away (R := A) (A := Localization.Away x) x
    exact RingHom.smooth_algebraMap.2 this
  rw [show f = φ ≫ b by rw [← ha, Category.assoc, hab, Category.comp_id]]
  have : IsIso b := ⟨a, hba, hab⟩
  exact hs.comp (RingHom.Smooth.of_bijective (f := b.hom.toRingHom)
    (ConcreteCategory.bijective_of_isIso b))

/-- The map on `π₀` of an edge has a property stable under isomorphisms when the edge has it. -/
theorem piZeroMap_of_edgeMap {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    {x y : (animatedAlgebras k) _⦋0⦌} (e : Edge x y)
    (h : P (edgeMap (animatedAlgebras.piZero k) e).hom.toRingHom) :
    P (animatedAlgebras.piZeroMap e.edge) := by
  by_contra hn
  exact nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
    (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ ¬ P f.hom.toRingHom)
    (e.map (𝟙 _ ≫ animatedAlgebras.piZero k)) hn h

variable [Algebra ℚ k]

/-- The edge of the localisation of a semifree algebra is smooth. -/
theorem isSmooth_toAnimated_incl (X : (semifreeAlgebras k).Obj) (a : X.1.zeroCycles) :
    animatedAlgebras.IsSmooth
      ((dgEdge (Y := Localisation.obj X a) (Localisation.incl a)).map (toAnimated k)).edge :=
  ⟨(isFlat_toAnimated_iff _).2 ((congrArg CommDGAlgCat.IsFlatMap
      (simplexMap_algebraEdge (R := X) (S := Localisation.obj X a) (Localisation.incl a))).mpr
        (Localisation.isFlatMap_incl a)),
    piZeroMap_of_edgeMap (P := fun f ↦ f.Smooth) _
      (invertsUniversally_map_localisation X a).smooth⟩

/-- **Localisations of animated algebras.**  Every element of `π₀` is inverted universally by a
smooth map that is coCartesian over `π₀`. -/
theorem exists_smooth_localisation (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k) _⦋0⦌) (r : pointRing (animatedAlgebras.piZero k) (𝟙 _) A) :
    ∃ (t : (animatedAlgebras k) _⦋0⦌) (e : Edge A t),
      IsCoCartesianEdge (animatedAlgebras.piZero k) e.edge ∧
        InvertsUniversally (edgeMap (animatedAlgebras.piZero k) e) r ∧
          animatedAlgebras.IsSmooth e.edge := by
  have := animatedAlgebras.quasicategory k
  have hin : InnerFibration (animatedAlgebras.piZero k) := innerFibration_of_quasicategory_nerve _
  obtain ⟨-, -, G, -, H, h₀, h₁, hH⟩ := id hT
  let X : (semifreeAlgebras k).Obj := (G.app _ A).obj ⟨⟨0⟩⟩
  have hX : G.app _ A = dgVertex X := CoherentNerve.eq_vertexOf_obj _
  let i₀ := Edge.mk' (X := (animatedAlgebras k : SSet.{u + 1}))
    (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const A) (𝟙 Δ[1]) ≫ H))
  let j : Edge ((toAnimated k).app _ (dgVertex X)) A :=
    i₀.ofEq ((δ_one_component H _).trans (by rw [h₀, ← hX]; rfl))
      ((δ_zero_component H _).trans (by rw [h₁]; rfl))
  have hj : InfinityCat.IsInvertibleEdge j := isInvertibleEdge_of_edge_eq (f := i₀) rfl (hH _)
  obtain ⟨i, hi, hij⟩ := exists_inverse_edge hj
  have := isIso_edgeMap (animatedAlgebras.piZero k) hi
  obtain ⟨a, ha⟩ := exists_zeroCycles_eq_piZero X ((edgeMap (animatedAlgebras.piZero k) i).hom r)
  have hl := invertsUniversally_map_localisation X a
  rw [ha] at hl
  let l := (dgEdge (Y := Localisation.obj X a) (Localisation.incl a)).map (toAnimated k)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
      i.toTruncated ≫ Truncated.HomotopyCategory.homMk l.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i l e).2 he.symm
  refine ⟨_, e, isCoCartesianEdge_of_compStruct hin s
    (isCoCartesianEdge_piZero_of_isInvertibleEdge hi)
    (isCoCartesianEdge_toAnimated_app hT (Localisation.isCoCartesianEdge_incl X a)), ?_,
    (animatedAlgebras.isSmooth_of_isInvertibleEdge i hi).comp s (isSmooth_toAnimated_incl X a)⟩
  have hri : (inv (edgeMap (animatedAlgebras.piZero k) i)).hom
      ((edgeMap (animatedAlgebras.piZero k) i).hom r) = r :=
    congrArg (fun F : pointRing (animatedAlgebras.piZero k) (𝟙 _) A ⟶
      pointRing (animatedAlgebras.piZero k) (𝟙 _) A ↦ F.hom r)
      (IsIso.hom_inv_id (edgeMap (animatedAlgebras.piZero k) i))
  rw [← hri]
  refine InvertsUniversally.of_square (κ' := 𝟙 _) ?_ hl
  rw [Category.comp_id, ← edgeMap_comp (animatedAlgebras.piZero k) s, IsIso.inv_hom_id_assoc]

end DerivedGeometry
