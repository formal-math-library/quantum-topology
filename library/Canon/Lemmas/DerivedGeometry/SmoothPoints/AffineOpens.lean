import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.OpenIntersection
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Intersection
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.DerivedGeometry.ArtinStack

/-!
# Affine opens are smooth points

An affine open inside a larger one is given by a smooth map of algebras: on `π₀` it is locally a
localisation, and it is flat.  Applied to the slice under a point, this says that over a prestack
with affine diagonal the affine of an affine open is smooth, so a finite affine open cover is a
smooth atlas.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.1 and 4.2.

## Main results

* `DerivedGeometry.Prestack.isSmooth_proj_of_isStronglyInitial`: affine opens in affine opens.
* `DerivedGeometry.Prestack.isSmoothPoint_of_isAffineOpenPoint`: affine opens are smooth points.
* `DerivedGeometry.Prestack.exists_isSmoothAtlas_of_cover`: covers are atlases.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat

set_option synthInstance.maxHeartbeats 100000

noncomputable section

/-- A map bijective up to powers of elements whose images generate the unit ideal of the target
is smooth. -/
theorem RingHom.smooth_of_bijective_away {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {ι : Type*} (a : ι → R) (hspan : Ideal.span (Set.range fun j => φ (a j)) = ⊤)
    (hker : ∀ j x, φ x = 0 → ∃ n, a j ^ n * x = 0)
    (hsurj : ∀ j y, ∃ n x, φ (a j) ^ n * y = φ x) : φ.Smooth := by
  refine RingHom.Smooth.ofLocalizationSpanTarget φ _ hspan ?_
  rintro ⟨_, j, rfl⟩
  let := ((algebraMap S (Localization.Away (φ (a j)))).comp φ).toAlgebra
  have := φ.isLocalizationAway_of_bijective_away (a j) (hker j) (hsurj j)
  exact RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away (a j))

namespace DerivedGeometry

/-- The whole of a prestack is a Zariski open. -/
theorem isZariskiOpen_univ {k : Type u} [CommRing k] {B X : SSet.{u + 1}}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) (p : X ⟶ B) : IsZariskiOpen π p Set.univ :=
  fun _ => ⟨⊤, fun _ _ => iff_of_true trivial (Set.subset_univ _)⟩

namespace Prestack

open CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {P Q : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
  (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q)

include hP hQ in
set_option maxHeartbeats 800000 in
/-- An edge between dg points initial in Zariski opens lies over a smooth map. -/
theorem isSmooth_proj_of_dgPoints_edge {y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {hyP : y ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
      {w | w.1.1 ∈ P}).obj (op ⦋0⦌)}
    (hy : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
      (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ P} : SSet.{u + 1})) ⟨y, hyP⟩)
    {hzQ : z ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
      {w | w.1.1 ∈ Q}).obj (op ⦋0⦌)}
    (hz : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
      (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ Q} : SSet.{u + 1})) ⟨z, hzQ⟩)
    (e : SSet.Edge y z) :
    animatedAlgebras.IsSmooth (Y.proj.app _ (e.map (dgPoints.point Y)).edge) := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
  obtain ⟨S, φ, he, hproj⟩ := exists_algebraEdge_of_edge e hR.symm
  rw [hproj, SSet.Edge.map_edge]
  refine (isSmooth_toAnimated_iff _).2 ?_
  rw [simplexMap_algebraEdge]
  refine ⟨isFlatMap_of_edge hP hQ hy hz e he, ?_⟩
  obtain ⟨n, a, ha, h⟩ := exists_zeroCycles_of_edge hP hQ hy hz e he
  refine RingHom.smooth_of_bijective_away _ _ ha (fun j r hr => ?_) fun j s => ?_
  · obtain ⟨N, hN⟩ := (h j 0).1 ⟨r.1, r.2⟩ (Subtype.ext (congrArg Subtype.val hr))
    exact ⟨N, Subtype.ext (congrArg Subtype.val hN)⟩
  · obtain ⟨N, x, hx⟩ := (h j 0).2 ⟨s.1, s.2⟩
    exact ⟨N, ⟨x.1, x.2⟩, Subtype.ext (congrArg Subtype.val hx)⟩

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
include hT

omit [Algebra ℚ k] in
/-- An initial point of a Zariski open has an invertible edge to a dg point initial in it. -/
theorem exists_dgPoint_of_isStronglyInitial
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
    {x : (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x) :
    ∃ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (hw : w ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
        {z | z.1.1 ∈ P}).obj (op ⦋0⦌))
      (j : SSet.Edge x.1 ((dgPoints.point Y).app _ w)),
      IsInvertibleEdge j ∧ IsStronglyInitial (X := (InfinityCat.fullSubcomplex
        (dgPoints Y : SSet.{u + 1}) {z | z.1.1 ∈ P} : SSet.{u + 1})) ⟨w, hw⟩ := by
  have := pointSlice.quasicategory_base Y
  have : Quasicategory (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) :=
    quasicategory_fullSubcomplex P
  obtain ⟨w, j, hj⟩ := exists_dgPoint_model hT x.1
  have hxP := (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hwP : w.1.1 ∈ P := hP.mem_of_edge j hxP
  let jF : SSet.Edge (X := (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1})) x
      ⟨w.1.1, (vertex_mem_fullSubcomplex_iff _).2 hwP⟩ :=
    Edge.mk ⟨j.edge, mem_fullSubcomplex_of_edge j hxP hwP⟩ (Subtype.ext j.src_eq)
      (Subtype.ext j.tgt_eq)
  have hjF : IsInvertibleEdge jF :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' jF.edge) rfl (isInvertibleEdge_fullSubcomplex
      jF.edge (isInvertibleEdge_of_edge_eq (f := j) rfl hj))
  obtain ⟨J⟩ := hjF.nonempty_invStruct
  obtain ⟨hm, hs⟩ := isStronglyInitial_dgPoints_of_open hT hP
    ((vertex_mem_fullSubcomplex_iff _).2 hwP) (hx.of_invStruct J)
  exact ⟨w, hm, j, hj, hs⟩

include hP hQ in
set_option maxHeartbeats 800000 in
/-- **An edge between the points of affine opens lies over a smooth map.** -/
theorem isSmooth_proj_of_isStronglyInitial
    {x : (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x)
    {x' : (InfinityCat.fullSubcomplex Y.points Q : SSet.{u + 1}) _⦋0⦌}
    (hx' : IsStronglyInitial x') (e : SSet.Edge x.1 x'.1) :
    animatedAlgebras.IsSmooth (Y.proj.app _ e.edge) := by
  have := pointSlice.quasicategory_base Y
  have : Quasicategory (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) :=
    quasicategory_fullSubcomplex P
  obtain ⟨w, hwm, j, hj, hw⟩ := exists_dgPoint_of_isStronglyInitial hT hP hx
  obtain ⟨w', hwm', j', hj', hw'⟩ := exists_dgPoint_of_isStronglyInitial hT hQ hx'
  obtain ⟨I⟩ := hj'.nonempty_invStruct
  have hxP := (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hwP : w.1.1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 hwm
  have hxP' : x'.1 ∈ P := hP.mem_of_edge e hxP
  have hwP' : w'.1.1 ∈ P := hP.mem_of_edge j' hxP'
  obtain ⟨d⟩ := hw.nonempty_edge ⟨w', (vertex_mem_fullSubcomplex_iff _).2 hwP'⟩
  let d' : SSet.Edge w w' := d.map (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) _).ι
  have hd := isSmooth_proj_of_dgPoints_edge hP hQ hw hw' d'
  let F := InfinityCat.fullSubcomplex Y.points P
  let lift : ∀ {a b : Y.points _⦋0⦌} (_ : SSet.Edge a b) (ha : a ∈ P) (hb : b ∈ P),
      SSet.Edge (X := (F : SSet.{u + 1})) ⟨a, (vertex_mem_fullSubcomplex_iff _).2 ha⟩
        ⟨b, (vertex_mem_fullSubcomplex_iff _).2 hb⟩ := fun g ha hb =>
    Edge.mk ⟨g.edge, mem_fullSubcomplex_of_edge g ha hb⟩ (Subtype.ext g.src_eq)
      (Subtype.ext g.tgt_eq)
  obtain ⟨g⟩ := hx.nonempty_edge ⟨w'.1.1, (vertex_mem_fullSubcomplex_iff _).2 hwP'⟩
  obtain ⟨s⟩ := hx.nonempty_compStruct (lift j hxP hwP)
    (lift (d'.map (dgPoints.point Y)) hwP hwP') g
  obtain ⟨t⟩ := hx.nonempty_compStruct g (lift I.inv hwP' hxP') (lift e hxP hxP')
  have hg := animatedAlgebras.IsSmooth.comp ((s.map F.ι).map Y.proj)
    (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (hj.map Y.proj)) hd
  have hI : IsInvertibleEdge I.inv := ⟨j', j', ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  have hI' : animatedAlgebras.IsSmooth (((lift I.inv hwP' hxP').map F.ι).map Y.proj).edge :=
    animatedAlgebras.isSmooth_of_isInvertibleEdge (I.inv.map Y.proj) (hI.map Y.proj)
  have ht := animatedAlgebras.IsSmooth.comp ((t.map F.ι).map Y.proj) hg hI'
  rw [SSet.Edge.map_edge] at ht
  exact ht

variable (hdiag : HasAffineDiagonal Y.proj)
include hdiag

/-- **Affine opens are smooth points.** Over a prestack with affine diagonal the affine of an
affine open is affine over it, with smooth base changes. -/
theorem isSmoothPoint_of_isAffineOpenPoint {c : Y.points _⦋0⦌} (hc : IsAffineOpenPoint Y c) :
    IsSmoothPoint Y c := by
  have := pointSlice.quasicategory_base Y
  have := animatedAlgebras.quasicategory k
  obtain ⟨P, hP, hcP, hinit⟩ := hc
  have hup : ∀ a b : Y.points _⦋0⦌, SSet.Edge a b → a ∈ P → b ∈ P :=
    fun _ _ g h => hP.mem_of_edge g h
  let j := (InfinityCat.fullSubcomplex Y.points P).ι
  have hjl : leftFibrations j := InfinityCat.leftFibrations_fullSubcomplex_ι P hup
  have : Quasicategory (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) :=
    quasicategory_fullSubcomplex P
  have hja : IsAffineMorphism j :=
    isAffineMorphism_fullSubcomplex_ι (isAffineMorphism_forget_points hT hdiag) hup hinit
  have hcomp : ∀ t : (animatedAlgebras k) _⦋2⦌,
      animatedAlgebras.IsSmooth ((animatedAlgebras k).δ 2 t) →
      animatedAlgebras.IsSmooth ((animatedAlgebras k).δ 0 t) →
        animatedAlgebras.IsSmooth ((animatedAlgebras k).δ 1 t) := fun t h₂ h₀ => by
    obtain ⟨_, _, _, _, _, _, s, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
    rw [s.d₂] at h₂
    rw [s.d₀] at h₀
    rw [s.d₁]
    exact animatedAlgebras.IsSmooth.comp s h₂ h₀
  have hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (g : SSet.Edge a b), IsInvertibleEdge g →
      animatedAlgebras.IsSmooth g.edge := fun g hg =>
    animatedAlgebras.isSmooth_of_isInvertibleEdge g hg
  have hjS : IsAffineMorphismWith Y.proj {g | animatedAlgebras.IsSmooth g} j := by
    have hY : leftFibrations Y.proj := Y.2
    have hjY : leftFibrations (j ≫ Y.proj) := by
      first
        | exact MorphismProperty.comp_mem _ _ _ hjl hY
        | exact fun _ _ i hi => by
            have := hjl i hi
            have := hY i hi
            infer_instance
    apply isAffineMorphismWith_of_forall
    · exact hcomp
    · exact fun g hg => hinv g hg
    all_goals try with_reducible assumption
    intro y
    let T := pointSlice Y y
    let τ : T.points ⟶ Y.points := altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)
    have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
    have hs := HomInitial.isStronglyInitial_identity y
    let Q : Set (T.points _⦋0⦌) := τ.app _ ⁻¹' P
    have hQ : IsZariskiOpen (animatedAlgebras.piZero k) T.proj Q :=
      IsZariskiOpen.preimage _ hP τ
    obtain ⟨v, hv⟩ := hja.exists_isStronglyInitial_pullback hτ hs
    have hmem : ∀ x, (Limits.pullback.fst τ j).app _ x ∈ Q := fun x => by
      show τ.app _ ((Limits.pullback.fst τ j).app _ x) ∈ P
      rw [show τ.app _ ((Limits.pullback.fst τ j).app _ x) =
          j.app _ ((Limits.pullback.snd τ j).app _ x) from
        congrArg (fun f => f.app _ x) (Limits.pullback.condition (f := τ) (g := j))]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((Limits.pullback.snd τ j).app _ x).2
    let r : (InfinityCat.fullSubcomplex T.points Q : SSet.{u + 1}) ⟶ Limits.pullback τ j :=
      Limits.pullback.lift (InfinityCat.fullSubcomplex T.points Q).ι
        (SSet.Subcomplex.lift ((InfinityCat.fullSubcomplex T.points Q).ι ≫ τ)
          (range_le_fullSubcomplex _ fun x => (vertex_mem_fullSubcomplex_iff x.1).1 x.2))
        (SSet.Subcomplex.lift_ι _ _).symm
    let l : Limits.pullback τ j ⟶ (InfinityCat.fullSubcomplex T.points Q : SSet.{u + 1}) :=
      SSet.Subcomplex.lift (Limits.pullback.fst τ j) (range_le_fullSubcomplex _ hmem)
    have hr : r ≫ Limits.pullback.snd τ j ≫ j = (InfinityCat.fullSubcomplex T.points Q).ι ≫ τ := by
      rw [← Limits.pullback.condition, Limits.pullback.lift_fst_assoc]
    have : IsIso l := by
      refine ⟨r, Limits.pullback.hom_ext ?_ ?_, ?_⟩
      · rw [Category.assoc, Limits.pullback.lift_fst, SSet.Subcomplex.lift_ι, Category.id_comp]
      · rw [← cancel_mono j, Category.assoc, Category.assoc, hr, ← Category.assoc,
          SSet.Subcomplex.lift_ι, Category.id_comp]
        exact Limits.pullback.condition
      · rw [← cancel_mono (InfinityCat.fullSubcomplex T.points Q).ι, Category.assoc,
          SSet.Subcomplex.lift_ι, Limits.pullback.lift_fst, Category.id_comp]
    obtain ⟨e⟩ := hs.nonempty_edge ((Limits.pullback.fst τ j).app _ v)
    refine ⟨_, τ, sliceIdentity y, v, e, hτ, hs, SSet.yonedaEquiv_const _, hv, ?_⟩
    exact isSmooth_proj_of_isStronglyInitial (Y := T) (isZariskiOpen_univ _ _) hQ hT
      (isStronglyInitial_univ hs) ((isStronglyInitial_app_iff_of_isIso l v).2 hv) e
  refine IsAffineMorphismWith.of_isStronglyInitial hcomp hinv Y.2 hjS hjl
    (altSlice.leftFibrations_forget _) hinit (HomInitial.isStronglyInitial_identity c) ?_
  exact SSet.yonedaEquiv_const c

/-- **Covers are atlases.** Over a prestack with affine diagonal the points of a finite affine
open cover form a smooth atlas. -/
theorem exists_isSmoothAtlas_of_cover
    (h : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Y.proj) :
    ∃ (ι : Type (u + 1)) (_ : Small.{u} ι) (v : ι → Y.points _⦋0⦌), IsSmoothAtlas Y v := by
  obtain ⟨n, P, hP, hcov⟩ := h
  choose a ha using fun i => (hP i).2
  refine ⟨ULift.{u + 1} (Fin n), inferInstance, fun i => (a i.down).1,
    fun i => isSmoothPoint_of_isAffineOpenPoint hT hdiag
      ⟨P i.down, (hP i.down).1, (a i.down).2, ha i.down⟩, fun y p => ?_⟩
  obtain ⟨t, e, ht, he⟩ := exists_edge_field (Y.proj.app _ y) p
  obtain ⟨g, hg₁, hg₂⟩ := SSet.leftFibrations.exists_lift_edge Y.property y e.edge e.src_eq
  let e' : SSet.Edge y (Y.points.δ 0 g) := SSet.Edge.mk g hg₁ rfl
  obtain rfl : Y.proj.app _ (Y.points.δ 0 g) = t :=
    (SSet.δ_naturality_apply Y.proj 0 g).trans ((congrArg _ hg₂).trans e.tgt_eq)
  obtain rfl : e'.map Y.proj = e := SSet.Edge.ext hg₂
  obtain ⟨i, hi⟩ := hcov (Y.points.δ 0 g) ht
  obtain ⟨d⟩ := (ha i).nonempty_edge ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hi⟩
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k))
    (Y.proj.app _ (Y.points.δ 0 g))) := ht.nontrivial
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (pointRing (animatedAlgebras.piZero k)
    (𝟙 (animatedAlgebras k)) (Y.proj.app _ (Y.points.δ 0 g)))) := inferInstance
  exact ⟨⟨i⟩, _, e', d.map (InfinityCat.fullSubcomplex Y.points (P i)).ι, q, he ⟨q, rfl⟩⟩

end Prestack

end DerivedGeometry

end
