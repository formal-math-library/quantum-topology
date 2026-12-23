import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.DerivedGeometry.QCohSmall.DGPointOpens
import Canon.Lemmas.DerivedGeometry.QCohSmall.LocalisationEdge
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.FibreSmall
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.SectionsSmall.SubsetUnion
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Mathlib.RingTheory.FiniteType

/-!
# Sections over the dg points of schemes almost of finite type have small fillers

A scheme almost of finite type is covered by finitely many affine opens with Noetherian `π₀`.
Modules over one algebra have essentially small mapping spaces, hence so do sheaves over a basic
open, and, by descent along basic covers, over every open inside an affine one and over their
finite unions.  So the sections over the dg points of the scheme have small fillers.

## Main results

* `DerivedGeometry.hasSmallFillers_sectionsOver_of_basicPoints_cover`,
  `DerivedGeometry.hasSmallFillers_sectionsOver_of_subset`
* `DerivedGeometry.Prestack.hasSmallFillers_sectionsOver_dgPoints`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.LeftLocalization
open InfinityCat.MarkedPair

noncomputable section

namespace InfinityCat.MarkedPair

/-- Descent from a set of vertices to a smaller one gives small fillers of sections. -/
theorem hasSmallFillers_sectionsOver_of_descends_subset {Y S K : SSet.{u + 1}} {q : Y ⟶ S}
    {v : K ⟶ S} {U V : Set (K _⦋0⦌)}
    (hUV : InfinityCat.fullSubcomplex K U ≤ InfinityCat.fullSubcomplex K V)
    (hdesc : Descends q ((InfinityCat.fullSubcomplex K V).ι ≫ v)
      (InfinityCat.fullSubcomplex (InfinityCat.fullSubcomplex K V : SSet.{u + 1})
        ((InfinityCat.fullSubcomplex K V).ι.app _ ⁻¹' U)).ι)
    (hU : HasSmallFillers.{u} (sectionsOver q ((InfinityCat.fullSubcomplex K U).ι ≫ v))) :
    HasSmallFillers.{u} (sectionsOver q ((InfinityCat.fullSubcomplex K V).ι ≫ v)) := by
  have hA : InfinityCat.fullSubcomplex (InfinityCat.fullSubcomplex K V : SSet.{u + 1})
      ((InfinityCat.fullSubcomplex K V).ι.app _ ⁻¹' U) =
        (InfinityCat.fullSubcomplex K U).preimage (InfinityCat.fullSubcomplex K V).ι := by
    ext d x
    exact Iff.rfl
  refine hdesc.hasSmallFillers_sectionsOver ?_
  rw [hA]
  exact hasSmallFillers_sectionsOver_preimage hUV hU

/-- Sections over the empty set of vertices have small fillers. -/
theorem hasSmallFillers_sectionsOver_empty {Y S K : SSet.{u + 1}} (q : Y ⟶ S) (v : K ⟶ S) :
    HasSmallFillers.{u}
      (sectionsOver q ((InfinityCat.fullSubcomplex K (∅ : Set (K _⦋0⦌))).ι ≫ v)) := by
  refine hasSmallFillers_of_small fun d => ?_
  suffices Subsingleton ((sectionsOver q
      ((InfinityCat.fullSubcomplex K (∅ : Set (K _⦋0⦌))).ι ≫ v)).obj d) from inferInstance
  obtain ⟨⟨m⟩⟩ := d
  refine ⟨fun a b => SSet.yonedaEquiv.symm.injective (sectionsAt_hom_ext ?_)⟩
  ext d ⟨x, z⟩
  exact absurd (x.2 (SimplexCategory.const ⦋0⦌ d.unop 0)) (Set.notMem_empty _)

end InfinityCat.MarkedPair

namespace DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- `π₀` of the animated algebra of a dg algebra. -/
abbrev piZeroDG (k : Type u) [CommRing k] : DGAlgebra k ⟶ nerve (CommAlgCat.{u} k) :=
  toAnimated k ≫ animatedAlgebras.piZero k

/-- The dg algebras, at the one point set. -/
abbrev atOne (k : Type u) [CommRing k] : DGAlgebra k ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
  lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1))

section AffineOpen

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hdesc : ∀ (s : (DGAlgebra k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (piZeroDG k) (𝟙 (DGAlgebra k)) s),
    Ideal.span (Set.range f) = ⊤ → Descends (moduleFamilyProj k) (sliceEnd s ≫ atOne k)
      (InfinityCat.fullSubcomplex (slice s) (unitArrows (piZeroDG k) f)).ι)

variable {X : SSet.{u + 1}} {p : X ⟶ DGAlgebra k} (hp : SSet.leftFibrations p) {P : Set (X _⦋0⦌)}
  (hP : IsZariskiOpen (piZeroDG k) p P) {y : X _⦋0⦌}
  {hy : y ∈ (InfinityCat.fullSubcomplex X P).obj (op ⦋0⦌)}
  (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex X P : SSet.{u + 1})) ⟨y, hy⟩)

include hp hP hinit

/-- Sheaves on a basic open of an affine open have small fillers. -/
theorem hasSmallFillers_sectionsOver_basicPoints (f : pointRing (piZeroDG k) p y) :
    HasSmallFillers.{u} (sectionsOver (moduleFamilyProj k)
      ((InfinityCat.fullSubcomplex X (basicPoints (piZeroDG k) p y f)).ι ≫ p ≫ atOne k)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨z, hz, hzinit⟩ := exists_isStronglyInitial_basicPoints hinit hp hP f
    (exists_dgLocalisation_edge (p.app _ y) f)
  refine hasSmallFillers_sectionsOver_of_isStronglyInitial
    (isCoCartesianFamily_moduleFamilyProj k).1 hzinit ?_
  have h : ((InfinityCat.fullSubcomplex X (basicPoints (piZeroDG k) p y f)).ι ≫ p ≫ atOne k).app
      (op ⦋0⦌) ⟨z, hz⟩ = (p.app _ z, NFin.pt.{u + 1} 1) :=
    Prod.ext rfl (const_app_zero (NFin.pt.{u + 1} 1) (p.app _ z))
  rw [h]
  exact hasSmallFillers_fibre_moduleFamilyProj _

include hT hdesc

/-- Sheaves on an open that basic opens of an affine open cover have small fillers. -/
theorem hasSmallFillers_sectionsOver_of_basicPoints_cover {V : Set (X _⦋0⦌)}
    (hV : IsZariskiOpen (piZeroDG k) p V) (hVP : V ⊆ P) {n : ℕ}
    (f : Fin (n + 1) → pointRing (piZeroDG k) p y)
    (hfV : ∀ j, basicPoints (piZeroDG k) p y (f j) ⊆ V)
    (hcov : ∀ x ∈ V, IsField (pointRing (piZeroDG k) p x) →
      ∃ j, x ∈ basicPoints (piZeroDG k) p y (f j)) :
    HasSmallFillers.{u} (sectionsOver (moduleFamilyProj k)
      ((InfinityCat.fullSubcomplex X V).ι ≫ p ≫ atOne k)) := by
  have := innerFibration_moduleFamilyProj k
  have hsmall := hasSmallFillers_sectionsOver_iUnion (q := moduleFamilyProj k) (p ≫ atOne k)
    (Set.range (basicPoints (piZeroDG k) p y))
    (by rintro _ ⟨g, rfl⟩ a b e ha
        exact mem_basicPoints_of_edge hinit hP e ha)
    (by rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
        exact ⟨g * g', basicPoints_mul hinit hP g g'⟩)
    (by rintro _ ⟨g, rfl⟩
        exact hasSmallFillers_sectionsOver_basicPoints hp hP hinit g)
    Finset.univ_nonempty (fun j => basicPoints (piZeroDG k) p y (f j)) fun j _ => ⟨f j, rfl⟩
  have hU : (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), basicPoints (piZeroDG k) p y (f j)) =
      ⋃ j, basicPoints (piZeroDG k) p y (f j) :=
    Set.iUnion_congr fun j => Set.ext fun x => by simp
  rw [hU] at hsmall
  refine hasSmallFillers_sectionsOver_of_descends_subset (fun d x hx w => ?_) ?_ hsmall
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hx w)
    exact hfV j hj
  have hB : SSet.leftFibrations ((InfinityCat.fullSubcomplex X V).ι ≫ p) :=
    leftHornInclusions.{u + 1}.rlp.comp_mem _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι V fun _ _ e => hV.mem_of_edge e) hp
  rw [Set.preimage_iUnion, ← Category.assoc (InfinityCat.fullSubcomplex X V).ι p]
  exact descends_iUnion_of_isZariskiOpen hT hdesc
    (X := (InfinityCat.fullSubcomplex X V : SSet.{u + 1}))
    (p := (InfinityCat.fullSubcomplex X V).ι ≫ p) hB
    (fun j => (InfinityCat.fullSubcomplex X V).ι.app _ ⁻¹' basicPoints (piZeroDG k) p y (f j))
    (fun j => isZariskiOpen_preimage_basicPoints hinit (InfinityCat.fullSubcomplex X V).ι
      (fun x => hVP ((vertex_mem_fullSubcomplex_iff _).1 x.2)) (f j))
    fun x hx => hcov ((InfinityCat.fullSubcomplex X V).ι.app _ x)
      ((vertex_mem_fullSubcomplex_iff _).1 x.2) hx

/-- **Sheaves on an open inside an affine open have small fillers**, when the ring of that affine
open is Noetherian. -/
theorem hasSmallFillers_sectionsOver_of_subset [IsNoetherianRing (pointRing (piZeroDG k) p y)]
    {V : Set (X _⦋0⦌)} (hV : IsZariskiOpen (piZeroDG k) p V) (hVP : V ⊆ P) :
    HasSmallFillers.{u} (sectionsOver (moduleFamilyProj k)
      ((InfinityCat.fullSubcomplex X V).ι ≫ p ≫ atOne k)) := by
  obtain ⟨n, f, hfV, hcov⟩ := exists_basicPoints_cover hinit hV hVP
  exact hasSmallFillers_sectionsOver_of_basicPoints_cover hT hdesc hp hP hinit hV hVP f hfV hcov

end AffineOpen

namespace Prestack

variable {k : Type u} [Field k] [Algebra ℚ k] {Z : Prestack k}

omit [Algebra ℚ k] in
/-- The ring of a dg point is that of the point under it. -/
theorem pointRing_dgPoints (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    pointRing (piZeroDG k) (dgPoints.algebra Z) z =
      pointRing (animatedAlgebras.piZero k) Z.proj z.1.1 :=
  congrArg (fun A => nerveEquiv ((animatedAlgebras.piZero k).app _ A))
    (show Z.proj.app _ z.1.1 = (toAnimated k).app _ z.1.2 from z.2).symm

omit [Algebra ℚ k] in
/-- A quasi-compact scheme is covered by finitely many opens, each of which has a dg point as
its initial point. -/
theorem exists_dg_affine_cover (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj) :
    ∃ (n : ℕ) (c : Fin n → AffineChart Z) (P : Fin n → Set (Z.points _⦋0⦌)),
      (∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Z.proj (P i) ∧
        ∃ h : (c i).1.1.1 ∈ (InfinityCat.fullSubcomplex Z.points (P i)).obj (op ⦋0⦌),
          IsStronglyInitial (X := (InfinityCat.fullSubcomplex Z.points (P i) : SSet.{u + 1}))
            ⟨(c i).1.1.1, h⟩) ∧
      ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) → ∃ i, x ∈ P i := by
  obtain ⟨-, hq, -⟩ := isEquivalence_dgPoints_fst hT Z
  obtain ⟨n, P, hP, hmem⟩ := hcov
  choose x hx using fun i => (hP i).2
  have hopen : ∀ i, IsAffineOpenPoint Z (x i).1 := fun i => ⟨P i, (hP i).1, (x i).2, hx i⟩
  choose c e he using fun i => exists_chart_of_isAffineOpenPoint hT (hopen i)
  choose P' hP' hc hinit using fun i => (c i).2
  refine ⟨n, c, P', fun i => ⟨hP' i, hc i, hinit i⟩, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := hmem z hz
  obtain ⟨I⟩ := (he i).nonempty_invStruct
  obtain ⟨a⟩ := nonempty_edge_of_mem (hx i) hi
  exact ⟨i, (hP' i).mem_of_edge a
    ((hP' i).mem_of_edge I.inv ((vertex_mem_fullSubcomplex_iff _).1 (hc i)))⟩

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hdesc : ∀ (s : (DGAlgebra k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (piZeroDG k) (𝟙 (DGAlgebra k)) s),
    Ideal.span (Set.range f) = ⊤ → Descends (moduleFamilyProj k) (sliceEnd s ≫ atOne k)
      (InfinityCat.fullSubcomplex (slice s) (unitArrows (piZeroDG k) f)).ι)

include hT hdesc

/-- Sheaves, as sections over the dg points, have small fillers when finitely many opens contain
the points with values in fields and belong to a class of opens that is closed under intersection
and on each of which sheaves have small fillers. -/
theorem hasSmallFillers_sectionsOver_dgPoints_of_class {n : ℕ}
    {P : Fin n → Set (Z.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Z.proj (P i))
    (hmem : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) → ∃ i, x ∈ P i)
    (𝒞 : Set (Set ((dgPoints Z : SSet.{u + 1}) _⦋0⦌)))
    (hedge : ∀ V ∈ 𝒞, ∀ {a b : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}, Edge a b → a ∈ V → b ∈ V)
    (hinter : ∀ V ∈ 𝒞, ∀ V' ∈ 𝒞, V ∩ V' ∈ 𝒞)
    (hsmallC : ∀ V ∈ 𝒞, HasSmallFillers.{u} (sectionsOver (moduleFamilyProj k)
      ((InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1}) V).ι ≫
        dgPoints.algebra Z ≫ atOne k)))
    (hmemC : ∀ i, {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ | z.1.1 ∈ P i} ∈ 𝒞) :
    HasSmallFillers.{u} (sectionsOver (moduleFamilyProj k) (dgPoints.algebra Z ≫ atOne k)) := by
  have := innerFibration_moduleFamilyProj k
  let Q : Fin n → Set ((dgPoints Z : SSet.{u + 1}) _⦋0⦌) := fun i => {z | z.1.1 ∈ P i}
  have hQ : ∀ i, IsZariskiOpen (piZeroDG k) (dgPoints.algebra Z) (Q i) := fun i =>
    IsZariskiOpen.dgPoints (hP i)
  refine (descends_iUnion_of_isZariskiOpen hT hdesc (X := (dgPoints Z : SSet.{u + 1}))
    (p := dgPoints.algebra Z) (leftFibrations_algebra Z) Q hQ
    (fun z hz => hmem z.1.1 (pointRing_dgPoints z ▸ hz))).hasSmallFillers_sectionsOver ?_
  obtain hn | hn := isEmpty_or_nonempty (Fin n)
  · rw [Set.iUnion_of_empty]
    exact hasSmallFillers_sectionsOver_empty _ _
  have hsmall := hasSmallFillers_sectionsOver_iUnion (q := moduleFamilyProj k)
    (dgPoints.algebra Z ≫ atOne k) 𝒞 hedge hinter hsmallC Finset.univ_nonempty Q
    fun i _ => hmemC i
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin n)), Q i) = ⋃ i, Q i :=
    Set.iUnion_congr fun j => Set.ext fun x => by simp
  rwa [hU] at hsmall

/-- **Sections over the dg points have small fillers** when finitely many affine opens cover, their
algebras are almost of finite type and modules descend along basic covers. -/
theorem hasSmallFillers_sectionsOver_dgPoints
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj)
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y)) :
    HasSmallFillers.{u} (sectionsOver (moduleFamilyProj k) (dgPoints.algebra Z ≫ atOne k)) := by
  obtain ⟨n, c, P, hP, hmem⟩ := exists_dg_affine_cover hT hcov
  let Q : Fin n → Set ((dgPoints Z : SSet.{u + 1}) _⦋0⦌) := fun i => {z | z.1.1 ∈ P i}
  have hQ : ∀ i, IsZariskiOpen (piZeroDG k) (dgPoints.algebra Z) (Q i) := fun i =>
    IsZariskiOpen.dgPoints (hP i).1
  refine hasSmallFillers_sectionsOver_dgPoints_of_class hT hdesc (fun i => (hP i).1) hmem
    {V | IsZariskiOpen (piZeroDG k) (dgPoints.algebra Z) V ∧ ∃ i, V ⊆ Q i}
    (fun V hV a b e ha => hV.1.mem_of_edge e ha)
    (fun V hV V' hV' => ⟨hV.1.inter hV'.1, hV.2.imp fun i hi =>
      Set.inter_subset_left.trans hi⟩)
    (fun V ⟨hV, i, hi⟩ => ?_) fun i => ⟨hQ i, i, subset_rfl⟩
  obtain ⟨hy, hinit⟩ := (hP i).2
  obtain ⟨hyQ, hinitQ⟩ := isStronglyInitial_dgPoints_of_open hT (hP i).1 hy hinit
  have : IsNoetherianRing (pointRing (piZeroDG k) (dgPoints.algebra Z) (c i).1) := by
    rw [pointRing_dgPoints]
    have : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) Z.proj (c i).1.1.1) :=
      (hfin _ (c i).2).1
    exact Algebra.FiniteType.isNoetherianRing k _
  exact hasSmallFillers_sectionsOver_of_subset hT hdesc (leftFibrations_algebra Z) (hQ i) hinitQ
    hV hi

omit hT hdesc in
/-- Sheaves have small fillers when sections of modules over the dg points have. -/
theorem hasSmallFillers_qcoh_of_sectionsOver (h : HasSmallFillers.{u}
      (sectionsOver (moduleFamilyProj k) (dgPoints.algebra Z ≫ atOne k))) :
    HasSmallFillers.{u} (QCoh Z : SSet.{u + 1}) := by
  have hb : baseAt (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      dgPoints.algebra Z ≫ atOne k := by
    rw [baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, comp_const]
  obtain ⟨F, hF⟩ := exists_restrict (q := moduleFamilyProj k)
    (g := dgPoints.algebra Z ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1)
    (g' := fst (dgPoints Z : SSet.{u + 1}) Δ[0] ≫ dgPoints.algebra Z ≫ atOne k)
    (t' := stdSimplex.obj₀Equiv.symm 0) (𝟙 _) (by rw [Category.id_comp, hb, baseAt_fst])
  have hiso : IsIso F := isIso_of_restrict_id (by rw [hb, baseAt_fst]) hF
  exact HasSmallFillers.of_iso (@asIso _ _ _ _ F hiso) h

end Prestack

end DerivedGeometry

end
