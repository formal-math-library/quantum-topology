import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.DerivedGeometry.SmoothDescent.FlatCoverDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentLocus
import Canon.Lemmas.InfinityCat.MarkedDescent.SliceTransport
import Mathlib.RingTheory.Idempotents

/-!
# Descent to a set of arrows containing the parts of a product decomposition

A complete family of orthogonal idempotents of `H₀ R` cuts out loci of arrows out of `R`, moved
along arrows to the loci of the images of the idempotents.  When coCartesian sections of modules
descend along the loci over every algebra, they descend to every set of arrows out of `R` that is
closed under edges and contains the loci.

## Main results

* `DerivedGeometry.forget_mem_idempotentLocus_iff`: loci move along arrows.
* `DerivedGeometry.descends_locusParts_of_points`: the parts have initial points.
* `DerivedGeometry.descends_fullSubcomplex_of_idempotentLoci`: sets containing the loci.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace DerivedGeometry

/-- A finite discrete category as a simplicial set. -/
abbrev partsIndex (n : ℕ) : SSet.{u + 1} := nerve (AsSmall.{u + 1} (Discrete (Fin n)))

/-- The index of a vertex of `partsIndex n`. -/
abbrev partNumber {n : ℕ} (i : (partsIndex.{u} n) _⦋0⦌) : Fin n :=
  (AsSmall.down.obj (nerveEquiv i)).as

/-- The chains in the index are constant. -/
theorem partNumber_map_eq {n m : ℕ} (c : (partsIndex.{u} n) _⦋m⦌) (e e' : ⦋0⦌ ⟶ ⦋m⦌) :
    partNumber ((partsIndex.{u} n).map e.op c) = partNumber ((partsIndex.{u} n).map e'.op c) := by
  have key : ∀ a : Fin (m + 1),
      (AsSmall.down.obj ((show ComposableArrows _ m from c).obj 0)).as =
        (AsSmall.down.obj ((show ComposableArrows _ m from c).obj a)).as := fun a =>
    Discrete.eq_of_hom (AsSmall.down.map ((show ComposableArrows _ m from c).map
      (homOfLE (Fin.zero_le a))))
  exact (key (e.toOrderHom 0)).symm.trans (key (e'.toOrderHom 0))

/-- The index with a vertex of every number. -/
theorem partNumber_surjective {n : ℕ} (i : Fin n) :
    ∃ j : (partsIndex.{u} n) _⦋0⦌, partNumber j = i :=
  ⟨nerveEquiv.symm (AsSmall.up.obj ⟨i⟩), rfl⟩

/-- The arrow carried by the image of an object of a slice is the image of its arrow. -/
theorem slicePointEdge_postcomp {A B : SSet.{u}} (F : A ⟶ B) {y : A _⦋0⦌} {y' : B _⦋0⦌}
    (hy : (SSet.const y : Δ[0] ⟶ A) ≫ F = SSet.const y')
    (a : (altSlice (SSet.const y : Δ[0] ⟶ A)) _⦋0⦌) :
    (slicePointEdge ((altSlice.postcomp F hy).app _ a)).edge =
      F.app _ (slicePointEdge a).edge :=
  rfl

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The objects of the slice under `R` that lie in the locus of the index paired with them. -/
abbrev locusParts (R : (semifreeAlgebras k).Obj) {n : ℕ}
    (r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R)) :
    Set ((partsIndex.{u} n ⊗ altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k) :
      SSet.{u + 1}) _⦋0⦌) :=
  {a | a.2 ∈ idempotentLocus R (r (partNumber a.1))}

/-- The map of `H₀` of an object of the slice, to `H₀` of its algebra. -/
abbrev locusMap {R R' : (semifreeAlgebras k).Obj}
    {z : (altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌}
    (hz : (altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)).app _ z =
      algebraVertex R') :
    pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R) ⟶
      pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R') :=
  pointMap (dgAlgebraPiZero k) (𝟙 _) ((slicePointEdge z).ofEq rfl hz)

omit [Algebra ℚ k] in
/-- The map of `H₀` carried by an edge depends only on the edge as a simplex. -/
theorem pointMap_heq {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) {s t t' : B _⦋0⦌}
    (e : SSet.Edge s t) (e' : SSet.Edge s t') (h : e.edge = e'.edge) :
    HEq (pointMap π (𝟙 B) e) (pointMap π (𝟙 B) e') := by
  obtain rfl : t = t' := e.tgt_eq.symm.trans ((congrArg (B.δ 0) h).trans e'.tgt_eq)
  exact heq_of_eq (congrArg _ (SSet.Edge.ext h))

omit [Algebra ℚ k] in
/-- A value is one independently of the name of the ring. -/
theorem hom_apply_eq_one_congr {A B B' : CommAlgCat.{u} k} (hB : B = B') {f : A ⟶ B} {f' : A ⟶ B'}
    (h : HEq f f') (r : A) : f.hom r = 1 ↔ f'.hom r = 1 := by
  subst hB
  rw [eq_of_heq h]

omit [Algebra ℚ k] in
/-- Along an edge of arrows out of a point, values of the maps of algebras are one together. -/
theorem pointMap_apply_eq_one_iff {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    {s s' t : B _⦋0⦌} {w w' : (altSlice (SSet.const s : Δ[0] ⟶ B)) _⦋0⦌} (ε : Edge w w')
    (hw : (altSlice.forget (SSet.const s : Δ[0] ⟶ B)).app _ w = s') (e : Edge s' t)
    (he : (forgetEdge ε).edge = e.edge) (r : pointRing π (𝟙 B) s) :
    (pointMap π (𝟙 B) (slicePointEdge w')).hom r = 1 ↔
      (pointMap π (𝟙 B) e).hom
        ((pointMap π (𝟙 B) ((slicePointEdge w).ofEq rfl hw)).hom r) = 1 := by
  subst hw
  obtain rfl := (forgetEdge ε).tgt_eq.symm.trans ((congrArg (B.δ 0) he).trans e.tgt_eq)
  obtain rfl := SSet.Edge.ext he
  exact Eq.congr_left (congrArg (fun f => f.hom r)
    (homEquiv_map_slicePointEdge (𝟙 B ≫ π) ε).symm)

/-- **Loci move along arrows.** -/
theorem forget_mem_idempotentLocus_iff {R R' : (semifreeAlgebras k).Obj}
    (r : pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R))
    {z : (altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌}
    (hz : (altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)).app _ z =
      algebraVertex R')
    (hz' : (SSet.const z : Δ[0] ⟶ _) ≫ altSlice.forget _ = SSet.const (algebraVertex R'))
    (a : (altSlice (SSet.const z : Δ[0] ⟶
      altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))) _⦋0⦌) :
    (altSlice.forget _).app _ a ∈ idempotentLocus R r ↔
      (altSlice.postcomp (altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))
        hz').app _ a ∈ idempotentLocus R' ((locusMap hz).hom r) :=
  pointMap_apply_eq_one_iff _ (slicePointEdge a) hz (slicePointEdge _)
    (slicePointEdge_postcomp (altSlice.forget _) hz' a).symm r

/-- The set of a locus is closed under edges. -/
theorem idempotentLocus_of_edge {R : (semifreeAlgebras k).Obj}
    (r : pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R))
    {a b : (altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌} (e : Edge a b)
    (ha : a ∈ idempotentLocus R r) : b ∈ idempotentLocus R r := by
  let G := 𝟙 (DGAlgebra k) ≫ dgAlgebraPiZero k
  change (nerve.homEquiv ((slicePointEdge b).map G)).hom r = 1
  rw [← homEquiv_map_slicePointEdge G e]
  change (nerve.homEquiv ((forgetEdge e).map G)).hom
    ((nerve.homEquiv ((slicePointEdge a).map G)).hom r) = 1
  have ha' : (nerve.homEquiv ((slicePointEdge a).map G)).hom r = 1 := ha
  rw [ha', map_one]

section Points

variable {R : (semifreeAlgebras k).Obj} {n : ℕ}
  (r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R))
  (η : Fin n → (altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌)
  (hη : ∀ i, ∃ h : η i ∈ idempotentLocus R (r i),
    IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ (idempotentLocus R (r i)) : SSet.{u + 1}))
      ⟨η i, (vertex_mem_fullSubcomplex_iff _).2 h⟩)

include hη in
/-- An initial point of a locus is initial over the index. -/
theorem isInitialOver_locusParts {j : (partsIndex.{u} n) _⦋0⦌}
    (hj : (j, η (partNumber j)) ∈
      (InfinityCat.fullSubcomplex _ (locusParts R r)).obj (op ⦋0⦌)) :
    IsInitialOver ((InfinityCat.fullSubcomplex _ (locusParts R r)).ι ≫ fst _ _)
      ⟨(j, η (partNumber j)), hj⟩ := by
  intro m σ τ hστ hσ
  obtain ⟨h, hinit⟩ := hη (partNumber j)
  have hτ : ∀ y : (Δ[m + 1] : SSet.{u + 1}) _⦋0⦌, partNumber (τ.app _ y) = partNumber j := by
    intro y
    have h₀ : τ.app _ (boundaryVertex m 0).1 = j :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hστ (op ⦋0⦌)) (boundaryVertex m 0)).symm.trans
        (congrArg (fun w => w.1.1) hσ)
    rw [← h₀]
    have key : ∀ y : (Δ[m + 1] : SSet.{u + 1}) _⦋0⦌, τ.app _ y =
        (partsIndex.{u} n).map (stdSimplex.objEquiv y).op (SSet.yonedaEquiv τ) := fun y => by
      refine (congrArg (τ.app _) ?_).trans (NatTrans.naturality_apply τ _ _)
      exact stdSimplex.objEquiv.injective (Category.comp_id _).symm
    rw [key, key]
    exact partNumber_map_eq _ _ _
  let σ₂ := σ ≫ (InfinityCat.fullSubcomplex _ (locusParts R r)).ι ≫ snd _ _
  have hσ₂ : Subcomplex.range σ₂ ≤
      InfinityCat.fullSubcomplex _ (idempotentLocus R (r (partNumber j))) := by
    refine range_le_fullSubcomplex _ fun y => ?_
    have hy : (σ.app _ y).1.2 ∈ idempotentLocus R (r (partNumber (σ.app _ y).1.1)) :=
      (vertex_mem_fullSubcomplex_iff (σ.app _ y).1).1 (σ.app _ y).2
    have hy' : partNumber (σ.app _ y).1.1 = partNumber j :=
      (congrArg partNumber (ConcreteCategory.congr_hom
        (NatTrans.congr_app hστ (op ⦋0⦌)) y)).trans (hτ _)
    rwa [hy'] at hy
  obtain ⟨l, hl⟩ := hinit m (Subcomplex.lift σ₂ hσ₂)
    (Subtype.ext (congrArg (fun w => w.1.2) hσ))
  refine ⟨Subcomplex.lift (lift τ (l ≫ Subcomplex.ι _)) ?_, ?_, rfl⟩
  · refine range_le_fullSubcomplex _ fun y => ?_
    change (l.app _ y).1 ∈ idempotentLocus R (r (partNumber (τ.app _ y)))
    rw [hτ]
    exact (vertex_mem_fullSubcomplex_iff (l.app _ y).1).1 (l.app _ y).2
  · rw [← cancel_mono (InfinityCat.fullSubcomplex _ (locusParts R r)).ι, Category.assoc,
      Subcomplex.lift_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc]
      exact hστ.symm
    · rw [Category.assoc, lift_snd, reassoc_of% hl, Subcomplex.lift_ι, Category.assoc]

include hη in
/-- **Sections descend to the parts as soon as they descend to their initial points.** -/
theorem descends_locusParts_of_points
    (h : ∀ d : partsIndex.{u} n ⟶ altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k),
      (∀ j, d.app _ j = η (partNumber j)) → Descends (moduleFamilyProj k) (sliceBase R) d) :
    Descends (moduleFamilyProj k) (sliceBase R)
      ((InfinityCat.fullSubcomplex _ (locusParts R r)).ι ≫ snd _ _) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let m : (partsIndex.{u} n) _⦋0⦌ →
      (InfinityCat.fullSubcomplex _ (locusParts R r) : SSet.{u + 1}) _⦋0⦌ := fun j =>
    ⟨(j, η (partNumber j)), (vertex_mem_fullSubcomplex_iff _).2 (hη (partNumber j)).1⟩
  obtain ⟨s, hs, hsm⟩ := IsInitialOver.exists_section
    (π := (InfinityCat.fullSubcomplex _ (locusParts R r)).ι ≫ fst _ _) m (fun _ => rfl)
    fun j => isInitialOver_locusParts r η hη (m j).2
  have : Mono s := mono_of_mono_fac hs
  have hl : leftAnodyne s := IsInitialOver.leftAnodyne_section hs fun j => by
    rw [hsm]
    exact isInitialOver_locusParts r η hη (m j).2
  refine MarkedPair.Descends.of_comp_right (MarkedPair.descends_of_leftAnodyne hq hl _) (h _ ?_)
  intro j
  exact congrArg (fun w => w.1.2) (hsm j)

end Points

/-- **Sets containing the loci.** If sections descend along the loci over every algebra, they
descend to every set of arrows out of `R` closed under edges that contains the loci of a complete
family of orthogonal idempotents. -/
theorem descends_fullSubcomplex_of_idempotentLoci {R : (semifreeAlgebras k).Obj} {n : ℕ}
    (r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R))
    (hr : CompleteOrthogonalIdempotents r)
    (hparts : ∀ (R' : (semifreeAlgebras k).Obj)
      (r' : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R')),
      CompleteOrthogonalIdempotents r' → Descends (moduleFamilyProj k) (sliceBase R')
        ((InfinityCat.fullSubcomplex _ (locusParts R' r')).ι ≫ snd _ _))
    (V : Set ((altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌))
    (hV : ∀ {a b}, Edge a b → a ∈ V → b ∈ V) (hrV : ∀ i, idempotentLocus R (r i) ⊆ V) :
    Descends (moduleFamilyProj k) (sliceBase R) (InfinityCat.fullSubcomplex _ V).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let L := altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)
  let W := InfinityCat.fullSubcomplex L V
  have hπ : leftFibrations (W.ι ≫ altSlice.forget _) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (LeftLocalization.leftFibrations_fullSubcomplex_ι V hV) (altSlice.leftFibrations_forget _)
  let D : Set ((partsIndex.{u} n ⊗ (W : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌) :=
    {a | a.2.1 ∈ idempotentLocus R (r (partNumber a.1))}
  have hd : Descends (moduleFamilyProj k)
      ((W.ι ≫ altSlice.forget _) ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      ((InfinityCat.fullSubcomplex _ D).ι ≫ snd _ _) := by
    refine MarkedPair.descends_parts_of_forall_slice_base hq hπ _ D fun z z' hz => ?_
    obtain ⟨R', rfl⟩ : ∃ R', algebraVertex R' = z' := ⟨algebraOf z', algebraVertex_algebraOf z'⟩
    have hzι : (SSet.const z : Δ[0] ⟶ _) ≫ W.ι = SSet.const z.1 := SSet.const_comp z _
    have hx : (SSet.const z.1 : Δ[0] ⟶ L) ≫ altSlice.forget _ =
        SSet.const (algebraVertex R') := by
      rw [← hzι, Category.assoc, hz]
    have hx₀ : (altSlice.forget _).app _ z.1 = algebraVertex R' :=
      (congrArg ((altSlice.forget _).app _) (SSet.yonedaEquiv_const z.1).symm).trans
        (((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hx)).trans
          (SSet.yonedaEquiv_const _))
    refine ⟨locusParts R' fun i => (locusMap hx₀).hom (r i), fun a => ?_,
      hparts R' _ (hr.map (locusMap hx₀).hom.toRingHom)⟩
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (altSlice.postcomp_forget W.ι hzι) (op ⦋0⦌)) a.2
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (altSlice.postcomp_postcomp W.ι (altSlice.forget _) hzι hx) (op ⦋0⦌)) a.2
    exact (iff_of_eq (congrArg (· ∈ idempotentLocus R (r (partNumber a.1))) h₁.symm)).trans
      ((forget_mem_idempotentLocus_iff _ hx₀ hx _).trans
        (iff_of_eq (congrArg
          (· ∈ idempotentLocus R' ((locusMap hx₀).hom (r (partNumber a.1)))) h₂)))
  -- the parts inside `V` are the parts
  have hle : Subcomplex.range ((InfinityCat.fullSubcomplex _ D).ι ≫ _ ◁ W.ι) ≤
      InfinityCat.fullSubcomplex _ (locusParts R r) :=
    range_le_fullSubcomplex _ fun y => (vertex_mem_fullSubcomplex_iff y.1).1 y.2
  obtain ⟨e, he⟩ : ∃ e : (InfinityCat.fullSubcomplex _ D : SSet.{u + 1}) ⟶
      InfinityCat.fullSubcomplex _ (locusParts R r), e = Subcomplex.lift _ hle := ⟨_, rfl⟩
  have : IsIso e := by
    subst he
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro x y h
      exact Subtype.ext (Prod.ext (congrArg (fun w => w.1.1) h)
        (Subtype.ext (congrArg (fun w => w.1.2) h)))
    · rintro ⟨⟨i, a⟩, ha⟩
      exact ⟨⟨(i, ⟨a, fun f => hrV _ (ha f)⟩), fun f => ha f⟩, rfl⟩
  have hcomp : e ≫ (InfinityCat.fullSubcomplex _ (locusParts R r)).ι ≫ snd _ _ =
      ((InfinityCat.fullSubcomplex _ D).ι ≫ snd _ _) ≫ W.ι := by
    subst he
    rfl
  rw [Category.assoc] at hd
  refine MarkedPair.Descends.of_comp_right hd ?_
  rw [← hcomp]
  exact (hparts R r hr).comp (MarkedPair.descends_of_isIso hq.1 e)

end DerivedGeometry

end
