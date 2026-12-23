import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.LocusPartsDescent
import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex

/-!
# Descent to the parts cut out by idempotents, on a left fibration over algebras

Let `p : K ⟶ DGAlgebra k` be a left fibration.  CoCartesian sections of modules over `K` descend
to the objects over non-zero algebras, and to every set of objects closed under edges that,
locally on the clopen parts of the spectrum of `H₀`, contains every object: over every object
there are idempotents such that the arrows sending one of them to one end in the set.

## Main results

* `DerivedGeometry.descends_nontrivialObjects`
* `DerivedGeometry.descends_fullSubcomplex_of_forall_idempotents`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u + 1}}

/-- The objects over non-zero algebras. -/
abbrev nontrivialObjects (p : K ⟶ DGAlgebra k) : Set (K _⦋0⦌) :=
  {x | Nontrivial (pointRing (dgAlgebraPiZero k) p x)}

/-- The source of an edge over a non-zero algebra lies over a non-zero algebra. -/
theorem nontrivialObjects_of_edge {p : K ⟶ DGAlgebra k} {x y : K _⦋0⦌} (e : Edge x y)
    (hy : y ∈ nontrivialObjects p) : x ∈ nontrivialObjects p := by
  have : Nontrivial (pointRing (dgAlgebraPiZero k) p y) := hy
  exact RingHom.domain_nontrivial (pointMap (dgAlgebraPiZero k) p e).hom.toRingHom

/-- **The slice under an algebra descends to its objects over non-zero algebras.** -/
theorem descends_nontrivialObjects_slice (R : (semifreeAlgebras k).Obj) :
    Descends (moduleFamilyProj k) (sliceBase R) (InfinityCat.fullSubcomplex _ (nontrivialObjects
      (altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)))).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let L := altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)
  let f := altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)
  rcases subsingleton_or_nontrivial
      (pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R)) with hR | hR
  · -- over the zero algebra there is no such object, and none is needed
    have hempty : nontrivialObjects f = ∅ := Set.eq_empty_of_forall_notMem fun a ha => by
      have : Nontrivial (pointRing (dgAlgebraPiZero k) (𝟙 _)
          (f.app _ a)) := ha
      have := RingHom.domain_nontrivial
        (pointMap (dgAlgebraPiZero k) (𝟙 _) (slicePointEdge a)).hom.toRingHom
      exact false_of_nontrivial_of_subsingleton
        (pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R))
    rw [show nontrivialObjects (altSlice.forget _) = ∅ from hempty]
    exact descends_fullSubcomplex_of_idempotentLoci (n := 0) Fin.elim0
      ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, Subsingleton.elim _ _⟩
      (fun _ r' hr' => descends_locusParts r' hr') ∅ (fun _ h => h) fun i => i.elim0
  · -- otherwise there is an initial one
    obtain ⟨T, η, -, hinit⟩ := exists_initial_idempotentLoci (R := R) (n := 1) (fun _ => 1)
      ⟨⟨fun _ => one_mul 1, fun i j h => absurd (Subsingleton.elim i j) h⟩, by simp⟩
    obtain ⟨hw, hwinit⟩ := hinit 0
    have huniv : idempotentLocus R 1 = Set.univ :=
      Set.eq_univ_of_forall fun a => map_one _
    obtain ⟨w, hwL⟩ : ∃ w : L _⦋0⦌, IsStronglyInitial w := by
      have key : ∀ (S : Set (L _⦋0⦌)), S = Set.univ → ∀ (c : L _⦋0⦌)
          (hc : c ∈ (InfinityCat.fullSubcomplex L S).obj (op ⦋0⦌)),
          IsStronglyInitial (X := (InfinityCat.fullSubcomplex L S : SSet.{u + 1})) ⟨c, hc⟩ →
            IsStronglyInitial c := by
        rintro S rfl c hc h
        exact h.of_fullSubcomplex_univ
      exact ⟨_, key _ huniv _ _ hwinit⟩
    have hwmem : w ∈ nontrivialObjects f := by
      obtain ⟨e⟩ := hwL.nonempty_edge
        (altSlice.edgeVertex (algebraVertex R) (Edge.id (algebraVertex R)))
      refine nontrivialObjects_of_edge e ?_
      show Nontrivial (pointRing (dgAlgebraPiZero k) (𝟙 _) (f.app _ _))
      rw [show f.app _ (altSlice.edgeVertex (algebraVertex R) (Edge.id (algebraVertex R))) =
        algebraVertex R from forget_app_edgeVertex _]
      exact hR
    let P := InfinityCat.fullSubcomplex L (nontrivialObjects f)
    let w' : (P : SSet.{u + 1}) _⦋0⦌ := ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwmem⟩
    have hw' : IsStronglyInitial w' := hwL.fullSubcomplex _
    have := mono_of_point (SSet.const w' : Δ[0] ⟶ (P : SSet.{u + 1}))
    have := mono_of_point (SSet.const w : Δ[0] ⟶ L)
    refine MarkedPair.Descends.of_comp_right (r' := (SSet.const w' : Δ[0] ⟶ (P : SSet.{u + 1})))
      (MarkedPair.descends_of_leftAnodyne hq
        ((SSet.yonedaEquiv_symm_zero w') ▸ hw'.leftAnodyne) _) ?_
    rw [SSet.const_comp]
    exact MarkedPair.descends_of_leftAnodyne hq ((SSet.yonedaEquiv_symm_zero w) ▸ hwL.leftAnodyne) _

/-- **Sections descend to the objects over non-zero algebras.** -/
theorem descends_nontrivialObjects {p : K ⟶ DGAlgebra k} (hp : leftFibrations p) :
    Descends (moduleFamilyProj k) (p ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (InfinityCat.fullSubcomplex K (nontrivialObjects p)).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  refine MarkedPair.descends_fullSubcomplex_of_forall_slice_base hq hp _ _ fun x x' hx => ?_
  obtain ⟨R, rfl⟩ : ∃ R, algebraVertex R = x' := ⟨algebraOf x', algebraVertex_algebraOf x'⟩
  refine ⟨_, fun a => ?_, descends_nontrivialObjects_slice R⟩
  exact (iff_of_eq (congrArg (fun z => Nontrivial (pointRing (dgAlgebraPiZero k) (𝟙 _) z))
    (forget_app_postcomp p hx a))).symm

/-- **Sections descend to a set of objects that locally, on clopen parts of the spectrum, contains
every object.** -/
theorem descends_fullSubcomplex_of_forall_idempotents {p : K ⟶ DGAlgebra k}
    (hp : leftFibrations p) (W : Set (K _⦋0⦌)) (hW : ∀ {a b : K _⦋0⦌}, Edge a b → a ∈ W → b ∈ W)
    (hcov : ∀ x : K _⦋0⦌, ∃ (n : ℕ) (r : Fin n → pointRing (dgAlgebraPiZero k) p x),
      CompleteOrthogonalIdempotents r ∧ ∀ (i : Fin n) (y : K _⦋0⦌) (e : Edge x y),
        (pointMap (dgAlgebraPiZero k) p e).hom (r i) = 1 → y ∈ W) :
    Descends (moduleFamilyProj k) (p ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (InfinityCat.fullSubcomplex K W).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  refine MarkedPair.descends_fullSubcomplex_of_forall_slice_base hq hp _ _ fun x x' hx => ?_
  obtain ⟨R, rfl⟩ : ∃ R, algebraVertex R = x' := ⟨algebraOf x', algebraVertex_algebraOf x'⟩
  obtain ⟨P, hP, hPedge, -⟩ := exists_preimage_of_trivialFibration
    (altSlice.trivialFibrations_postcomp_vertex hp x hx)
    {a | (altSlice.forget (SSet.const x : Δ[0] ⟶ K)).app _ a ∈ W}
    (fun e => hW (e.map (altSlice.forget _)))
  refine ⟨P, hP, ?_⟩
  have hx₀ : p.app _ x = algebraVertex R :=
    (congrArg (p.app _) (SSet.yonedaEquiv_const x).symm).trans
      (((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hx)).trans
        (SSet.yonedaEquiv_const _))
  obtain ⟨n, r, hr, hrW⟩ := hcov x
  -- the idempotents, read over the name of the algebra
  obtain ⟨r', hr', hrP⟩ : ∃ r' : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R),
      CompleteOrthogonalIdempotents r' ∧ ∀ i, ∀ a : (altSlice (SSet.const x : Δ[0] ⟶ K)) _⦋0⦌,
        (altSlice.postcomp p hx).app _ a ∈ idempotentLocus R (r' i) →
          (altSlice.forget (SSet.const x : Δ[0] ⟶ K)).app _ a ∈ W := by
    suffices h : ∀ (y : (DGAlgebra k) _⦋0⦌) (hy : p.app _ x = y)
        (hx' : (SSet.const x : Δ[0] ⟶ K) ≫ p = SSet.const y),
        ∃ r' : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) y,
          CompleteOrthogonalIdempotents r' ∧ ∀ i, ∀ a : (altSlice (SSet.const x : Δ[0] ⟶ K)) _⦋0⦌,
            (pointMap (dgAlgebraPiZero k) (𝟙 _)
              (slicePointEdge ((altSlice.postcomp p hx').app _ a))).hom (r' i) = 1 →
              (altSlice.forget (SSet.const x : Δ[0] ⟶ K)).app _ a ∈ W from h _ hx₀ hx
    rintro _ rfl hx'
    refine ⟨r, hr, fun i a ha => hrW i _ (slicePointEdge a) ?_⟩
    refine (hom_apply_eq_one_congr (congrArg (pointRing (dgAlgebraPiZero k) (𝟙 _))
      (forget_app_postcomp p hx' a).symm) ?_ (r i)).2 ha
    exact pointMap_heq (dgAlgebraPiZero k) ((slicePointEdge a).map p)
      (slicePointEdge ((altSlice.postcomp p hx').app _ a)) (slicePointEdge_postcomp p hx' a).symm
  refine descends_fullSubcomplex_of_idempotentLoci r' hr' (fun _ r'' h => descends_locusParts r'' h)
    P (fun e hb => hPedge e hb) fun i b hb => ?_
  obtain ⟨t, ht⟩ := exists_section_of_trivialFibrations
    (altSlice.trivialFibrations_postcomp_vertex hp x hx)
  obtain ⟨a, rfl⟩ : ∃ a, (altSlice.postcomp p hx).app _ a = b :=
    ⟨t.app _ b, ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) b⟩
  exact (hP a).1 (hrP i a hb)

end DerivedGeometry

end
