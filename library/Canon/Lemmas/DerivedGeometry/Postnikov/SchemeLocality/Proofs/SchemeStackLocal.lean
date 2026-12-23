import Canon.DerivedGeometry.SchemeStack.Proofs.PointsClauses
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.PartsLocality
import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.Proofs.SchemePostnikovLocal
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.Proofs.Cover

/-!
# Stacks of separated schemes are Postnikov local

A prestack whose points lie in Zariski opens that are Postnikov local is Postnikov local.  Every
point of the stack of a separated scheme lands in a quasi-compact open, whose part of the stack is
a quasi-compact derived scheme.  So the stack of a separated scheme is Postnikov local.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* II.1, 7.2.

## Main results

* `DerivedGeometry.isPostnikovLocal_of_parts`: Postnikov locality from local opens.
* `DerivedGeometry.isPostnikovLocal_schemeStack`: stacks of separated schemes.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat AlgebraicGeometry CommDGAlgCat
open SSet (leftFibrations Edge IsUniversalMapTo)

noncomputable section

namespace DerivedGeometry

section Parts

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Postnikov locality from local opens.** -/
theorem isPostnikovLocal_of_parts {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : leftFibrations W.hom) (h : ∀ x : W.left _⦋0⦌, ∃ Q : Set (W.left _⦋0⦌), x ∈ Q ∧
      IsZariskiOpen (animatedAlgebras.piZero k) W.hom Q ∧
        IsPostnikovLocal (Over.mk ((InfinityCat.fullSubcomplex W.left Q).ι ≫ W.hom))) :
    IsPostnikovLocal W where
  tower A hA hs := by
    let S₀ : StrictSemifree k := ⟨A, hs⟩
    constructor
    · refine isLocalAlong_member_of_parts (η := towerUnit S₀)
        (fun S l => exists_nilpotent_retraction_of_bijective (bijective_towerUnit S₀ l S))
        (towerFamily_connective S₀) (op 0) hW (S := Under.mk (𝟙 S₀)) fun x => ?_
      obtain ⟨Q, hx, hQ, hl⟩ := h x
      exact ⟨Q, hx, fun _ _ d => hQ.mem_of_edge d, fun _ _ e he =>
        mem_iff_of_isHomeomorph hW hQ e he, (hl.tower A hA hs).1⟩
    · intro n
      refine isLocalAlong_member_of_parts (η := squareUnit S₀ n)
        (fun S l => exists_nilpotent_retraction_of_bijective (bijective_squareUnit S₀ n l S))
        (squareFamily_connective S₀ n) WalkingCospan.left hW (S := Under.mk (𝟙 S₀)) fun x => ?_
      obtain ⟨Q, hx, hQ, hl⟩ := h x
      exact ⟨Q, hx, fun _ _ d => hQ.mem_of_edge d, fun _ _ e he =>
        mem_iff_of_isHomeomorph hW hQ e he, (hl.tower A hA hs).2 n⟩
  split T _ _ N _ _ _ _ _ _ m := by
    obtain ⟨S₀, e, α, hα⟩ := exists_splitFamily_comparison (k := k) T N m
    have hT₀ := squareZeroShift_connective k T N (Int.natCast_nonneg m)
    refine (isLocalAlong_resolvedDiagram_iff α (fun l => ?_)
      (fun l => splitFamily_connective e N m l _) hα hW).2 ?_
    · match l with
      | WithInitial.star => exact hT₀
      | WithInitial.of WalkingCospan.left => exact cover_connective _ hT₀
      | WithInitial.of WalkingCospan.right => exact commQuotient_connective _ hT₀
      | WithInitial.of WalkingCospan.one => exact commQuotient_connective _ (cover_connective _ hT₀)
    refine isLocalAlong_member_of_parts (η := splitUnit e N m) (fun S l => match l with
      | WithInitial.star => exists_retraction_splitUnit_star e N m S
      | WithInitial.of o =>
        exists_nilpotent_retraction_of_bijective (bijective_splitUnit e N m o S))
      (splitFamily_connective e N m) WalkingCospan.left hW (S := Under.mk (𝟙 S₀)) fun x => ?_
    obtain ⟨Q, hx, hQ, hl⟩ := h x
    exact ⟨Q, hx, fun _ _ d => hQ.mem_of_edge d, fun _ _ e he =>
      mem_iff_of_isHomeomorph hW hQ e he, hl.split _ (underModule e N (Under.mk (𝟙 S₀))) m⟩

end Parts

/-- A smaller affine part is affine in the larger part. -/
theorem IsAffineSubprestack.of_subset {X : SSet.{u + 1}} {P Q : Set (X _⦋0⦌)}
    (h : IsAffineSubprestack Q) (hQP : Q ⊆ P) :
    IsAffineSubprestack (X := (InfinityCat.fullSubcomplex X P : SSet.{u + 1})) {a | a.1 ∈ Q} := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨e, he, -⟩ := exists_iso_fullSubcomplex_fullSubcomplex
    (U := P) (V := Q) (K := X) fun _ _ hz v => hQP (hz v)
  have := he
  refine ⟨(inv e).app _ x, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ e) ((congrArg (e.app _) hσ).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id e) (op ⦋0⦌)) x))
  exact ⟨τ ≫ inv e, by rw [← Category.assoc, hτ, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]⟩

/-- The image of the spectrum of a field in a union of sets lies in one of them. -/
theorem exists_range_subset_of_isField {R α ι : Type*} [CommRing R] (hR : IsField R)
    (f : PrimeSpectrum R → α) {V : ι → Set α} (h : Set.range f ⊆ ⋃ i, V i) :
    ∃ i, Set.range f ⊆ V i := by
  have hbot (q : PrimeSpectrum R) : q.asIdeal = ⊥ := by
    let := hR.toField
    exact Ideal.eq_bot_of_prime q.asIdeal
  have : Nontrivial R := ⟨hR.exists_pair_ne⟩
  obtain ⟨q₀⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h ⟨q₀, rfl⟩)
  refine ⟨i, ?_⟩
  rintro _ ⟨q, rfl⟩
  rwa [show q = q₀ from PrimeSpectrum.ext ((hbot q).trans (hbot q₀).symm)]

variable {k : Type u} [Field k] [CharZero k]

/-- **The stack of a separated scheme is Postnikov local.** -/
theorem isPostnikovLocal_schemeStack {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    [AlgebraicGeometry.IsSeparated X.hom] {W : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : (schemeOrdinaryPoints k).obj X ⟶ W} (hη : IsUniversalMapTo IsDerivedStack η) :
    IsPostnikovLocal W := by
  let Y : Prestack k := ⟨W, hη.1⟩
  have hT := isEquivalence_toAnimated k
  obtain ⟨s, c, hs, hc, hst⟩ := Prestack.exists_pointFunction_schemeOnClassicalPoints (W := Y) η
    (isEquivalence_schemeOnClassicalPoints hT _ hη)
  refine isPostnikovLocal_of_parts hη.1 fun x => ?_
  -- a quasi-compact open in which the point lands
  have : CompactSpace ((algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) Y.proj x))).left :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom x)))
  obtain ⟨T, hxT⟩ := (isCompact_range (s x).left.continuous).elim_finite_subcover
    (fun U : X.left.affineOpens => ((U : X.left.Opens) : Set X.left)) (fun U => U.1.isOpen)
    (fun q _ => TopologicalSpace.Opens.mem_iSup.1
      ((iSup_affineOpens_eq_top X.left).ge (TopologicalSpace.Opens.mem_top q)) |> Set.mem_iUnion.2)
  let V (i : Fin T.card) : X.left.Opens := (T.equivFin.symm i).1.1
  have hV : ⋃ U ∈ T, ((U : X.left.Opens) : Set X.left) =
      ((⨆ i, V i : X.left.Opens) : Set X.left) := by
    rw [TopologicalSpace.Opens.coe_iSup]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun U hU => ?_) (Set.iUnion_subset fun i => ?_)
    · exact Set.subset_iUnion_of_subset (T.equivFin ⟨U, hU⟩) (by
        simp only [V, Equiv.symm_apply_apply]
        exact subset_rfl)
    · exact Set.subset_iUnion₂_of_subset _ (T.equivFin.symm i).2 subset_rfl
  let P := pointLocus s ((⨆ i, V i : X.left.Opens) : Set X.left)
  have hP : IsZariskiOpen (animatedAlgebras.piZero k) W.hom P := isZariskiOpen_pointLocus hs _
  have hD := isDerivedStack_pointLocus hη.2.1 hs ((⨆ i, V i : X.left.Opens) : Set X.left)
  refine ⟨P, hxT.trans hV.le, hP, isPostnikovLocal_of_isQuasiCompactScheme hT
    (X := ⟨Over.mk ((InfinityCat.fullSubcomplex W.left P).ι ≫ W.hom), hD.1⟩)
    ⟨hD, T.card, fun i => {a | a.1 ∈ pointLocus s (V i : Set X.left)}, fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · exact IsZariskiOpen.preimage _ (isZariskiOpen_pointLocus hs (V i))
      (InfinityCat.fullSubcomplex W.left P).ι
  · refine IsAffineSubprestack.of_subset (Prestack.isAffineSubprestack_pointLocus (W := Y) hη c hs
      hc hst (T.equivFin.symm i).1.2) fun y hy => ?_
    exact Set.Subset.trans hy (SetLike.coe_subset_coe.2 (le_iSup V i))
  · intro y hy
    have h : Set.range (s y.1).left ⊆ ⋃ i, (V i : Set X.left) :=
      ((vertex_mem_fullSubcomplex_iff _).1 y.2).trans (TopologicalSpace.Opens.coe_iSup V).le
    exact exists_range_subset_of_isField hy _ h

end DerivedGeometry

end
