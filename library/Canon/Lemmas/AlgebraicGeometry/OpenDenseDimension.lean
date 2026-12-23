/-
A set covered by finitely many locally closed pieces is no bigger than the pieces.
-/
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.Topology.KrullDimensionCover
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.Topology.JacobsonSpace

/-!
# Dimension of dense open pieces and of finite covers by locally closed pieces

In a scheme locally of finite type over a field a non-empty open piece of an irreducible closed
set has the dimension of the whole.  So if the closed points of a closed set are covered by
finitely many locally closed sets of dimension at most `d`, then so is the closed set.  In any
space, the dimension is bounded by those of the irreducible components.

## Main results

* `topologicalKrullDim_le_of_forall_irreducibleComponents`: the bound by the components.
* `AlgebraicGeometry.topologicalKrullDim_le_inter_of_isOpen`: open pieces.
* `AlgebraicGeometry.topologicalKrullDim_le_of_closedPoints_subset_iUnion`: finite covers.
-/

noncomputable section

universe u v

open Topology TopologicalSpace Set

/-- The dimension of a space is bounded by the dimensions of its irreducible components. -/
theorem topologicalKrullDim_le_of_forall_irreducibleComponents {T : Type v} [TopologicalSpace T]
    {d : WithBot ℕ∞} (h : ∀ C ∈ irreducibleComponents T, topologicalKrullDim C ≤ d) :
    topologicalKrullDim T ≤ d := by
  refine iSup_le fun p => ?_
  obtain ⟨C, hC, hpC⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (p.last : Set T) p.last.isIrreducible
  have hCc := isClosed_of_mem_irreducibleComponents C hC
  have hsub : ∀ j, (p j : Set T) ⊆ C := fun j =>
    (SetLike.coe_subset_coe.2 (p.monotone (Fin.le_last j))).trans hpC
  let q : LTSeries (IrreducibleCloseds C) := LTSeries.mk p.length
    (fun j => ⟨Subtype.val ⁻¹' (p j : Set T), by
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := (p j).isIrreducible.nonempty
        exact ⟨⟨x, hsub j hx⟩, hx⟩
      · rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
        obtain ⟨z, hz, hzU, hzV⟩ := (p j).isIrreducible.2 U V hU hV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
        exact ⟨⟨z, hsub j hz⟩, hz, hzU, hzV⟩,
      (p j).isClosed.preimage continuous_subtype_val⟩)
    fun a b hab => by
      refine lt_of_le_of_ne (fun x hx => (p.strictMono hab).le hx) fun he => ?_
      refine (p.strictMono hab).ne (IrreducibleCloseds.ext (Set.ext fun x =>
        ⟨fun hx => (p.strictMono hab).le hx, fun hx => ?_⟩))
      exact (Set.ext_iff.1 (congrArg (fun Z : IrreducibleCloseds C => (Z : Set C)) he)
        ⟨x, hsub b hx⟩).2 hx
  exact le_trans (le_iSup_of_le q le_rfl) (h C hC)

namespace PrimeSpectrum

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- A non-empty open subset of the spectrum of an affine domain has the dimension of the domain. -/
theorem ringKrullDim_le_topologicalKrullDim_of_isOpen [IsDomain A] [Algebra.FiniteType k A]
    {O : Set (PrimeSpectrum A)} (hO : IsOpen O) (hne : O.Nonempty) :
    ringKrullDim A ≤ topologicalKrullDim O := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨x, hxO, hx⟩ := nonempty_inter_closedPoints hne hO.isLocallyClosed
  have hm : x.asIdeal.IsMaximal := (isClosed_singleton_iff_isMaximal x).1 hx
  obtain ⟨_, ⟨g, rfl⟩, hxg, hgO⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxO hO
  let B := Localization.Away g
  have hemb := localization_away_isOpenEmbedding B g
  have hrange := localization_away_comap_range B g
  have hpB : ∃ q : PrimeSpectrum B, comap (algebraMap A B) q = x := hrange.ge hxg
  obtain ⟨q, rfl⟩ := hpB
  calc ringKrullDim A = ((comap (algebraMap A B) q).asIdeal.height : WithBot ℕ∞) :=
        (Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal k _).symm
    _ = (q.asIdeal.height : WithBot ℕ∞) := by
        rw [show (comap (algebraMap A B) q).asIdeal = q.asIdeal.under A from rfl,
          IsLocalization.height_under (Submonoid.powers g) q.asIdeal]
    _ ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top q.2.ne_top
    _ = topologicalKrullDim (PrimeSpectrum B) := (topologicalKrullDim_eq_ringKrullDim B).symm
    _ ≤ topologicalKrullDim O := by
        refine IsInducing.topologicalKrullDim_le
          (f := fun y : PrimeSpectrum B => (⟨comap (algebraMap A B) y, ?_⟩ : O)) ?_
        · exact hgO (hrange.le ⟨y, rfl⟩)
        · exact hemb.isInducing.codRestrict _

/-- An open set that meets an irreducible closed set of the spectrum of an algebra of finite type
cuts out a piece of full dimension. -/
theorem topologicalKrullDim_le_inter_of_isOpen [Algebra.FiniteType k A]
    {W O : Set (PrimeSpectrum A)} (hW : IsClosed W) (hWi : IsIrreducible W) (hO : IsOpen O)
    (hne : (W ∩ O).Nonempty) : topologicalKrullDim W ≤ topologicalKrullDim ↑(W ∩ O) := by
  obtain ⟨I, rfl⟩ := (isClosed_iff_zeroLocus_ideal _).1 hW
  have hP : (vanishingIdeal (zeroLocus (I : Set A))).IsPrime :=
    isIrreducible_iff_vanishingIdeal_isPrime.1 hWi
  have hWP : zeroLocus (vanishingIdeal (zeroLocus (I : Set A)) : Set A) = zeroLocus (I : Set A) :=
    by
    rw [zeroLocus_vanishingIdeal_eq_closure, hW.closure_eq]
  set P := vanishingIdeal (zeroLocus (I : Set A))
  rw [← hWP] at hne ⊢
  let e := quotientHomeomorph P
  obtain ⟨x, hxW, hxO⟩ := hne
  rw [topologicalKrullDim_zeroLocus]
  calc ringKrullDim (A ⧸ P)
      ≤ topologicalKrullDim (e ⁻¹' (Subtype.val ⁻¹' O) : Set (PrimeSpectrum (A ⧸ P))) :=
        ringKrullDim_le_topologicalKrullDim_of_isOpen (k := k)
          ((hO.preimage continuous_subtype_val).preimage e.continuous)
          ⟨e.symm ⟨x, hxW⟩, show ((e (e.symm ⟨x, hxW⟩)) : PrimeSpectrum A) ∈ O by
            rw [e.apply_symm_apply]; exact hxO⟩
    _ ≤ _ := IsInducing.topologicalKrullDim_le
        (f := fun y => (⟨(e y.1).1, (e y.1).2, y.2⟩ : ↑(zeroLocus (P : Set A) ∩ O)))
        ((IsInducing.subtypeVal.comp (e.isInducing.comp IsInducing.subtypeVal)).codRestrict _)

end PrimeSpectrum

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

open CategoryTheory

/-- An open set that meets an irreducible closed set of a scheme locally of finite type over a
field cuts out a piece of full dimension. -/
theorem topologicalKrullDim_le_inter_of_isOpen (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] {W U : Set X} (hW : IsClosed W) (hWi : IsIrreducible W) (hU : IsOpen U)
    (hne : (W ∩ U).Nonempty) : topologicalKrullDim W ≤ topologicalKrullDim ↑(W ∩ U) := by
  refine topologicalKrullDim_le_of_subset_iUnion_range
    (fun V : {V : X.Opens // IsAffineOpen V ∧ (W ∩ V).Nonempty} => V.2.1.fromSpec)
    (fun V => V.2.1.fromSpec.isOpenEmbedding) ?_ fun V => ?_
  · intro x hx
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens))
      (x := x) trivial
    exact Set.mem_iUnion.2 ⟨⟨V, hV, x, hx, hxV⟩, hV.range_fromSpec.ge hxV⟩
  obtain ⟨V, hV, hWV⟩ := V
  let φ : k →+* Γ(X, V) := (f.appLE ⊤ V le_top).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let _ : Algebra k Γ(X, V) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(X, V) :=
    RingHom.FiniteType.comp (f.finiteType_appLE (isAffineOpen_top _) hV le_top)
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  have hemb := hV.fromSpec.isOpenEmbedding
  have hWr : (W ∩ Set.range hV.fromSpec).Nonempty := by rwa [hV.range_fromSpec]
  -- the open piece also meets the chart
  obtain ⟨z, hzW, hzU, y, rfl⟩ := hWi.2 U (Set.range hV.fromSpec) hU hemb.isOpen_range hne hWr
  refine le_trans (PrimeSpectrum.topologicalKrullDim_le_inter_of_isOpen (k := k)
    (hW.preimage hemb.continuous)
    ⟨⟨y, hzW⟩, hWi.2.preimage hemb⟩
    (hU.preimage hemb.continuous) ⟨y, hzW, hzU⟩) ?_
  exact IsInducing.topologicalKrullDim_le
    (f := fun a => (⟨hV.fromSpec a.1, a.2⟩ : ↑(W ∩ U)))
    ((hemb.isInducing.comp IsInducing.subtypeVal).codRestrict fun a => a.2)

/-- A closed set of a scheme locally of finite type over a field whose closed points are covered by
finitely many locally closed sets of dimension at most `d` has dimension at most `d`. -/
theorem topologicalKrullDim_le_of_closedPoints_subset_iUnion (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] {ι : Type v} [Finite ι] (Z : ι → Set X)
    (hZ : ∀ i, IsLocallyClosed (Z i)) {T : Set X} (hT : IsClosed T)
    (hcov : T ∩ closedPoints X ⊆ ⋃ i, Z i) {d : WithBot ℕ∞}
    (hd : ∀ i, topologicalKrullDim (Z i) ≤ d) : topologicalKrullDim T ≤ d := by
  classical
  have := LocallyOfFiniteType.jacobsonSpace f
  have := Fintype.ofFinite ι
  refine topologicalKrullDim_le_of_forall_irreducibleComponents fun C hC => ?_
  let W := Subtype.val '' C
  have hWc : IsClosed W :=
    hT.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC)
  have hWi : IsIrreducible W := hC.1.image _ continuous_subtype_val.continuousOn
  have hcl : W ⊆ ⋃₀ ↑(Finset.univ.image fun i => closure (W ∩ Z i)) := by
    rw [Finset.coe_image, Finset.coe_univ, image_univ, sUnion_range]
    refine (closure_inter_closedPoints hWc).superset.trans (closure_minimal ?_
      (isClosed_iUnion_of_finite fun i => isClosed_closure))
    rintro x ⟨hxW, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨Subtype.coe_image_subset _ _ hxW, hx⟩)
    exact mem_iUnion.2 ⟨i, subset_closure ⟨hxW, hi⟩⟩
  obtain ⟨_, hE, hWE⟩ := isIrreducible_iff_sUnion_isClosed.1 hWi _ (fun E hE => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hE
    exact isClosed_closure) hcl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hE
  obtain ⟨U, E, hU, hEc, hUE⟩ := hZ i
  have hWsub : W ⊆ E := hWE.trans (closure_minimal
    (fun x hx => (hUE.le hx.2).2) hEc)
  have hne : (W ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := hWi.nonempty
    obtain ⟨y, hy, hy'⟩ := closure_nonempty_iff.1 ⟨x, hWE hx⟩
    exact ⟨y, hy, (hUE.le hy').1⟩
  calc topologicalKrullDim C = topologicalKrullDim W :=
        (IsEmbedding.subtypeVal.homeomorphImage C).isHomeomorph.topologicalKrullDim_eq
    _ ≤ topologicalKrullDim ↑(W ∩ U) := topologicalKrullDim_le_inter_of_isOpen f hWc hWi hU hne
    _ ≤ topologicalKrullDim (Z i) :=
        (IsEmbedding.inclusion fun x hx => hUE.ge ⟨hx.2, hWsub hx.1⟩).isInducing
          |>.topologicalKrullDim_le
    _ ≤ d := hd i

end AlgebraicGeometry
