/-
Dimension bounds for unions of semi-infinite pieces of a Schubert variety.
-/
import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.ClassicalLanglands.PointsDimension
import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Exhausted
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Dimension of semi-infinite pieces

Suppose that the closure of `Gr^l` is the set of `k`-points of a scheme of finite type and that the
components of `S_ν ∩ cl Gr^l` have dimension `⟨ρ, ν + l⟩`.  Then this set is finite when the number
is zero, and the part of `cl Gr^l` in the `S_ν` with `⟨2ρ, ν⟩ ≤ c` lies in a closed set of
dimension at most `⟨ρ, l⟩ + c / 2`.

## Main results

* `AlgebraicGeometry.pointsDimension_le_of_subset_iUnion`: finite covers by locally closed sets.
* `AlgebraicGeometry.finite_of_pointsDimension_le_zero`: sets of dimension zero are finite.
* `HopfAlgebra.BorelTorus.pointsDimension_semiInfinite_inter_le`: one piece.
* `HopfAlgebra.BorelTorus.exists_isClosed_semiInfinite_bound`: the closed set.
* `HopfAlgebra.BorelTorus.exists_semiInfinite_bound`: the set, empty or with its dimension.
-/

noncomputable section

universe u w

open CategoryTheory Topology TopologicalSpace

/-- An irreducible space with closed points and dimension zero is a point. -/
theorem subsingleton_of_topologicalKrullDim_le_zero {T : Type*} [TopologicalSpace T] [T1Space T]
    (hirr : IsIrreducible (Set.univ : Set T)) (h : topologicalKrullDim T ≤ 0) : Subsingleton T := by
  refine ⟨fun x y => by_contra fun hxy => ?_⟩
  let a : IrreducibleCloseds T := ⟨{x}, isIrreducible_singleton, isClosed_singleton⟩
  let b : IrreducibleCloseds T := ⟨Set.univ, hirr, isClosed_univ⟩
  have hab : a < b := lt_of_le_of_ne (fun _ _ => trivial) fun he =>
    hxy ((Set.ext_iff.1 (congrArg (fun Z : IrreducibleCloseds T => (Z : Set T)) he) y).2
      trivial).symm
  have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ 0 :=
    (le_iSup_of_le (⟨1, ![a, b], fun i => by fin_cases i; exact hab⟩ :
      LTSeries (IrreducibleCloseds T)) le_rfl).trans h
  exact absurd (Nat.cast_le.1 (h1.trans_eq Nat.cast_zero.symm)) (by decide)

namespace AlgebraicGeometry

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {F : CommAlgCat.{u} k ⥤ Type (max u w)}
  {G : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType G.hom] {B : Subfunctor F}
  (e : schemePointsUlift.{u, w} G ≅ B.toFunctor) (hB : IsClosedSubfunctor B)

include e hB

/-- A closed set of points of a closed piece that is a scheme, covered by finitely many locally
closed sets of dimension at most `d`, has dimension at most `d`. -/
theorem pointsDimension_le_of_subset_iUnion {ι : Type*} [Finite ι]
    (s : ι → Set (F.obj (CommAlgCat.of k k))) (hs : ∀ i, IsLocallyClosed (s i))
    {S : Set (F.obj (CommAlgCat.of k k))} (hS : IsClosed S) (hSB : S ⊆ B.obj (CommAlgCat.of k k))
    (hcov : S ⊆ ⋃ i, s i) {d : WithBot ℕ∞} (hd : ∀ i, pointsDimension F (S ∩ s i) ≤ d) :
    pointsDimension F S ≤ d := by
  have hr : ∀ A, A ⊆ B.obj (CommAlgCat.of k k) →
      closedPointEmbedding e '' (closedPointEmbedding e ⁻¹' A) = A := fun A hA =>
    Set.image_preimage_eq_of_subset (hA.trans (range_closedPointEmbedding e).ge)
  have hemb := isClosedEmbedding_closedPointEmbedding e hB
  obtain ⟨T, hT, hTS⟩ := isClosed_induced_iff.1 (hS.preimage hemb.continuous)
  -- lift the pieces to the scheme
  have hlift : ∀ i, ∃ Z : Set G.left, IsLocallyClosed Z ∧
      (Subtype.val ⁻¹' Z : Set (closedPoints G.left)) = closedPointEmbedding e ⁻¹' (S ∩ s i) := by
    intro i
    obtain ⟨U, E, hU, hE, hUE⟩ := ((hS.isLocallyClosed.inter (hs i)).preimage hemb.continuous)
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨E', hE', rfl⟩ := isClosed_induced_iff.1 hE
    exact ⟨U' ∩ E', ⟨U', E', hU', hE', rfl⟩, hUE.symm⟩
  choose Z hZ hZs using hlift
  rw [← hr S hSB, ← hTS, pointsDimension_image_closedPointEmbedding e hB hT.isLocallyClosed]
  refine topologicalKrullDim_le_of_closedPoints_subset_iUnion G.hom Z hZ hT ?_ fun i => ?_
  · rintro x ⟨hxT, hx⟩
    have hxS : closedPointEmbedding e ⟨x, hx⟩ ∈ S := (Set.ext_iff.1 hTS ⟨x, hx⟩).1 hxT
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxS)
    exact Set.mem_iUnion.2 ⟨i, (Set.ext_iff.1 (hZs i) ⟨x, hx⟩).2 ⟨hxS, hi⟩⟩
  · rw [← pointsDimension_image_closedPointEmbedding e hB (hZ i), hZs i,
      hr _ (Set.inter_subset_left.trans hSB)]
    exact hd i

/-- A set of dimension zero of points of a closed piece that is a Noetherian scheme is finite. -/
theorem finite_of_pointsDimension_le_zero [CompactSpace G.left]
    {S : Set (F.obj (CommAlgCat.of k k))} (hSB : S ⊆ B.obj (CommAlgCat.of k k))
    (hd : pointsDimension F S ≤ 0) : S.Finite := by
  have hemb := isClosedEmbedding_closedPointEmbedding e hB
  have := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : IsNoetherian G.left := {}
  have : NoetherianSpace (closedPoints G.left) := IsInducing.subtypeVal.noetherianSpace
  have : T1Space (closedPoints G.left) := ⟨fun x => isClosed_induced_iff.2
    ⟨{x.1}, x.2, Set.ext fun y => Subtype.ext_iff.symm⟩⟩
  let A := closedPointEmbedding e ⁻¹' S
  have hdim : topologicalKrullDim A ≤ 0 :=
    (IsInducing.topologicalKrullDim_le
      (f := fun a : A => (⟨closedPointEmbedding e a.1, a.2⟩ : S))
      ((hemb.isInducing.comp IsInducing.subtypeVal).codRestrict fun a => a.2)).trans hd
  have : NoetherianSpace A := IsInducing.subtypeVal.noetherianSpace
  have hfin : (Set.univ : Set A).Finite := by
    rw [← sUnion_irreducibleComponents]
    refine NoetherianSpace.finite_irreducibleComponents.sUnion fun C hC => ?_
    have hirr : IsIrreducible (Set.univ : Set C) := by
      refine ⟨⟨⟨_, hC.1.nonempty.some_mem⟩, trivial⟩, ?_⟩
      rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨x, -, hxU⟩ ⟨y, -, hyV⟩
      obtain ⟨z, hz, hzU, hzV⟩ := hC.1.2 U V hU hV ⟨x, x.2, hxU⟩ ⟨y, y.2, hyV⟩
      exact ⟨⟨z, hz⟩, trivial, hzU, hzV⟩
    have := subsingleton_of_topologicalKrullDim_le_zero hirr
      ((topologicalKrullDim_subspace_le A C).trans hdim)
    exact Set.subsingleton_coe C |>.1 this |>.finite
  have hSA : S = closedPointEmbedding e '' (Subtype.val '' (Set.univ : Set A)) := by
    rw [Set.image_univ, Subtype.range_coe]
    exact (Set.image_preimage_eq_of_subset (hSB.trans (range_closedPointEmbedding e).ge)).symm
  rw [hSA]
  exact (hfin.image _).image _

end AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

open AlgebraicGeometry

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  {l : X →+ ℤ}
  (hl : ∀ ν : X →+ ℤ,
    ((P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)).Nonempty ↔
      P.grassmannianPoint ν ∈ closure (P.arcOrbit l)) ∧
    (P.grassmannianPoint ν ∈ closure (P.arcOrbit l) →
      ∃ d : ℕ, (2 * d : ℤ) = (ν + l) P.twoRho ∧
        ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)),
          pointsDimension (loopQuotient k H) (Subtype.val '' C) = d))

include hl

/-- A semi-infinite piece of a Schubert variety has dimension at most `⟨ρ, ν + l⟩`. -/
theorem pointsDimension_semiInfinite_inter_le (ν : X →+ ℤ) {d : ℕ}
    (hd : (ν + l) P.twoRho ≤ 2 * d + 1) :
    pointsDimension (loopQuotient k H) (P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)) ≤ d := by
  refine topologicalKrullDim_le_of_forall_irreducibleComponents fun C hC => ?_
  obtain ⟨x, hx⟩ := hC.1.nonempty
  obtain ⟨d', hd', hdC⟩ := (hl ν).2 ((hl ν).1.1 ⟨x.1, x.2⟩)
  rw [(IsEmbedding.subtypeVal.homeomorphImage C).isHomeomorph.topologicalKrullDim_eq]
  refine (hdC C hC).le.trans ?_
  exact_mod_cast (by omega : d' ≤ d)

variable {G : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType G.hom]
  (e : schemePointsUlift.{u, u + 1} G ≅
    (pointsClosure (loopQuotient k H) (P.arcOrbit l)).toFunctor)
include e

/-- A semi-infinite piece with `⟨ρ, ν + l⟩ = 0` is finite. -/
theorem finite_semiInfinite_inter [CompactSpace G.left] (ν : X →+ ℤ)
    (hν : (ν + l) P.twoRho ≤ 1) :
    (P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)).Finite :=
  finite_of_pointsDimension_le_zero e (isClosedSubfunctor_pointsClosure _)
    (Set.inter_subset_right.trans (pointsClosure_obj_eq_closure _).ge)
    (by simpa using P.pointsDimension_semiInfinite_inter_le hl ν (d := 0) (by simpa using hν))

/-- The part of a Schubert variety in the semi-infinite orbits with `⟨2ρ, ν⟩ ≤ c` lies in a closed
set of dimension at most `⟨ρ, l⟩ + c / 2`. -/
theorem exists_isClosed_semiInfinite_bound [CharZero k]
    (hclosed : ∀ ν, IsLocallyClosed (P.semiInfiniteOrbit ν) ∧
      closure (P.semiInfiniteOrbit ν) = ⋃ n ∈ {n | P.DominanceLE n ν}, P.semiInfiniteOrbit n)
    (hpos : ∀ x ∈ AddSubmonoid.closure P.positiveCoroots, 0 ≤ x P.twoRho)
    (hfin : {ν : X →+ ℤ | (P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)).Nonempty}.Finite)
    (c : ℤ) {d : ℕ} (hd : c + l P.twoRho ≤ 2 * d + 1) :
    ∃ Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k)), IsClosed Z ∧
      Z ⊆ closure (P.arcOrbit l) ∧ topologicalKrullDim Z ≤ d ∧
      ∀ ν, ν P.twoRho ≤ c → P.arcOrbit l ∩ P.semiInfiniteOrbit ν ⊆ Z := by
  let N := {ν : X →+ ℤ | (P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)).Nonempty ∧
    ν P.twoRho ≤ c}
  have hN : N.Finite := hfin.subset fun ν hν => hν.1
  let Z := ⋃ ν ∈ N, closure (P.semiInfiniteOrbit ν) ∩ closure (P.arcOrbit l)
  have hZc : IsClosed Z := hN.isClosed_biUnion fun ν _ => isClosed_closure.inter isClosed_closure
  have hZl : Z ⊆ closure (P.arcOrbit l) := Set.iUnion₂_subset fun ν _ => Set.inter_subset_right
  refine ⟨Z, hZc, hZl, ?_, fun ν hν x hx => ?_⟩
  · have := hN.to_subtype
    refine pointsDimension_le_of_subset_iUnion e (isClosedSubfunctor_pointsClosure _)
      (fun ν : N => P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l))
      (fun ν => (hclosed ν).1.inter isClosed_closure.isLocallyClosed) hZc
      (hZl.trans (pointsClosure_obj_eq_closure _).ge) (fun x hx => ?_) fun ν => ?_
    · obtain ⟨ν, hν, hxν, hxl⟩ := Set.mem_iUnion₂.1 hx
      rw [(hclosed ν).2] at hxν
      obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.1 hxν
      have hle : n P.twoRho ≤ c := by
        have h := hpos _ hn
        rw [AddMonoidHom.sub_apply] at h
        linarith [hν.2]
      exact Set.mem_iUnion.2 ⟨⟨n, ⟨x, hxn, hxl⟩, hle⟩, hxn, hxl⟩
    · refine le_trans (topologicalKrullDim_mono Set.inter_subset_right) ?_
      refine P.pointsDimension_semiInfinite_inter_le hl ν ?_
      rw [AddMonoidHom.add_apply]
      linarith [ν.2.2]
  · exact Set.mem_biUnion (x := ν) ⟨⟨x, hx.2, subset_closure hx.1⟩, hν⟩
      ⟨subset_closure hx.2, subset_closure hx.1⟩

/-- The part of an orbit in the semi-infinite orbits with `⟨2ρ, ν⟩ ≤ c` lies in a set that is
empty or of some dimension `d` with `2 d ≤ c + ⟨2ρ, l⟩`. -/
theorem exists_semiInfinite_bound [CharZero k]
    (hclosed : ∀ ν, IsLocallyClosed (P.semiInfiniteOrbit ν) ∧
      closure (P.semiInfiniteOrbit ν) = ⋃ n ∈ {n | P.DominanceLE n ν}, P.semiInfiniteOrbit n)
    (hpos : ∀ x ∈ AddSubmonoid.closure P.positiveCoroots, 0 ≤ x P.twoRho)
    (hfin : {ν : X →+ ℤ | (P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)).Nonempty}.Finite)
    (c : ℤ) :
    ∃ Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k)),
      (∀ ν, ν P.twoRho ≤ c → P.arcOrbit l ∩ P.semiInfiniteOrbit ν ⊆ Z) ∧
        (Z = ∅ ∨ ∃ d : ℕ, topologicalKrullDim Z ≤ (d : WithBot ℕ∞) ∧
          2 * (d : ℤ) ≤ c + l P.twoRho) := by
  by_cases hne : ∃ ν, ν P.twoRho ≤ c ∧
      (P.semiInfiniteOrbit ν ∩ closure (P.arcOrbit l)).Nonempty
  · obtain ⟨ν, hν, hne⟩ := hne
    obtain ⟨d', hd', -⟩ := (hl ν).2 ((hl ν).1.1 hne)
    rw [AddMonoidHom.add_apply] at hd'
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = (c + l P.twoRho) / 2 :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨Z, -, -, hZd, hZ⟩ :=
      P.exists_isClosed_semiInfinite_bound hl e hclosed hpos hfin c (d := d) (by omega)
    exact ⟨Z, hZ, Or.inr ⟨d, hZd, by omega⟩⟩
  · refine ⟨∅, fun ν hν x hx => ?_, Or.inl rfl⟩
    exact absurd ⟨ν, hν, x, hx.2, subset_closure hx.1⟩ hne

end HopfAlgebra.BorelTorus
