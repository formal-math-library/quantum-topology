import Canon.DerivedGeometry.AffineIntersectionCover
import Canon.Lemmas.DerivedGeometry.MappingPrestack.AffineCoverInduction
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.QCohSmall

/-!
# Quasi-coherent sheaves on a cover with affine intersections have small fillers

An affine open inside an affine open is covered by finitely many basic opens of the larger one,
as `Spec` of its algebra is compact.  So on a prestack with finitely many affine opens with
affine pairwise intersections every intersection of the opens inside one of them is covered by
finitely many basic opens of it, namely products of those covering the pairwise intersections.
Descent along basic covers then gives small fillers of quasi-coherent sheaves, without finiteness
conditions on the algebras.

## Main results

* `DerivedGeometry.Prestack.exists_isStronglyInitial_dgPoints_of_affine`
* `DerivedGeometry.Prestack.hasSmallFillers_qcoh_of_affineIntersectionCover`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.MarkedPair
open InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] {Z : Prestack k} (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

/-- The dg points in an affine open have a strongly initial one. -/
theorem exists_isStronglyInitial_dgPoints_of_affine {P : Set (Z.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P) (haff : IsAffineSubprestack P) :
    ∃ (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
      (h : y ∈ (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1})
        {z | z.1.1 ∈ P}).obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1})
        {z | z.1.1 ∈ P} : SSet.{u + 1})) ⟨y, h⟩ := by
  obtain ⟨-, hq, -⟩ := isEquivalence_dgPoints_fst hT Z
  obtain ⟨⟨x, hx⟩, hinit⟩ := haff
  obtain ⟨c, e, he⟩ := exists_chart_of_isAffineOpenPoint hT (Z := Z) ⟨P, hP, hx, hinit⟩
  obtain ⟨P', hP', hc, hinit'⟩ := c.2
  obtain ⟨I⟩ := he.nonempty_invStruct
  have hcP : c.1.1.1 ∈ P := hP.mem_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 hx)
  have hxP' : x ∈ P' := hP'.mem_of_edge I.inv ((vertex_mem_fullSubcomplex_iff _).1 hc)
  obtain rfl : P' = P := Set.ext fun z =>
    ⟨fun hz => hP.mem_of_edge (nonempty_edge_of_mem hinit' hz).some hcP,
      fun hz => hP'.mem_of_edge (nonempty_edge_of_mem hinit hz).some hxP'⟩
  exact ⟨c.1, isStronglyInitial_dgPoints_of_open hT hP hc hinit'⟩

variable [Algebra ℚ k]
  (hdesc : ∀ (s : (DGAlgebra k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (piZeroDG k) (𝟙 (DGAlgebra k)) s),
    Ideal.span (Set.range f) = ⊤ → Descends (moduleFamilyProj k) (sliceEnd s ≫ atOne k)
      (InfinityCat.fullSubcomplex (slice s) (unitArrows (piZeroDG k) f)).ι)

include hdesc

/-- **Quasi-coherent sheaves on a prestack with a finite cover by affine opens with affine
pairwise intersections have small fillers**, when modules descend along basic covers. -/
theorem hasSmallFillers_qcoh_of_affineIntersectionCover
    (hcov : HasAffineIntersectionCover (animatedAlgebras.piZero k) Z.proj) :
    HasSmallFillers.{u} (QCoh Z : SSet.{u + 1}) := by
  obtain ⟨n, P, hP, hPP, hmem⟩ := hcov
  let Q : Fin n → Set ((dgPoints Z : SSet.{u + 1}) _⦋0⦌) := fun i => {z | z.1.1 ∈ P i}
  have hQ : ∀ i, IsZariskiOpen (piZeroDG k) (dgPoints.algebra Z) (Q i) := fun i =>
    IsZariskiOpen.dgPoints (hP i).1
  choose y hy hinit using fun i => exists_isStronglyInitial_dgPoints_of_affine hT (hP i).1 (hP i).2
  have hyQ : ∀ i, y i ∈ Q i := fun i => (vertex_mem_fullSubcomplex_iff _).1 (hy i)
  have hcover : ∀ (S : Finset (Fin n)) (i : Fin n),
      IsZariskiOpen (piZeroDG k) (dgPoints.algebra Z) (Q i ∩ ⋂ j ∈ S, Q j) ∧
      ∃ (m : ℕ) (f : Fin (m + 1) → pointRing (piZeroDG k) (dgPoints.algebra Z) (y i)),
        (∀ j, basicPoints (piZeroDG k) (dgPoints.algebra Z) (y i) (f j) ⊆ Q i ∩ ⋂ j ∈ S, Q j) ∧
        ∀ x ∈ Q i ∩ ⋂ j ∈ S, Q j, IsField (pointRing (piZeroDG k) (dgPoints.algebra Z) x) →
          ∃ j, x ∈ basicPoints (piZeroDG k) (dgPoints.algebra Z) (y i) (f j) := by
    intro S i
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.inter_univ]
      refine ⟨hQ i, 0, fun _ => 1, fun _ => basicPoints_subset (hQ i) (hyQ i) 1, fun x hx _ => ?_⟩
      obtain ⟨e⟩ := nonempty_edge_of_mem (hinit i) hx
      exact ⟨0, e, by rw [map_one]; exact isUnit_one⟩
    | insert j S hj ih =>
      obtain ⟨hVo, m, f, hf, hfc⟩ := ih
      obtain ⟨z, hz, hzinit⟩ := exists_isStronglyInitial_dgPoints_of_affine hT
        ((hP i).1.inter (hP j).1) (hPP i j)
      obtain ⟨W, hW⟩ := ((hQ i).inter (hQ j)) (y i)
      obtain ⟨e⟩ := nonempty_edge_of_mem (hinit i) ((vertex_mem_fullSubcomplex_iff _).1 hz).1
      obtain ⟨m', g, hg, hgc⟩ := exists_basicPoints_cover_of_isCompact
        (V := Q i ∩ Q j) (hinit i) Set.inter_subset_left W hW
        (coe_eq_range_comap (leftFibrations_algebra Z) (exists_dgAlgebra_edge_field hT) (hinit i)
          hzinit Set.inter_subset_left hW e ▸
          isCompact_range (PrimeSpectrum.continuous_comap _))
      have hset : Q i ∩ ⋂ l ∈ insert j S, Q l = (Q i ∩ Q j) ∩ (Q i ∩ ⋂ l ∈ S, Q l) := by
        rw [Finset.set_biInter_insert]
        exact Set.inter_inter_distrib_left _ _ _
      rw [hset]
      refine ⟨((hQ i).inter (hQ j)).inter hVo, m' * (m + 1) + m, fun l =>
        let q := finProdFinEquiv.symm (Fin.cast (by ring : m' * (m + 1) + m + 1 =
          (m' + 1) * (m + 1)) l)
        g q.1 * f q.2, fun l => ?_, fun x hx hfield => ?_⟩
      · rw [basicPoints_mul (hinit i) (hQ i)]
        exact Set.inter_subset_inter (hg _) (hf _)
      · obtain ⟨a, ha⟩ := hgc x hx.1 hfield
        obtain ⟨b, hb⟩ := hfc x hx.2 hfield
        refine ⟨Fin.cast (by ring) (finProdFinEquiv (a, b)), ?_⟩
        simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        rw [basicPoints_mul (hinit i) (hQ i)]
        exact ⟨ha, hb⟩
  refine hasSmallFillers_qcoh_of_sectionsOver (hasSmallFillers_sectionsOver_dgPoints_of_class
    hT hdesc (fun i => (hP i).1) hmem
    (Set.range fun q : Fin n × Finset (Fin n) => Q q.1 ∩ ⋂ j ∈ q.2, Q j)
    ?_ ?_ ?_ fun i => ⟨(i, ∅), by simp [Q]⟩)
  · rintro _ ⟨q, rfl⟩ a b e ha
    exact (hcover q.2 q.1).1.mem_of_edge e ha
  · rintro _ ⟨⟨i, S⟩, rfl⟩ _ ⟨⟨j, T⟩, rfl⟩
    refine ⟨(i, insert j (S ∪ T)), ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert, Finset.mem_union,
      or_imp, forall_and, forall_eq]
    tauto
  · rintro _ ⟨⟨i, S⟩, rfl⟩
    obtain ⟨hVo, m, f, hf, hfc⟩ := hcover S i
    exact hasSmallFillers_sectionsOver_of_basicPoints_cover hT hdesc (leftFibrations_algebra Z)
      (hQ i) (hinit i) hVo Set.inter_subset_left f hf hfc

end DerivedGeometry.Prestack

end
