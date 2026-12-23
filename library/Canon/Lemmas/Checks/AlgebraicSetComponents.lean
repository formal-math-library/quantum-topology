/-
The irreducible components of an affine algebraic set are the members of its decomposition into
irreducible algebraic sets.
-/
import Canon.AlgebraicSet.Zariski
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.NoetherianSpace

/-!
# Irreducible components of an algebraic set

An affine algebraic set is irreducible when it is not the union of two proper algebraic subsets.
Every algebraic subset of `kᴺ` is the union of finitely many irreducible ones, none of which
contains another, and these are its irreducible components.

* `Checks.AlgebraicComponents.eq_irreducibleComponents_iff`: in a Noetherian space the irreducible
  components are the only finite family of irreducible closed sets that cover it without one
  containing another.
* `Checks.AlgebraicComponents.eq_irreducibleComponents_polynomialFunctions_iff`: the same for an
  algebraic set and its irreducible algebraic subsets.
-/

open Set TopologicalSpace Topology

namespace Checks.AlgebraicComponents

/-- In a Noetherian space the set of irreducible components is the only finite set of irreducible
closed sets that cover the space and of which none contains another. -/
theorem eq_irreducibleComponents_iff {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (F : Set (Set X)) : F = irreducibleComponents X ↔
      F.Finite ∧ ⋃₀ F = univ ∧ (∀ Z ∈ F, IsClosed Z ∧ IsIrreducible Z) ∧
        ∀ Z ∈ F, ∀ Z' ∈ F, Z ⊆ Z' → Z = Z' := by
  constructor
  · rintro rfl
    exact ⟨NoetherianSpace.finite_irreducibleComponents, sUnion_irreducibleComponents,
      fun Z hZ => ⟨isClosed_of_mem_irreducibleComponents Z hZ, hZ.1⟩,
      fun Z hZ Z' hZ' h => h.antisymm (hZ.2 hZ'.1 h)⟩
  · rintro ⟨hfin, hcov, hirr, hanti⟩
    have key {M : Set X} (hM : IsIrreducible M) : ∃ Z ∈ F, M ⊆ Z :=
      (isIrreducible_iff_sUnion_isClosed.1 hM) hfin.toFinset
        (fun Z hZ => (hirr Z (hfin.mem_toFinset.1 hZ)).1) (by simp [hcov]) |>.imp
          fun Z hZ => ⟨hfin.mem_toFinset.1 hZ.1, hZ.2⟩
    refine Subset.antisymm (fun Z hZ => ?_) fun M hM => ?_
    · refine ⟨(hirr Z hZ).2, fun M hM h => ?_⟩
      obtain ⟨Z', hZ', h'⟩ := key hM
      exact hanti Z hZ Z' hZ' (h.trans h') ▸ h'
    · obtain ⟨Z, hZ, h⟩ := key hM.1
      exact (h.antisymm (hM.2 (hirr Z hZ).2 h)) ▸ hZ

variable {k σ : Type*} [Field k]

/-- An affine algebraic set is irreducible: it has points and is not the union of two proper
algebraic subsets. -/
def IsIrreducibleSet (Z : Set (σ → k)) : Prop :=
  Z.Nonempty ∧ AffineVariety.IsAlgebraicSet Z ∧ ∀ Z₁ Z₂ : Set (σ → k),
    AffineVariety.IsAlgebraicSet Z₁ → AffineVariety.IsAlgebraicSet Z₂ → Z = Z₁ ∪ Z₂ →
      Z = Z₁ ∨ Z = Z₂

/-- The algebra of the polynomial functions on a subset of affine space. -/
noncomputable def polynomialFunctions (W : Set (σ → k)) : Subalgebra k (W → k) :=
  (MvPolynomial.aeval fun (i : σ) (x : W) => x.1 i).range

/-- A polynomial, as a function on a subset of affine space, takes its values. -/
theorem aeval_apply (W : Set (σ → k)) (p : MvPolynomial σ k) (x : W) :
    MvPolynomial.aeval (fun (i : σ) (y : W) => y.1 i) p x = MvPolynomial.eval x.1 p :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (fun (i : σ) (y : W) => y.1 i)
    (Pi.evalAlgHom k (fun _ : W => k) x)) p

/-- The closed subsets of `W` are its intersections with algebraic sets. -/
theorem isClosed_iff (W : Set (σ → k)) (Z : Set W) :
    IsClosed[AlgebraicSet.zariskiTopology (polynomialFunctions W)] Z ↔
      ∃ C, AffineVariety.IsAlgebraicSet C ∧ Subtype.val ⁻¹' C = Z := by
  rw [AlgebraicSet.isClosed_iff]
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨_, ⟨{p | (⟨_, p, rfl⟩ : polynomialFunctions W) ∈ S}, rfl⟩, Set.ext fun x => ?_⟩
    constructor
    · rintro h ⟨f, p, rfl⟩ hp
      exact (aeval_apply W p x).trans (h p hp)
    · exact fun h p hp => (aeval_apply W p x).symm.trans (h _ hp)
  · rintro ⟨_, ⟨S, rfl⟩, rfl⟩
    refine ⟨{f | ∃ p ∈ S, f = ⟨_, p, rfl⟩}, Set.ext fun x => ?_⟩
    constructor
    · rintro h _ ⟨p, hp, rfl⟩
      exact (aeval_apply W p x).trans (h p hp)
    · exact fun h p hp => (aeval_apply W p x).symm.trans (h _ ⟨p, hp, rfl⟩)

/-- The polynomial functions on a subset of an affine space of finite dimension give a Noetherian
space. -/
theorem noetherianSpace [Finite σ] (W : Set (σ → k)) :
    @NoetherianSpace W (AlgebraicSet.zariskiTopology (polynomialFunctions W)) := by
  let A := polynomialFunctions W
  have : IsNoetherianRing A := isNoetherianRing_of_surjective (MvPolynomial σ k) A
    (MvPolynomial.aeval fun (i : σ) (x : W) => x.1 i).rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _)
  let _ := AlgebraicSet.zariskiTopology A
  have hz {Z : Set W} (hZ : IsClosed Z) :
      AlgebraicSet.zeroLocus A (AlgebraicSet.vanishingIdeal A Z) = Z := by
    obtain ⟨S, rfl⟩ := (AlgebraicSet.isClosed_iff A Z).1 hZ
    exact Subset.antisymm (fun x hx f hf => hx f fun y hy => hy f hf) fun x hx f hf => hf x hx
  have hanti : StrictAnti fun C : Closeds W => AlgebraicSet.vanishingIdeal A (C : Set W) := by
    refine fun C D h => lt_of_le_of_ne (fun f hf x hx => hf x (h.le hx)) fun he =>
      h.ne (Closeds.ext ?_)
    rw [← hz C.isClosed, ← hz D.isClosed]
    exact congrArg (fun I : Ideal A => AlgebraicSet.zeroLocus A (I : Set A)) he.symm
  exact ((noetherianSpace_TFAE _).out 0 1).2 hanti.wellFoundedLT

/-- The closed subsets of an algebraic set `W` are the algebraic subsets of `W`. -/
theorem isClosed_iff_isAlgebraicSet_image {W : Set (σ → k)} (hW : AffineVariety.IsAlgebraicSet W)
    {Z : Set W} : IsClosed[AlgebraicSet.zariskiTopology (polynomialFunctions W)] Z ↔
      AffineVariety.IsAlgebraicSet (Subtype.val '' Z) := by
  rw [isClosed_iff]
  constructor
  · rintro ⟨C, hC, rfl⟩
    rw [Subtype.image_preimage_coe, ← sInter_pair]
    exact .sInter (by simp [hC, hW])
  · exact fun h => ⟨_, h, preimage_image_eq _ Subtype.val_injective⟩

/-- **The irreducible components of an affine algebraic set** `W` in a space of finite dimension are
the members of its decomposition: the only finite family of irreducible algebraic sets whose union
is `W` and of which none contains another. -/
theorem eq_irreducibleComponents_polynomialFunctions_iff [Finite σ] {W : Set (σ → k)}
    (hW : AffineVariety.IsAlgebraicSet W) (F : Set (Set W)) :
    F = AlgebraicSet.irreducibleComponents (polynomialFunctions W) ↔
      F.Finite ∧ ⋃₀ F = univ ∧ (∀ Z ∈ F, IsIrreducibleSet (Subtype.val '' Z)) ∧
        ∀ Z ∈ F, ∀ Z' ∈ F, Z ⊆ Z' → Z = Z' := by
  let _ := AlgebraicSet.zariskiTopology (polynomialFunctions W)
  have := noetherianSpace W
  refine (eq_irreducibleComponents_iff F).trans (and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => forall₂_congr fun Z _ => ?_)
  constructor
  · rintro ⟨hc, hn, hirr⟩
    refine ⟨hn.image _, (isClosed_iff_isAlgebraicSet_image hW).1 hc, fun Z₁ Z₂ h₁ h₂ h => ?_⟩
    have hsub : Z ⊆ Subtype.val ⁻¹' Z₁ ∪ Subtype.val ⁻¹' Z₂ := fun x hx =>
      h.subset (mem_image_of_mem _ hx)
    refine (isPreirreducible_iff_isClosed_union_isClosed.1 hirr _ _ ((isClosed_iff W _).2
      ⟨Z₁, h₁, rfl⟩) ((isClosed_iff W _).2 ⟨Z₂, h₂, rfl⟩) hsub).imp (fun h' => ?_) fun h' => ?_
    · exact (image_subset_iff.2 h').antisymm (subset_union_left.trans h.superset)
    · exact (image_subset_iff.2 h').antisymm (subset_union_right.trans h.superset)
  · rintro ⟨hn, ha, hirr⟩
    have hc : IsClosed Z := (isClosed_iff_isAlgebraicSet_image hW).2 ha
    refine ⟨hc, image_nonempty.1 hn, isPreirreducible_iff_isClosed_union_isClosed.2
      fun A B hA hB h => ?_⟩
    have hu : Subtype.val '' Z = Subtype.val '' (Z ∩ A) ∪ Subtype.val '' (Z ∩ B) := by
      rw [← image_union, ← inter_union_distrib_left, inter_eq_left.2 h]
    refine (hirr _ _ ((isClosed_iff_isAlgebraicSet_image hW).1 (hc.inter hA))
      ((isClosed_iff_isAlgebraicSet_image hW).1 (hc.inter hB)) hu).imp (fun h' => ?_) fun h' => ?_
    · exact inter_eq_left.1 (image_injective.2 Subtype.val_injective h').symm
    · exact inter_eq_left.1 (image_injective.2 Subtype.val_injective h').symm

end Checks.AlgebraicComponents
