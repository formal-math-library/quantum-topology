import Canon.Lemmas.AffineGroup.TorusTorsor.Subgroup
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.PinnedQuotient
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# The kernel of a map of pinned groups

Let a map of pinned connected reductive groups come from an inclusion of based root data with the
same simple roots.  Its kernel is the part of the torus that is trivial on the sublattice of
characters, and the first group is a torsor under it over the second one.

## Main results

* `HopfAlgebra.Pinning.comp_eq_counit_iff`: the points of the kernel.
* `HopfAlgebra.Pinning.faithfullyFlat`: the map is faithfully flat, and finite and etale if the
  lattices have the same rank.
-/

noncomputable section

open RootPairing Set

universe u v

namespace HopfAlgebra

/-- The part of a maximal torus that is trivial on a subgroup of the characters is closed. -/
theorem BorelTorus.surjective_comp_torus {k : Type u} [Field k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : BorelTorus k H X) (N : AddSubgroup X) : Function.Surjective
      ((AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' N)).comp P.torus) := fun z ↦ by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single q c =>
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N q
    obtain ⟨a, ha⟩ := P.torus_surjective (AddMonoidAlgebra.single x c)
    exact ⟨a, by simp [ha]⟩

namespace Pinning

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {H' : Type u} [CommRing H']
  [HopfAlgebra k H'] [ConnectedSpace (PrimeSpectrum H')] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X']
  [Module.Finite ℤ X'] {ι ι' : Type v} [Finite ι] [Finite ι'] {Y Y' : Type u} [AddCommGroup Y]
  [AddCommGroup Y'] {R : RootDatum ι X Y} {R' : RootDatum ι' X' Y'} [R.IsReduced] [R'.IsReduced]
  {b : R.Base} {b' : R'.Base} {P : Pinning k H X} {P' : Pinning k H' X'} (hH : IsReductive k H)
  (hH' : IsReductive k H') (hb : P.HasBasedRootDatum R b) (hb' : P'.HasBasedRootDatum R' b')
  {f : X' →+ X} (σ : b'.support ≃ b.support)
  (hroot : ∀ i : b'.support, f (R'.root i) = R.root (σ i))
  (hcoroot : ∀ (i : b'.support) x, R.coroot' (σ i) (f x) = R'.coroot' i x)
  (hf : Function.Injective f) {Φ : H' →ₐc[k] H}
  (ht : ∀ a, P.torus (Φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P'.torus a))
  (he : ∀ (i : b'.support) a, PointDerivation.toForm k H (P.rootVector (R.root (σ i))) (Φ a) =
    PointDerivation.toForm k H' (P'.rootVector (R'.root i)) a)

include hH hH' hb hb' hroot hcoroot hf ht he

/-- **The kernel of a map of pinned groups** is the part of the torus that is trivial on the
sublattice. -/
theorem comp_eq_counit_iff {A : Type u} [CommRing A] [Algebra k A] (g : H →ₐ[k] A) :
    (∀ a, g (Φ a) = algebraMap k A (Coalgebra.counit a)) ↔
      ∃ t : Multiplicative X →* A, (∀ x, t (Multiplicative.ofAdd (f x)) = 1) ∧
        ∀ a, g a = AddMonoidAlgebra.lift k A X t (P.torus a) := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ht1, ht2⟩ a ↦ ?_⟩
  · have hr := (injective_and_mem_range_iff hH hH' hb hb' σ hroot hcoroot hf ht he).2
    obtain ⟨t, ht⟩ := exists_eq_lift (P.surjective_comp_torus f.range) (g := g) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := (hr a).2 ha
      rw [h, CoalgHomClass.counit_comp_apply]
    refine ⟨t.comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' f.range)), fun x ↦ ?_,
      fun a ↦ (ht a).trans ?_⟩
    · exact (congrArg (t ∘ .ofAdd) ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩)).trans (map_one t)
    · rw [BialgHom.comp_apply]
      induction P.torus a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single x c => simp
  · rw [ht2, ht, ← CoalgHomClass.counit_comp_apply P'.torus]
    induction P'.torus a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single x c => simp [ht1, Algebra.algebraMap_eq_smul_one]

/-- **A map of pinned groups is faithfully flat**, and finite and etale if the lattices have the
same rank. -/
theorem faithfullyFlat : (Φ : H' →+* H).FaithfullyFlat ∧
    ((∀ x, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ f.range) →
      (Φ : H' →+* H).Finite ∧ (Φ : H' →+* H).Etale) := by
  obtain ⟨hi, hr⟩ := injective_and_mem_range_iff hH hH' hb hb' σ hroot hcoroot hf ht he
  let _ := (Φ : H' →+* H).toAlgebra
  obtain ⟨h1, h2⟩ := faithfullyFlat_of_subgroup (R := H') (P.surjective_comp_torus f.range) hi hr
  refine ⟨h1, fun h ↦ ?_⟩
  have h3 := QuotientAddGroup.mk'_surjective f.range
  have : Module.Finite ℤ (X ⧸ f.range) :=
    .of_surjective (QuotientAddGroup.mk' f.range).toIntLinearMap h3
  have h4 : Finite (X ⧸ f.range) := Module.finite_of_fg_torsion _ fun q ↦ by
    obtain ⟨x, rfl⟩ := h3 q
    obtain ⟨n, hn, hx⟩ := h x
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, (QuotientAddGroup.eq_zero_iff _).2 hx⟩
  exact h2 h4 (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit

end Pinning

end HopfAlgebra
