/-
Comparison of the based root data of a pinned group, and its dual.
-/
import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Based root data of a pinned group

A triple `(G, B, T)` determines its roots, its simple roots and, by uniqueness of coroots, its
coroots, so its based root data differ only by re-indexing. Hence the dual pinned group exists and
is unique up to a unique isomorphism as soon as based root data are realised by pinned groups and
isomorphisms of based root data by unique isomorphisms of pinned groups.

## Main results

* `HopfAlgebra.BorelTorus.HasBasedRootDatum.exists_equiv`: two based root data of `(G, B, T)` are
  isomorphic by the identity of the characters.
* `HopfAlgebra.Pinning.IsDual.exists_equiv`: two pinned groups dual to one have isomorphic based
  root data.
-/

noncomputable section

universe u v w

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

namespace BorelTorus.HasBasedRootDatum

variable {P : BorelTorus k H X} {ι : Type v} {ι' : Type w} {Y Y' : Type u} [AddCommGroup Y]
  [AddCommGroup Y'] {R : RootDatum ι X Y} {R' : RootDatum ι' X Y'} {b : R.Base} {b' : R'.Base}

/-- The coroots of equal roots of two based root data of `(G, B, T)` give the same linear form. -/
theorem coroot'_eq (h : P.HasBasedRootDatum R b) (h' : P.HasBasedRootDatum R' b') {i : ι} {j : ι'}
    (hij : R.root i = R'.root j) : R.coroot' i = R'.coroot' j :=
  LinearMap.toAddMonoidHom_injective <| (h.isCoroot i).unique P (hij ▸ h'.isCoroot j)

/-- Two based root data of `(G, B, T)` differ by re-indexing: an isomorphism between them is the
identity on characters and matches the simple roots. -/
theorem exists_equiv (h : P.HasBasedRootDatum R b) (h' : P.HasBasedRootDatum R' b') :
    ∃ e : RootPairing.Equiv R R', (∀ x, e.weightMap x = x) ∧
      ∀ i, e.indexEquiv i ∈ b'.support ↔ i ∈ b.support := by
  have hrange : Set.range R.root = Set.range R'.root := h.range_root.trans h'.range_root.symm
  let σ : ι ≃ ι' := (Equiv.ofInjective _ R.root.injective).trans
    ((Equiv.setCongr hrange).trans (Equiv.ofInjective _ R'.root.injective).symm)
  have hσ : ∀ i, R'.root (σ i) = R.root i := fun i =>
    Equiv.apply_ofInjective_symm R'.root.injective _
  let cw : Y' ≃ₗ[ℤ] Y := R'.flip.toPerfPair ≪≫ₗ R.flip.toPerfPair.symm
  have hcw : ∀ y, R.flip.toPerfPair (cw y) = R'.flip.toPerfPair y := fun y =>
    R.flip.toPerfPair.apply_symm_apply _
  refine ⟨⟨⟨LinearMap.id, cw.toLinearMap, σ, ?_, ?_, ?_⟩, Function.bijective_id,
    cw.bijective⟩, fun x => rfl, fun i => ?_⟩
  · exact LinearMap.ext fun y => LinearMap.ext fun x => (LinearMap.congr_fun (hcw y) x).symm
  · exact funext fun i => (hσ i).symm
  · refine funext fun j => R.flip.toPerfPair.injective ?_
    rw [Function.comp_apply, LinearEquiv.coe_coe, hcw]
    exact (coroot'_eq h h' (i := σ.symm j) (j := j)
      (by rw [← hσ, σ.apply_symm_apply])).symm
  · have hiff := Set.ext_iff.1 (h.image_support.trans h'.image_support.symm) (R.root i)
    rw [R.root.injective.mem_set_image] at hiff
    show σ i ∈ b'.support ↔ _
    rw [← Finset.mem_coe, ← R'.root.injective.mem_set_image, hσ, ← Finset.mem_coe]
    exact hiff.symm

omit [Algebra.FiniteType k H] in
/-- All based root data of `(G, B, T)` are reduced if one is. -/
theorem isReduced (h : P.HasBasedRootDatum R b) (h' : P.HasBasedRootDatum R' b')
    (hred : R.IsReduced) : R'.IsReduced := by
  refine ⟨fun i j hij => ?_⟩
  have hrange : Set.range R.root = Set.range R'.root := h.range_root.trans h'.range_root.symm
  obtain ⟨i₀, hi⟩ : R'.root i ∈ Set.range R.root := hrange ▸ Set.mem_range_self i
  obtain ⟨j₀, hj⟩ : R'.root j ∈ Set.range R.root := hrange ▸ Set.mem_range_self j
  rw [← hi, ← hj] at hij ⊢
  exact hred.eq_or_eq_neg i₀ j₀ hij

end BorelTorus.HasBasedRootDatum

namespace Pinning

/-- Two pinned groups dual to `P` have based root data with an isomorphism that is the identity on
the cocharacters of the torus of `P` and matches the simple roots. -/
theorem IsDual.exists_equiv {P : Pinning k H X} {Hd Hd' : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] [CommRing Hd'] [HopfAlgebra k Hd'] {Pd : Pinning k Hd (Module.Dual ℤ X)}
    {Pd' : Pinning k Hd' (Module.Dual ℤ X)} (h : P.IsDual Pd) (h' : P.IsDual Pd') :
    ∃ (ι ι' : Type u) (_ : Finite ι) (_ : Finite ι') (R : RootDatum ι X (Module.Dual ℤ X))
      (R' : RootDatum ι' X (Module.Dual ℤ X)) (b : R.Base) (b' : R'.Base)
      (e : RootPairing.Equiv R'.flip R.flip),
      P.HasBasedRootDatum R b ∧ P.HasBasedRootDatum R' b' ∧
      Pd.HasBasedRootDatum R.flip b.flip ∧ Pd'.HasBasedRootDatum R'.flip b'.flip ∧
      (∀ l, e.weightMap l = l) ∧ ∀ i, e.indexEquiv i ∈ b.support ↔ i ∈ b'.support := by
  obtain ⟨ι, hι, R, b, hev, hR, hRd⟩ := h
  obtain ⟨ι', hι', R', b', hev', hR', hRd'⟩ := h'
  obtain ⟨e, hw, hb⟩ := hR.exists_equiv hR'
  have hc : ∀ l, e.coweightMap l = l := fun l => by
    refine LinearMap.ext fun x => ?_
    have h1 : R'.toLinearMap (e.weightMap x) l = R.toLinearMap x (e.coweightMap l) :=
      LinearMap.congr_fun (e.weight_coweight_transpose_apply R R' l) x
    rw [hw, hev', hev] at h1
    exact h1.symm
  refine ⟨ι, ι', hι, hι', R, R', b, b', ⟨⟨e.coweightMap, e.weightMap, e.indexEquiv.symm, ?_, ?_,
    ?_⟩, e.bijective_coweightMap, e.bijective_weightMap⟩, hR, hR', hRd, hRd', hc, fun i => ?_⟩
  · refine LinearMap.ext fun x => LinearMap.ext fun l => ?_
    exact (LinearMap.congr_fun (e.weight_coweight_transpose_apply R R' l) x).symm
  · exact e.coroot_coweightMap
  · exact e.root_weightMap
  · have := hb (e.indexEquiv.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

end Pinning

end HopfAlgebra
