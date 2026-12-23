/-
The symmetry of the first characteristic polynomial of an infinite cyclic covering of an oriented
three-manifold near whose end a deck transformation is homotopic to the identity.
-/
import Canon.Lemmas.Duality.KroneckerBridge
import Canon.Lemmas.Duality.MilnorDuality
import Canon.Lemmas.Duality.MilnorShift.Cover
import Canon.Lemmas.LinearAlgebra.InvertCharpoly
import Canon.Lemmas.SingularCohomology.MayerVietoris
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.SingularHomology.CyclicCoveringWang
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Milnor duality of an infinite cyclic covering of an open three-manifold with tame ends

Let `Z` be a subset of a compact Hausdorff space `M`, for example the boundary of a compact
manifold, `p : E → Zᶜ` an infinite cyclic covering with a duality of dimension three, and let
near `Z` the deck transformation `d` be homotopic to the identity.  If the first rational
homology of `E` is finite dimensional, then, writing `τ` for the pull-back along the generator:

* a power of `τ - 1` times `τ ^ d - 1` kills the classes with compact support of degree one which
  vanish in `E`, so every such class, and by duality every class of degree two, is killed by a
  non-zero polynomial in `τ`;
* hence Milnor's shift identifies the first cohomology with supports away from `Z` with the
  second cohomology with compact support, the dual of the first cohomology;
* `τ ^ d - 1` kills the kernel and the cokernel of the comparison with the first cohomology.

So the characteristic polynomial of `τ` is self-reciprocal up to a unit.  Unlike
`CyclicCovering.associated_toLaurent_charpoly_of_isShiftNilpotentNear`, nothing is asked of
`τ - 1` or of the homology in degree two.

## Main results

* `CyclicCovering.IsDeckHomotopicNear`: the hypothesis near `Z`.
* `CyclicCovering.associated_invert_toLaurent_charpoly_of_isDeckHomotopicNear`: the symmetry.
-/

open Set Polynomial LaurentPolynomial Submodule AlgebraicTopology CategoryTheory
open scoped Topology

noncomputable section

namespace AlgebraicTopology

/-- A homeomorphism acts surjectively on the cohomology with compact support. -/
theorem surjective_compactSupportCohomologyMap {X : Type} [TopologicalSpace X] (q : ℕ)
    (f : X ≃ₜ X) : Function.Surjective (compactSupportCohomologyMap q f) := by
  intro y
  obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk y
  refine ⟨Subquotient.mk (singularCochainMap_mem_compactSupportCocycles_univ f.symm φ hφ), ?_⟩
  rw [compactSupportCohomologyMap_mk, Subquotient.mk_eq_mk_iff, ← LinearMap.comp_apply,
    ← singularCochainMap_comp,
    show ((f.symm : C(X, X)).comp (f : C(X, X))) = ContinuousMap.id X from
      ContinuousMap.ext fun x => f.symm_apply_apply x,
    singularCochainMap_id, LinearMap.id_apply, sub_self]
  exact zero_mem _

end AlgebraicTopology

namespace LinearMap

/-- In a pairing invariant under `T` and a surjective `S`, a polynomial killing the right factor
gives, with its coefficients in the opposite order, one killing the left factor. -/
theorem exists_aeval_eq_zero_of_pairing {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (β : V →ₗ[K] W →ₗ[K] K) (hβ : Function.Injective β)
    (T : Module.End K V) (S : Module.End K W) (hS : Function.Surjective S)
    (hinv : ∀ x y, β (T x) (S y) = β x y) {a : K[X]} (ha : a ≠ 0) (hkill : aeval S a = 0) :
    ∃ b : K[X], b ≠ 0 ∧ aeval T b = 0 := by
  have hpow : ∀ (n : ℕ) x y, β ((T ^ n) x) ((S ^ n) y) = β x y := by
    intro n
    induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hinv]
  refine ⟨a.reverse, fun h => ha ((reverse_eq_zero).1 h), ext fun x => hβ (ext fun y => ?_)⟩
  set N := a.natDegree with hN
  obtain ⟨y, rfl⟩ : ∃ y', (S ^ N) y' = y := by
    rw [Module.End.coe_pow]; exact hS.iterate N y
  rw [zero_apply, map_zero, zero_apply,
    aeval_eq_sum_range' (n := N + 1) (Nat.lt_succ_of_le (reverse_natDegree_le a)),
    ← Finset.sum_range_reflect]
  simp only [sum_apply, map_sum, LinearMap.smul_apply, map_smul, Nat.add_sub_cancel]
  have hterm : ∀ i ∈ Finset.range (N + 1),
      a.reverse.coeff (N - i) • β ((T ^ (N - i)) x) ((S ^ N) y) =
        β x (a.coeff i • (S ^ i) y) := by
    intro i hi
    have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [coeff_reverse, ← hN, revAt_le (Nat.sub_le N i), Nat.sub_sub_self hi', map_smul,
      show (S ^ N) y = (S ^ (N - i)) ((S ^ i) y) by
        rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hi'], hpow]
  rw [Finset.sum_congr rfl hterm, ← map_sum]
  have hsum : ∑ i ∈ Finset.range (N + 1), a.coeff i • (S ^ i) y = aeval S a y := by
    rw [aeval_eq_sum_range, sum_apply]
    rfl
  rw [hsum, hkill, zero_apply, map_zero]

end LinearMap

namespace CyclicCovering

variable {M : Type} [TopologicalSpace M] {Z : Set M} {E : Type} [TopologicalSpace E]
  [AddAction ℤ E] {p : E → ↥Zᶜ}

/-- The deck transformation `d` is homotopic to the identity near `Z`: every open neighbourhood
`N` of `Z` contains one, `N'`, with a homotopy over `N` from the inclusion of the part over `N'`
to its translate by `d`. -/
def IsDeckHomotopicNear (p : E → ↥Zᶜ) (d : ℕ) : Prop :=
  ∀ N : Set M, IsOpen N → Z ⊆ N → ∃ N' : Set M, IsOpen N' ∧ Z ⊆ N' ∧ N' ⊆ N ∧
    ∃ H : C(unitInterval × ↥(p ⁻¹' (Subtype.val ⁻¹' N')), E),
      (∀ s x, (p (H (s, x)) : M) ∈ N) ∧ (∀ x, H (0, x) = x) ∧
        ∀ x, H (1, x) = (d : ℤ) +ᵥ (x : E)

/-- The pull-back along the deck transformation `d` is the `d`-th power of the one along the
generator. -/
theorem singularCochainMap_deck_natCast (hp : IsAddQuotientCoveringMap p ℤ) (k d : ℕ) :
    singularCochainMap ℚ ℚ k (deck hp (d : ℤ)) = singularCochainMap ℚ ℚ k (deck hp 1) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, Nat.cast_zero,
      show deck hp 0 = ContinuousMap.id E from ContinuousMap.ext fun x => zero_vadd ℤ x,
      singularCochainMap_id]
    rfl
  | succ d ih =>
    rw [pow_succ', ← ih, Nat.cast_succ,
      show deck hp ((d : ℤ) + 1) = (deck hp (d : ℤ)).comp (deck hp 1) from
        ContinuousMap.ext fun x => add_vadd (d : ℤ) 1 x,
      singularCochainMap_comp]
    rfl

variable (hp : IsAddQuotientCoveringMap p ℤ) {d : ℕ}

/-- Near `Z`, for a cochain whose coboundary vanishes there, the change under the deck
transformation `d` is a coboundary. -/
theorem IsDeckHomotopicNear.exists_isVanishingOn (hnear : IsDeckHomotopicNear p d) {N : Set M}
    (hN : IsOpen N) (hZN : Z ⊆ N) :
    ∃ N' : Set M, IsOpen N' ∧ Z ⊆ N' ∧
      (∀ β : singularCochain E ℚ 0,
        IsVanishingOn (singularCoboundary ℚ E ℚ 0 β) (p ⁻¹' (Subtype.val ⁻¹' N)) →
        IsVanishingOn (singularCochainMap ℚ ℚ 0 (deck hp (d : ℤ)) β - β)
          (p ⁻¹' (Subtype.val ⁻¹' N'))) ∧
      ∀ (k : ℕ) (β : singularCochain E ℚ (k + 1)),
        IsVanishingOn (singularCoboundary ℚ E ℚ (k + 1) β) (p ⁻¹' (Subtype.val ⁻¹' N)) →
        ∃ ξ : singularCochain E ℚ k,
          IsVanishingOn (singularCochainMap ℚ ℚ (k + 1) (deck hp (d : ℤ)) β - β -
            singularCoboundary ℚ E ℚ k ξ) (p ⁻¹' (Subtype.val ⁻¹' N')) := by
  obtain ⟨N', hN', hZN', -, H, hH, hH0, hH1⟩ := hnear N hN hZN
  refine ⟨N', hN', hZN', ?_⟩
  let W := p ⁻¹' (Subtype.val ⁻¹' N)
  let W' := p ⁻¹' (Subtype.val ⁻¹' N')
  let F : C(unitInterval × ↥W', ↥W) := ⟨fun z => ⟨H z, hH z.1 z.2⟩, H.continuous.subtype_mk _⟩
  let f : C(↥W', ↥W) := F.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  let g : C(↥W', ↥W) := F.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))
  have hom : f.Homotopy g :=
    ({ toContinuousMap := F, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl } :
      g.Homotopy f).symm
  have hf : (subsetInclusion W).comp f = (deck hp (d : ℤ)).comp (subsetInclusion W') :=
    ContinuousMap.ext fun x => hH1 x
  have hg : (subsetInclusion W).comp g = subsetInclusion W' := ContinuousMap.ext fun x => hH0 x
  have key : ∀ (k : ℕ) (β : singularCochain E ℚ k),
      IsVanishingOn (singularCoboundary ℚ E ℚ k β) W →
      singularCochainMap ℚ ℚ k (subsetInclusion W')
          (singularCochainMap ℚ ℚ k (deck hp (d : ℤ)) β - β) ∈
        singularCoboundariesB ℚ ↥W' ℚ k := by
    intro k β hβ
    have hcyc : singularCochainMap ℚ ℚ k (subsetInclusion W) β ∈
        singularCocyclesB ℚ ↥W ℚ k := by
      refine mem_singularCocycles_iff.2 ?_
      rw [← singularCochainMap_singularCoboundary]
      exact (isVanishingOn_iff_restriction_eq_zero _).1 hβ
    have h1 := singularCochainMap_sub_mem_singularCoboundaries ℚ ℚ k hom ⟨_, hcyc⟩
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      ← singularCochainMap_comp, hf, hg, singularCochainMap_comp, LinearMap.comp_apply,
      ← map_sub] at h1
    exact h1
  refine ⟨fun β hβ => ?_, fun k β hβ => ?_⟩
  · rw [isVanishingOn_iff_restriction_eq_zero (R := ℚ)]
    exact mem_singularCoboundaries_zero_iff.1 (key 0 β hβ)
  · obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (key (k + 1) β hβ)
    refine ⟨extendByZero W' η, ?_⟩
    rw [isVanishingOn_iff_restriction_eq_zero (R := ℚ), map_sub,
      singularCochainMap_singularCoboundary, singularCochainMap_subsetInclusion_extendByZero, hη,
      sub_self]

variable [T2Space M] [CompactSpace M] {h : E → ℝ} (hh : IsHeight h)

/-- `τ ^ d - 1` sends every cocycle to one with support away from `Z`, up to a coboundary. -/
theorem IsDeckHomotopicNear.exists_mem_proper (hnear : IsDeckHomotopicNear p d) (q : ℕ)
    {ψ : singularCochain E ℚ q} (hψ : singularCoboundary ℚ E ℚ q ψ = 0) :
    ∃ ψ' ∈ (MilnorShift.ShiftData.ofCover hp hh).proper ℚ ℚ q,
      singularCoboundary ℚ E ℚ q ψ' = 0 ∧
        singularCochainMap ℚ ℚ q (deck hp (d : ℤ)) ψ - ψ - ψ' ∈
          singularCoboundariesB ℚ E ℚ q := by
  obtain ⟨N', hN', hZN', h0, hs⟩ := hnear.exists_isVanishingOn hp isOpen_univ (subset_univ Z)
  have hδ : singularCoboundary ℚ E ℚ q (singularCochainMap ℚ ℚ q (deck hp (d : ℤ)) ψ - ψ) = 0 := by
    rw [map_sub, ← singularCochainMap_singularCoboundary, hψ, map_zero, sub_self]
  have hvan : IsVanishingOn (singularCoboundary ℚ E ℚ q ψ)
      (p ⁻¹' (Subtype.val ⁻¹' (univ : Set M))) := by
    rw [hψ]
    exact isVanishingOn_zero _ _
  cases q with
  | zero =>
    exact ⟨_, (MilnorShift.ShiftData.mem_proper_ofCover hp hh).2 ⟨N', hN', hZN', h0 ψ hvan⟩, hδ,
      by rw [sub_self]; exact Submodule.zero_mem _⟩
  | succ l =>
    obtain ⟨ξ, hξ⟩ := hs l ψ hvan
    refine ⟨_, (MilnorShift.ShiftData.mem_proper_ofCover hp hh).2 ⟨N', hN', hZN', hξ⟩, ?_, ?_⟩
    · rw [map_sub, hδ, singularCoboundary_sq_apply, sub_zero]
    · rw [sub_sub_cancel]
      exact mem_singularCoboundaries_succ_iff.2 ⟨ξ, rfl⟩

/-- `τ ^ d - 1` sends a cochain with support away from `Z` which is a coboundary to the
coboundary of such a cochain. -/
theorem IsDeckHomotopicNear.sub_mem_coboundariesOf (hnear : IsDeckHomotopicNear p d) (q : ℕ)
    {φ : singularCochain E ℚ q} (hφ : φ ∈ (MilnorShift.ShiftData.ofCover hp hh).proper ℚ ℚ q)
    (hφ' : φ ∈ singularCoboundariesB ℚ E ℚ q) :
    singularCochainMap ℚ ℚ q (deck hp (d : ℤ)) φ - φ ∈
      MilnorShift.coboundariesOf ((MilnorShift.ShiftData.ofCover hp hh).proper ℚ ℚ) q := by
  cases q with
  | zero =>
    rw [mem_singularCoboundaries_zero_iff.1 hφ', map_zero, sub_zero]
    exact Submodule.zero_mem _
  | succ l =>
    obtain ⟨β, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hφ'
    obtain ⟨N, hN, hZN, hvan⟩ := (MilnorShift.ShiftData.mem_proper_ofCover hp hh).1 hφ
    obtain ⟨N', hN', hZN', h0, hs⟩ := hnear.exists_isVanishingOn hp hN hZN
    rw [MilnorShift.mem_coboundariesOf_succ]
    cases l with
    | zero =>
      refine ⟨_, (MilnorShift.ShiftData.mem_proper_ofCover hp hh).2 ⟨N', hN', hZN', h0 β hvan⟩, ?_⟩
      rw [map_sub, singularCochainMap_singularCoboundary]
    | succ l =>
      obtain ⟨ξ, hξ⟩ := hs l β hvan
      refine ⟨_, (MilnorShift.ShiftData.mem_proper_ofCover hp hh).2 ⟨N', hN', hZN', hξ⟩, ?_⟩
      rw [map_sub, map_sub, singularCoboundary_sq_apply, sub_zero,
        singularCochainMap_singularCoboundary]

section Uniform

variable [LocallyCompactSpace E] [LocallyPathConnectedSpace E] [PathConnectedSpace E]

omit [T2Space M] [CompactSpace M] in
include hp in
/-- Over a compact set a point is joined to its translate inside a translate of one compact set. -/
theorem exists_isCompact_joinedIn {C : Set ↥Zᶜ} (hC : IsCompact C) :
    ∃ S Q : Set E, IsCompact S ∧ IsCompact Q ∧
      (∀ x ∈ p ⁻¹' C, ∃ k : ℤ, ∃ s ∈ S, k +ᵥ s = x) ∧
        ∀ s ∈ S, JoinedIn Q s ((1 : ℤ) +ᵥ s) := by
  classical
  have hloc : ∀ e : E, ∃ S Q : Set E, S ∈ 𝓝 e ∧ IsCompact S ∧ IsCompact Q ∧
      ∀ s ∈ S, JoinedIn Q s ((1 : ℤ) +ᵥ s) := by
    intro e
    obtain ⟨L, hLc, heL⟩ := exists_compact_mem_nhds e
    obtain ⟨O, ⟨hO, hOp⟩, hOL⟩ := (path_connected_basis e).mem_iff.1 heL
    obtain ⟨S, hS, hSO, hSc⟩ := local_compact_nhds hO
    let γ := PathConnectedSpace.somePath e ((1 : ℤ) +ᵥ e)
    refine ⟨S, L ∪ range γ ∪ deck hp 1 '' L, hS, hSc,
      (hLc.union (isCompact_range γ.continuous)).union (hLc.image (map_continuous _)),
      fun s hs => ?_⟩
    have h1 : JoinedIn L s e := (hOp.joinedIn s (hSO hs) e (mem_of_mem_nhds hO)).mono hOL
    have h2 : JoinedIn (range γ) e ((1 : ℤ) +ᵥ e) := ⟨γ, fun t => mem_range_self t⟩
    have h3 : JoinedIn (deck hp 1 '' L) ((1 : ℤ) +ᵥ e) ((1 : ℤ) +ᵥ s) :=
      ⟨h1.symm.somePath.map (map_continuous (deck hp 1)),
        fun t => ⟨_, h1.symm.somePath_mem t, rfl⟩⟩
    exact ((h1.mono fun _ hx => Or.inl (Or.inl hx)).trans
      (h2.mono fun _ hx => Or.inl (Or.inr hx))).trans (h3.mono fun _ hx => Or.inr hx)
  choose S Q hS hSc hQc hJ using hloc
  obtain ⟨J, hJ'⟩ := hC.elim_finite_subcover (fun e => p '' interior (S e))
    (fun e => hp.isCoveringMap.isOpenMap _ isOpen_interior) fun y _ => by
      obtain ⟨e, rfl⟩ := hp.surjective y
      exact mem_iUnion.2 ⟨e, e, mem_interior_iff_mem_nhds.2 (hS e), rfl⟩
  refine ⟨⋃ e ∈ J, S e, ⋃ e ∈ J, Q e, J.isCompact_biUnion fun e _ => hSc e,
    J.isCompact_biUnion fun e _ => hQc e, fun x hx => ?_, fun s hs => ?_⟩
  · obtain ⟨e, he, z, hz, hzx⟩ := mem_iUnion₂.1 (hJ' hx)
    obtain ⟨k, hk⟩ := hp.apply_eq_iff_mem_orbit.1 hzx.symm
    exact ⟨k, z, mem_iUnion₂.2 ⟨e, he, interior_subset hz⟩, hk⟩
  · obtain ⟨e, he, hse⟩ := mem_iUnion₂.1 hs
    exact (hJ e s hse).mono fun _ hx => mem_iUnion₂.2 ⟨e, he, hx⟩

include hh in
/-- **A class of degree one with compact support which vanishes in the covering** is killed by
`(τ - 1) (τ ^ d - 1)`. -/
theorem IsDeckHomotopicNear.mem_compactSupportCoboundaries (hnear : IsDeckHomotopicNear p d)
    {φ : singularCochain E ℚ 1} (hφ : φ ∈ compactSupportCocycles (univ : Set E) 1)
    (hφ' : φ ∈ singularCoboundariesB ℚ E ℚ 1) :
    singularCochainMap ℚ ℚ 1 (deck hp 1) (singularCochainMap ℚ ℚ 1 (deck hp (d : ℤ)) φ - φ) -
        (singularCochainMap ℚ ℚ 1 (deck hp (d : ℤ)) φ - φ) ∈
      compactSupportCoboundaries (univ : Set E) 1 := by
  obtain ⟨⟨K₀, hK₀, -, hφK⟩, -⟩ := hφ
  have hC₀ : IsCompact (Subtype.val '' (p '' K₀) : Set M) :=
    (hK₀.image hp.continuous).image continuous_subtype_val
  have hprop : φ ∈ (MilnorShift.ShiftData.ofCover hp hh).proper ℚ ℚ 1 :=
    (MilnorShift.ShiftData.mem_proper_ofCover hp hh).2
      ⟨(Subtype.val '' (p '' K₀))ᶜ, hC₀.isClosed.isOpen_compl,
        fun z hz ⟨y, _, hy⟩ => y.2 (hy ▸ hz),
        hφK.mono fun x hx hK => hx ⟨p x, ⟨x, hK, rfl⟩, rfl⟩⟩
  obtain ⟨g, hg, hgφ⟩ := MilnorShift.mem_coboundariesOf_succ.1
    (hnear.sub_mem_coboundariesOf hp hh 1 hprop hφ')
  obtain ⟨N, hN, hZN, hgN⟩ := (MilnorShift.ShiftData.mem_proper_ofCover hp hh).1 hg
  -- off a compact set the coboundary of `g` vanishes
  set K : Set E := K₀ ∪ deck hp (-(d : ℤ)) '' K₀ with hKdef
  have hKc : IsCompact K := hK₀.union (hK₀.image (map_continuous _))
  have hδK : IsVanishingOn (singularCoboundary ℚ E ℚ 0 g) Kᶜ := by
    rw [hgφ]
    refine IsVanishingOn.sub ?_ (hφK.mono fun x hx h => hx (Or.inl h))
    refine (hφK.singularCochainMap ℚ (deck hp (d : ℤ))).mono fun x hx h => ?_
    exact hx (Or.inr ⟨_, h, neg_vadd_vadd (d : ℤ) x⟩)
  have hC : IsCompact (Subtype.val ⁻¹' Nᶜ : Set ↥Zᶜ) :=
    Subtype.isCompact_iff.2 (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (compl_subset_compl.2 hZN)]
      exact hN.isClosed_compl.isCompact)
  obtain ⟨S, Q, hS, hQ, hcov, hjoin⟩ := exists_isCompact_joinedIn hp hC
  -- only finitely many translates of `Q` meet `K`
  obtain ⟨A, hA⟩ := (hKc.image hh.continuous).isBounded.subset_ball 0
  obtain ⟨B, hB⟩ := (hQ.image hh.continuous).isBounded.subset_ball 0
  set F : Set ℤ := {k | ∃ x ∈ Q, k +ᵥ x ∈ K} with hF
  have hFfin : F.Finite := (finite_Icc (-⌈A + B⌉) ⌈A + B⌉).subset fun k ⟨x, hx, hk⟩ => by
    have h1 := hA ⟨_, hk, rfl⟩
    have h2 := hB ⟨_, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at h1 h2
    rw [hh.map_vadd] at h1
    have hle := Int.le_ceil (A + B)
    constructor <;> exact (Int.cast_le (R := ℝ)).1 (by push_cast; linarith)
  refine mem_compactSupportCoboundaries_succ.2
    ⟨singularCochainMap ℚ ℚ 0 (deck hp 1) g - g,
      ⟨⋃ k ∈ F, deck hp k '' S, hFfin.isCompact_biUnion fun k _ => hS.image (map_continuous _),
        subset_univ _, ?_⟩, ?_⟩
  · intro σ hσ
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have hx : x ∈ (⋃ k ∈ F, deck hp k '' S)ᶜ := by
      have h' := hσ default
      rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h'
    have hval : singularCochainMap ℚ ℚ 0 (deck hp 1) g (SingularSimplex.vertexAt x) =
        g (SingularSimplex.vertexAt ((1 : ℤ) +ᵥ x)) := by
      rw [singularCochainMap_apply, SingularSimplex.toSSet_map_vertexAt]
      rfl
    rw [Pi.sub_apply, hval, sub_eq_zero]
    have hzero : ∀ y : E, (p y : M) ∈ N → g (SingularSimplex.vertexAt y) = 0 := fun y hy =>
      hgN _ fun t => by rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
    by_cases hxN : (p x : M) ∈ N
    · rw [hzero x hxN, hzero _ (by rw [hp.map_vadd]; exact hxN)]
    · obtain ⟨k, s, hs, rfl⟩ := hcov x hxN
      have hk : k ∉ F := fun hk => hx (mem_iUnion₂.2 ⟨k, hk, s, hs, rfl⟩)
      have hj := hjoin s hs
      let γ : Path (k +ᵥ s) ((1 : ℤ) +ᵥ (k +ᵥ s)) :=
        (hj.somePath.map (map_continuous (deck hp k))).cast rfl (vadd_comm (1 : ℤ) k s)
      have h0 := hδK (SingularSimplex.ofPath γ) fun t => by
        rw [SingularSimplex.toMap_ofPath]
        exact fun hmem => hk ⟨_, hj.somePath_mem _, hmem⟩
      rw [singularCoboundary_zero_ofPath] at h0
      exact sub_eq_zero.1 h0
  · rw [map_sub, ← singularCochainMap_singularCoboundary, hgφ]

end Uniform

section Symmetry

variable [ParacompactSpace ↥Zᶜ] [LocallyCompactSpace E] [LocallyPathConnectedSpace E]
  [PathConnectedSpace E] (f : E ≃ₜ E) (hf : ∀ x, f x = (1 : ℤ) +ᵥ x)
  {P : ∀ j q, j + q = 3 → singularCohomologyB ℚ E ℚ j →ₗ[ℚ]
    Subquotient (compactSupportCocycles (univ : Set E) q)
      (compactSupportCoboundaries univ q) →ₗ[ℚ] ℚ}
  (hPi : ∀ j q h, Function.Injective (P j q h)) (hPs : ∀ j q h, Function.Surjective (P j q h))
  (hPT : ∀ j q h x y, P j q h (singularCohomologyB.map ℚ ℚ j (f : C(E, E)) x)
    (compactSupportCohomologyMap q f y) = P j q h x y)

include hp f hf hPi hPs hPT in
/-- **The characteristic polynomial on the first homology is self-reciprocal.**  Let `p : E → Zᶜ`
be an infinite cyclic covering with a duality of dimension three, `Z` a subset of a compact
Hausdorff space near which the deck transformation `d > 0` is homotopic to the identity, and let
the first rational homology of `E` be finite dimensional.  Then the characteristic polynomial of
the generator on it is, up to a unit of `ℚ[T;T⁻¹]`, unchanged by the inversion of the
variable. -/
theorem associated_invert_toLaurent_charpoly_of_isDeckHomotopicNear (hd : 0 < d)
    (hnear : IsDeckHomotopicNear p d)
    [Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of E))] :
    Associated
      (invert (toLaurent (LinearMap.charpoly
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom (deck hp 1))).hom)))
      (toLaurent (LinearMap.charpoly
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom (deck hp 1))).hom)) := by
  obtain ⟨h, hh⟩ := exists_isHeight hp
  have hfD : f = (MilnorShift.ShiftData.ofCover hp hh).τ := Homeomorph.ext hf
  have hfd : (f : C(E, E)) = deck hp 1 := ContinuousMap.ext hf
  have : Module.Finite ℚ (singularCohomologyB ℚ E ℚ 1) := finite_singularCohomologyB_rat 1
  rw [← charpoly_singularCohomologyB_map 1 (deck hp 1), ← hfd]
  subst hfD
  set D := MilnorShift.ShiftData.ofCover hp hh
  let T : ∀ k, Module.End ℚ (singularCohomologyB ℚ E ℚ k) := fun k =>
    singularCohomologyB.map ℚ ℚ k (D.τ : C(E, E))
  have hτd : ∀ k, singularCochainMap ℚ ℚ k (deck hp (d : ℤ)) =
      (singularCochainMap ℚ ℚ k (D.τ : C(E, E))) ^ d := fun k => by
    rw [hfd, singularCochainMap_deck_natCast]
  -- the polynomial which `T` satisfies in degree one
  let χ := (T 1).charpoly
  have hX : ∀ n, 0 < n → (Polynomial.X ^ n - 1 : ℚ[X]) ≠ 0 := fun n hn =>
    (monic_X_pow_sub_C (1 : ℚ) hn.ne').ne_zero
  -- classes of degree one with compact support
  let a₁ : ℚ[X] := (Polynomial.X - 1) * (Polynomial.X ^ d - 1) * χ
  have ha₁ : a₁ ≠ 0 := mul_ne_zero (mul_ne_zero (by simpa using hX 1 one_pos) (hX d hd))
    (LinearMap.charpoly_monic _).ne_zero
  have hW1 : aeval (compactSupportCohomologyMap 1 D.τ) a₁ = 0 := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨ψ, hψ, rfl⟩ := Subquotient.exists_mk y
    rw [map_mul, Module.End.mul_apply]
    unfold compactSupportCohomologyMap
    rw [Subquotient.aeval_map_mk, Subquotient.aeval_map_mk]
    refine (Subquotient.mk_eq_zero_iff _).2 ?_
    have hB : aeval (singularCochainMap ℚ ℚ 1 (D.τ : C(E, E))) χ ψ ∈
        singularCoboundariesB ℚ E ℚ 1 := by
      have h0 : aeval (T 1) χ (Subquotient.mk (Z := singularCocyclesB ℚ E ℚ 1)
          (B := singularCoboundariesB ℚ E ℚ 1) (Submodule.mem_inf.1 hψ).2) = 0 := by
        exact LinearMap.congr_fun (LinearMap.aeval_self_charpoly (T 1)) _
      have hτZ : ∀ φ ∈ singularCocyclesB ℚ E ℚ 1,
          singularCochainMap ℚ ℚ 1 (D.τ : C(E, E)) φ ∈ singularCocyclesB ℚ E ℚ 1 :=
        fun φ hφ => (singularCocycleMap ℚ ℚ 1 (D.τ : C(E, E)) ⟨φ, hφ⟩).2
      refine (Subquotient.mk_eq_zero_iff (Z := singularCocyclesB ℚ E ℚ 1)
        (B := singularCoboundariesB ℚ E ℚ 1)
        (Subquotient.aeval_apply_mem _ hτZ χ (Submodule.mem_inf.1 hψ).2)).1 (Eq.trans ?_ h0)
      exact (Subquotient.aeval_map_mk _ hτZ
        (fun φ hφ hB => singularCoboundaries_le_comap_singularCocycleMap ℚ ℚ 1 (D.τ : C(E, E))
          (show (⟨φ, hφ⟩ : singularCocyclesB ℚ E ℚ 1) ∈ _ from hB)) χ _).symm
    have hmem := hnear.mem_compactSupportCoboundaries hp hh
      (Subquotient.aeval_apply_mem _ (singularCochainMap_mem_compactSupportCocycles_univ D.τ) χ hψ)
      hB
    rw [hτd, ← hfd] at hmem
    rw [map_sub, sub_sub_sub_comm] at hmem
    simpa only [map_mul, map_sub, map_one, map_pow, aeval_X, Module.End.mul_apply,
      LinearMap.sub_apply, Module.End.one_apply] using hmem
  -- classes of degree two with compact support
  have hW2 : ∀ y, ∃ a : ℚ[X], a ≠ 0 ∧ aeval (compactSupportCohomologyMap 2 D.τ) a y = 0 := by
    have := ShiftDuality.finite_of_surjective_dual (P 1 2 rfl) (hPs 1 2 rfl)
    exact fun y => ⟨_, (LinearMap.charpoly_monic (compactSupportCohomologyMap 2 D.τ)).ne_zero, by
      rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply]⟩
  obtain ⟨a₂, ha₂, hV2⟩ := LinearMap.exists_aeval_eq_zero_of_pairing (P 2 1 rfl) (hPi 2 1 rfl)
    (T 2) _ (surjective_compactSupportCohomologyMap 1 D.τ) (fun x y => hPT 2 1 rfl x y) ha₁ hW1
  -- the comparison with the classes with support away from `Z`
  have hker : ∀ k (x : D.properCohomology k), D.properCohomologyToCohomology k x = 0 →
      (D.properCohomologyMap k ^ d - 1) x = 0 := by
    intro k x hx
    obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk x
    have hφB : φ ∈ singularCoboundariesB ℚ E ℚ k :=
      (Subquotient.mk_eq_zero_iff (Z := singularCocyclesB ℚ E ℚ k)
        (B := singularCoboundariesB ℚ E ℚ k) (Submodule.mem_inf.1 hφ).2).1 hx
    have e : D.properCohomologyMap k ^ d - 1 =
        aeval (D.properCohomologyMap k) (Polynomial.X ^ d - 1 : ℚ[X]) := by simp
    unfold MilnorShift.ShiftData.properCohomologyMap at e ⊢
    rw [e, Subquotient.aeval_map_mk, Subquotient.mk_eq_zero_iff]
    have := hnear.sub_mem_coboundariesOf hp hh k (Submodule.mem_inf.1 hφ).1 hφB
    rw [hτd] at this
    simpa using this
  have hcoker : ∀ y, ((T 1 ^ d - 1 : Module.End ℚ (singularCohomologyB ℚ E ℚ 1)) ^ 1) y ∈
      LinearMap.range (D.properCohomologyToCohomology 1) := by
    intro y
    obtain ⟨ψ, hψ, rfl⟩ := Subquotient.exists_mk (Z := singularCocyclesB ℚ E ℚ 1)
      (B := singularCoboundariesB ℚ E ℚ 1) y
    obtain ⟨ψ', hψ', hδ', hdiff⟩ :=
      hnear.exists_mem_proper hp hh 1 (mem_singularCocycles_iff.1 hψ)
    refine ⟨Subquotient.mk (Submodule.mem_inf.2 ⟨hψ', LinearMap.mem_ker.2 hδ'⟩), ?_⟩
    have e : (T 1 ^ d - 1) ^ 1 = aeval (T 1) (Polynomial.X ^ d - 1 : ℚ[X]) := by simp
    rw [e]
    refine Eq.trans ?_ (Subquotient.aeval_map_mk _
      (fun φ hφ => (singularCocycleMap ℚ ℚ 1 (D.τ : C(E, E)) ⟨φ, hφ⟩).2)
      (fun φ hφ hB => singularCoboundaries_le_comap_singularCocycleMap ℚ ℚ 1 (D.τ : C(E, E))
        (show (⟨φ, hφ⟩ : singularCocyclesB ℚ E ℚ 1) ∈ _ from hB)) _ hψ).symm
    refine ((Subquotient.mk_eq_mk_iff _ _).2 ?_).symm
    rw [hτd] at hdiff
    simpa using hdiff
  have hU : ∀ k, k = 1 ∨ k = 1 + 1 → ∀ x : D.properCohomology k,
      ∃ a : ℚ[X], a ≠ 0 ∧ aeval (D.properCohomologyMap k) a x = 0 := by
    intro k hk x
    obtain ⟨a, ha, h0⟩ : ∃ a : ℚ[X], a ≠ 0 ∧ aeval (T k) a = 0 := by
      rcases hk with rfl | rfl
      · exact ⟨χ, (LinearMap.charpoly_monic _).ne_zero, LinearMap.aeval_self_charpoly _⟩
      · exact ⟨a₂, ha₂, hV2⟩
    refine ⟨(Polynomial.X ^ d - 1) * a, mul_ne_zero (hX d hd) ha, ?_⟩
    rw [map_mul, map_sub, map_pow, aeval_X, map_one, Module.End.mul_apply]
    refine hker k _ ?_
    rw [ShiftDuality.apply_aeval _ _ _ (D.properCohomologyToCohomology_map k)]
    exact LinearMap.congr_fun h0 _
  obtain ⟨e, he⟩ := D.exists_linearEquiv_properCohomology
    (MilnorShift.ShiftData.bounded_ofCover hp hh) 1 hU fun k hk y => by
      rcases hk with rfl | rfl
      · exact ⟨a₁, ha₁, by rw [hW1, LinearMap.zero_apply]⟩
      · exact hW2 y
  have := ShiftDuality.finite_of_surjective_dual (P 1 2 rfl) (hPs 1 2 rfl)
  have := Module.Finite.equiv e.symm
  refine LinearMap.associated_invert_toLaurent_charpoly_of_pairing (T 1)
    (D.properCohomologyMap 1) (D.properCohomologyToCohomology 1)
    (D.properCohomologyToCohomology_map 1) hd (m := 1)
    (fun x hx => by rw [pow_one]; exact hker 1 x hx) hcoker
    ((P 1 2 rfl).compl₂ e.toLinearMap) ?_ ?_ fun y x => ?_
  · intro x x' hxx'
    refine hPi 1 2 rfl (LinearMap.ext fun y => ?_)
    obtain ⟨u, rfl⟩ := e.surjective y
    exact LinearMap.congr_fun hxx' u
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine e.map_eq_zero_iff.1 (ShiftDuality.eq_zero_of_forall_pairing_eq_zero (P 1 2 rfl)
      (hPs 1 2 rfl) fun v => ?_)
    exact LinearMap.congr_fun hx v
  · rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe, he, hPT]

end Symmetry

end CyclicCovering
