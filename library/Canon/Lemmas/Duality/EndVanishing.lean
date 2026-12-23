/-
Vanishing of the rational cohomology of a non-compact oriented manifold in its two top degrees.
-/
import Canon.Lemmas.Duality.CompactSupportLow
import Canon.Lemmas.Duality.KroneckerBridge
import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.Duality.PairingCohomology
import Canon.Lemmas.SingularHomology.IntToRat
import Canon.Lemmas.TopManifold.FlatComplementEnd

/-!
# The top cohomology of a non-compact oriented manifold

Let `M` be an oriented manifold of dimension `n` for which Poincaré duality holds in pairing form
(`AlgebraicTopology.Oriented.IsPoincareDualityOn O univ`).  A rational cohomology class of degree
`j` vanishes as soon as the cohomology with compact support vanishes in the complementary degree
`n - j`.  This file draws the consequences for the degrees `j ≥ n - 1`, where the cohomology with
compact support is controlled by the end of `M`
(`Canon.Lemmas.Duality.CompactSupportLow`), and applies them to the complement of a connected
locally flat submanifold of codimension at least two in a closed manifold, such as a knot.

## Main statements

* `AlgebraicTopology.mem_singularCoboundariesB_of_surjective`: a rational cocycle whose pull-back
  along a map which is surjective on integral homology is a coboundary, is a coboundary.
* `AlgebraicTopology.Oriented.IsPoincareDualityOn.subsingleton_singularCohomologyB`: duality
  turns the vanishing of the cohomology with compact support in the complementary degree into
  the vanishing of `H^j(M; ℚ)`; the cases `j > n`, `j = n` and `j + 1 = n` are
  `subsingleton_singularCohomologyB_of_lt`, `subsingleton_singularCohomologyB_self` and
  `subsingleton_singularCohomologyB_of_add_one_eq`.
* `AlgebraicTopology.Oriented.IsPoincareDualityOn.subsingleton_singularHomology_rat`: for a path
  connected non-compact `M` with one end near which the first cohomology is detected, the
  rational homology of `M` vanishes in every degree `k` with `n ≤ k + 1`.
* `AlgebraicTopology.Oriented.IsPoincareDualityOn.subsingleton_singularHomology_rat_compl`: the
  same for the complement of a connected closed subset `Z` of a compact Hausdorff space, when the
  points of `Z` have small connected punctured neighbourhoods and a point of `Z` has small
  neighbourhoods carrying the first integral homology of the complement;
  `subsingleton_singularHomology_rat_compl_of_hasFlatChartAt` is the case of a locally flat
  submanifold of codimension at least two.
-/

open Set
open scoped Topology


noncomputable section

namespace AlgebraicTopology

section Surjective

variable {W X : Type} [TopologicalSpace W] [TopologicalSpace X]

/-- A continuous map which is surjective on integral singular homology in degree `k` is
surjective on rational singular homology in degree `k`. -/
theorem surjective_singularHomology_rat_map (k : ℕ) (f : C(W, X))
    (hf : Function.Surjective ⇑(((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom) :
    Function.Surjective ⇑(((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).hom := by
  intro v
  obtain ⟨m, hm, z, hz⟩ := exists_int_smul_eq_singularHomologyIntToRat v
  obtain ⟨w, rfl⟩ := hf z
  refine ⟨(m : ℚ)⁻¹ • singularHomologyIntToRat W k w, ?_⟩
  rw [map_smul, ← singularHomologyIntToRat_map, ← hz, smul_smul,
    inv_mul_cancel₀ (Int.cast_ne_zero.2 hm), one_smul]

/-- **Detecting coboundaries on a subspace that carries the homology.**  Let `f : W → X` be a
continuous map which is surjective on integral homology in degree `k`.  A rational `k`-cocycle of
`X` whose pull-back along `f` is a coboundary is a coboundary. -/
theorem mem_singularCoboundariesB_of_surjective (k : ℕ) (f : C(W, X))
    (hf : Function.Surjective ⇑(((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom)
    {φ : singularCochain X ℚ k} (hφ : φ ∈ singularCocyclesB ℚ X ℚ k)
    (h : singularCochainMap ℚ ℚ k f φ ∈ singularCoboundariesB ℚ W ℚ k) :
    φ ∈ singularCoboundariesB ℚ X ℚ k := by
  let a : singularCohomologyB ℚ X ℚ k := Submodule.Quotient.mk ⟨φ, hφ⟩
  have ha : singularCohomologyB.map ℚ ℚ k f a = 0 :=
    singularCohomologyB.mk_eq_zero_iff.2 h
  have h0 : singularCohomologyRatEquivDual X k a = 0 := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := surjective_singularHomology_rat_map k f hf v
    rw [← singularCohomologyRatEquivDual_map, ha, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]
  exact singularCohomologyB.mk_eq_zero_iff.1
    ((singularCohomologyRatEquivDual X k).map_eq_zero_iff.1 h0)

end Surjective

namespace Oriented

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- **Duality turns vanishing with compact support into vanishing.**  On an oriented manifold
`M` of dimension `n` with Poincaré duality in pairing form, if the cohomology with compact
support vanishes in the degree complementary to `j` (every cocycle with compact support of
degree `n - j` is the coboundary of a cochain with compact support), then `H^j(M; ℚ) = 0`. -/
theorem IsPoincareDualityOn.subsingleton_singularCohomologyB [T2Space M] (hO : IsOrientation O)
    (hD : IsPoincareDualityOn O univ) {j : ℕ}
    (h : ∀ q, j + q = n →
      compactSupportCocycles (univ : Set M) q ≤ compactSupportCoboundaries univ q) :
    Subsingleton (singularCohomologyB ℚ M ℚ j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨ψ, hψ, rfl⟩ := Submodule.Subquotient.exists_mk x
  refine (Submodule.Subquotient.mk_eq_zero_iff hψ).2 ?_
  rw [← coboundariesOn_univ]
  have hψ' : ψ ∈ cocyclesOn (univ : Set M) j := by
    rw [cocyclesOn_univ]
    exact hψ
  exact hD.mem_coboundariesOn hψ' fun q hq φ hφ =>
    cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO isOpen_univ hq hψ' (h q hq hφ)

/-- On an oriented manifold of dimension `n` with Poincaré duality in pairing form, the rational
cohomology vanishes above the dimension. -/
theorem IsPoincareDualityOn.subsingleton_singularCohomologyB_of_lt
    (hD : IsPoincareDualityOn O univ) {j : ℕ} (hj : n < j) :
    Subsingleton (singularCohomologyB ℚ M ℚ j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨ψ, hψ, rfl⟩ := Submodule.Subquotient.exists_mk x
  refine (Submodule.Subquotient.mk_eq_zero_iff hψ).2 ?_
  rw [← coboundariesOn_univ]
  exact hD.mem_coboundariesOn (by rw [cocyclesOn_univ]; exact hψ) fun q hq => by omega

/-- **The top cohomology of a non-compact manifold vanishes.**  On a path connected oriented
manifold of dimension `n` which is not compact, with Poincaré duality in pairing form,
`H^n(M; ℚ) = 0`: it is dual to the cohomology with compact support of degree `0`. -/
theorem IsPoincareDualityOn.subsingleton_singularCohomologyB_self [T2Space M]
    [PathConnectedSpace M] [NoncompactSpace M] (hO : IsOrientation O)
    (hD : IsPoincareDualityOn O univ) : Subsingleton (singularCohomologyB ℚ M ℚ n) :=
  hD.subsingleton_singularCohomologyB hO fun q hq => by
    obtain rfl : q = 0 := by omega
    exact compactSupportCocycles_zero_le

/-- **The cohomology just below the top degree, and the end.**  Let `M` be an oriented manifold
of dimension `n` with Poincaré duality in pairing form.  Suppose that `M` has one end (every
compact set `L` lies in a compact set `L'` such that any two points off `L'` are joined by a path
off `L`) near which its first cohomology is detected (a rational `1`-cocycle which vanishes on
the simplices off a compact set is a coboundary).  Then `H^j(M; ℚ) = 0` for `j + 1 = n`: it is
dual to the cohomology with compact support of degree `1`. -/
theorem IsPoincareDualityOn.subsingleton_singularCohomologyB_of_add_one_eq [T2Space M]
    (hO : IsOrientation O) (hD : IsPoincareDualityOn O univ)
    (hend : ∀ L : Set M, IsCompact L → ∃ L' : Set M, IsCompact L' ∧ L ⊆ L' ∧
      ∀ x, x ∉ L' → ∀ y, y ∉ L' → JoinedIn Lᶜ x y)
    (hdet : ∀ L : Set M, IsCompact L → ∀ φ : singularCochain M ℚ 1,
      singularCoboundary ℚ M ℚ 1 φ = 0 → IsVanishingOn φ Lᶜ →
        φ ∈ singularCoboundariesB ℚ M ℚ 1)
    {j : ℕ} (hj : j + 1 = n) : Subsingleton (singularCohomologyB ℚ M ℚ j) :=
  hD.subsingleton_singularCohomologyB hO fun q hq => by
    obtain rfl : q = 1 := by omega
    exact compactSupportCocycles_one_le hend hdet

/-- **The rational homology of a non-compact manifold with one simple end vanishes from one
below the dimension on.**  Let `M` be a path connected oriented manifold of dimension `n` which
is not compact, with Poincaré duality in pairing form.  Suppose that `M` has one end near which
its first cohomology is detected.  Then `H_k(M; ℚ) = 0` for every `k` with `n ≤ k + 1`. -/
theorem IsPoincareDualityOn.subsingleton_singularHomology_rat [T2Space M] [PathConnectedSpace M]
    [NoncompactSpace M] (hO : IsOrientation O) (hD : IsPoincareDualityOn O univ)
    (hend : ∀ L : Set M, IsCompact L → ∃ L' : Set M, IsCompact L' ∧ L ⊆ L' ∧
      ∀ x, x ∉ L' → ∀ y, y ∉ L' → JoinedIn Lᶜ x y)
    (hdet : ∀ L : Set M, IsCompact L → ∀ φ : singularCochain M ℚ 1,
      singularCoboundary ℚ M ℚ 1 φ = 0 → IsVanishingOn φ Lᶜ →
        φ ∈ singularCoboundariesB ℚ M ℚ 1)
    {k : ℕ} (hk : n ≤ k + 1) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) := by
  have : Subsingleton (singularCohomologyB ℚ M ℚ k) := by
    rcases Nat.lt_trichotomy n k with h | rfl | h
    · exact hD.subsingleton_singularCohomologyB_of_lt h
    · exact hD.subsingleton_singularCohomologyB_self hO
    · exact hD.subsingleton_singularCohomologyB_of_add_one_eq hO hend hdet (by omega)
  exact AlgebraicTopology.subsingleton_singularHomology_rat k

section Complement

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {Z : Set Y}
  {O : singularChain ↥Zᶜ n → ↥Zᶜ → Prop}

/-- **The rational homology of the complement of a tame connected set vanishes from one below
the dimension on.**  Let `Z` be a connected closed subset of a compact Hausdorff space `Y` whose
complement is a path connected oriented manifold of dimension `n` with Poincaré duality in
pairing form.  Suppose that every point of `Z` has arbitrarily small open neighbourhoods `V`
with `V \ Z` path connected, and that some point `z₀` of `Z` has, in each of its
neighbourhoods, the image of a map into the complement of `Z` which is surjective on the first
integral homology.  Then `H_k(Y \ Z; ℚ) = 0` for every `k` with `n ≤ k + 1`. -/
theorem IsPoincareDualityOn.subsingleton_singularHomology_rat_compl [PathConnectedSpace ↥Zᶜ]
    (hO : IsOrientation O) (hD : IsPoincareDualityOn O univ) (hZ : IsClosed Z)
    (hZc : IsPreconnected Z)
    (hloc : ∀ z ∈ Z, ∀ U ∈ 𝓝 z, ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧ IsPathConnected (V \ Z))
    {z₀ : Y} (hz₀ : z₀ ∈ Z)
    (htube : ∀ U ∈ 𝓝 z₀, ∃ (T : Type) (_ : TopologicalSpace T) (f : C(T, ↥Zᶜ)),
      (∀ t, (f t : Y) ∈ U) ∧
        Function.Surjective ⇑(((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom)
    {k : ℕ} (hk : n ≤ k + 1) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥Zᶜ)) := by
  -- the complement is not compact: `z₀` is a limit of points of the complement
  have : NoncompactSpace ↥Zᶜ := ⟨fun hc => by
    have hop : IsOpen Z := by
      have h := (hc.image continuous_subtype_val).isClosed
      rwa [image_univ, Subtype.range_coe, isClosed_compl_iff] at h
    obtain ⟨V, hVZ, -, -, hV⟩ := hloc z₀ hz₀ Z (hop.mem_nhds hz₀)
    obtain ⟨x, hx⟩ := hV.nonempty
    exact hx.2 (hVZ hx.1)⟩
  refine hD.subsingleton_singularHomology_rat hO
    (fun L hL => TopManifold.exists_isCompact_forall_joinedIn_compl hZ hZc hloc hL)
    (fun L hL φ hδ hφ => ?_) hk
  -- a map into the complement of `L` which is surjective on the first homology
  obtain ⟨T, _, f, hfU, hf⟩ := htube (Subtype.val '' L)ᶜ
    ((hL.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds (by
      rintro ⟨c, -, rfl⟩
      exact c.2 hz₀))
  refine mem_singularCoboundariesB_of_surjective 1 f hf (mem_singularCocycles_iff.2 hδ) ?_
  have h0 : singularCochainMap ℚ ℚ 1 f φ = 0 :=
    funext fun σ => IsVanishingOn.singularCochainMap ℚ f hφ σ fun t ht =>
      hfU _ ⟨_, ht, rfl⟩
  rw [h0]
  exact Submodule.zero_mem _

/-- **The rational homology of the complement of a locally flat submanifold of codimension at
least two vanishes from one below the dimension on**, for instance that of the complement of a
locally flat knot in a closed oriented `3`-manifold in the degrees `k ≥ 2`.  Let `Z` be a
connected closed subset of a compact Hausdorff space `Y` with a flat chart of type `(ℝᵐ, ℝᵈ)`,
`d + 2 ≤ m`, at each of its points, whose complement is a path connected oriented manifold of
dimension `n` with Poincaré duality in pairing form.  Suppose that some point `z₀` of `Z` has,
in each of its neighbourhoods, the image of a map into the complement of `Z` which is surjective
on the first integral homology.  Then `H_k(Y \ Z; ℚ) = 0` for every `k` with `n ≤ k + 1`. -/
theorem IsPoincareDualityOn.subsingleton_singularHomology_rat_compl_of_hasFlatChartAt
    [PathConnectedSpace ↥Zᶜ] (hO : IsOrientation O) (hD : IsPoincareDualityOn O univ)
    (hZ : IsClosed Z) (hZc : IsPreconnected Z) {m d : ℕ} (hd : d + 2 ≤ m)
    (hflat : ∀ z ∈ Z, TopManifold.HasFlatChartAt m d Z z) {z₀ : Y} (hz₀ : z₀ ∈ Z)
    (htube : ∀ U ∈ 𝓝 z₀, ∃ (T : Type) (_ : TopologicalSpace T) (f : C(T, ↥Zᶜ)),
      (∀ t, (f t : Y) ∈ U) ∧
        Function.Surjective ⇑(((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom)
    {k : ℕ} (hk : n ≤ k + 1) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥Zᶜ)) :=
  hD.subsingleton_singularHomology_rat_compl hO hZ hZc
    (fun z hz _ hU => (hflat z hz).exists_isOpen_isPathConnected_diff hd hz hU) hz₀ htube hk

end Complement

end Oriented

end AlgebraicTopology
