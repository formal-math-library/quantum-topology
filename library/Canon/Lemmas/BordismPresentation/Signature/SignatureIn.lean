/-
The signature of an open part of a closed oriented manifold and its additivity under cutting.
-/
import Canon.Lemmas.BordismPresentation.Signature.FormSignature
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.Duality.Oriented.SelfPairing

/-!
# Signatures of open parts and cutting

In a closed oriented manifold `M` of dimension `k + k`, `k` even, the signature of an open set `U`
is that of the intersection form on the classes with compact support in `U`.  It is the signature
of the open manifold `U` itself, so it is the same in every closed manifold which contains `U`.
If `M` is covered by disjoint open `U`, `U'` and an open `N` which can be moved within `M` into
`U ∪ U'`, the signature of `M` is the sum of those of `U` and `U'`: this is cutting and pasting
(Novikov additivity), with no condition on the smooth structure along the cut.

## Main definitions

* `BordismPresentation.SignatureLayer.signatureIn`: the signature of an open part.

## Main results

* `BordismPresentation.SignatureLayer.signatureIn_univ_eq_add`: cutting along a set which can be
  moved off itself.
* `BordismPresentation.SignatureLayer.signatureIn_univ_eq`: the case of one part.
* `BordismPresentation.SignatureLayer.signatureIn_range_eq`: invariance under open embeddings.
-/

open Set AlgebraicTopology Topology

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
  {O : singularChain M n → M → Prop} {k : ℕ}

/-- The signature of the intersection form on the classes with compact support in `U`. -/
def signatureIn (hO : IsOrientation O) (hk : k + k = n) (U : Set M) : ℤ :=
  (sigPos ((Oriented.selfPairing hO hk).toQuadraticMap.restrict (classesIn U k)) : ℤ) -
    sigNeg ((Oriented.selfPairing hO hk).toQuadraticMap.restrict (classesIn U k))

/-- The signature of the whole manifold is that of its intersection form. -/
theorem signatureIn_univ (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n) (he : Even k) :
    signatureIn hO hk univ = (sigPos (Oriented.selfPairing hO hk).toQuadraticMap : ℤ) -
      sigNeg (Oriented.selfPairing hO hk).toQuadraticMap := by
  have := Oriented.finiteDimensional_middle hO hn hk
  have htop : classesIn (univ : Set M) k = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
    exact mk_mem_classesIn (mem_compactSupportCocycles_univ hφ)
  exact sigPos_sub_sigNeg_restrict_eq _ (Oriented.selfPairing_isSymm hO hk he)
    (Oriented.selfPairing_nondegenerate hO hn hk he) _ (htop ▸ le_top)

omit [T2Space M] [CompactSpace M] in
/-- A cocycle which is a coboundary on two disjoint open sets is one on every set which can be
moved into their union. -/
theorem mem_coboundariesOn_of_homotopy {U U' N : Set M} (hU : IsOpen U) (hU' : IsOpen U')
    (hdisj : Disjoint U U') {G : C(unitInterval × N, M)} (h0 : ∀ x : N, G (0, x) = x)
    (h1 : ∀ x : N, G (1, x) ∈ U ∪ U') {b : singularCochain M ℚ k}
    (hb : b ∈ singularCocyclesB ℚ M ℚ k) (hbU : b ∈ coboundariesOn U k)
    (hbU' : b ∈ coboundariesOn U' k) : b ∈ coboundariesOn N k := by
  have hbc : b ∈ cocyclesOn (univ : Set M) k := by rw [cocyclesOn_univ]; exact hb
  have hunion : b ∈ coboundariesOn (U ∪ U') k := by
    cases k with
    | zero =>
      exact mem_coboundariesOn_zero.2 ((mem_coboundariesOn_zero.1 hbU).union_of_disjoint
        (mem_coboundariesOn_zero.1 hbU') hU hU' hdisj)
    | succ i =>
      obtain ⟨α, hα⟩ := mem_coboundariesOn_succ.1 hbU
      obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hbU'
      refine mem_coboundariesOn_union_of_sub_mem_coboundariesOn hU hU'
        (cocyclesOn_anti (subset_univ _) _ hbc) hα hβ ?_
      refine mem_coboundariesOn_of_isVanishingOn fun σ hσ => ?_
      exact (disjoint_left.1 hdisj (hσ (stdSimplex.vertex 0)).1
        (hσ (stdSimplex.vertex 0)).2).elim
  refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun c hc hdc => ?_
  let v : C(N, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨c₀, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := v) IsEmbedding.subtypeVal
    (c := c) (by rwa [show range v = N from Subtype.range_val])
  have hdc₀ : singularChainBoundary N k c₀ = 0 := by
    refine singularChainPush_injective _ (f := v) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hdc, map_zero]
  have e0 : homotopySlice G 0 = v := ContinuousMap.ext h0
  rw [← e0, ← linearCombination_singularChainPush_eq_of_homotopy G (fun q => mem_univ _) hbc hdc₀]
  refine linearCombination_eq_zero_of_mem_coboundariesOn hunion
    (singularChainPush_mem_singularChainsIn_of_forall _ _ h1 _) ?_
  rw [singularChainBoundary_singularChainPush, hdc₀, map_zero]

/-- **Cutting a closed manifold.**  If disjoint open `U`, `U'` and an open `N` cover `M`, and `N`
can be moved within `M` into `U ∪ U'`, the signature of `M` is the sum of those of `U` and
`U'`. -/
theorem signatureIn_univ_eq_add (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    (he : Even k) {U U' N : Set M} (hU : IsOpen U) (hU' : IsOpen U') (hN : IsOpen N)
    (hcov : U ∪ U' ∪ N = univ) (hdisj : Disjoint U U') (G : C(unitInterval × N, M))
    (h0 : ∀ x : N, G (0, x) = x) (h1 : ∀ x : N, G (1, x) ∈ U ∪ U') :
    signatureIn hO hk univ = signatureIn hO hk U + signatureIn hO hk U' := by
  have := Oriented.finiteDimensional_middle hO hn hk
  have horth := Oriented.orthogonal_classesIn_le hO hn hk he hU hU' hN hcov hdisj
    fun b hb => mem_coboundariesOn_of_homotopy hU hU' hdisj h0 h1 hb
  have hs := sigPos_sub_sigNeg_restrict_eq _ (Oriented.selfPairing_isSymm hO hk he)
    (Oriented.selfPairing_nondegenerate hO hn hk he) _ horth
  obtain ⟨hp, hq⟩ := LinearMap.BilinForm.sigPos_restrict_sup _
    (Oriented.selfPairing_isSymm hO hk he) _ _
    fun x hx y hy => Oriented.selfPairing_eq_zero_of_disjoint hO hk hU' hdisj hx hy
  rw [signatureIn_univ hO hn hk he, ← hs, hp, hq, signatureIn, signatureIn]
  push_cast
  ring

/-- The empty set has signature zero. -/
theorem signatureIn_empty (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n) :
    signatureIn hO hk (∅ : Set M) = 0 := by
  have := Oriented.finiteDimensional_middle hO hn hk
  have hv : ∀ x : classesIn (∅ : Set M) k, x = 0 := by
    rintro ⟨x, hx⟩
    obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
    obtain ⟨K, -, hK, hv⟩ := hφ.1
    rw [subset_empty_iff] at hK
    rw [hK, compl_empty] at hv
    exact Subtype.ext ((cocycleClass_eq_zero_iff _).2
      (isVanishingOn_univ_iff.1 hv ▸ Submodule.zero_mem _))
  have h0 := Module.finrank_eq_zero_iff_of_free ℚ (classesIn (∅ : Set M) k)
    |>.2 ⟨fun x y => (hv x).trans (hv y).symm⟩
  have hp := sigPos_le_finrank ((Oriented.selfPairing hO hk).toQuadraticMap.restrict
    (classesIn (∅ : Set M) k))
  have hq := sigPos_le_finrank (-(Oriented.selfPairing hO hk).toQuadraticMap.restrict
    (classesIn (∅ : Set M) k))
  rw [h0] at hp hq
  rw [sigPos_neg] at hq
  rw [signatureIn, Nat.le_zero.1 hp, Nat.le_zero.1 hq, sub_self]

/-- **Cutting off one set**: if the open `U` and an open `N` cover `M` and `N` can be moved within
`M` into `U`, the signature of `M` is that of `U`. -/
theorem signatureIn_univ_eq (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n) (he : Even k)
    {U N : Set M} (hU : IsOpen U) (hN : IsOpen N) (hcov : U ∪ N = univ)
    (G : C(unitInterval × N, M)) (h0 : ∀ x : N, G (0, x) = x) (h1 : ∀ x : N, G (1, x) ∈ U) :
    signatureIn hO hk univ = signatureIn hO hk U := by
  rw [signatureIn_univ_eq_add hO hn hk he hU isOpen_empty hN (by rw [union_empty, hcov])
    (disjoint_empty U) G h0 fun x => Or.inl (h1 x), signatureIn_empty hO hn hk, add_zero]

/-! ### Invariance under open embeddings -/

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {O' : singularChain Y n → Y → Prop}

/-- The signature of an open part is that of the intersection form of the part as an open
manifold. -/
theorem signatureIn_range (hO : IsOrientation O) (hO' : IsOrientation O') (hn : n ≠ 0)
    (hk : k + k = n) (he : Even k) {ι : C(Y, M)} (hι : IsOpenEmbedding ι)
    (hor : MapsOrientation ι O' O) :
    signatureIn hO hk (range ι) =
      (sigPos (Oriented.middlePairing hO' hk he).toQuadraticMap : ℤ) -
        sigNeg (Oriented.middlePairing hO' hk he).toQuadraticMap := by
  have := Oriented.finiteDimensional_middle hO hn hk
  let r : classesIn (range ι) k →ₗ[ℚ] classesIn (univ : Set Y) k :=
    ((singularCohomologyB.map ℚ ℚ k ι).comp (classesIn (range ι) k).subtype).codRestrict _
      fun x => by
        obtain ⟨φ, hφ, hx⟩ := exists_mk_eq_of_mem_classesIn x.2
        rw [LinearMap.comp_apply, Submodule.subtype_apply, hx]
        exact mk_mem_classesIn
          (singularCochainMap_mem_compactSupportCocycles_of_subset hι hφ)
  have hrc : ∀ (φ : singularCochain M ℚ k) (hφ : φ ∈ compactSupportCocycles (range ι) k),
      r ⟨_, mk_mem_classesIn hφ⟩ = supportedClass k
        ⟨_, singularCochainMap_mem_compactSupportCocycles_of_subset hι hφ⟩ :=
    fun φ hφ => Subtype.ext rfl
  have hr : Function.Surjective r := fun y => by
    obtain ⟨⟨φ', hφ'⟩, rfl⟩ := supportedClass_surjective k y
    obtain ⟨φ, hφ, hsub⟩ := exists_mem_compactSupportCocycles_range_sub_mem hι hφ'
    exact ⟨⟨_, mk_mem_classesIn hφ⟩,
      (hrc φ hφ).trans (Subtype.ext ((Submodule.Quotient.eq _).2 hsub))⟩
  have := Module.Finite.of_surjective r hr
  refine sigPos_sub_sigNeg_eq_of_surjective hr fun x => ?_
  obtain ⟨φ, hφ, hx⟩ := exists_mk_eq_of_mem_classesIn x.2
  obtain rfl : x = ⟨_, mk_mem_classesIn hφ⟩ := Subtype.ext hx
  rw [hrc φ hφ]
  refine (Oriented.middlePairing_apply hO' hk he _ _).trans
    (Oriented.cupPairing_singularCochainMap_of_isOpenEmbedding hι hO' hO hor hk hφ.2 hφ)

variable {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  {O'' : singularChain M' n → M' → Prop}

/-- **An open manifold has the same signature in every closed manifold which contains it.** -/
theorem signatureIn_range_eq (hO : IsOrientation O) (hO'' : IsOrientation O'')
    (hO' : IsOrientation O') (hn : n ≠ 0) (hk : k + k = n) (he : Even k) {ι : C(Y, M)}
    (hι : IsOpenEmbedding ι) (hor : MapsOrientation ι O' O) {ι' : C(Y, M')}
    (hι' : IsOpenEmbedding ι') (hor' : MapsOrientation ι' O' O'') :
    signatureIn hO hk (range ι) = signatureIn hO'' hk (range ι') :=
  (signatureIn_range hO hO' hn hk he hι hor).trans
    (signatureIn_range hO'' hO' hn hk he hι' hor').symm

end BordismPresentation.SignatureLayer
