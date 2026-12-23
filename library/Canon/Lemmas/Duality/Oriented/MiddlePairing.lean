/-
The intersection form of an open oriented manifold.
-/
import Canon.Lemmas.Duality.Oriented.CupPairingInvariance
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# The intersection form of an open oriented manifold

Let `M` be a Hausdorff manifold of dimension `n = k + k`, not assumed to be compact, with an
orientation `O` on chains.  The intersection form lives on the image `classesIn univ k` of the
cohomology with compact supports in `H^k(M; ℚ)`: there it is nondegenerate, by Poincaré duality,
and for a compact `M` it is the form of the whole cohomology.

For open `U`, the classes with compact support in `U` form a subspace; a class orthogonal to it
vanishes on `U`.  If `M` is cut into disjoint open `U`, `U'` and an open `N` with compact closure,
and classes vanishing on `U` and `U'` vanish on `N`, then the orthogonal of the classes of the
two parts lies in their sum.  This is Novikov additivity for open manifolds.

## Main definitions

* `AlgebraicTopology.Oriented.middlePairing`: the form on `classesIn univ k`.
* `AlgebraicTopology.Oriented.middleClassesIn`: the subspace of an open set.

## Main results

* `AlgebraicTopology.Oriented.middlePairing_isSymm`, `middlePairing_nondegenerate`.
* `AlgebraicTopology.Oriented.orthogonal_middleClassesIn_le`: the cut lemma.
* `AlgebraicTopology.Oriented.middlePairing_pullback`: invariance under homeomorphisms that keep
  the orientation.
-/

open Set Submodule

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M]

/-- The class map from the cocycles with compact support. -/
def supportedClass (k : ℕ) :
    compactSupportCocycles (univ : Set M) k →ₗ[ℚ] classesIn (univ : Set M) k :=
  ((((singularCoboundariesB ℚ M ℚ k).submoduleOf (singularCocyclesB ℚ M ℚ k)).mkQ).comp
    (Submodule.inclusion (show compactSupportCocycles (univ : Set M) k ≤ singularCocyclesB ℚ M ℚ k
      from fun _ h => h.2))).codRestrict _ fun φ => mk_mem_classesIn φ.2

/-- The class of a cocycle with compact support is its cohomology class. -/
theorem coe_supportedClass {k : ℕ} (φ : compactSupportCocycles (univ : Set M) k) :
    (supportedClass k φ : singularCohomologyB ℚ M ℚ k) =
      cocycleClass (show φ.1 ∈ singularCocyclesB ℚ M ℚ k from φ.2.2) :=
  rfl

/-- Every class of `classesIn univ k` is the class of a cocycle with compact support. -/
theorem supportedClass_surjective (k : ℕ) :
    Function.Surjective (supportedClass (M := M) k) := fun x => by
  obtain ⟨φ, hφ, h⟩ := exists_mk_eq_of_mem_classesIn x.2
  exact ⟨⟨φ, hφ⟩, Subtype.ext h.symm⟩

/-- A class with compact support is zero exactly when the cocycle is a coboundary. -/
theorem supportedClass_eq_zero_iff {k : ℕ} (φ : compactSupportCocycles (univ : Set M) k) :
    supportedClass k φ = 0 ↔ φ.1 ∈ singularCoboundariesB ℚ M ℚ k := by
  rw [← cocycleClass_eq_zero_iff (show φ.1 ∈ singularCocyclesB ℚ M ℚ k from φ.2.2),
    ← coe_supportedClass, Submodule.coe_eq_zero]

/-- A cochain vanishing on two disjoint open sets vanishes on their union: singular simplices are
connected. -/
theorem IsVanishingOn.union_of_disjoint {A : Type*} [AddCommGroup A] {k : ℕ}
    {φ : singularCochain M A k} {U V : Set M} (hφU : IsVanishingOn φ U) (hφV : IsVanishingOn φ V)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) : IsVanishingOn φ (U ∪ V) := by
  intro σ hσ
  have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected
  rcases (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_or_subset hU hV hdisj
    (range_subset_iff.2 hσ) with h | h
  · exact hφU σ fun t => h (mem_range_self t)
  · exact hφV σ fun t => h (mem_range_self t)

/-- A cocycle with compact support which is a coboundary on an open set with compact closure is,
up to a coboundary, a cocycle with compact support outside that set. -/
theorem exists_sub_mem_coboundaries_of_mem_coboundariesOn [T2Space M] {m : ℕ} {U N : Set M}
    (hN : IsOpen N) (hNc : IsCompact (closure N)) (hcov : U ∪ N = univ)
    {b : singularCochain M ℚ (m + 1)} (hb : b ∈ compactSupportCocycles (univ : Set M) (m + 1))
    (hbN : b ∈ coboundariesOn N (m + 1)) :
    ∃ φ ∈ compactSupportCocycles U (m + 1),
      b - φ ∈ singularCoboundariesB ℚ M ℚ (m + 1) := by
  classical
  obtain ⟨η, hη⟩ := mem_coboundariesOn_succ.1 hbN
  let η' : singularCochain M ℚ m := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ N then η σ else 0
  have h₁ : IsVanishingOn (η - η') N := fun σ hσ => by
    show η σ - η' σ = 0
    rw [show η' σ = η σ from if_pos hσ, sub_self]
  have h₂ : IsVanishingOn η' (closure N)ᶜ := fun σ hσ =>
    if_neg fun h => hσ (stdSimplex.vertex 0) (subset_closure (h _))
  set φ := b - singularCoboundary ℚ M ℚ m η' with hφ
  have hφN : IsVanishingOn φ N := by
    have h := hη.add (h₁.singularCoboundary ℚ)
    rwa [map_sub, sub_add_sub_cancel] at h
  obtain ⟨K, hK, -, hbK⟩ := hb.1
  have hφK : IsVanishingOn φ (K ∪ closure N)ᶜ :=
    (hbK.mono (compl_subset_compl.2 subset_union_left)).sub
      ((h₂.singularCoboundary ℚ).mono (compl_subset_compl.2 subset_union_right))
  have hKN : IsCompact (K ∪ closure N) := hK.union hNc
  have hU : (K ∪ closure N) \ N ⊆ U := fun x hx =>
    (hcov.ge (mem_univ x)).resolve_right hx.2
  refine ⟨φ, ⟨⟨(K ∪ closure N) \ N, hKN.diff hN, hU, ?_⟩, ?_⟩, ?_⟩
  · rw [compl_sdiff, union_comm]
    exact hφK.union_of_disjoint hφN hKN.isClosed.isOpen_compl hN
      (disjoint_compl_left.mono_right (subset_closure.trans subset_union_right))
  · rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, map_sub, singularCoboundary_sq_apply, sub_zero]
    exact hb.2
  · rw [hφ, sub_sub_cancel]
    exact ⟨η', rfl⟩

namespace Oriented

variable [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop} {k : ℕ}

/-- In an even degree the cup pairing of cocycles with compact support is symmetric. -/
theorem cupPairing_comm (hO : IsOrientation O) (hk : k + k = n) (he : Even k)
    {φ ψ : singularCochain M ℚ k} (hφ : φ ∈ compactSupportCocycles (univ : Set M) k)
    (hψ : ψ ∈ compactSupportCocycles (univ : Set M) k) :
    cupPairing O univ φ ψ = cupPairing O univ ψ φ := by
  obtain ⟨K, z, hK, -, hφK, hψK, hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_of_mem_compactSupportCochains₂ hO isOpen_univ hφ.1 hψ.1
  rw [cupPairing_eq hO isOpen_univ hk (by rw [cocyclesOn_univ]; exact hφ.2) hψ.2 hK
      (subset_univ K) hψK hz hzK,
    cupPairing_eq hO isOpen_univ hk (by rw [cocyclesOn_univ]; exact hψ.2) hφ.2 hK
      (subset_univ K) hφK hz hzK]
  subst hk
  have hflip : (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ :=
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a
  have hc := cochainCupAux_sub_mem_relativeCoboundaries (R := ℚ) (S := Kᶜ) (LinearMap.mul ℚ ℚ)
    (p := k) (q := k) (φ := φ) (ψ := ψ)
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hφK, hφ.2⟩
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hψK, hψ.2⟩
  rw [hflip, (he.mul_right k).neg_one_pow, one_smul] at hc
  obtain ⟨θ, hθ, h⟩ := mem_relativeCoboundaries_iff.1 hc
  refine sub_eq_zero.1 ((linearCombination_sub_cochain _ _ _).symm.trans ?_)
  rw [← h, linearCombination_singularCoboundaryTo]
  exact linearCombination_eq_zero_of_mem_relativeCochains hθ hzK.1

/-- The cup pairing of two cocycles with compact support as a bilinear map. -/
def supportedCupPairing (hO : IsOrientation O) (hk : k + k = n) :
    compactSupportCocycles (univ : Set M) k →ₗ[ℚ] compactSupportCocycles (univ : Set M) k →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun φ ψ => cupPairing O univ φ.1 ψ.1)
    (fun φ φ' ψ => cupPairing_add_left hO isOpen_univ hk (by rw [cocyclesOn_univ]; exact φ.2.2)
      (by rw [cocyclesOn_univ]; exact φ'.2.2) ψ.2)
    (fun r φ ψ => cupPairing_smul_left hO isOpen_univ hk r
      (by rw [cocyclesOn_univ]; exact φ.2.2) ψ.2)
    (fun φ ψ ψ' => cupPairing_add_right hO isOpen_univ hk (by rw [cocyclesOn_univ]; exact φ.2.2)
      ψ.2 ψ'.2)
    (fun r φ ψ => cupPairing_smul_right hO isOpen_univ hk r
      (by rw [cocyclesOn_univ]; exact φ.2.2) ψ.2)

/-- The intersection form on the image of the compactly supported cohomology of middle degree. -/
def middlePairing (hO : IsOrientation O) (hk : k + k = n) (he : Even k) :
    LinearMap.BilinForm ℚ (classesIn (univ : Set M) k) :=
  LinearMap.compl₁₂ ((supportedCupPairing hO hk).liftQ₂ (LinearMap.ker (supportedClass k))
      (LinearMap.ker (supportedClass k))
      (fun φ hφ => LinearMap.ext fun ψ =>
        cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ hk
          (by rw [coboundariesOn_univ]; exact (supportedClass_eq_zero_iff φ).1 hφ) ψ.2)
      (fun ψ hψ => LinearMap.ext fun φ => (cupPairing_comm hO hk he φ.2 ψ.2).trans
        (cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ hk
          (by rw [coboundariesOn_univ]; exact (supportedClass_eq_zero_iff ψ).1 hψ) φ.2)))
    ((supportedClass k).quotKerEquivOfSurjective (supportedClass_surjective k)).symm.toLinearMap
    ((supportedClass k).quotKerEquivOfSurjective (supportedClass_surjective k)).symm.toLinearMap

/-- The form on the classes of two cocycles with compact support is their cup pairing. -/
theorem middlePairing_apply (hO : IsOrientation O) (hk : k + k = n) (he : Even k)
    (φ ψ : compactSupportCocycles (univ : Set M) k) :
    middlePairing hO hk he (supportedClass k φ) (supportedClass k ψ) =
      cupPairing O univ φ.1 ψ.1 := by
  have h : ∀ χ : compactSupportCocycles (univ : Set M) k,
      ((supportedClass k).quotKerEquivOfSurjective (supportedClass_surjective k)).symm
        (supportedClass k χ) = Submodule.Quotient.mk χ := fun χ => by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [middlePairing, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h]
  rfl

/-- The form is symmetric. -/
theorem middlePairing_isSymm (hO : IsOrientation O) (hk : k + k = n) (he : Even k) :
    (middlePairing hO hk he).IsSymm := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨φ, rfl⟩ := supportedClass_surjective k x
  obtain ⟨ψ, rfl⟩ := supportedClass_surjective k y
  rw [middlePairing_apply, middlePairing_apply]
  exact cupPairing_comm hO hk he φ.2 ψ.2

/-- The subspace of the classes with compact support in `U`. -/
def middleClassesIn (U : Set M) (k : ℕ) : Submodule ℚ (classesIn (univ : Set M) k) :=
  (classesIn U k).comap (classesIn (univ : Set M) k).subtype

omit [T2Space M] in
/-- The class of a cocycle with compact support in `U` lies in the subspace of `U`. -/
theorem supportedClass_mem_middleClassesIn {U : Set M}
    (φ : compactSupportCocycles (univ : Set M) k) (hφ : φ.1 ∈ compactSupportCocycles U k) :
    supportedClass k φ ∈ middleClassesIn U k :=
  mk_mem_classesIn hφ

/-- A class orthogonal to the classes of an open set is a coboundary there. -/
theorem mem_coboundariesOn_of_middlePairing (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    (he : Even k) {U : Set M} (hU : IsOpen U) (b : compactSupportCocycles (univ : Set M) k)
    (h : ∀ y ∈ middleClassesIn U k, middlePairing hO hk he (supportedClass k b) y = 0) :
    b.1 ∈ coboundariesOn U k := by
  have hb : b.1 ∈ cocyclesOn (univ : Set M) k := by rw [cocyclesOn_univ]; exact b.2.2
  refine (isPoincareDualityOn_of_isOpen hO hn hU).mem_coboundariesOn
    (cocyclesOn_anti (subset_univ U) k hb) fun q hq φ hφ => ?_
  obtain rfl : q = k := by omega
  rw [cupPairing_eq_of_subset hO hk hU isOpen_univ (subset_univ U) hb hφ]
  have h' := h _ (supportedClass_mem_middleClassesIn
    ⟨φ, compactSupportCocycles_mono (subset_univ U) _ hφ⟩ hφ)
  rwa [middlePairing_apply] at h'

/-- The form is nondegenerate, by Poincaré duality. -/
theorem middlePairing_nondegenerate (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    (he : Even k) : (middlePairing hO hk he).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (middlePairing_isSymm hO hk he).isRefl).2 fun x hx => ?_
  obtain ⟨φ, rfl⟩ := supportedClass_surjective k x
  refine (supportedClass_eq_zero_iff φ).2 ?_
  rw [← coboundariesOn_univ]
  exact mem_coboundariesOn_of_middlePairing hO hn hk he isOpen_univ φ fun y _ => hx y

/-- **The cut lemma.**  If disjoint open `U`, `U'` and an open `N` with compact closure cover `M`
and every cocycle which is a coboundary on `U` and on `U'` is one on `N`, then the orthogonal of
the classes of `U` and `U'` lies in their sum. -/
theorem orthogonal_middleClassesIn_le (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    (he : Even k) {U U' N : Set M} (hU : IsOpen U) (hU' : IsOpen U') (hN : IsOpen N)
    (hNc : IsCompact (closure N)) (hcov : U ∪ U' ∪ N = univ) (hdisj : Disjoint U U')
    (hext : ∀ b ∈ compactSupportCocycles (univ : Set M) k,
      b ∈ coboundariesOn U k → b ∈ coboundariesOn U' k → b ∈ coboundariesOn N k) :
    (middlePairing hO hk he).orthogonal (middleClassesIn U k ⊔ middleClassesIn U' k) ≤
      middleClassesIn U k ⊔ middleClassesIn U' k := by
  intro x hx
  obtain ⟨b, rfl⟩ := supportedClass_surjective k x
  have h : ∀ y ∈ middleClassesIn U k ⊔ middleClassesIn U' k,
      middlePairing hO hk he (supportedClass k b) y = 0 := fun y hy => by
    rw [(middlePairing_isSymm hO hk he).eq]
    exact hx y hy
  have hbU := mem_coboundariesOn_of_middlePairing hO hn hk he hU b fun y hy =>
    h y (Submodule.mem_sup_left hy)
  have hbU' := mem_coboundariesOn_of_middlePairing hO hn hk he hU' b fun y hy =>
    h y (Submodule.mem_sup_right hy)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨φ, hφ, hbφ⟩ := exists_sub_mem_coboundaries_of_mem_coboundariesOn hN hNc hcov b.2
    (hext b.1 b.2 hbU hbU')
  obtain ⟨φU, hφU, φV, hφV, hsum, hδ⟩ :=
    exists_add_coboundary_mem_compactSupportCochains_inter hU hU' hφ
  have h0 : singularCoboundary ℚ M ℚ (m + 1) φU = 0 := by
    obtain ⟨K, -, hK, hv⟩ := hδ
    rw [hdisj.inter_eq, subset_empty_iff] at hK
    rw [hK, compl_empty] at hv
    exact isVanishingOn_univ_iff.1 hv
  have h0' : singularCoboundary ℚ M ℚ (m + 1) φV = 0 := by
    have h := (mem_compactSupportCocycles.1 hφ).2
    rwa [← hsum, map_add, h0, zero_add] at h
  let cU : compactSupportCocycles (univ : Set M) (m + 1) :=
    ⟨φU, compactSupportCochains_mono (subset_univ U) _ hφU, h0⟩
  let cV : compactSupportCocycles (univ : Set M) (m + 1) :=
    ⟨φV, compactSupportCochains_mono (subset_univ U') _ hφV, h0'⟩
  refine Submodule.mem_sup.2 ⟨_, supportedClass_mem_middleClassesIn cU ⟨hφU, h0⟩, _,
    supportedClass_mem_middleClassesIn cV ⟨hφV, h0'⟩, ?_⟩
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  refine (supportedClass_eq_zero_iff _).2 ?_
  change φU + φV - b.1 ∈ singularCoboundariesB ℚ M ℚ (m + 1)
  rw [hsum, ← neg_sub]
  exact Submodule.neg_mem _ hbφ

/-- A homeomorphism which keeps the orientation preserves the form. -/
theorem middlePairing_pullback {M' : Type} [TopologicalSpace M'] [T2Space M']
    {O' : singularChain M' n → M' → Prop} (hO : IsOrientation O) (hO' : IsOrientation O')
    (hk : k + k = n) (he : Even k) (f : M ≃ₜ M')
    (hf : MapsOrientation (f.symm : C(M', M)) O' O)
    (φ' ψ' : compactSupportCocycles (univ : Set M') k)
    (φ ψ : compactSupportCocycles (univ : Set M) k)
    (hφ : φ.1 = singularCochainMap ℚ ℚ k (f : C(M, M')) φ'.1)
    (hψ : ψ.1 = singularCochainMap ℚ ℚ k (f : C(M, M')) ψ'.1) :
    middlePairing hO hk he (supportedClass k φ) (supportedClass k ψ) =
      middlePairing hO' hk he (supportedClass k φ') (supportedClass k ψ') := by
  rw [middlePairing_apply, middlePairing_apply, hφ, hψ]
  exact cupPairing_singularCochainMap hO hO' f hf isOpen_univ hk
    (by rw [cocyclesOn_univ]; exact φ'.2.2) ψ'.2

end Oriented

end AlgebraicTopology
