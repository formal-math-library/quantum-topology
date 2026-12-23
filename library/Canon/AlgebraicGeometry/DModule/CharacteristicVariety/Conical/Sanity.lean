import Canon.AlgebraicGeometry.DModule.CharacteristicVariety.Conical

noncomputable section

open MvPolynomial IsLocalRing

namespace DModule

variable {k : Type*} [Field k]

/-- The cotangent fibre `{x = 1} ⊆ T*𝔸¹` is conical (`λ = 0` moves `(1, ξ)` to `(1, 0)`, which
stays in it).
Catalogue: rt-def-conical-variety. -/
theorem isConical_fibre_one :
    IsConical (PrimeSpectrum.zeroLocus {(X (Sum.inl 0) - 1 : CotangentCoordRing k 1)}) := by
  intro c p hp
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hp ⊢
  change fibreScaling k 1 c (X (Sum.inl 0) - 1) ∈ p.asIdeal
  simpa only [Fin.isValue, map_sub, fibreScaling_X_inl, map_one, SetLike.mem_coe] using hp

/-- The complement of the zero section, `{ξ ≠ 0} ⊆ T*𝔸¹`, is not conical: it is stable under
`λ ∈ kˣ` but `λ = 0` sends `(1, 1)` to `(1, 0)`.
Catalogue: rt-def-conical-variety. -/
theorem not_isConical_basicOpen :
    ¬ IsConical ((PrimeSpectrum.basicOpen (X (Sum.inr 0) : CotangentCoordRing k 1) :
      Set (PrimeSpectrum (CotangentCoordRing k 1)))) := by
  intro h
  have hp := h 0 ⟨RingHom.ker (eval fun _ => (1 : k)), RingHom.ker_isPrime _⟩ (by
    simp only [Fin.isValue, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Set.mem_compl_iff,
      PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      eval_X, one_ne_zero, not_false_eq_true])
  simp only [Fin.isValue, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, AlgHom.toRingHom_eq_coe,
    Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.comap_asIdeal, Ideal.coe_comap,
    RingHom.coe_coe, Set.singleton_subset_iff, Set.mem_preimage, fibreScaling_X_inr, C_0,
    zero_mul, SetLike.mem_coe, zero_mem, not_true_eq_false] at hp

/-- The horizontal line `{ξ = 1} ⊆ T*𝔸¹` is not conical.
Catalogue: rt-def-conical-variety. -/
theorem not_isConical_fibreCoord_eq_one :
    ¬ IsConical (PrimeSpectrum.zeroLocus {(X (Sum.inr 0) - 1 : CotangentCoordRing k 1)}) := by
  intro h
  have hp := h 0 ⟨RingHom.ker (eval fun _ => (1 : k)), RingHom.ker_isPrime _⟩ (by
    simp only [Fin.isValue, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
      SetLike.mem_coe, RingHom.mem_ker, map_sub, eval_X, map_one, sub_self])
  simp only [Fin.isValue, AlgHom.toRingHom_eq_coe, PrimeSpectrum.mem_zeroLocus,
    PrimeSpectrum.comap_asIdeal, Ideal.coe_comap, RingHom.coe_coe, Set.singleton_subset_iff,
    Set.mem_preimage, map_sub, fibreScaling_X_inr, C_0, zero_mul, map_one, zero_sub,
    SetLike.mem_coe, neg_mem_iff, RingHom.mem_ker, one_ne_zero] at hp

/-- `π(a, b) = a` on `k²`.
Catalogue: rt-not-projection-k-2n-k-n. -/
theorem cotangentProj_one (a b : k) : cotangentProj k 1 (Sum.elim ![a] ![b]) = ![a] := by
  funext i
  fin_cases i
  rfl

/-- On `Spec`, `π` sends the `k`-point `(x, ξ)` to the `k`-point `x`.
Catalogue: rt-not-projection-k-2n-k-n. -/
theorem cotangentProjSpec_ker_eval (n : ℕ) (p : Fin n ⊕ Fin n → k) :
    cotangentProjSpec ⟨RingHom.ker (eval p), RingHom.ker_isPrime _⟩ =
      ⟨RingHom.ker (eval (cotangentProj k n p)), RingHom.ker_isPrime _⟩ := by
  refine PrimeSpectrum.ext (Ideal.ext fun f => ?_)
  simp only [cotangentProjSpec, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename, cotangentProj]
  rfl

/-- `q((a, b), (c, d)) = (a, c, b, d)` on `k² × k² → k⁴`: base coordinates first.
Catalogue: rt-not-coordinate-reordering-map-q-products-cotangent-spaces. -/
theorem cotangentProdEquiv_one_one (a b c d : k) :
    cotangentProdEquiv k 1 1 (Sum.elim ![a] ![b], Sum.elim ![c] ![d]) =
      Sum.elim ![a, c] ![b, d] := by
  funext i
  rcases i with i | i <;> fin_cases i <;> rfl

/-- `q` covers the identification of the bases: `π(q(p, p')) = (π p, π p')`.
Catalogue: rt-not-coordinate-reordering-map-q-products-cotangent-spaces. -/
theorem cotangentProj_cotangentProdEquiv (n m : ℕ) (p : Fin n ⊕ Fin n → k)
    (p' : Fin m ⊕ Fin m → k) :
    cotangentProj k (n + m) (cotangentProdEquiv k n m (p, p')) =
      Fin.append (cotangentProj k n p) (cotangentProj k m p') := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [cotangentProj, cotangentProdEquiv, LinearEquiv.funCongrLeft_comp,
      LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumSumSumComm_apply, Equiv.sumComm_apply,
      Function.comp_apply, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_apply_inl_inl,
      Equiv.sumAssoc_apply_inl_inr, Sum.swap_inl, Equiv.sumAssoc_symm_apply_inr_inr, id_eq,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr, Fin.append_left, Fin.append_right]

section Oracle

variable {n : ℕ}

/-- The fibre scaling fixes the base ring `k[x] ⊆ k[x, ξ]`.
Catalogue: rt-def-conical-variety. -/
theorem fibreScaling_comp_rename (c : k) :
    (fibreScaling k n c).comp (rename (R := k) (Sum.inl : Fin n → Fin n ⊕ Fin n)) =
      rename Sum.inl := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.coe_comp, Function.comp_apply, rename_X, fibreScaling_X_inl]

/-- The `i`-th symbol is homogeneous of degree `i` in `ξ`: `s_λ(σ_i(P)) = λ^i σ_i(P)`.
Catalogue: rt-def-conical-variety. -/
theorem fibreScaling_symbol [CharZero k] (c : k) (i : ℕ)
    (P : Module.End k (MvPolynomial (Fin n) k)) :
    fibreScaling k n c (symbol k n i P) = C (c ^ i) * symbol k n i P := by
  unfold symbol
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [Finset.Nat.mem_antidiagonalTuple] at hα
  have hr := congrArg (fun φ => φ ((List.ofFn fun j => adCoord k n j ^ α j).prod P 1))
    (fibreScaling_comp_rename (k := k) (n := n) c)
  simp only [AlgHom.comp_apply] at hr
  simp only [map_mul, map_prod, map_pow, fibreScaling_X_inr, hr, algHom_C, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hα, algebraMap_eq]
  rw [← C_pow]
  ring

/-- Test (Miličić, Prop. 3.8, filtered form): the characteristic variety of a `D(n)`-module
for any filtration `θ` is conical, since `Ch` is cut out by `ξ`-homogeneous symbols.
Catalogue: rt-def-conical-variety. -/
theorem isConical_characteristicVariety [CharZero k] {F : Type*} [AddCommGroup F]
    [Module (Algebra.diffOp k (MvPolynomial (Fin n) k)) F]
    (θ : Algebra.DModuleFiltration k (MvPolynomial (Fin n) k) F) :
    IsConical (characteristicVariety θ) := by
  intro c p hp
  rw [characteristicVariety, PrimeSpectrum.mem_zeroLocus] at hp ⊢
  intro s hs
  change s ∈ Ideal.span _ at hs
  refine Submodule.span_induction (p := fun s _ => fibreScaling k n c s ∈ p.asIdeal)
    ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨i, P, h1, h2, rfl⟩
    rw [fibreScaling_symbol]
    exact p.asIdeal.mul_mem_left _ (hp (Ideal.subset_span ⟨i, P, h1, h2, rfl⟩))
  · rw [map_zero]
    exact p.asIdeal.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro a x _ hx
    rw [smul_eq_mul, map_mul]
    exact p.asIdeal.mul_mem_left _ hx

/-- Test (Miličić, Prop. 3.8): the singular support `Ch(F)` of a `D(n)`-module is conical.
Catalogue: rt-def-conical-variety. -/
theorem isConical_singularSupport [CharZero k] (F : Type*) [AddCommGroup F]
    [Module (Algebra.diffOp k (MvPolynomial (Fin n) k)) F] :
    IsConical (singularSupport k n F) := by
  intro c p hp
  simp only [singularSupport, Set.mem_iInter] at hp ⊢
  exact fun θ hθ => isConical_characteristicVariety θ c p (hp θ hθ)

end Oracle

end DModule

namespace AlgebraicGeometry.cotangentBundle

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- The zero section `{ω = 0} ⊆ T*U` (the zero locus of all `ι(D)`) is conical.
Catalogue: rt-def-conical-variety. -/
theorem isConical_zeroSection :
    IsConical (PrimeSpectrum.zeroLocus (Set.range (SymmetricAlgebra.ι A (Derivation k A A)))) := by
  intro c p hp
  rw [PrimeSpectrum.mem_zeroLocus] at hp ⊢
  rintro _ ⟨D, rfl⟩
  change scaling k A c (SymmetricAlgebra.ι A _ D) ∈ p.asIdeal
  rw [scaling_ι, Algebra.smul_def]
  exact p.asIdeal.mul_mem_left _ (hp ⟨D, rfl⟩)

/-- The complement of the zero section of `T*𝔸¹`, `{ω(∂_t) ≠ 0}`, is not conical.
Catalogue: rt-def-conical-variety. -/
theorem not_isConical_basicOpen :
    ¬ IsConical (k := k) ((PrimeSpectrum.basicOpen (SymmetricAlgebra.ι (MvPolynomial Unit k) _
      (pderiv () : Derivation k (MvPolynomial Unit k) (MvPolynomial Unit k))) :
      Set (PrimeSpectrum (SymmetricAlgebra (MvPolynomial Unit k)
        (Derivation k (MvPolynomial Unit k) (MvPolynomial Unit k)))))) := by
  intro h
  let f : Derivation k (MvPolynomial Unit k) (MvPolynomial Unit k) →ₗ[MvPolynomial Unit k]
      MvPolynomial Unit k :=
    { toFun := fun D => D (X ())
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp := h 0 ⟨RingHom.ker (SymmetricAlgebra.lift f).toRingHom, RingHom.ker_isPrime _⟩ (by
    simp only [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, AlgHom.toRingHom_eq_coe,
      Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker, RingHom.coe_coe, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_mk,
      AddHom.coe_mk, pderiv_X, Pi.single_eq_same, one_ne_zero, not_false_eq_true, f])
  simp only [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, AlgHom.toRingHom_eq_coe,
    Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.comap_asIdeal, Ideal.coe_comap,
    RingHom.coe_coe, Set.singleton_subset_iff, Set.mem_preimage, scaling_ι, algebraMap_eq, C_0,
    zero_smul, SetLike.mem_coe, zero_mem, not_true_eq_false] at hp

/-- `N_Z(U) = ∅` for `Z = ∅` (`I = A`).
Catalogue: rt-def-conormal-variety. -/
theorem conormalVariety_top : conormalVariety k (⊤ : Ideal A) = ∅ :=
  PrimeSpectrum.zeroLocus_empty_of_one_mem (Or.inl ⟨1, Submodule.mem_top, map_one _⟩)

/-- The conormal variety of a point: `N_{0}(𝔸¹) = T*_0 𝔸¹`, the whole cotangent fibre.
Catalogue: rt-def-conormal-variety. -/
theorem conormalVariety_point :
    conormalVariety k (Ideal.span {(X () : MvPolynomial Unit k)}) =
      PrimeSpectrum.zeroLocus {algebraMap (MvPolynomial Unit k)
        (SymmetricAlgebra (MvPolynomial Unit k)
          (Derivation k (MvPolynomial Unit k) (MvPolynomial Unit k))) (X ())} := by
  refine Set.Subset.antisymm (PrimeSpectrum.zeroLocus_anti_mono ?_) fun p hp => ?_
  · rw [Set.singleton_subset_iff]
    exact Or.inl ⟨X (), Ideal.subset_span rfl, rfl⟩
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hp
  rw [conormalVariety, PrimeSpectrum.mem_zeroLocus, Set.union_subset_iff]
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    exact p.asIdeal.mul_mem_left _ hp
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (hD _ (Ideal.subset_span rfl))
    have hDe : D = (g * X ()) • pderiv () := MvPolynomial.derivation_ext fun i => by
      cases i
      rw [Derivation.smul_apply, pderiv_X_self, smul_eq_mul, mul_one, hg]
    rw [hDe, map_smul, Algebra.smul_def, map_mul]
    exact p.asIdeal.mul_mem_right _ (p.asIdeal.mul_mem_left _ hp)

/-- Every conormal variety is conical.
Catalogue: rt-def-conormal-variety. -/
theorem isConical_conormalVariety (I : Ideal A) : IsConical (conormalVariety k I) := by
  intro c p hp
  rw [conormalVariety, PrimeSpectrum.mem_zeroLocus, Set.union_subset_iff] at hp ⊢
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    change scaling k A c (algebraMap A _ a) ∈ p.asIdeal
    rw [AlgHom.commutes]
    exact hp.1 ⟨a, ha, rfl⟩
  · rintro _ ⟨D, hD, rfl⟩
    change scaling k A c (SymmetricAlgebra.ι A _ D) ∈ p.asIdeal
    rw [scaling_ι, Algebra.smul_def]
    exact p.asIdeal.mul_mem_left _ (hp.2 ⟨D, hD, rfl⟩)

/-- `N_U(U)` (`I = 0`) is the zero section `{ω = 0}`, the zero locus of all `ι(D)`.
Catalogue: rt-def-conormal-variety. -/
theorem conormalVariety_bot :
    conormalVariety k (⊥ : Ideal A) =
      PrimeSpectrum.zeroLocus (Set.range (SymmetricAlgebra.ι A (Derivation k A A))) := by
  refine Set.Subset.antisymm (PrimeSpectrum.zeroLocus_anti_mono ?_)
    (PrimeSpectrum.zeroLocus_anti_mono ?_)
  · rintro _ ⟨D, rfl⟩
    refine Or.inr ⟨D, fun a ha => ?_, rfl⟩
    rw [Submodule.mem_bot] at ha ⊢
    rw [ha, map_zero]
  · rintro _ (⟨a, ha, rfl⟩ | ⟨D, -, rfl⟩)
    · rw [SetLike.mem_coe, Submodule.mem_bot] at ha
      rw [ha, map_zero]
      exact ⟨0, map_zero _⟩
    · exact ⟨D, rfl⟩

/-- The point of `T*𝔸¹` with `ω(∂_t) = 1` (the kernel of `ι(D) ↦ D(t)`) lies over `U = 𝔸¹` but
not in `N_U(U)`: `ω` does not vanish on `T_z U`.
Catalogue: rt-def-conormal-variety. -/
theorem not_mem_conormalVariety_bot :
    (⟨RingHom.ker (SymmetricAlgebra.lift
        ({ toFun := fun D => D (X ())
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          Derivation k (MvPolynomial Unit k) (MvPolynomial Unit k) →ₗ[MvPolynomial Unit k]
            MvPolynomial Unit k)).toRingHom, RingHom.ker_isPrime _⟩ :
        PrimeSpectrum (SymmetricAlgebra (MvPolynomial Unit k)
          (Derivation k (MvPolynomial Unit k) (MvPolynomial Unit k)))) ∉
      conormalVariety k (⊥ : Ideal (MvPolynomial Unit k)) := by
  rw [conormalVariety_bot, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff]
  intro h
  have h1 := h (pderiv ())
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    SymmetricAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk, pderiv_X,
    Pi.single_eq_same, one_ne_zero] at h1

end AlgebraicGeometry.cotangentBundle

namespace IsLocalRing

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [IsLocalRing R] [Algebra k R]
  {S : Type*} [CommRing S] [IsLocalRing S] [Algebra k S]

/-- For `Y = X` (`φ = id`), `p_x` is the identity of `T*_x X`.
Catalogue: rt-con-natural-projection-cotangent-spaces-along-smooth-closed-subv. -/
theorem cotangentProjection_id :
    cotangentProjection (AlgHom.id k R) Function.surjective_id = LinearMap.id := by
  ext ω
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ ω
  rfl

/-- `p_x` is onto (`Y` closed in `X`).
Catalogue: rt-con-natural-projection-cotangent-spaces-along-smooth-closed-subv. -/
theorem cotangentProjection_surjective (φ : R →ₐ[k] S) (hφ : Function.Surjective φ) :
    Function.Surjective (cotangentProjection φ hφ) := by
  intro ω
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ ω
  obtain ⟨x, rfl⟩ := hφ y
  have hx : x ∈ maximalIdeal R := (mem_maximalIdeal _).2 fun hu =>
    (mem_maximalIdeal _).1 hy (hu.map φ)
  exact ⟨(maximalIdeal R).toCotangent ⟨x, hx⟩, rfl⟩

/-- `p_x(df(x)) = d(f|_Y)(x)` at a `k`-rational point.
Catalogue: rt-con-natural-projection-cotangent-spaces-along-smooth-closed-subv. -/
theorem cotangentProjection_differential (φ : R →ₐ[k] S) (hφ : Function.Surjective φ)
    (hR : Function.Surjective (algebraMap k (ResidueField R)))
    (hS : Function.Surjective (algebraMap k (ResidueField S))) (f : R) :
    cotangentProjection φ hφ (differential hR f) = differential hS (φ f) := by
  have keyR (c : k) : residue R (algebraMap k R c) = algebraMap k (ResidueField R) c := by
    rw [IsScalarTower.algebraMap_apply k R (ResidueField R), ResidueField.algebraMap_eq]
  have keyS (c : k) : residue S (algebraMap k S c) = algebraMap k (ResidueField S) c := by
    rw [IsScalarTower.algebraMap_apply k S (ResidueField S), ResidueField.algebraMap_eq]
  have hcR := Function.surjInv_eq hR (residue R f)
  have hcS := Function.surjInv_eq hS (residue S (φ f))
  have h1 : f - algebraMap k R (Function.surjInv hR (residue R f)) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_sub, keyR, hcR, sub_self]
  have h2 : φ f - algebraMap k S (Function.surjInv hR (residue R f)) ∈ maximalIdeal S := by
    rw [← AlgHom.commutes φ, ← map_sub]
    exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h1
      ((IsLocalHom.of_surjective φ.toRingHom hφ).map_nonunit _ hu)
  have hc : Function.surjInv hR (residue R f) = Function.surjInv hS (residue S (φ f)) := by
    apply (algebraMap k (ResidueField S)).injective
    rw [hcS, ← keyS, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← neg_sub]
    exact neg_mem h2
  simp only [cotangentProjection, differential, cotangentMap, Ideal.mapCotangent_toCotangent]
  congr 2
  rw [map_sub, AlgHom.commutes, hc]

end IsLocalRing
