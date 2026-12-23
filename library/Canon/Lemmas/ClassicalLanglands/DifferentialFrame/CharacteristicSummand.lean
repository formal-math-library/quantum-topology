/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicPullback

/-!
# Covectors of a summand with fewer coefficients

Let a module `M` over the operators with coefficients in `R` be a summand of a module `N` with
coefficients in a finitely generated algebra `B` over `R`.  For suitable filtrations the graded
module of `N` is mapped onto the graded module of `M`.  So there are points of the characteristic
variety of `N` over every point of the one of `M`, and they have values in the same field if it is
algebraically closed.

## Main results

* `Module.exists_ringHom_comp_eq_of_surjective`: points of the support over points of the support of
  a quotient.
* `DifferentialFrame.IsCharacteristic.exists_comp_eq`: the covectors of a summand.
-/

noncomputable section

open MvPolynomial TensorProduct

/-- **Points over the points of a quotient.**  A module over a finitely generated `T`-algebra `T'`
is mapped onto a finitely generated `T`-module.  Then a point of the support of the latter with
values in an algebraically closed field comes from a point of the support of the former. -/
theorem Module.exists_ringHom_comp_eq_of_surjective {T T' L L' K : Type*} [CommRing T]
    [CommRing T'] [Algebra T T'] [Algebra.FiniteType T T'] [AddCommGroup L] [Module T L]
    [Module.Finite T L] [AddCommGroup L'] [Module T' L'] (f : L' →+ L)
    (hf : ∀ (t : T) y, f (algebraMap T T' t • y) = t • f y) (hs : Function.Surjective f)
    [Field K] [IsAlgClosed K] (θ : T →+* K) (hθ : Module.annihilator T L ≤ RingHom.ker θ) :
    ∃ θ' : T' →+* K, θ'.comp (algebraMap T T') = θ ∧ Module.annihilator T' L' ≤ RingHom.ker θ' := by
  let _ := θ.toAlgebra
  obtain ⟨φ, hφ⟩ := Module.exists_linearMap_ne_zero_of_mem_support (S := T) (G := L)
    (⊥ : PrimeSpectrum K) (by rw [Module.support_eq_zeroLocus]; exact hθ)
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  obtain ⟨y, rfl⟩ := hs x
  let J := Module.annihilator T' L'
  let _ : Module (T' ⧸ J) L' := Module.quotientAnnihilator
  have hJ : ∀ (t : T') (z : L'), (Ideal.Quotient.mk J t) • z = t • z := fun t z => rfl
  -- the fibre of the quotient by the annihilator is not zero
  let g : T' ⧸ J →ₗ[T] (⊥ : PrimeSpectrum K).asIdeal.ResidueField :=
    { toFun := fun s => φ (f (s • y))
      map_add' := fun s s' => by rw [add_smul, map_add, map_add]
      map_smul' := fun t s => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
        have h : t • Ideal.Quotient.mk J s = Ideal.Quotient.mk J (algebraMap T T' t * s) := by
          rw [map_mul, Algebra.smul_def]
          rfl
        rw [h, hJ, mul_smul, hf, map_smul, hJ, RingHom.id_apply] }
  let h := (TensorProduct.isBaseChange T (T' ⧸ J) K).lift g
  have h1 : h 1 ≠ 0 := by
    refine ne_of_eq_of_ne ((TensorProduct.isBaseChange T (T' ⧸ J) K).lift_eq g 1) ?_
    show φ (f ((1 : T' ⧸ J) • y)) ≠ 0
    rwa [one_smul]
  have : Nontrivial (K ⊗[T] (T' ⧸ J)) := ⟨1, 0, fun h0 => h1 (by rw [h0, map_zero])⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[T] (T' ⧸ J))
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K ((K ⊗[T] (T' ⧸ J)) ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId K ((K ⊗[T] (T' ⧸ J)) ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let s : K ⊗[T] (T' ⧸ J) →ₐ[K] K := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)
  let s' : T' ⧸ J →ₐ[T] K := (s.restrictScalars T).comp Algebra.TensorProduct.includeRight
  refine ⟨s'.toRingHom.comp (Ideal.Quotient.mk J), RingHom.ext fun t => s'.commutes t,
    fun j hj => ?_⟩
  show s' (Ideal.Quotient.mk J j) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hj, map_zero]

namespace DifferentialFrame

variable {R B D E M N : Type*} [CommRing R] [CommRing B] [Algebra R B] [Ring D] [Ring E] {n : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame B E n} [AddCommGroup M] [Module D M]
  [AddCommGroup N] [Module E N] {φ : D →+* E}
  (hφ : ∀ r, φ (Φ.coeff r) = Ψ.coeff (algebraMap R B r)) (hφ' : ∀ i, φ (Φ.op i) = Ψ.op i)

include hφ hφ'

private theorem map_nf_algebraMap (s : MvPolynomial (Fin n) R) :
    φ (Φ.nf s) = Ψ.nf (MvPolynomial.map (algebraMap R B) s) := by
  induction s using MvPolynomial.induction_on with
  | C a => rw [nf_C, hφ, map_C, nf_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [nf_mul_X, map_mul, hp, hφ', map_mul, map_X, nf_mul_X]

private theorem map_mem_orderLT {j : ℕ} {P : D} (hP : P ∈ Φ.orderLT j) : φ P ∈ Ψ.orderLT j := by
  obtain ⟨s, hs, rfl⟩ := hP
  refine (map_nf_algebraMap hφ hφ' s).symm ▸ Ψ.nf_mem_orderLT (mem_polyLT.2 fun α hα =>
    mem_polyLT.1 hs α fun h => hα ?_)
  rw [coeff_map, h, map_zero]

/-- The map of graded modules of an additive map that is linear over the smaller ring. -/
private theorem exists_grMap (G : Φ.Filtration M) (H : Ψ.Filtration N) {π : N →+ M}
    (hπ : ∀ (P : D) y, π (φ P • y) = P • π y) (h : ∀ j, ∀ y ∈ H.level j, π y ∈ G.level j) :
    ∃ f : H.Gr →+ G.Gr, (∀ j y, f (H.cls j y) = G.cls j ⟨π y, h _ _ y.2⟩) ∧
      ∀ (s : MvPolynomial (Fin n) R) y, f (MvPolynomial.map (algebraMap R B) s • y) = s • f y := by
  let f : H.Gr →+ G.Gr := DirectSum.toAddMonoid fun j =>
    QuotientAddGroup.lift _
      ((G.cls j).comp (AddMonoidHom.mk' (fun x : H.level (j + 1) =>
        (⟨π x, h _ _ x.2⟩ : G.level (j + 1))) fun x y => Subtype.ext (map_add π (x : N) y)))
      fun x hx => (G.cls_eq_zero_iff _).2 (h _ _ (AddSubgroup.mem_addSubgroupOf.1 hx))
  have hf : ∀ j y, f (H.cls j y) = G.cls j ⟨π y, h _ _ y.2⟩ := fun j y =>
    DirectSum.toAddMonoid_of _ _ _
  refine ⟨f, hf, fun s y => ?_⟩
  induction y using H.gr_induction with
  | zero => simp only [smul_zero, map_zero]
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]
  | cls j x =>
    induction s using MvPolynomial.induction_on' with
    | monomial α c =>
      rw [map_monomial, hf, G.monomial_smul_cls, H.monomial_smul_cls, hf]
      have h1 := map_nf_algebraMap hφ hφ' (monomial α c)
      rw [map_monomial] at h1
      exact G.cls_congr rfl ((congrArg (fun P => π (P • (x : N))) h1).symm.trans (hπ _ _))
    | add p q hp hq => simp only [add_smul, map_add, hp, hq]

variable {ι : M →+ N} (hι : ∀ (P : D) x, ι (P • x) = φ P • ι x) {π : N →+ M} {ρ : B → R}
  (hρ : ∀ b x, π (Ψ.coeff b • ι x) = Φ.coeff (ρ b) • x)

include hι hρ

/-- The projections of the values of an operator are values of an operator of the same order. -/
private theorem exists_smul_eq {j : ℕ} {P : E} (hP : P ∈ Ψ.orderLT j) :
    ∃ Q ∈ Φ.orderLT j, ∀ x, π (P • ι x) = Q • x := by
  obtain ⟨s, hs, rfl⟩ := hP
  refine polyLT_induction (P := fun s => ∃ Q ∈ Φ.orderLT j, ∀ x, π (Ψ.nf s • ι x) = Q • x)
    ⟨0, zero_mem _, by simp⟩ ?_ (fun α b hα => ?_) hs
  · rintro s t ⟨Q, hQ, h⟩ ⟨Q', hQ', h'⟩
    exact ⟨Q + Q', add_mem hQ hQ', fun x => by simp only [map_add, add_smul, h, h']⟩
  · refine ⟨_, Φ.nf_mem_orderLT (monomial_mem_polyLT (ρ b) hα), fun x => ?_⟩
    have h1 := map_nf_algebraMap hφ hφ' (monomial α 1)
    rw [map_monomial, nf_monomial, nf_monomial, map_one, map_one, map_one, one_mul, one_mul] at h1
    rw [nf_monomial, nf_monomial, ← h1, mul_smul, ← hι, hρ, mul_smul]

variable (hπ : ∀ (P : D) y, π (φ P • y) = P • π y) (hπι : ∀ x, π (ι x) = x)

include hπ hπι

/-- Good filtrations of a finitely generated submodule of `M` and of the submodule of `N` that it
generates: the steps of the latter are projected onto the steps of the former. -/
private theorem exists_filtrations (S : Submodule D M) [Module.Finite D S] :
    ∃ (G : Φ.Filtration S) (T : Submodule E N) (H : Ψ.Filtration T) (π' : T →+ S),
      G.IsGood ∧ H.IsGood ∧ (∀ (P : D) (y : T), π' (φ P • y) = P • π' y) ∧
        ∀ j, (H.level j).map π' = G.level j := by
  classical
  obtain ⟨W, hW⟩ := (Module.Finite.fg_top : (⊤ : Submodule D S).FG)
  let V : Finset N := W.image fun w : S => ι (w : M)
  let T := Submodule.span E (V : Set N)
  let V' : Finset T := V.preimage Subtype.val Subtype.val_injective.injOn
  have hV' : Submodule.span E (V' : Set T) = ⊤ := by
    rw [Finset.coe_preimage]
    exact Submodule.span_span_coe_preimage
  have hS : ∀ y : T, π y ∈ S.toAddSubgroup := by
    rintro ⟨y, hy⟩
    induction hy using Submodule.closure_induction with
    | zero => exact (map_zero π).symm ▸ zero_mem _
    | add x y _ _ hx hy => exact (map_add π x y).symm ▸ add_mem hx hy
    | smul_mem P g hg =>
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨d, hd⟩ := Ψ.exists_mem_orderLT P
      obtain ⟨Q, -, hQ⟩ := exists_smul_eq hφ hφ' hι hρ hd
      exact (hQ w).symm ▸ S.smul_mem Q w.2
  let π' : T →+ S := (π.comp T.subtype.toAddMonoidHom).codRestrict S.toAddSubgroup hS
  refine ⟨Φ.spanFiltration (W : Set S) hW, T, Ψ.spanFiltration (V' : Set T) hV', π',
    spanFiltration_isGood W hW, spanFiltration_isGood V' hV', fun P y => Subtype.ext (hπ P y),
    fun j => le_antisymm ?_ ?_⟩
  · refine AddSubgroup.map_le_iff_le_comap.2 ((AddSubgroup.closure_le _).2 ?_)
    rintro _ ⟨P, hP, g, hg, rfl⟩
    obtain ⟨w, hw, h⟩ := Finset.mem_image.1 (Finset.mem_preimage.1 hg)
    obtain ⟨Q, hQ, h'⟩ := exists_smul_eq hφ hφ' hι hρ hP
    exact AddSubgroup.subset_closure ⟨Q, hQ, w, hw, Subtype.ext
      ((congrArg (fun z => π (P • z)) h).symm.trans (h' w))⟩
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨Q, hQ, w, hw, rfl⟩
    have hw' : ι (w : M) ∈ V := Finset.mem_image_of_mem (fun w : S => ι (w : M)) hw
    exact ⟨φ Q • ⟨ι w, Submodule.subset_span hw'⟩, AddSubgroup.subset_closure
      ⟨φ Q, map_mem_orderLT hφ hφ' hQ, _, Finset.mem_preimage.2 hw', rfl⟩,
      Subtype.ext ((hπ Q (ι w)).trans (congrArg (Q • ·) (hπι w)))⟩

omit hφ hφ' hι hρ hπ hπι in
/-- **The covectors of a summand with fewer coefficients.**  The module `M` over the operators with
coefficients in `R` is a summand of `N`, which has coefficients in `B`, and the multiples `b x` of
elements of `M` are projected to multiples of `x`.  Then the covectors of `M` are covectors of
`N`. -/
theorem IsCharacteristic.exists_comp_eq [Algebra.FiniteType R B] (φ : D →+* E)
    (hφ : ∀ r, φ (Φ.coeff r) = Ψ.coeff (algebraMap R B r)) (hφ' : ∀ i, φ (Φ.op i) = Ψ.op i)
    (ι : M →+ N) (hι : ∀ (P : D) x, ι (P • x) = φ P • ι x) (π : N →+ M)
    (hπ : ∀ (P : D) y, π (φ P • y) = P • π y) (hπι : ∀ x, π (ι x) = x) (ρ : B → R)
    (hρ : ∀ b x, π (Ψ.coeff b • ι x) = Φ.coeff (ρ b) • x) {K : Type*} [Field K] [IsAlgClosed K]
    {q : R →+* K} {η : Fin n → K} (h : Φ.IsCharacteristic M q η) :
    ∃ q' : B →+* K, q'.comp (algebraMap R B) = q ∧ Ψ.IsCharacteristic N q' η := by
  obtain ⟨S, G₀, hG₀, hP⟩ := h
  have := hG₀.finite
  obtain ⟨G, T, H, π', hG, hH, hπ', hlevel⟩ := exists_filtrations hφ hφ' hι hρ hπ hπι S
  obtain ⟨f, hf, hfs⟩ := exists_grMap hφ hφ' G H hπ' fun j y hy => hlevel j ▸ ⟨y, hy, rfl⟩
  have hsurj : Function.Surjective f := fun z => by
    induction z using G.gr_induction with
    | zero => exact ⟨0, map_zero f⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add f a b⟩
    | cls j x =>
      obtain ⟨y, hy, h⟩ := (hlevel (j + 1)).ge x.2
      exact ⟨H.cls j ⟨y, hy⟩, (hf j _).trans (G.cls_congr rfl h)⟩
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  let _ : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) B) := algebraMvPolynomial
  have : IsScalarTower R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) B) :=
    .of_algebraMap_eq fun r => (map_C (algebraMap R B) r).symm
  have : Algebra.FiniteType (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) B) :=
    .of_restrictScalars_finiteType R _ _
  obtain ⟨θ, hθ, hker⟩ := Module.exists_ringHom_comp_eq_of_surjective f hfs hsurj (eval₂Hom q η)
    (hG.annihilator_le hG₀ hP)
  have hθs : ∀ s, θ (MvPolynomial.map (algebraMap R B) s) = eval₂Hom q η s := RingHom.congr_fun hθ
  have hθ' : eval₂Hom (θ.comp C) η = θ := by
    refine MvPolynomial.ringHom_ext (fun b => by simp) fun i => ?_
    simpa using (hθs (X i)).symm
  refine ⟨θ.comp C, RingHom.ext fun r => ?_, T, H, hH, ?_⟩
  · simpa using hθs (C r)
  · rw [hθ']
    exact hker

end DifferentialFrame

end
