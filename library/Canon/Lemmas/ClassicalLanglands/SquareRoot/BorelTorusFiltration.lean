/-
The unipotent radical of a Borel subgroup fixes a vector in every representation of the Borel.
-/
import Canon.ClassicalLanglands.BorelTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.ComoduleAction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.UnipotentFiltration
import Canon.Lemmas.Comodule.Exact
import Canon.Lemmas.Hopf.SubgroupPoints

/-!
# Representations of a Borel subgroup and its unipotent radical

Every non-zero representation of a Borel subgroup `B` has a non-zero subrepresentation on which
the unipotent radical `N` of `B` acts trivially. By induction every representation of `B` is a
successive extension of representations of `B / N`.

## Main results

* `FDComod.exists_invariant_subobject`: the subrepresentation, for any reduced group and any
  normal reduced subgroup with unipotent points.
* `HopfAlgebra.BorelTorus.exists_invariant_subobject`: the case of `N` in `B`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u

namespace FDComod

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A tensor whose values at all linear forms on the first factor vanish is zero. -/
theorem eq_zero_of_forall_dual {V C : Type*} [AddCommGroup V] [Module k V] [AddCommGroup C]
    [Module k C] {z : V ⊗[k] C}
    (h : ∀ η : Module.Dual k V, TensorProduct.lid k C (η.rTensor C z) = 0) : z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply, ← h (b.coord i)]
  clear h
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul v c => simp

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsReduced A]
  {C : Type u} [CommRing C] [Algebra k C] [IsReduced C]

/-- A non-zero representation of a reduced affine algebraic group has a non-zero subrepresentation
on which a given normal reduced subgroup with unipotent points acts trivially. -/
theorem exists_invariant_subobject (π : A →ₐ[k] C) (hπ : Function.Surjective π)
    (hu : ∀ g : A →ₐ[k] k, (∀ a, π a = 0 → g a = 0) → HopfAlgebra.IsUnipotentPoint k g)
    (hone : ∀ a, π a = 0 → counit (R := k) a = 0)
    (hmul : ∀ g h : WithConv (A →ₐ[k] k), (∀ a, π a = 0 → g.ofConv a = 0) →
      (∀ a, π a = 0 → h.ofConv a = 0) → ∀ a, π a = 0 → (g * h).ofConv a = 0)
    (hnormal : ∀ g h : WithConv (A →ₐ[k] k), (∀ a, π a = 0 → h.ofConv a = 0) →
      ∀ a, π a = 0 → (g * h * g⁻¹).ofConv a = 0)
    (M : FDComod k A) [Nontrivial M] :
    ∃ (U : FDComod k A) (i : U ⟶ M), Function.Injective (Hom.toLinearMap i) ∧ Nontrivial U ∧
      ∀ u : U, π.toLinearMap.lTensor U (U.coact u) = u ⊗ₜ[k] 1 := by
  classical
  let I : Ideal A := RingHom.ker π.toRingHom
  have hI : ∀ a, a ∈ I ↔ π a = 0 := fun a ↦ RingHom.mem_ker
  have : IsReduced (A ⧸ I) :=
    isReduced_of_injective _ (RingHom.quotientKerEquivOfSurjective (f := π.toRingHom) hπ).injective
  have : IsReduced (A ⧸ (⊥ : Ideal A)) :=
    isReduced_of_injective _ (RingEquiv.quotientBot A).injective
  obtain ⟨n, W, hW0, hWn, -, hB, hN⟩ :=
    M.toRightComodule.exists_invariantFiltration (I := I) (J := ⊥)
      (fun g hg ↦ hu g fun a ha ↦ hg a ((hI a).2 ha)) (fun a ha ↦ hone a ((hI a).1 ha))
      (fun g h hg hh a ha ↦ hmul g h (fun b hb ↦ hg b ((hI b).2 hb))
        (fun b hb ↦ hh b ((hI b).2 hb)) a ((hI a).1 ha))
      (fun g h _ hh ↦ ⟨g⁻¹ * h * g, fun a ha ↦ by
        simpa using hnormal g⁻¹ h (fun b hb ↦ hh b ((hI b).2 hb)) a ((hI a).1 ha), by group⟩)
  have hex : ∃ i, W i ≠ ⊥ := ⟨n, by rw [hWn]; exact top_ne_bot⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h ↦ Nat.find_spec hex (by rw [h, hW0])
  have hne : W (j + 1) ≠ ⊥ := hj ▸ Nat.find_spec hex
  have hbot : W j = ⊥ := not_not.1 (Nat.find_min hex (by omega))
  let Y : Submodule k M := W (j + 1)
  have hmem : ∀ y : Y, M.coact y ∈ LinearMap.range (Y.subtype.rTensor A) := fun y ↦ by
    have h := mem_range_rTensor_subtype_ker A Y.mkQ (w := M.coact y)
      (eq_zero_of_forall_dual fun η ↦ by
        rw [← LinearMap.rTensor_comp_apply]
        exact (Ideal.mem_bot).1 (hB (j + 1) y y.2 (η ∘ₗ Y.mkQ) fun w hw ↦ by
          simp [(Submodule.Quotient.mk_eq_zero Y).2 hw]))
    rwa [Submodule.ker_mkQ] at h
  obtain ⟨r, hr⟩ := Y.subtype.exists_leftInverse_of_injective Y.ker_subtype
  let c : Y →ₗ[k] Y ⊗[k] A := r.rTensor A ∘ₗ M.coact ∘ₗ Y.subtype
  have hc : Y.subtype.rTensor A ∘ₗ c = M.coact ∘ₗ Y.subtype := LinearMap.ext fun y ↦ by
    obtain ⟨z, hz⟩ := hmem y
    simp only [c, LinearMap.comp_apply]
    rw [Submodule.subtype_apply, ← hz]
    refine congrArg _ ?_
    rw [← LinearMap.rTensor_comp_apply, hr, LinearMap.rTensor_id, LinearMap.id_apply]
  refine ⟨ofInjective M Y.subtype Y.injective_subtype c hc,
    ofInjectiveι M Y.subtype Y.injective_subtype c hc, Y.injective_subtype,
    Submodule.nontrivial_iff_ne_bot.2 hne, fun (u : Y) ↦ ?_⟩
  show π.toLinearMap.lTensor Y (c u) = u ⊗ₜ[k] 1
  refine rTensor_injective C Y.injective_subtype ?_
  rw [rTensor_lTensor_apply, show Y.subtype.rTensor A (c u) = M.coact u from
    LinearMap.congr_fun hc u, LinearMap.rTensor_tmul, ← sub_eq_zero]
  refine eq_zero_of_forall_dual fun η ↦ ?_
  have h := (hI _).1 (hN j u u.2 η fun w hw ↦ by
    rw [hbot] at hw
    rw [(Submodule.mem_bot k).1 hw, map_zero])
  rw [map_sub, sub_eq_zero, AlgHom.commutes] at h
  rw [map_sub, map_sub, sub_eq_zero, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    ← Algebra.algebraMap_eq_smul_one]
  refine Eq.trans ?_ h
  have : ∀ z : M ⊗[k] A, TensorProduct.lid k C (η.rTensor C (π.toLinearMap.lTensor M z)) =
      π (TensorProduct.lid k A (η.rTensor A z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp
  exact this _

end FDComod

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The Borel subgroup is a closed subgroup. -/
theorem isHopfIdeal_borel : P.borel.IsHopfIdeal k :=
  P.isBorel.prop.1.1

/-- The Borel subgroup is reduced. -/
theorem isReduced_borel [Algebra.FiniteType k H] : IsReduced (H ⧸ P.borel) :=
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P.borel)
    Ideal.Quotient.mk_surjective
  have : Algebra.Smooth k (H ⧸ P.borel) := P.isBorel.prop.1.2.1
  HopfPoint.isReduced_of_formallySmooth (K := k)

/-- The unipotent radical is reduced. -/
theorem isReduced_radical [Algebra.FiniteType k H] : IsReduced (H ⧸ P.radical) :=
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P.radical)
    Ideal.Quotient.mk_surjective
  have : Algebra.Smooth k (H ⧸ P.radical) := P.isUnipotentRadical.1.2.1.2.1
  HopfPoint.isReduced_of_formallySmooth (K := k)

/-- Every non-zero representation of the Borel subgroup has a non-zero subrepresentation on which
the unipotent radical acts trivially. -/
theorem exists_invariant_subobject [Algebra.FiniteType k H] [P.borel.IsHopfIdeal k]
    (M : FDComod k (H ⧸ P.borel)) [Nontrivial M] :
    ∃ (U : FDComod k (H ⧸ P.borel)) (i : U ⟶ M), Function.Injective (FDComod.Hom.toLinearMap i) ∧
      Nontrivial U ∧ ∀ u : U,
        (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1).toLinearMap.lTensor U (U.coact u) =
          u ⊗ₜ[k] 1 := by
  have := P.isReduced_borel
  have := P.isReduced_radical
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P.borel)
    Ideal.Quotient.mk_surjective
  obtain ⟨hle, ⟨hhopf, -, -⟩, hnor, huni⟩ := P.isUnipotentRadical.1
  let q : H →ₐc[k] H ⧸ P.borel := Bialgebra.Quotient.mkBialgHom P.borel
  let π : H ⧸ P.borel →ₐ[k] H ⧸ P.radical := Ideal.Quotient.factorₐ k hle
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hle
  -- a point of `N` inside `B`, read on `G`
  let up : WithConv (H ⧸ P.borel →ₐ[k] k) →* WithConv (H →ₐ[k] k) :=
    { toFun := fun g ↦ toConv (g.ofConv.comp (q : H →ₐ[k] H ⧸ P.borel))
      map_one' := WithConv.ofConv_injective (AlgHom.ext fun a ↦ by
        simp [q, AlgHom.convOne_apply])
      map_mul' := fun g h ↦
        WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib g h q) }
  have hup : ∀ g : WithConv (H ⧸ P.borel →ₐ[k] k), (∀ a, π a = 0 → g.ofConv a = 0) →
      ∀ a ∈ P.radical, (up g).ofConv a = 0 := fun g hg a ha ↦
    hg _ (Ideal.Quotient.eq_zero_iff_mem.2 ha)
  have hdown : ∀ g : WithConv (H ⧸ P.borel →ₐ[k] k), (∀ a ∈ P.radical, (up g).ofConv a = 0) →
      ∀ a, π a = 0 → g.ofConv a = 0 := fun g hg a ha ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hg a (Ideal.Quotient.eq_zero_iff_mem.1 ha)
  refine FDComod.exists_invariant_subobject π hπ (fun g hg b ↦ ?_) (fun a ha ↦ ?_)
    (fun g h hg hh ↦ hdown _ ?_) (fun g h hh ↦ hdown _ ?_) M
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨n, hn⟩ := huni (up (toConv g)).ofConv (hup (toConv g) hg) b
    refine ⟨n, ?_⟩
    have hcomm : ∀ (m : ℕ) (c : H), (((rightTranslation k g).toLinearMap - 1) ^ m) (q c) =
        q ((((rightTranslation k (up (toConv g)).ofConv).toLinearMap - 1) ^ m) c) := by
      intro m
      induction m with
      | zero => intro c; rfl
      | succ m ih =>
        intro c
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        generalize ((((rightTranslation k (up (toConv g)).ofConv).toLinearMap - 1) ^ m) c) = d
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, AlgHom.toLinearMap_apply]
        congr 1
        simp only [rightTranslation, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          Bialgebra.comulAlgHom_apply]
        rw [← CoalgHomClass.map_comp_comul_apply q]
        induction comul (R := k) d using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y => simp [up]
    simpa [hn, q] using hcomm n b
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    show counit (R := k) a = 0
    exact hhopf.toIsCoideal.counit_eq_zero
      ((Ideal.Quotient.eq_zero_iff_mem (I := P.radical)).1 ha)
  · intro a ha
    rw [map_mul]
    exact HopfPoint.mul_apply_eq_zero P.radical (u := toUnits (up g)) (v := toUnits (up h))
      (hup g hg) (hup h hh) ha
  · intro a ha
    rw [map_mul, map_mul, map_inv]
    exact hnor k (toUnits (up g)) (toUnits (up h))
      (fun b hb ↦ by simp [up, q, Ideal.Quotient.eq_zero_iff_mem.2 hb]) (hup h hh) a ha

end HopfAlgebra.BorelTorus
