/-
The probability of success of one attempt in a forced measurement.
-/
import Canon.Lemmas.Anyon.DualDimension
import Canon.Lemmas.Anyon.TeleportValues

/-!
# One attempt of a forced measurement

After the outcome `e` of `B C` the pair of charges `A B` is found in the vacuum with probability
`d_e / d²` when `a* ⊗ a` has no multiplicities. Then forced measurement has the tail bound
`(1 - d⁻²)^N` and a mean number of attempts of at most `d²`.

## Main results

* `Anyon.wanted_expectation`: the weight `N_e d_e / d²` of the outcome `e` in the wanted state.
* `Anyon.Settled.outcomeProbability_vacuum`: the probability of success of one attempt.
* `Anyon.notHaltedWeight_forcedMeasurement_le`: the tail bound.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (atFirst pairFirst)

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The trace of a charge projection is the multiplicity times the dimension of the charge. -/
theorem fpTrace_chargeProj (e : SimpleClass C) (X : C) :
    fpTrace X (chargeProj e X) =
      (Module.finrank ℂ (e.out ⟶ X) : ℂ) * (FPdim e.out : ℂ) := by
  obtain ⟨hv, -, -⟩ := (exists_orthonormal_hom e.out X).choose_spec
  rw [chargeProj_eq_sum]
  refine (map_sum (fpTrace X) _ _).trans ?_
  rw [Finset.sum_congr rfl fun i _ => fpTrace_comp_comm _ _]
  refine (Finset.sum_congr rfl fun i _ => show fpTrace e.out
      ((exists_orthonormal_hom e.out X).choose i ≫
        dagger ((exists_orthonormal_hom e.out X).choose i)) = (FPdim e.out : ℂ) by
    rw [hv, if_pos rfl, fpTrace_id]).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The dimension of a unitary dual of a simple object is at least `1`. -/
theorem UnitaryDual.one_le_dim {a : C} [Simple a] (p : UnitaryDual a) : 1 ≤ p.dim := by
  rw [p.dim_eq_fpDim]
  exact FrobeniusPerron.one_le_FPdim ℂ a (Simple.not_isZero a)

variable {a : C} [Simple a] (p : UnitaryDual a)

/-- The other pairing of a unitary dual, of `a*` with `a`. -/
@[instance_reducible] noncomputable def UnitaryDual.dualPairing : ExactPairing p.dual a :=
  letI := p.exactPairing
  daggerExactPairing a p.dual

/-- The contraction of an endomorphism of `a* ⊗ a` with the loop of `a` on the left. -/
noncomputable def contractLeft (P : p.dual ⊗ a ⟶ p.dual ⊗ a) : a ⟶ a :=
  (λ_ a).inv ≫ p.coev ▷ a ≫ (α_ a p.dual a).hom ≫ a ◁ P ≫ (α_ a p.dual a).inv ≫
    dagger p.coev ▷ a ≫ (λ_ a).hom

/-- The trace of an endomorphism of `a* ⊗ a` is the scalar of its contraction times `d`. -/
theorem fpTrace_eq_endScalar_contractLeft (P : p.dual ⊗ a ⟶ p.dual ⊗ a) :
    fpTrace (p.dual ⊗ a) P = endScalar ℂ (contractLeft p P) * (p.dim : ℂ) := by
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hunit : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  let _ := p.exactPairing
  let _ := p.dualPairing
  have : Simple p.dual := IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  have scalar : ∀ {x x' : C} [Simple x] (q : ExactPairing x x'),
      rightTr q (𝟙 x) = leftTr q (𝟙 x) → rightTr q = leftTr q := fun {x x'} _ q h => by
    refine LinearMap.ext fun f => ?_
    obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ x) f
    rw [← hc]
    change rightTr q (c • 𝟙 x : End x) = leftTr q (c • 𝟙 x : End x)
    rw [map_smul, map_smul]
    exact congrArg (c • ·) h
  have hd : p.coev' ≫ dagger p.coev' = (p.dim : ℂ) • 𝟙 (𝟙_ C) := by
    rw [← p.balanced, p.coev_comp_dagger]
  have hp : rightTr p.exactPairing = leftTr p.exactPairing := scalar _ (by
    refine smul_id_injective ℂ hunit ?_
    beta_reduce
    rw [rightTr_smul_id, leftTr_smul_id]
    change p.coev ≫ (𝟙 a) ▷ p.dual ≫ dagger p.coev =
      dagger (dagger p.coev') ≫ p.dual ◁ (𝟙 a) ≫ dagger p.coev'
    rw [dagger_dagger, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, p.balanced])
  have hq : rightTr p.dualPairing = leftTr p.dualPairing := scalar _ (by
    refine smul_id_injective ℂ hunit ?_
    beta_reduce
    rw [rightTr_smul_id, leftTr_smul_id]
    change dagger (dagger p.coev') ≫ (𝟙 p.dual) ▷ a ≫ dagger (dagger (dagger p.coev')) =
      dagger (dagger p.coev) ≫ a ◁ (𝟙 p.dual) ≫ dagger p.coev
    simp only [dagger_dagger, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      p.balanced])
  let t : ExactPairing (p.dual ⊗ a) (p.dual ⊗ a) :=
    @ExactPairing.tensor C _ _ p.dual a a p.dual p.dualPairing p.exactPairing
  have ht := rightTr_tensor_eq_leftTr_tensor p.dualPairing p.exactPairing hq hp
  obtain ⟨Z₀, t₀, hR, hL⟩ := exists_exactPairing_trace_eq_fpTrace (p.dual ⊗ a)
  have hfp : leftTr t = fpTrace (p.dual ⊗ a) :=
    ht.symm.trans (rightTr_eq_fpTrace_of_rightTr_eq_leftTr t₀ hR hL t ht)
  have c2 : dagger (ε_ (p.dual ⊗ a) (p.dual ⊗ a)) ≫ (p.dual ⊗ a) ◁ P ≫
      ε_ (p.dual ⊗ a) (p.dual ⊗ a) =
      dagger (ε_ a p.dual) ≫ p.dual ◁ contractLeft p P ≫ ε_ a p.dual := by
    have he : contractLeft p P = (λ_ a).inv ≫ dagger (ε_ p.dual a) ▷ a ≫ (α_ a p.dual a).hom ≫
        a ◁ P ≫ (α_ a p.dual a).inv ≫ ε_ p.dual a ▷ a ≫ (λ_ a).hom := by
      change _ = (λ_ a).inv ≫ dagger (dagger p.coev) ▷ a ≫ (α_ a p.dual a).hom ≫ a ◁ P ≫
        (α_ a p.dual a).inv ≫ dagger p.coev ▷ a ≫ (λ_ a).hom
      rw [dagger_dagger]
      rfl
    rw [he, dagger_tensor_evaluation, ExactPairing.tensor_evaluation]
    monoidal
  refine smul_id_injective ℂ hunit ?_
  beta_reduce
  rw [← hfp, leftTr_smul_id]
  refine c2.trans ?_
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ a)
    (contractLeft p P)
  rw [← hc, endScalar_smul_id (k := ℂ) (id_nonzero a)]
  change dagger (dagger p.coev') ≫ p.dual ◁ (c • 𝟙 a) ≫ dagger p.coev' = _
  rw [dagger_dagger, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, hd, smul_smul]

/-- The wanted state on the three anyons. -/
noncomputable abbrev wanted : a ⟶ a ⊗ (p.dual ⊗ a) := pairFirst p.unitPair a

/-- The wanted state has weight `N_e d_e / d²` on the outcome `e` of `B C`. -/
theorem wanted_expectation (e : SimpleClass C) :
    wanted p ≫ a ◁ chargeProj e (p.dual ⊗ a) ≫ dagger (wanted p) =
      (((Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) : ℝ) * FPdim e.out / p.dim ^ 2 : ℝ) : ℂ) •
        𝟙 a := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ a)
    (contractLeft p (chargeProj e (p.dual ⊗ a)))
  have h := fpTrace_eq_endScalar_contractLeft p (chargeProj e (p.dual ⊗ a))
  rw [← hc, endScalar_smul_id (k := ℂ) (id_nonzero a), fpTrace_chargeProj] at h
  have hw : wanted p ≫ a ◁ chargeProj e (p.dual ⊗ a) ≫ dagger (wanted p) =
      ((p.dim⁻¹ : ℝ) : ℂ) • contractLeft p (chargeProj e (p.dual ⊗ a)) := by
    simp only [wanted, pairFirst, UnitaryDual.unitPair, dagger_comp,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_leftUnitor_inv, dagger_smul, Complex.conj_ofReal,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
      contractLeft, Category.assoc, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt p.dim_pos.le]
  have hd : (p.dim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.dim_pos.ne'
  rw [hw, ← hc, smul_smul]
  congr 1
  push_cast
  field_simp
  linear_combination -h

omit [Simple a] in
/-- When the charge `e` occurs at most once in `X`, its projection factors through it. -/
theorem chargeProj_eq_of_finrank_le_one (e : SimpleClass C) (X : C)
    (he : Module.finrank ℂ (e.out ⟶ X) ≤ 1) :
    ∃ v : e.out ⟶ X, chargeProj e X = dagger v ≫ v := by
  rcases Nat.lt_or_ge (Module.finrank ℂ (e.out ⟶ X)) 1 with h | h
  · refine ⟨0, ?_⟩
    rw [chargeProj_eq_sum, Limits.comp_zero]
    exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
  · refine ⟨(exists_orthonormal_hom e.out X).choose ⟨0, h⟩, ?_⟩
    rw [chargeProj_eq_sum]
    exact Finset.sum_eq_single _ (fun i _ hi => absurd (Fin.ext (by omega)) hi)
      (fun h => absurd (Finset.mem_univ _) h)

/-- With `N_e ≤ 1` the morphisms `a ⟶ a ⊗ e` are the multiples of any one that is not zero. -/
theorem exists_smul_eq_of_finrank_le_one {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) {g g' : a ⟶ a ⊗ e.out} (hg : g ≠ 0) :
    ∃ c : ℂ, g' = c • g := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : Module.Finite ℂ (e.out ⟶ p.dual ⊗ a) := IsLocallyFinite.finite_hom (k := ℂ) _ _
  let _ := p.exactPairing
  let T := (tensorLeftHomEquiv a a p.dual e.out).symm
  have hT : ∀ (c : ℂ) (h : a ⟶ a ⊗ e.out), T (c • h) = c • T h := fun c h => by
    simp [T, tensorLeftHomEquiv, MonoidalLinear.whiskerLeft_smul]
  have h0 : T 0 = 0 := by simpa using hT 0 0
  have hne : dagger (T g) ≠ 0 := fun h => hg (T.injective (by
    rw [h0, ← dagger_dagger (T g), h, map_zero]))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (dagger (T g)) hne).1
    (le_antisymm he (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hne⟩)) (dagger (T g'))
  refine ⟨starRingEnd ℂ c, T.injective ?_⟩
  rw [hT, ← dagger_dagger (T g'), ← hc, dagger_smul, dagger_dagger]

/-- In the image of the outcome `e` of `B C` there is one state up to a factor. -/
theorem exists_eq_smul_wanted {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) {f : a ⟶ a ⊗ (p.dual ⊗ a)}
    (hf : f ≫ a ◁ chargeProj e (p.dual ⊗ a) = f) (hne : f ≠ 0) :
    ∃ c : ℂ, f = c • (wanted p ≫ a ◁ chargeProj e (p.dual ⊗ a)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨v, hv⟩ := chargeProj_eq_of_finrank_le_one e _ he
  have hf' : (f ≫ a ◁ dagger v) ≫ a ◁ v = f := by
    rwa [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← hv]
  have hw : (wanted p ≫ a ◁ dagger v) ≫ a ◁ v = wanted p ≫ a ◁ chargeProj e (p.dual ⊗ a) := by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← hv]
  have hgne : wanted p ≫ a ◁ dagger v ≠ 0 := by
    intro h0
    have hz : wanted p ≫ a ◁ chargeProj e (p.dual ⊗ a) = 0 := by
      rw [← hw, h0, Limits.zero_comp]
    have h := wanted_expectation p e
    rw [← Category.assoc, hz, Limits.zero_comp] at h
    have h1 := smul_id_injective ℂ (id_nonzero a) ((zero_smul ℂ (𝟙 a)).trans h)
    rw [eq_comm, Complex.ofReal_eq_zero, div_eq_zero_iff, mul_eq_zero, Nat.cast_eq_zero] at h1
    rcases h1 with (h1 | h1) | h1
    · have hX : ∀ w : e.out ⟶ p.dual ⊗ a, w = 0 := fun w => by
        have : Module.Finite ℂ (e.out ⟶ p.dual ⊗ a) := IsLocallyFinite.finite_hom (k := ℂ) _ _
        exact Subsingleton.elim (h := Module.finrank_zero_iff.1 h1) _ _
      exact hne (by rw [← hf', hX v, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero])
    · exact (FPdim_out_pos e).ne' h1
    · exact pow_ne_zero 2 p.dim_pos.ne' h1
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_le_one p he (g' := f ≫ a ◁ dagger v) hgne
  exact ⟨c, by rw [← hf', hc, Linear.smul_comp, hw]⟩

variable {t y : C}

/-- A state left by the outcome `e` of `B C`: the state `ψ` carried by a morphism of the three
anyons in the image of the projection onto `e`. -/
def Settled (ψ : t ⟶ y ⊗ a) (e : SimpleClass C) (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) : Prop :=
  ∃ f : a ⟶ a ⊗ (p.dual ⊗ a), f ≫ a ◁ chargeProj e (p.dual ⊗ a) = f ∧ φ = ψ ≫ y ◁ f

/-- The state before teleportation is settled at the vacuum. -/
theorem settled_teleportState_false (ψ : t ⟶ y ⊗ a) :
    Settled p ψ (SimpleClass.unit ℂ C) (teleportState p false ψ) := by
  refine ⟨(ρ_ a).inv ≫ a ◁ p.unitPair', ?_, rfl⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  have h : p.unitPair' ≫ chargeProj (SimpleClass.unit ℂ C) (p.dual ⊗ a) = p.unitPair' :=
    (cancel_epi e.hom).1 (by rw [← Category.assoc, comp_chargeProj])
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h]

variable {ψ : t ⟶ y ⊗ a}

/-- Two further measurements keep a state settled, at the last outcome of `B C`. -/
theorem Settled.step {e : SimpleClass C} {φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))}
    (h : Settled p ψ e φ) (k : ℂ) (f e' : SimpleClass C) :
    Settled p ψ e' (k • teleportPairProj p false e' (teleportPairProj p true f φ)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨g, -, rfl⟩ := h
  refine ⟨k • (g ≫ atFirst (chargeProj f (a ⊗ p.dual)) a ≫ a ◁ chargeProj e' (p.dual ⊗ a)),
    ?_, ?_⟩
  · simp only [Linear.smul_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      chargeProj_comp_self]
  · simp only [teleportPairProj, atFirst, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      Category.assoc, MonoidalCategory.whiskerLeft_comp]

variable [Simple t]

omit [Simple a] in
/-- A state carried by an isometry up to a factor keeps its norm up to that factor. -/
theorem stateNormSq_carried {X : C} (ψ : t ⟶ y ⊗ a) (g : a ⟶ X) {r : ℝ}
    (hg : g ≫ dagger g = (r : ℂ) • 𝟙 a) :
    stateNormSq (ψ ≫ y ◁ g) = r * stateNormSq ψ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  refine stateNormSq_eq_of_comp_dagger ?_
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, Category.assoc,
    ← Category.assoc (y ◁ g), ← MonoidalCategory.whiskerLeft_comp, hg,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, comp_dagger_self_eq_stateNormSq, smul_smul,
    Complex.ofReal_mul]

/-- In a settled state the weight of the vacuum outcome of `A B` is `d_e / d²` of the whole, and
at least `1 / d²` of it. -/
theorem Settled.stateNormSq_vacuum (hm : ∀ e : SimpleClass C,
      Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1)
    {e : SimpleClass C} {φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))} (h : Settled p ψ e φ) :
    stateNormSq (teleportPairProj p true (SimpleClass.unit ℂ C) φ) =
      FPdim e.out / p.dim ^ 2 * stateNormSq φ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨f, hf, rfl⟩ := h
  by_cases hne : f = 0
  · subst hne
    have h0 : ψ ≫ y ◁ (0 : a ⟶ a ⊗ (p.dual ⊗ a)) = 0 := by
      rw [MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
    rw [h0]
    simp [teleportPairProj, (stateNormSq_eq_zero_iff (0 : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)))).2 rfl]
  have hn : (Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) : ℝ) = 1 := by
    have : Module.Finite ℂ (e.out ⟶ p.dual ⊗ a) := IsLocallyFinite.finite_hom (k := ℂ) _ _
    obtain ⟨v, hv⟩ := chargeProj_eq_of_finrank_le_one e _ (hm e)
    have hv0 : v ≠ 0 := fun h0 => hne (by
      rw [← hf, hv, h0, Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero])
    exact_mod_cast le_antisymm (hm e) (Module.finrank_pos_iff_exists_ne_zero.2 ⟨v, hv0⟩)
  obtain ⟨c, rfl⟩ := exists_eq_smul_wanted p (hm e) hf hne
  set r : ℝ := FPdim e.out / p.dim ^ 2
  set g := wanted p ≫ a ◁ chargeProj e (p.dual ⊗ a) with hgdef
  have hgw : g ≫ dagger (wanted p) = (r : ℂ) • 𝟙 a := by
    rw [hgdef, Category.assoc, wanted_expectation, hn, one_mul]
  have hgg : g ≫ dagger g = (r : ℂ) • 𝟙 a := by
    rw [hgdef, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, dagger_chargeProj,
      Category.assoc, ← Category.assoc (a ◁ _), ← MonoidalCategory.whiskerLeft_comp,
      chargeProj_comp_self, wanted_expectation, hn, one_mul]
  have hv : teleportPairProj p true (SimpleClass.unit ℂ C) (ψ ≫ y ◁ (c • g)) =
      ψ ≫ y ◁ ((c * r) • wanted p) := by
    change (ψ ≫ y ◁ (c • g)) ≫ y ◁ atFirst (chargeProj _ (a ⊗ p.dual)) a = _
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, atFirst_chargeProj_unit p,
      Linear.smul_comp, ← Category.assoc g, hgw, Linear.smul_comp, Category.id_comp, smul_smul]
  have n1 : ∀ (k : ℂ) {X : C} (w : a ⟶ X) {s : ℝ}, w ≫ dagger w = (s : ℂ) • 𝟙 a →
      (k • w) ≫ dagger (k • w) = ((‖k‖ ^ 2 * s : ℝ) : ℂ) • 𝟙 a := fun k X w s hw => by
    rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, hw, smul_smul, smul_smul,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  have hw1 : wanted p ≫ dagger (wanted p) = ((1 : ℝ) : ℂ) • 𝟙 a := by
    rw [pairFirst_isometry p.unitPair_isometry, Complex.ofReal_one, one_smul]
  rw [hv, stateNormSq_carried ψ _ (n1 _ _ hw1), stateNormSq_carried ψ _ (n1 _ _ hgg), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_one]
  ring

/-- The squared norms after the outcomes of one measurement add up. -/
theorem sum_stateNormSq_teleportPairProj [Fintype (SimpleClass C)] (b : Bool)
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    ∑ c, stateNormSq (teleportPairProj p b c φ) = stateNormSq φ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have hsum : ∑ c, teleportPairProj p b c φ = φ := by
    cases b <;> simp only [teleportPairProj, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← CategoryTheory.whiskerLeft_sum, ← CategoryTheory.sum_whiskerRight, sum_chargeProj,
      id_whiskerRight, Category.id_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  simp only [← re_stateInner_teleportPairProj p b, stateInner, ← Complex.re_sum]
  rw [← daggerInner_sum_left, hsum]
  rfl

omit [DaggerCategory C] [IsCStarFusion C] in
/-- After an attempt and an outcome of `B C` the protocol is as at the start. -/
theorem forcedMeasurement_afterFirst (f e : SimpleClass C) :
    ((forcedMeasurement C).afterFirst f).afterFirst e = forcedMeasurement C := by
  simp only [forcedMeasurement, AdaptiveProtocol.afterFirst, AdaptiveProtocol.mk.injEq]
  funext h
  cases h with
  | nil => simp
  | cons o h =>
    have : (f :: e :: o :: h).length % 2 = (o :: h).length % 2 := by
      simp only [List.length_cons]; omega
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons, this]

variable (hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1)

include hm in
/-- The weight of `N` failed attempts from a settled state is at most `(1 - d⁻²)^N` of it. -/
theorem notHaltedWeight_forcedMeasurement_le [Fintype (SimpleClass C)] :
    ∀ (N : ℕ) (e : SimpleClass C) (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))), Settled p ψ e φ →
      AdaptiveProtocol.notHaltedWeight stateNormSq (teleportPairProj p) (forcedMeasurement C)
        (2 * N) φ ≤ (1 - 1 / p.dim ^ 2) ^ N * stateNormSq φ
  | 0, _, φ, _ => by
    simp [AdaptiveProtocol.notHaltedWeight, AdaptiveProtocol.applyHistory, forcedMeasurement]
  | N + 1, e, φ, hφ => by
    classical
    have h0 : stateNormSq (0 : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) = 0 :=
      (stateNormSq_eq_zero_iff _).2 rfl
    set z₀ := SimpleClass.unit ℂ C
    set r : ℝ := 1 - 1 / p.dim ^ 2
    have hr : 0 ≤ r := sub_nonneg.2 ((div_le_one (pow_pos p.dim_pos 2)).2
      (one_le_pow₀ p.one_le_dim))
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
      AdaptiveProtocol.notHaltedWeight_succ h0,
      show (forcedMeasurement C).next [] = some true by simp [forcedMeasurement],
      Option.elim_some]
    have hterm : ∀ f, AdaptiveProtocol.notHaltedWeight stateNormSq (teleportPairProj p)
        ((forcedMeasurement C).afterFirst f) (2 * N + 1) (teleportPairProj p true f φ) ≤
        if f = z₀ then 0 else r ^ N * stateNormSq (teleportPairProj p true f φ) := by
      intro f
      rw [AdaptiveProtocol.notHaltedWeight_succ h0]
      by_cases hf : f = z₀
      · simp [forcedMeasurement, AdaptiveProtocol.afterFirst, hf, z₀]
      rw [show ((forcedMeasurement C).afterFirst f).next [] = some false by
          simpa [forcedMeasurement, AdaptiveProtocol.afterFirst, z₀] using hf,
        Option.elim_some, if_neg hf]
      simp only [forcedMeasurement_afterFirst (C := C)]
      calc _ ≤ ∑ o, r ^ N *
            stateNormSq (teleportPairProj p false o (teleportPairProj p true f φ)) :=
          Finset.sum_le_sum fun o _ => notHaltedWeight_forcedMeasurement_le N o _
            (by simpa using hφ.step p 1 f o)
        _ = _ := by rw [← Finset.mul_sum, sum_stateNormSq_teleportPairProj]
    refine (Finset.sum_le_sum fun f _ => hterm f).trans ?_
    have hsum := sum_stateNormSq_teleportPairProj p true φ
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr N)
    rw [Finset.filter_ne', ← sub_nonneg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)] at hsum
    have hv := hφ.stateNormSq_vacuum p hm
    have hd1 : 1 / p.dim ^ 2 ≤ FPdim e.out / p.dim ^ 2 :=
      div_le_div_of_nonneg_right (FrobeniusPerron.one_le_FPdim ℂ e.out (Simple.not_isZero _))
        (pow_nonneg p.dim_pos.le 2)
    nlinarith [mul_le_mul_of_nonneg_right hd1 (stateNormSq_nonneg φ)]

include hm in
/-- In a settled unit state the vacuum outcome of `A B` has probability `d_e / d²`. -/
theorem Settled.outcomeProbability_vacuum {e : SimpleClass C}
    {φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))} (h : Settled p ψ e φ) (hφ : IsUnitState φ) :
    outcomeProbability stateInner (teleportPairProj p true (SimpleClass.unit ℂ C)) φ =
      FPdim e.out / p.dim ^ 2 := by
  rw [outcomeProbability, re_stateInner_teleportPairProj, h.stateNormSq_vacuum p hm, hφ, mul_one]

/-- After a possible record of forced measurement that goes on with `A B` the state is a settled
unit state, at the last outcome of `B C`. -/
theorem settled_finalState : ∀ (h : List (SimpleClass C)) (e : SimpleClass C)
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))), Settled p ψ e φ → IsUnitState φ →
      (forcedMeasurement C).next h = some true →
      0 < (forcedMeasurement C).probability stateInner (teleportPairProj p) h φ →
      Settled p ψ (h.getLast?.getD e)
          ((forcedMeasurement C).finalState stateInner (teleportPairProj p) h φ) ∧
        IsUnitState ((forcedMeasurement C).finalState stateInner (teleportPairProj p) h φ)
  | [], _, _, hs, hu, _, _ => ⟨hs, hu⟩
  | [o], _, _, _, _, hn, _ => by
    by_cases ho : o = SimpleClass.unit ℂ C <;> simp [forcedMeasurement, ho] at hn
  | f :: o :: h, e, φ, hs, hu, hn, hp => by
    have hf : f ≠ SimpleClass.unit ℂ C := fun hf => by
      simp [AdaptiveProtocol.probability, AdaptiveProtocol.afterFirst, forcedMeasurement, hf]
        at hp
    have h2 : ((forcedMeasurement C).afterFirst f).next [] = some false := by
      simp [forcedMeasurement, AdaptiveProtocol.afterFirst, hf]
    have h1 : (forcedMeasurement C).next [] = some true := by simp [forcedMeasurement]
    simp only [AdaptiveProtocol.probability, AdaptiveProtocol.finalState, h1, h2,
      Option.elim_some, forcedMeasurement_afterFirst (C := C)] at hp ⊢
    have unit : ∀ {b : Bool} {c : SimpleClass C} {v : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))},
        0 < outcomeProbability stateInner (teleportPairProj p b c) v →
          IsUnitState (postMeasurement stateInner (teleportPairProj p b c) v) := by
      intro b c v hv
      rw [outcomeProbability, re_stateInner_teleportPairProj] at hv
      rw [IsUnitState, postMeasurement, outcomeProbability, re_stateInner_teleportPairProj,
        stateNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
    have nn : ∀ (b : Bool) (c : SimpleClass C) (v : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))),
        0 ≤ outcomeProbability stateInner (teleportPairProj p b c) v := fun b c v => by
      rw [outcomeProbability, re_stateInner_teleportPairProj]; exact stateNormSq_nonneg _
    have hp1 := (nn true f φ).lt_of_ne fun h0 => by rw [← h0, zero_mul] at hp; exact hp.false
    have hp' := pos_of_mul_pos_right hp hp1.le
    have hp2 := (nn false o _).lt_of_ne fun h0 => by rw [← h0, zero_mul] at hp'; exact hp'.false
    have hnext : (forcedMeasurement C).next h = some true := by
      rw [← forcedMeasurement_afterFirst (C := C) f o]; exact hn
    have hst : Settled p ψ o (postMeasurement stateInner (teleportPairProj p false o)
        (postMeasurement stateInner (teleportPairProj p true f) φ)) := by
      have hl : ∀ (k : ℂ) (v : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))),
          teleportPairProj p false o (k • v) = k • teleportPairProj p false o v :=
        fun k v => Linear.smul_comp _ _ _ k v _
      simp only [postMeasurement, hl, smul_smul]
      exact hs.step p _ f o
    have := settled_finalState h o _ hst (unit hp2) hnext (pos_of_mul_pos_right hp' hp2.le)
    cases h with
    | nil => exact this
    | cons x l =>
      simp only [List.getLast?_cons, Option.getD_some] at this ⊢
      exact this

end Anyon
