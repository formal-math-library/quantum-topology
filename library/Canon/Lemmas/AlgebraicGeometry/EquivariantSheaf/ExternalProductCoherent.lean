import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherenceCriterion
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Localizing

/-!
# External products of coherent modules are coherent

On a product of opens the sum over the weights of an external product is the tensor product of the
sums over the weights of the factors.  So it is finite for coherent factors, and localises when
they do.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.External.totEquivPairTot`
* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.externalProduct`
-/

open CategoryTheory TensorProduct DirectSum LaurentCoaction

noncomputable section

section Kernel

variable {k : Type*} [Field k] {M M' N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] [AddCommGroup N] [Module k N]

/-- If powers of `a` kill the kernel of `f`, powers of `a ⊗ 1` kill that of `f ⊗ 1`. -/
theorem LinearMap.exists_rTensor_pow_eq_zero (f : M →ₗ[k] M') (a : Module.End k M)
    (ha : ∀ x, f x = 0 → ∃ n : ℕ, (a ^ n) x = 0) {z : M ⊗[k] N} (hz : f.rTensor N z = 0) :
    ∃ n : ℕ, (a ^ n).rTensor N z = 0 := by
  obtain ⟨w, rfl⟩ := (Module.Flat.rTensor_exact N (LinearMap.exact_subtype_ker_map f) z).1 hz
  clear hz
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul x y =>
    obtain ⟨n, hn⟩ := ha x x.2
    exact ⟨n, by simp [hn]⟩
  | add u v hu hv =>
    obtain ⟨n, hn⟩ := hu
    obtain ⟨m, hm⟩ := hv
    refine ⟨n + m, ?_⟩
    rw [map_add, map_add]
    nth_rewrite 1 [add_comm n m]
    rw [pow_add, pow_add, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp,
      LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.comp_apply, hn, hm, map_zero,
      map_zero, add_zero]

/-- If powers of `a` kill the kernel of `f`, powers of `1 ⊗ a` kill that of `1 ⊗ f`. -/
theorem LinearMap.exists_lTensor_pow_eq_zero (f : M →ₗ[k] M') (a : Module.End k M)
    (ha : ∀ x, f x = 0 → ∃ n : ℕ, (a ^ n) x = 0) {z : N ⊗[k] M} (hz : f.lTensor N z = 0) :
    ∃ n : ℕ, (a ^ n).lTensor N z = 0 := by
  obtain ⟨n, hn⟩ := f.exists_rTensor_pow_eq_zero a ha (z := TensorProduct.comm k N M z)
    ((LinearMap.congr_fun f.rTensor_comp_comm z).trans (by simp [hz]))
  refine ⟨n, (TensorProduct.comm k N M).injective ?_⟩
  rw [map_zero, ← hn]
  exact (LinearMap.congr_fun (a ^ n).rTensor_comp_comm z).symm

end Kernel

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- A function invertible on a smaller open acts invertibly on the sums over the weights there. -/
theorem isUnit_algebraMap_tot {U V : P} (h : U ≤ V) (M : X.Modules) {g : X.ring U}
    (hg : IsUnit (X.res h g)) :
    IsUnit (algebraMap (X.ring U) (Module.End (X.ring U)
      ((ModuleCat.restrictScalars (X.res h).toRingHom).obj ((totFunctor V).obj M))) g) := by
  obtain ⟨u, hu⟩ := hg
  refine (Module.End.isUnit_iff _).2 (Function.bijective_iff_has_inverse.2
    ⟨fun y => (u⁻¹ : (X.ring V)ˣ) • (show Tot M V from y), fun y => ?_, fun y => ?_⟩)
  · show (u⁻¹ : (X.ring V)ˣ) • (X.res h g • (show Tot M V from y)) = _
    rw [← hu, ← Units.smul_def, inv_smul_smul]
  · show X.res h g • ((u⁻¹ : (X.ring V)ˣ) • (show Tot M V from y)) = _
    rw [← hu, ← Units.smul_def, smul_inv_smul]

namespace External

variable (M : X.Modules) (N : Y.Modules)

open scoped Classical in
/-- The sum over the weights of the external product as tensors of sections. -/
def totToPairTot (U : P × Q) : Tot (obj M N) U →ₗ[ℂ] PairTot M N U :=
  DirectSum.toModule ℂ ℤ _ fun k => (weightPart M N (⟨U, k⟩ : (X.prod Y).Site)).subtype

theorem totToPairTot_totOf (U : P × Q) (k : ℤ)
    (z : (obj M N).obj.obj (⟨U, k⟩ : (X.prod Y).Site)) :
    totToPairTot M N U (totOf (obj M N) U k z) = (z : weightPart M N ⟨U, k⟩).1 := by
  classical
  rw [totToPairTot]
  exact DirectSum.toModule_lof (R := ℂ) (M := fun k => weightPart M N ⟨U, k⟩) k z

theorem pairRes_refl (U : P × Q) (z : PairTot M N U) : pairRes M N (le_refl U) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add z z' hz hz' => rw [map_add, hz, hz']
  | tmul x y =>
    rw [pairRes_tmul]
    exact congrArg₂ (· ⊗ₜ[ℂ] ·) (totRes_self x) (totRes_self y)

/-- The functions act as on tensors. -/
theorem totToPairTot_smul (U : P × Q) (f : (X.prod Y).ring U) (z : Tot (obj M N) U) :
    totToPairTot M N U (f • z) = pairAct M N U f (totToPairTot M N U z) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
  | of k z =>
    induction f using piece_induction with
    | hadd a b ha hb =>
      rw [add_smul, map_add, ha, hb]
      exact (LinearMap.congr_fun (map_add (pairAct M N U) a b) _).symm
    | hpiece i a ha =>
      show totToPairTot M N U (a • totOf (obj M N) U k z) =
        pairAct M N U a (totToPairTot M N U (totOf (obj M N) U k z))
      rw [smul_totOf rfl ha, totToPairTot_totOf, totToPairTot_totOf]
      refine Eq.trans ?_ (congrArg (pairAct M N U a) (pairRes_refl M N U _))
      exact pairMap_of_le M N _ (le_refl U) _

/-- Restriction is restriction of tensors. -/
theorem totToPairTot_totRes {U V : P × Q} (h : U ≤ V) (z : Tot (obj M N) U) :
    totToPairTot M N V (totRes (obj M N) h z) = pairRes M N h (totToPairTot M N U z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | of k z =>
    show totToPairTot M N V (DirectSum.toModule ℂ ℤ (Tot (obj M N) V) _
        (totOf (obj M N) U k z)) = _
    rw [DirectSum.toModule_lof]
    refine (totToPairTot_totOf M N V k _).trans ?_
    refine Eq.trans ?_ (congrArg (pairRes M N h) (totToPairTot_totOf M N U k z)).symm
    refine (pairMap_of_le M N _ h _).trans ?_
    rw [homComponent_coe (X := X.prod Y) h (d := k) (e := k) (by
      rw [sub_self]; exact one_mem_piece V)]
    exact LinearMap.congr_fun (pairAct_one M N V) _

theorem totToPairTot_bijective (U : P × Q) : Function.Bijective (totToPairTot M N U) := by
  classical
  refine ⟨fun z z' hz => DirectSum.ext_component ℂ fun k => ?_, fun z => ?_⟩
  · have key (w : Tot (obj M N) U) :
        weightProj M N U k (totToPairTot M N U w) = (w k : weightPart M N ⟨U, k⟩).1 := by
      induction w using DirectSum.induction_on with
      | zero => simp; rfl
      | add w w' hw hw' =>
        rw [map_add, map_add, hw, hw']
        rfl
      | of j w =>
        show weightProj M N U k (totToPairTot M N U (totOf (obj M N) U j w)) =
          ((totOf (obj M N) U j w) k : weightPart M N ⟨U, k⟩).1
        rw [totToPairTot_totOf]
        by_cases hj : j = k
        · subst hj
          rw [DirectSum.lof_apply]
          exact weightProj_eq_self M N (A := ⟨U, j⟩) w.2
        · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)]
          show _ = (0 : PairTot M N U)
          obtain ⟨w, hw⟩ := w
          show weightProj M N U k w = 0
          induction hw using Submodule.span_induction with
          | zero => exact map_zero _
          | add w w' _ _ hw hw' => rw [map_add, hw, hw', add_zero]
          | smul c w _ hw => rw [map_smul, hw, smul_zero]
          | mem w hw =>
            obtain ⟨a, b, x, y, hab, rfl⟩ := hw
            rw [weightProj_totOf, if_neg]
            exact fun e => hj (hab.symm.trans e)
    exact Subtype.ext ((key z).symm.trans ((congrArg _ hz).trans (key z')))
  · induction z using pairTot_induction with
    | hadd z z' hz hz' =>
      obtain ⟨t, rfl⟩ := hz
      obtain ⟨t', rfl⟩ := hz'
      exact ⟨t + t', map_add _ t t'⟩
    | htmul i j x y =>
      exact ⟨totOf (obj M N) U (i + j) ⟨_, Submodule.subset_span ⟨i, j, x, y, rfl, rfl⟩⟩,
        totToPairTot_totOf M N U _ _⟩

/-- **The sections of an external product are the tensors of sections.** -/
def totEquivPairTot (U : P × Q) : Tot (obj M N) U ≃ₗ[ℂ] PairTot M N U :=
  .ofBijective (totToPairTot M N U) (totToPairTot_bijective M N U)

variable {M N}

/-- The external product of finite modules is finite. -/
theorem finite_tot_obj (U : P × Q) [Module.Finite (X.ring U.1) (Tot M U.1)]
    [Module.Finite (Y.ring U.2) (Tot N U.2)] :
    Module.Finite ((X.prod Y).ring U) (Tot (obj M N) U) := by
  obtain ⟨a, x, hx⟩ := Module.Finite.exists_fin (R := X.ring U.1) (M := Tot M U.1)
  obtain ⟨b, y, hy⟩ := Module.Finite.exists_fin (R := Y.ring U.2) (M := Tot N U.2)
  let gen : Fin a × Fin b → Tot (obj M N) U := fun p =>
    (totEquivPairTot M N U).symm (x p.1 ⊗ₜ[ℂ] y p.2)
  have hgen (p : Fin a × Fin b) : totToPairTot M N U (gen p) = x p.1 ⊗ₜ[ℂ] y p.2 :=
    (totEquivPairTot M N U).apply_symm_apply _
  refine ⟨Submodule.fg_def.2 ⟨_, Set.finite_range gen, Submodule.eq_top_iff'.2 fun t => ?_⟩⟩
  suffices ∀ z, ∃ t ∈ Submodule.span ((X.prod Y).ring U) (Set.range gen),
      totToPairTot M N U t = z by
    obtain ⟨t', ht', e⟩ := this (totToPairTot M N U t)
    exact (totToPairTot_bijective M N U).1 e ▸ ht'
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add z z' hz hz' =>
    obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨t', ht', rfl⟩ := hz'
    exact ⟨t + t', add_mem ht ht', map_add _ _ _⟩
  | tmul u v =>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (show u ∈ Submodule.span (X.ring U.1) (Set.range x) by rw [hx]; trivial)
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (show v ∈ Submodule.span (Y.ring U.2) (Set.range y) by rw [hy]; trivial)
    refine ⟨∑ i, ∑ j, (show (X.prod Y).ring U from c i ⊗ₜ[ℂ] e j) • gen (i, j),
      sum_mem fun i _ => sum_mem fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
    rw [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [totToPairTot_smul, hgen]
    erw [pairAct_tmul, TensorProduct.map_tmul]
    rfl

/-- The external product of localised modules is localised. -/
theorem isLocalizedModule_totRes_obj {U V : P × Q} (h : U ≤ V) {g₁ : X.ring U.1}
    {g₂ : Y.ring U.2}
    (hg : IsUnit ((X.prod Y).res h (show (X.prod Y).ring U from g₁ ⊗ₜ[ℂ] g₂)))
    (h₁ : IsLocalizedModule (Submonoid.powers g₁) (totResHom M h.1).hom)
    (h₂ : IsLocalizedModule (Submonoid.powers g₂) (totResHom N h.2).hom) :
    IsLocalizedModule (Submonoid.powers (show (X.prod Y).ring U from g₁ ⊗ₜ[ℂ] g₂))
      (totResHom (obj M N) h).hom := by
  let g : (X.prod Y).ring U := g₁ ⊗ₜ[ℂ] g₂
  have hpow (n : ℕ) : g ^ n = (g₁ ^ n) ⊗ₜ[ℂ] (g₂ ^ n) := Algebra.TensorProduct.tmul_pow _ _ n
  have hact (n : ℕ) (W : P × Q) (hW : U ≤ W) (x : Tot M W.1) (y : Tot N W.2) :
      pairAct M N W ((X.prod Y).res hW (g ^ n)) (x ⊗ₜ[ℂ] y) =
        (X.res hW.1 (g₁ ^ n) • x) ⊗ₜ[ℂ] (Y.res hW.2 (g₂ ^ n) • y) := by
    rw [hpow]
    show pairAct M N W (Algebra.TensorProduct.map (X.res hW.1) (Y.res hW.2) _) _ = _
    rw [Algebra.TensorProduct.map_tmul, pairAct_tmul, TensorProduct.map_tmul]
    rfl
  refine ⟨?_, fun y => ?_, fun {y₁ y₂} hy => ?_⟩
  · rintro ⟨_, n, rfl⟩
    exact isUnit_algebraMap_tot h _ (by rw [map_pow]; exact hg.pow n)
  · suffices ∀ z : PairTot M N V, ∃ (n : ℕ) (t : Tot (obj M N) U),
        pairAct M N V ((X.prod Y).res h (g ^ n)) z = pairRes M N h (totToPairTot M N U t) by
      obtain ⟨n, t, ht⟩ := this (totToPairTot M N V y)
      refine ⟨⟨t, ⟨g ^ n, n, rfl⟩⟩, (totToPairTot_bijective M N V).1 ?_⟩
      show totToPairTot M N V ((X.prod Y).res h (g ^ n) • (show Tot (obj M N) V from y)) =
        totToPairTot M N V (totRes (obj M N) h t)
      rw [totToPairTot_smul, totToPairTot_totRes]
      exact ht
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | add z z' hz hz' =>
      obtain ⟨n, t, ht⟩ := hz
      obtain ⟨m, t', ht'⟩ := hz'
      refine ⟨n + m, g ^ m • t + g ^ n • t', ?_⟩
      rw [map_add, map_add, totToPairTot_smul, totToPairTot_smul, map_add]
      erw [pairRes_pairAct, pairRes_pairAct]
      rw [← ht, ← ht', pow_add, map_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [mul_comm ((X.prod Y).res h (g ^ n))]
        exact LinearMap.congr_fun (pairAct_mul M N V _ _) z
      · exact LinearMap.congr_fun (pairAct_mul M N V _ _) z'
    | tmul x y =>
      obtain ⟨⟨x₀, _, r, rfl⟩, hx⟩ :=
        IsLocalizedModule.surj (Submonoid.powers g₁) (totResHom M h.1).hom x
      obtain ⟨⟨y₀, _, s, rfl⟩, hy⟩ :=
        IsLocalizedModule.surj (Submonoid.powers g₂) (totResHom N h.2).hom y
      change Tot M U.1 at x₀
      change Tot N U.2 at y₀
      change X.res h.1 (g₁ ^ r) • x = totRes M h.1 x₀ at hx
      change Y.res h.2 (g₂ ^ s) • y = totRes N h.2 y₀ at hy
      refine ⟨r + s, (totEquivPairTot M N U).symm ((g₁ ^ s • x₀) ⊗ₜ[ℂ] (g₂ ^ r • y₀)), ?_⟩
      rw [hact, show totToPairTot M N U ((totEquivPairTot M N U).symm _) = _ from
        (totEquivPairTot M N U).apply_symm_apply _, pairRes_tmul, LinearMap.map_smulₛₗ,
        LinearMap.map_smulₛₗ, ← hx, ← hy, ← mul_smul, ← mul_smul]
      show _ = ((X.res h.1 (g₁ ^ s) * X.res h.1 (g₁ ^ r)) • x) ⊗ₜ[ℂ]
        ((Y.res h.2 (g₂ ^ r) * Y.res h.2 (g₂ ^ s)) • y)
      rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, add_comm s r]
  · let a₁ : Module.End ℂ (Tot M U.1) := Algebra.lsmul ℂ ℂ (Tot M U.1) g₁
    let a₂ : Module.End ℂ (Tot N U.2) := Algebra.lsmul ℂ ℂ (Tot N U.2) g₂
    have ha₁ (n : ℕ) : (a₁ ^ n : Module.End ℂ _) = Algebra.lsmul ℂ ℂ (Tot M U.1) (g₁ ^ n) :=
      (map_pow _ _ _).symm
    have ha₂ (n : ℕ) : (a₂ ^ n : Module.End ℂ _) = Algebra.lsmul ℂ ℂ (Tot N U.2) (g₂ ^ n) :=
      (map_pow _ _ _).symm
    let f₁ := totResLin M h.1
    let f₂ := totResLin N h.2
    have hk₁ (x : Tot M U.1) (hx : f₁ x = 0) : ∃ n : ℕ, (a₁ ^ n) x = 0 := by
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq
        (S := Submonoid.powers g₁) (f := (totResHom M h.1).hom) (x₁ := x) (x₂ := (0 : Tot M U.1))
        (hx.trans (map_zero (totRes M h.1)).symm)
      change g₁ ^ n • x = g₁ ^ n • (0 : Tot M U.1) at hn
      exact ⟨n, (LinearMap.congr_fun (ha₁ n) x).trans (hn.trans (smul_zero _))⟩
    have hk₂ (x : Tot N U.2) (hx : f₂ x = 0) : ∃ n : ℕ, (a₂ ^ n) x = 0 := by
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq
        (S := Submonoid.powers g₂) (f := (totResHom N h.2).hom) (x₁ := x) (x₂ := (0 : Tot N U.2))
        (hx.trans (map_zero (totRes N h.2)).symm)
      change g₂ ^ n • x = g₂ ^ n • (0 : Tot N U.2) at hn
      exact ⟨n, (LinearMap.congr_fun (ha₂ n) x).trans (hn.trans (smul_zero _))⟩
    change Tot (obj M N) U at y₁ y₂
    let z := totToPairTot M N U (y₁ - y₂)
    have hz : f₁.rTensor _ (f₂.lTensor _ z) = 0 := by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
      show pairRes M N h (totToPairTot M N U (y₁ - y₂)) = 0
      change totRes (obj M N) h y₁ = totRes (obj M N) h y₂ at hy
      rw [← totToPairTot_totRes, map_sub, sub_eq_zero.2 hy, map_zero]
    obtain ⟨n, hn⟩ := f₁.exists_rTensor_pow_eq_zero a₁ hk₁ hz
    obtain ⟨m, hm⟩ := f₂.exists_lTensor_pow_eq_zero a₂ hk₂ (z := (a₁ ^ n).rTensor _ z) (by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
      exact hn)
    refine ⟨⟨g ^ (m + n), m + n, rfl⟩, sub_eq_zero.1 ?_⟩
    show g ^ (m + n) • y₁ - g ^ (m + n) • y₂ = 0
    rw [← smul_sub]
    refine (totToPairTot_bijective M N U).1 ?_
    rw [totToPairTot_smul, map_zero, hpow, pairAct_tmul]
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor] at hm
    have e : TensorProduct.map (Algebra.lsmul ℂ ℂ (Tot M U.1) (g₁ ^ (m + n)))
        (Algebra.lsmul ℂ ℂ (Tot N U.2) (g₂ ^ (m + n))) =
          TensorProduct.map (a₁ ^ m) (a₂ ^ n) ∘ₗ TensorProduct.map (a₁ ^ n) (a₂ ^ m) := by
      rw [← TensorProduct.map_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← pow_add,
        ← pow_add, ha₁, ha₂, add_comm n m]
    refine (LinearMap.congr_fun e z).trans ?_
    rw [LinearMap.comp_apply]
    exact (congrArg _ hm).trans (map_zero _)

end External

open External

/-- **The external product of coherent modules is coherent.** -/
theorem IsCoherent.externalProduct [IsLocalizing X] [IsLocalizing Y] {M : X.Modules}
    {N : Y.Modules} (hM : IsCoherent M) (hN : IsCoherent N) :
    IsCoherent (((GradedRingDiagram.externalProduct X Y).obj M).obj N) := by
  show IsCoherent (obj M N)
  refine isCoherent_of_finite_of_isLocalized (fun U => ?_) fun {U V} h => ?_
  · have := hM.finite_tot U.1
    have := hN.finite_tot U.2
    exact finite_tot_obj U
  · obtain ⟨g₁, hg₁⟩ := IsLocalizing.exists_away (X := X) h.1
    obtain ⟨g₂, hg₂⟩ := IsLocalizing.exists_away (X := Y) h.2
    have hg := Algebra.TensorProduct.isLocalizationAway_map (X.res h.1) (Y.res h.2) g₁ g₂ hg₁ hg₂
    refine ⟨_, hg, isLocalizedModule_totRes_obj h ?_ (hM.isLocalizedModule_totRes h.1 g₁ hg₁)
      (hN.isLocalizedModule_totRes h.2 g₂ hg₂)⟩
    let := ((X.prod Y).res h).toRingHom.toAlgebra
    exact @IsLocalization.Away.algebraMap_isUnit _ _ ((X.prod Y).ring V) _ _ _ hg

end AlgebraicGeometry.GradedRingDiagram
