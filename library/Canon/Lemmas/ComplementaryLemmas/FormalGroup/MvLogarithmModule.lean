import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LogarithmLaw

/-!
# The formal `A`-module with a given logarithm, in several variables

Let `f(X) ≡ X` modulo degree `2` be a tuple over `L ⊇ B`. If the law `f⁻¹(f(X) + f(Y))` and the
series `f⁻¹(a f(X))`, `a ∈ A`, have their coefficients in `B`, then they form a formal `A`-module
over `B`.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule MvFormalGroup

variable {L : Type*} [CommRing L] {m : ℕ} {f : Fin m → MvPowerSeries (Fin m) L} {τ : Type*}

/-- `[a](b)` has no constant term if `b` has none. -/
theorem constantCoeff_smulOfLog_subst (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (a : L)
    {b : Fin m → MvPowerSeries τ L} (hb : ∀ j, constantCoeff (b j) = 0) (j : Fin m) :
    constantCoeff ((smulOfLog f a j).subst b) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hb) hb
    (constantCoeff_smulOfLog hf a j)

/-- `f([a](b)) = a f(b)` for `[a] = smulOfLog f a`. -/
theorem subst_smulOfLog_subst (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (a : L)
    {b : Fin m → MvPowerSeries τ L} (hb : ∀ j, constantCoeff (b j) = 0) (j : Fin m) :
    (f j).subst (fun i ↦ (smulOfLog f a i).subst b) = a • (f j).subst b := by
  have hs := hasSubst_of_constantCoeff_zero hb
  rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_smulOfLog hf a)) hs,
    subst_smulOfLog hf, subst_smul hs]

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra B L]

/-- The formal `A`-module over `B` with logarithm `f` over `L ⊇ B`. -/
theorem exists_mvFormalAModule (hinj : Function.Injective (algebraMap B L))
    (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hlaw : ∀ i e, coeff e (lawOfLog f i) ∈ (algebraMap B L).range)
    (hsmul : ∀ (a : A) i e, coeff e (smulOfLog f (algebraMap B L (algebraMap A B a)) i) ∈
      (algebraMap B L).range) :
    ∃ M : MvFormalAModule A B m,
      (∀ i, MvPowerSeries.map (algebraMap B L) (M.law.toFun i) = lawOfLog f i) ∧
      ∀ a i, MvPowerSeries.map (algebraMap B L) (M.smul a i) =
        smulOfLog f (algebraMap B L (algebraMap A B a)) i := by
  obtain ⟨F, hcomm, hF, -⟩ := exists_mvFormalGroup_of_lawOfLog hinj hf hlaw
  obtain ⟨g, hg⟩ : ∃ g : A → Fin m → MvPowerSeries (Fin m) B, ∀ a i,
      MvPowerSeries.map (algebraMap B L) (g a i) =
        smulOfLog f (algebraMap B L (algebraMap A B a)) i :=
    ⟨fun a i e ↦ (hsmul a i e).choose,
      fun a i ↦ MvPowerSeries.ext fun e ↦ (hsmul a i e).choose_spec⟩
  have hinj' {τ : Type} {a b : MvPowerSeries τ B}
      (h : MvPowerSeries.map (algebraMap B L) a = MvPowerSeries.map (algebraMap B L) b) : a = b :=
    MvPowerSeries.ext fun e ↦ hinj <| by rw [← coeff_map, ← coeff_map, h]
  have hF0 (i : Fin m) : constantCoeff (F.toFun i) = 0 := hinj <| by
    rw [← constantCoeff_map, hF, constantCoeff_lawOfLog hf, map_zero]
  have hg0 (a : A) (i : Fin m) : constantCoeff (g a i) = 0 := hinj <| by
    rw [← constantCoeff_map, hg, constantCoeff_smulOfLog hf, map_zero]
  refine ⟨{
    law := F
    comm := hcomm
    smul := g
    constantCoeff_smul := hg0
    smul_map_add := fun a ↦ ?_
    smul_add := fun a b ↦ ?_
    smul_mul := fun a b ↦ ?_
    smul_one := ?_
    coeff_smul := fun a i j ↦ ?_ }, hF, hg⟩
  · have hX (c : Fin 2) (j : Fin m) :
        constantCoeff (X (c, j) : MvPowerSeries (Fin 2 × Fin m) B) = 0 := constantCoeff_X _
    have hX' (c : Fin 2) (j : Fin m) :
        constantCoeff (X (c, j) : MvPowerSeries (Fin 2 × Fin m) L) = 0 := constantCoeff_X _
    have hs (c : Fin 2) := hasSubst_of_constantCoeff_zero (hX c)
    have h0 (c : Fin 2) (j : Fin m) :
        constantCoeff ((g a j).subst fun k ↦ (X (c, k) : MvPowerSeries (Fin 2 × Fin m) B)) = 0 :=
      constantCoeff_subst_eq_zero (hs c) (hX c) (hg0 a j)
    have h0' (c : Fin 2) := constantCoeff_smulOfLog_subst hf
      (algebraMap B L (algebraMap A B a)) (hX' c)
    funext i
    refine hinj' ?_
    rw [map_subst₂ _ _ (h0 0) (h0 1), map_subst (hasSubst_of_constantCoeff_zero hF0)]
    simp only [map_subst (hs 0), map_subst (hs 1), map_X, hF, hg]
    refine congrFun (eq_of_subst_eq hf
      (constantCoeff_smulOfLog_subst hf _ (constantCoeff_lawOfLog hf))
      (constantCoeff_subst₂ (constantCoeff_lawOfLog hf) (h0' 0) (h0' 1)) fun j ↦ ?_) i
    rw [subst_smulOfLog_subst hf _ (constantCoeff_lawOfLog hf), subst_lawOfLog hf,
      subst_subst₂_lawOfLog hf (h0' 0) (h0' 1), subst_smulOfLog_subst hf _ (hX' 0),
      subst_smulOfLog_subst hf _ (hX' 1), ← smul_add]
    rfl
  · funext i
    refine hinj' ?_
    rw [map_subst₂ _ _ (hg0 a) (hg0 b), hg]
    simp only [hF, hg]
    have h0 (a : L) := constantCoeff_smulOfLog hf a
    refine congrFun (eq_of_subst_eq hf (h0 _)
      (constantCoeff_subst₂ (constantCoeff_lawOfLog hf) (h0 _) (h0 _)) fun j ↦ ?_) i
    rw [subst_smulOfLog hf, subst_subst₂_lawOfLog hf (h0 _) (h0 _), subst_smulOfLog hf,
      subst_smulOfLog hf, map_add, map_add, add_smul]
  · funext i
    refine hinj' ?_
    rw [map_subst (hasSubst_of_constantCoeff_zero (hg0 b)), hg, hg]
    simp only [hg]
    refine congrFun (eq_of_subst_eq hf (constantCoeff_smulOfLog hf _)
      (constantCoeff_smulOfLog_subst hf _ (constantCoeff_smulOfLog hf _)) fun j ↦ ?_) i
    rw [subst_smulOfLog hf, subst_smulOfLog_subst hf _ (constantCoeff_smulOfLog hf _),
      subst_smulOfLog hf, map_mul, map_mul, mul_smul]
  · funext i
    refine hinj' ?_
    rw [hg, map_X]
    refine congrFun (eq_of_subst_eq hf (constantCoeff_smulOfLog hf _) (ψ := X)
      constantCoeff_X fun j ↦ ?_) i
    rw [subst_smulOfLog hf, map_one, map_one, one_smul, subst_self, id]
  · refine hinj ?_
    rw [← coeff_map, hg, modEqDegree_smulOfLog hf _ i _ (by rw [Finsupp.degree_single]; omega),
      coeff_smul, coeff_X]
    simp only [Finsupp.single_left_inj one_ne_zero, eq_comm (a := j)]
    split_ifs <;> simp

end ComplementaryLemmas.FunctionalEquation
