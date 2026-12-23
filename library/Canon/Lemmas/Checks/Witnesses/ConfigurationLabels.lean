/-
The configuration space integral of a trivalent graph times its class.
-/
import Canon.Lemmas.Jacobi.VogelLadder
import Canon.Lemmas.StatementNotions.AxelrodSinger.IteratedIntegral
import Canon.Models.FurtherNotions.GraphNamings.Integral
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The integral of a trivalent graph times its class

A trivalent graph is given with names of its vertices and of the three half-edges at each vertex.
With other names the integral over the configurations and the class of the graph change by the same
sign, the product of the signs of the permutations of the half-edges at the vertices.  So the
product of the two belongs to the graph without names.

## Main results

* `Checks.ConfigurationLabels.isConfigurationIntegral_renamed`: the integral after a renaming.
* `Checks.ConfigurationLabels.cls_renamed`: the class after a renaming.
* `Checks.ConfigurationLabels.smul_cls_eq`: the product is the same for isomorphic graphs.
-/

open Jacobi Jacobi.Diagram MeasureTheory FurtherNotions.GraphNamings
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ConfigurationLabels

variable {m : ℕ} {D D' : Diagram (Fin m) Empty} {σ : Equiv.Perm (Fin m)}
  {τ : Fin m → Equiv.Perm (Fin 3)}

/-- **The class** of a graph is multiplied by the signs of the permutations of the half-edges at
the vertices. -/
theorem cls_renamed
    (hD : ∀ h, D'.slotPair (slotRenaming σ τ h) = slotRenaming σ τ (D.slotPair h)) :
    D'.cls ℝ = (∏ v, ((Equiv.Perm.sign (τ v) : ℤ) : ℝ)) • D.cls ℝ := by
  have h : D' = (D.conj (slotsPerm Empty τ)).relabel σ := by
    refine (rename_eq_iff.2 hD).symm.trans ?_
    rw [rename, relabel, conj, conj, map_map]
    congr 1
    ext1 x
    rcases x with ⟨v, i⟩ | l <;> rfl
  rw [h, cls_relabel, cls_conj_slotsPerm, ← Int.cast_smul_eq_zsmul ℝ, Units.coe_prod, Int.cast_prod]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The density** of a graph is multiplied by the same signs, at a configuration where the form
changes its sign when two of the points are exchanged. -/
theorem configurationDensity_renamed
    (hD : ∀ h, D'.slotPair (slotRenaming σ τ h) = slotRenaming σ τ (D.slotPair h))
    (hloop : ∀ h, (D.slotPair h).1 ≠ h.1) {x : Fin m → M}
    (hη : ∀ v w, v ≠ w → ∀ a b a' b' : EuclideanSpace ℝ (Fin 3),
      η (x w, x v) ![(b, a), (b', a')] = -η (x v, x w) ![(a, b), (a', b')])
    (u : Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    D'.configurationDensity η (fun v => x (σ.symm v)) (fun a => u (σ.symm a.1, a.2)) =
      (∏ v, ((Equiv.Perm.sign (τ v) : ℤ) : ℝ)) * D.configurationDensity η x u := by
  set e : Equiv.Perm (Fin m × Fin 3) := slotRenaming σ τ with hedef
  let f : Equiv.Perm (Fin m × Fin 3) := σ.prodCongr (Equiv.refl _)
  let s : ℝ := ∏ v, ((Equiv.Perm.sign (τ v) : ℤ) : ℝ)
  have hsign : ((Equiv.Perm.sign e : ℤ) : ℝ) = ((Equiv.Perm.sign f : ℤ) : ℝ) * s := by
    rw [hedef, slotRenaming, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrRight]
    push_cast
    rfl
  obtain ⟨g, hg, hswap⟩ : ∃ g : M → M →
      (Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ,
      (∀ y z v, η (y, z) v = g y z v) ∧ ∀ y z v w, g y z ![v, w] = -g y z ![w, v] :=
    ⟨fun y z v => η (y, z) v, fun _ _ _ => rfl,
      fun y z v w => ContinuousAlternatingMap.vec2_eq_neg_swap (η (y, z)) w v⟩
  let F : Equiv.Perm (Fin m × Fin 3) → Fin m × Fin 3 → ℝ := fun ρ h =>
    g (x h.1) (x (D.slotPair h).1)
      ![(slotVector h.1 u (ρ h), slotVector (D.slotPair h).1 u (ρ h)),
        (slotVector h.1 u (ρ (D.slotPair h)), slotVector (D.slotPair h).1 u (ρ (D.slotPair h)))]
  have hF : ∀ ρ h, F ρ (D.slotPair h) = F ρ h := fun ρ h => by
    have h1 := hη _ _ (hloop h).symm (slotVector h.1 u (ρ (D.slotPair h)))
      (slotVector (D.slotPair h).1 u (ρ (D.slotPair h))) (slotVector h.1 u (ρ h))
      (slotVector (D.slotPair h).1 u (ρ h))
    rw [hg, hg] at h1
    simp only [F, StatementNotions.AxelrodSinger.slotPair_slotPair]
    exact h1.trans ((congrArg Neg.neg (hswap _ _ _ _)).trans (neg_neg _))
  have hvec : ∀ (k : Fin m × Fin 3) (t : Fin m),
      slotVector (σ t) (fun a => u (σ.symm a.1, a.2)) (f k) = slotVector t u k := fun k t => by
    simp [slotVector, f]
  have key : ∀ ρ : Equiv.Perm (Fin m × Fin 3), ∏ h ∈ D'.tailSlots,
      g (x (σ.symm h.1)) (x (σ.symm (D'.slotPair h).1))
        ![(slotVector h.1 (fun a => u (σ.symm a.1, a.2)) (f (ρ (e.symm h))),
            slotVector (D'.slotPair h).1 (fun a => u (σ.symm a.1, a.2)) (f (ρ (e.symm h)))),
          (slotVector h.1 (fun a => u (σ.symm a.1, a.2)) (f (ρ (e.symm (D'.slotPair h)))),
            slotVector (D'.slotPair h).1 (fun a => u (σ.symm a.1, a.2))
              (f (ρ (e.symm (D'.slotPair h)))))] =
      ∏ h ∈ D.tailSlots, F ρ h := by
    intro ρ
    refine (Finset.prod_congr rfl fun h _ => ?_).trans (prod_tailSlots_renamed hD (hF ρ))
    obtain ⟨k, rfl⟩ := e.surjective h
    have hfst : ∀ k, (e k).1 = σ k.1 := fun _ => rfl
    simp only [F, hD, hfst, Equiv.symm_apply_apply, hvec]
  unfold configurationDensity edgeWedge
  simp only [hg]
  rw [card_tailSlots_renamed hD, mul_left_comm, Finset.mul_sum _ _ s]
  refine congrArg (HMul.hMul _) (Fintype.sum_equiv ((Equiv.mulLeft f⁻¹).trans (Equiv.mulRight e))
    _ _ fun ρ' => ?_)
  obtain ⟨ρ, rfl⟩ : ∃ ρ, f * ρ * e⁻¹ = ρ' := ⟨f⁻¹ * ρ' * e, by group⟩
  have hρ : (Equiv.mulLeft f⁻¹).trans (Equiv.mulRight e) (f * ρ * e⁻¹) = ρ := by
    simp [mul_assoc]
  have hf : ((Equiv.Perm.sign f : ℤ) : ℝ) * ((Equiv.Perm.sign f : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hsg : ((Equiv.Perm.sign (f * ρ * e⁻¹) : ℤ) : ℝ) = s * ((Equiv.Perm.sign ρ : ℤ) : ℝ) := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
    push_cast
    rw [hsign]
    linear_combination s * ((Equiv.Perm.sign ρ : ℤ) : ℝ) * hf
  rw [hρ, hsg, ← mul_assoc]
  exact congrArg (HMul.hMul _) (key ρ)

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- The configurations with a vertex at a given point do not matter for an integral. -/
theorem isIntegralOverConfigurations_congr_of_ne (p : M)
    {F F' : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}
    (hF : ∀ x, Function.Injective x → (∀ v, x v ≠ p) → ∀ u, F' x u = F x u) {r : ℝ}
    (h : IsIntegralOverConfigurations o F r) : IsIntegralOverConfigurations o F' r := by
  intro ρ hρ
  have hm : ∀ c : Fin m → M, MeasurableSet (configurationChartDomain c) := fun c =>
    (ConfigurationPartition.isOpen_configurationChartDomain c).measurableSet
  have hne : ∀ c : Fin m → M, ∀ᵐ y : Fin m → EuclideanSpace ℝ (Fin 3), ∀ v,
      y v ≠ extChartAt (𝓡 3) (c v) p := fun c => by
    refine ae_all_iff.2 fun v => ae_iff.2 ?_
    simpa [volume_pi] using Measure.pi_hyperplane
      (fun _ : Fin m => (volume : Measure (EuclideanSpace ℝ (Fin 3)))) v (extChartAt (𝓡 3) (c v) p)
  have key : ∀ c : Fin m → M, ∀ᵐ y : Fin m → EuclideanSpace ℝ (Fin 3),
      y ∈ configurationChartDomain c → weightedIntegrand o F' (fun a b => ρ a b) c y =
        weightedIntegrand o F (fun a b => ρ a b) c y := fun c => by
    filter_upwards [hne c] with y hy hd
    unfold weightedIntegrand
    rw [hF _ hd.2 fun v hv => hy v ?_]
    rw [← hv, (extChartAt (𝓡 3) (c v)).right_inv (hd.1 v)]
  obtain ⟨h1, h2⟩ := h ρ hρ
  refine ⟨fun c => (h1 c).congr_fun_ae ?_, ?_⟩
  · exact ((ae_restrict_iff' (hm c)).2 (key c)).mono fun y hy => hy.symm
  · rw [← h2]
    exact finsum_congr fun c => setIntegral_congr_ae (hm c) (key c)

/-- **The integral** of a graph is multiplied by the signs of the permutations of the half-edges
at the vertices. -/
theorem isConfigurationIntegral_renamed
    (hD : ∀ h, D'.slotPair (slotRenaming σ τ h) = slotRenaming σ τ (D.slotPair h)) {r : ℝ}
    (h : D.IsConfigurationIntegral o η r) :
    D'.IsConfigurationIntegral o η ((∏ v, ((Equiv.Perm.sign (τ v) : ℤ) : ℝ)) * r) := by
  obtain ⟨⟨e, q, ν, hη⟩, hloop, h⟩ := h
  have hiso : IsIsomorphic D D' := ⟨slotRenaming σ τ, mem_renamings_iff.2 ⟨σ, τ, rfl⟩, hD⟩
  refine ⟨⟨e, q, ν, hη⟩, hiso.hasNoLoop hloop, ?_⟩
  have h1 := isIntegralOverConfigurations_renamed (σ := σ)
    (F' := fun x u => (∏ v, ((Equiv.Perm.sign (τ v) : ℤ) : ℝ)) *
      D.configurationDensity η (fun v => x (σ v)) fun a => u (σ a.1, a.2)) (fun x _ u => by simp)
    (StatementNotions.AxelrodSinger.isIntegralOverConfigurations_const_mul h
      (∏ v, ((Equiv.Perm.sign (τ v) : ℤ) : ℝ)))
  refine isIntegralOverConfigurations_congr_of_ne (e 0) (fun x hx hp u => ?_) h1
  have h2 := configurationDensity_renamed hD ((Vacuum.isLoopFree_iff D).1 hloop)
    (x := fun v => x (σ v)) (fun v w hvw => hη.2.2.2.1 _ _ (hx.ne (σ.injective.ne hvw)) (hp _)
      (hp _)) fun a => u (σ a.1, a.2)
  simpa using h2

/-- **The product of the integral and the class** is the same for isomorphic graphs, so it does not
depend on the names of the vertices and of the half-edges at the vertices. -/
theorem smul_cls_eq (hD : IsIsomorphic D D') {r r' : ℝ} (h : D.IsConfigurationIntegral o η r)
    (h' : D'.IsConfigurationIntegral o η r') : r' • D'.cls ℝ = r • D.cls ℝ := by
  obtain ⟨e, he, hDe⟩ := hD
  obtain ⟨σ, τ, rfl⟩ := mem_renamings_iff.1 he
  have hs : (∏ v, ((Equiv.Perm.sign (τ v) : ℤ) : ℝ)) * ∏ v, ((Equiv.Perm.sign (τ v) : ℤ) : ℝ) =
      1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
  rw [h'.2.2.unique (isConfigurationIntegral_renamed hDe h).2.2, cls_renamed hDe, smul_smul,
    mul_right_comm, hs, one_mul]

end Checks.ConfigurationLabels

end
