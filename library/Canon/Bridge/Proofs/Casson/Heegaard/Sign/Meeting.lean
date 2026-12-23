import Canon.Bridge.Proofs.Casson.Heegaard.LocusQuotient
import Canon.Lemmas.Casson.Sign.LocalSign
import Canon.Bridge.Proofs.Casson.Heegaard.Sign.SlotBlock
import Canon.Other.Proofs.Lemmas.Manifold.Casson.WordDifferential

/-!
# The differential of a moved restriction between loci, in tuples

A restriction of the locus of a free group to that of a surface, followed by a map that comes from
a smooth map of tuples, has as differential the differential matrix of the map of tuples, both
sides translated to the identity on the right.

## Main results

* `Casson.HeegaardSign.exists_mfderiv_cocycle`
-/

noncomputable section

open Matrix Topology SU2Rep Casson.IsCassonOrientation
open Canon.CassonHeegaard (SUTwoTuple differentialMatrix restriction oneParameter velocity
  entries oneParameter_zero velocity_update)
open scoped Manifold ContDiff

namespace Casson.HeegaardSign

/-- Values on words are smooth along a smooth family of tuples. -/
theorem contDiffOn_lift {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {c : E → SUTwoTuple ι} (hc : ∀ k p q, ContDiffOn ℝ ∞ (fun z => (c z k).1 p q) S)
    (w : FreeGroup ι) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => (FreeGroup.lift (c z) w).1 p q) S := by
  revert p q
  induction w using FreeGroup.induction_on with
  | C1 =>
    intro p q
    simp only [map_one]
    exact contDiffOn_const
  | of k =>
    intro p q
    simp only [FreeGroup.lift_apply_of]
    exact hc k p q
  | inv_of k ih =>
    intro p q
    simp only [map_inv, SU2Rep.coe_inv, star_apply]
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (ih q p)
  | mul v w hv hw =>
    intro p q
    simp only [map_mul, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hv p 0).mul (hw 0 q)).add ((hv p 1).mul (hw 1 q))

/-- The curves along the units in one member are smooth. -/
theorem contDiff_update_oneParameter {κ : Type*} [DecidableEq κ] (u : SUTwoTuple κ) (k : κ)
    (l : Fin 3) (i : κ) (p q : Fin 2) :
    ContDiff ℝ ∞ fun t => (Function.update u k (u k * oneParameter l t) i).1 p q := by
  by_cases hi : i = k
  · subst hi
    simp only [Function.update_self, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      oneParameter, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcos : ContDiff ℝ ∞ fun t : ℝ => (Real.cos t : ℂ) :=
      Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
    have hsin : ContDiff ℝ ∞ fun t : ℝ => (Real.sin t : ℂ) :=
      Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
    exact (contDiff_const.mul ((hcos.mul contDiff_const).add (hsin.mul contDiff_const))).add
      (contDiff_const.mul ((hcos.mul contDiff_const).add (hsin.mul contDiff_const)))
  · simp only [Function.update_of_ne hi]
    exact contDiff_const

variable {Γ : Type*} [Group Γ]

/-- The velocity of a family in the coordinates translated on the right is the velocity of the
values in those translated on the left, conjugated. -/
theorem su2CoordLin_familyVelocity {σ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : ∀ δ p q, DifferentiableAt ℝ (fun t => (σ t δ).1 p q) 0) (δ : Γ) {ι : Type*}
    {c : ℝ → SUTwoTuple ι} (i : ι) (hc : (fun t => c t i) =ᶠ[𝓝 0] fun t => σ t δ) :
    (fun l => su2CoordLin l (familyVelocity σ 0 1 δ)) =
      adMatrix (c 0 i) *ᵥ fun m => velocity c (i, m) := by
  have h0 : c 0 i = σ 0 δ := hc.eq_of_nhds
  set D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun p q => deriv (fun t => (c t i).1 p q) 0 with hD
  have hvel : familyVelocity σ 0 1 δ = D * (c 0 i)⁻¹.1 := by
    unfold familyVelocity
    rw [h0]
    congr 1
    ext p q
    simp only [hD, Matrix.of_apply, fderiv_apply_one_eq_deriv]
    exact ((hc.fun_comp fun y => y.1 p q).deriv_eq).symm
  have hmem : D * (c 0 i)⁻¹.1 ∈ su2 := hvel ▸ (familyVelocity_mem_cocycles hσ 1).1 δ
  have hX : star (c 0 i).1 * D ∈ su2 := by
    have h := conj_mem_su2 (c 0 i)⁻¹ hmem
    rw [inv_inv, SU2Rep.coe_inv, mul_assoc, mul_assoc, star_mul_self, mul_one] at h
    exact h
  funext l
  rw [hvel, adMatrix_mulVec]
  congr 1
  have e : (fun m => velocity c (i, m)) = fun m => su2CoordLin m (star (c 0 i).1 * D) := by
    funext m
    fin_cases m <;> rfl
  rw [show su2Mat (velocity c (i, 0)) (velocity c (i, 1)) (velocity c (i, 2)) =
      star (c 0 i).1 * D from ?_]
  · rw [← mul_assoc (c 0 i).1, mul_star_self, one_mul]
  · rw [congrFun e 0, congrFun e 1, congrFun e 2]
    exact su2Mat_su2CoordLin hX

variable {g n m : ℕ} {a b : Fin g → Γ}

variable {Γ₁ : Type*} [Group Γ₁] [HasTraceCharts Γ₁ m] [HasTraceCharts Γ n]
  (x₁ : FreeGroupBasis (Fin g) Γ₁) {φ : Γ →* Γ₁} {w : Fin g × Fin 2 → FreeGroup (Fin g)}
  {r : irreducibleLocus Γ₁ → irreducibleLocus Γ} {h : irreducibleLocus Γ → irreducibleLocus Γ}
  {Φ : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}

/-- The differential on a coordinate vector. -/
theorem exists_mfderiv_cocycle_single (hΓ₁ : HasTangentCharts Γ₁ m) (hΓ : HasTangentCharts Γ n)
    (hab : IsStandardGenerators a b)
    (hw : ∀ k, x₁.repr (φ (letters a b k)) = w k)
    (hr : ∀ y, RepSpace.IsRestriction φ y.1 (r y).1) (hh : ContMDiff (𝓡 n) (𝓡 n) ∞ h)
    {F : (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hFΦ : ∀ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ, RepSpace.mk σ ∈ irreducibleLocus Γ →
      F (entries (letterTuple a b σ)) = entries (Φ (letterTuple a b σ)))
    (hΦ : ∀ (σ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (hσ : RepSpace.mk σ ∈ irreducibleLocus Γ),
      ∃ (σ' : Γ →* specialUnitaryGroup (Fin 2) ℂ) (hσ' : RepSpace.mk σ' ∈ irreducibleLocus Γ),
        h ⟨RepSpace.mk σ, hσ⟩ = ⟨RepSpace.mk σ', hσ'⟩ ∧
          letterTuple a b σ' = Φ (letterTuple a b σ))
    {ρA : Γ₁ →* specialUnitaryGroup (Fin 2) ℂ} (hρA : RepSpace.mk ρA ∈ irreducibleLocus Γ₁)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (hx : letterTuple a b ρ = Φ (restriction w fun k => ρA (x₁ k))) (k : Fin g) (l : Fin 3) :
    ∃ f ∈ cocycles ρA, ∃ G ∈ cocycles ρ,
      (fun p : Fin g × Fin 3 => su2CoordLin p.2 (f (x₁ p.1))) =
          slotBlock (fun j => ρA (x₁ j)) *ᵥ Pi.single (k, l) 1 ∧
        slotCoords a b G = slotBlock (letterTuple a b ρ) *ᵥ
          (differentialMatrix (Φ ∘ restriction w) (fun j => ρA (x₁ j)) *ᵥ Pi.single (k, l) 1) ∧
        mfderiv (𝓡 m) (𝓡 n) (h ∘ r) ⟨RepSpace.mk ρA, hρA⟩ (tangentOfCocycle hρA f) =
          tangentOfCocycle (n := n) hρ G := by
  classical
  set u : SUTwoTuple (Fin g) := fun j => ρA (x₁ j) with hu
  set c : ℝ → SUTwoTuple (Fin g) := fun t => Function.update u k (u k * oneParameter l t) with hc
  have hc0 : c 0 = u := by simp [hc, oneParameter_zero]
  set σ : ℝ → Γ₁ →* specialUnitaryGroup (Fin 2) ℂ :=
    fun t => (FreeGroup.lift (c t)).comp x₁.repr.toMonoidHom with hσ
  have hσx : ∀ t j, σ t (x₁ j) = c t j := fun t j => by simp [hσ]
  have hσ0 : σ 0 = ρA := x₁.ext_hom _ _ fun j => by rw [hσx, hc0]
  have hσs : ∀ δ p q, ContDiff ℝ ∞ fun t => (σ t δ).1 p q := fun δ p q =>
    contDiffOn_univ.1 (contDiffOn_lift (fun j p q =>
      (contDiff_update_oneParameter u k l j p q).contDiffOn) (x₁.repr δ) p q)
  obtain ⟨γ₁, γ₂, hne⟩ :=
    (forall_invariant_iff_exists_not_commute ρA).1 (mk_mem_irreducibleLocus_iff.1 hρA)
  set S : Set ℝ := {t | (σ t γ₁).1 * (σ t γ₂).1 ≠ (σ t γ₂).1 * (σ t γ₁).1} with hS
  have hSopen : IsOpen S := by
    have hcm : ∀ δ, Continuous fun t => (σ t δ).1 := fun δ =>
      continuous_matrix fun p q => (hσs δ p q).continuous
    exact isOpen_ne_fun ((hcm γ₁).mul (hcm γ₂)) ((hcm γ₂).mul (hcm γ₁))
  have hS0 : (0 : ℝ) ∈ S := by
    simp only [hS, Set.mem_ofPred_eq, hσ0]
    exact fun e => hne (Subtype.ext e)
  have hirr : ∀ t ∈ S, RepSpace.mk (σ t) ∈ irreducibleLocus Γ₁ := fun t ht =>
    mk_mem_irreducibleLocus_iff.2 ((forall_invariant_iff_exists_not_commute _).2
      ⟨γ₁, γ₂, fun e => ht (congrArg Subtype.val e)⟩)
  have hres : ∀ t (ht : t ∈ S), RepSpace.mk ((σ t).comp φ) ∈ irreducibleLocus Γ ∧
      (r ⟨_, hirr t ht⟩).1 = RepSpace.mk ((σ t).comp φ) := fun t ht => by
    have e := eq_mk_of_isRestriction (hr ⟨_, hirr t ht⟩)
    exact ⟨e ▸ (r ⟨_, hirr t ht⟩).2, e⟩
  have hlt : ∀ t, letterTuple a b ((σ t).comp φ) = restriction w (c t) := fun t => by
    funext j
    simp [letterTuple, restriction, hσ, hw]
  choose σ' hσ'mem hσ'h hσ'Φ using fun t (ht : t ∈ S) => hΦ _ (hres t ht).1
  set τ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ := fun t => if ht : t ∈ S then σ' t ht else ρ
    with hτ
  have hτS : ∀ t (ht : t ∈ S), letterTuple a b (τ t) = Φ (restriction w (c t)) := fun t ht => by
    simp only [hτ, dif_pos ht, hσ'Φ t ht, hlt]
  have hτ0 : τ 0 = ρ :=
    HeegaardLocus.hom_ext_of_surjective (HeegaardLocus.surjective_lift_letters hab) fun k =>
      congrFun (show letterTuple a b (τ 0) = letterTuple a b ρ by rw [hτS 0 hS0, hc0, hx]) k
  have hent : ∀ j p q, ContDiffOn ℝ ∞ (fun t => (letterTuple a b (τ t) j).1 p q) S := by
    intro j p q
    have h1 : ContDiff ℝ ∞ fun t => F (entries (restriction w (c t))) := hF.comp <| by
      refine contDiff_pi.2 fun i => contDiff_pi.2 fun p' => contDiff_pi.2 fun q' => ?_
      exact contDiffOn_univ.1 (contDiffOn_lift (fun j p q =>
        (contDiff_update_oneParameter u k l j p q).contDiffOn) (w i) p' q')
    refine ((contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 h1 j) p) q).contDiffOn).congr
      fun t ht => ?_
    rw [hτS t ht, ← hlt t, hFΦ _ (hres t ht).1]
    rfl
  have hτs : ∀ δ p q, ContDiffOn ℝ ∞ (fun t => (τ t δ).1 p q) S := fun δ p q => by
    obtain ⟨v, rfl⟩ := HeegaardLocus.surjective_lift_letters hab δ
    refine (contDiffOn_lift hent v p q).congr fun t _ => ?_
    rw [lift_letterTuple]
    rfl
  set L : ℝ → irreducibleLocus Γ₁ := fun t =>
    if ht : t ∈ S then ⟨RepSpace.mk (σ t), hirr t ht⟩ else ⟨RepSpace.mk ρA, hρA⟩ with hL
  have hLS : ∀ t ∈ S, (L t).1 = RepSpace.mk (σ t) := fun t ht => by simp [hL, dif_pos ht]
  have hL0 : L 0 = ⟨RepSpace.mk ρA, hρA⟩ := Subtype.ext (by rw [hLS 0 hS0, hσ0])
  have hMS : ∀ t ∈ S, ((h ∘ r ∘ L) t).1 = RepSpace.mk (τ t) := fun t ht => by
    have e1 : L t = ⟨_, hirr t ht⟩ := Subtype.ext (hLS t ht)
    have e2 : r ⟨_, hirr t ht⟩ = ⟨_, (hres t ht).1⟩ := Subtype.ext (hres t ht).2
    simp only [Function.comp_apply, e1, e2, hσ'h t ht, hτ, dif_pos ht]
  have hσd : ∀ δ p q, DifferentiableAt ℝ (fun t => (σ t δ).1 p q) 0 := fun δ p q =>
    ((hσs δ p q).differentiable (by simp)) 0
  have hτd : ∀ δ p q, DifferentiableAt ℝ (fun t => (τ t δ).1 p q) 0 := fun δ p q =>
    ((hτs δ p q).contDiffAt (hSopen.mem_nhds hS0)).differentiableAt (by simp)
  refine ⟨familyVelocity σ 0 1, hσ0 ▸ familyVelocity_mem_cocycles hσd 1,
    familyVelocity τ 0 1, hτ0 ▸ familyVelocity_mem_cocycles hτd 1, ?_, ?_, ?_⟩
  · funext ⟨j, s⟩
    refine (congrFun (su2CoordLin_familyVelocity hσd (x₁ j) (c := c) j
      (Filter.Eventually.of_forall fun t => (hσx t j).symm)) s).trans ?_
    rw [hc0]
    refine Eq.trans ?_ (congrFun (slotBlock_mulVec u _ j) s).symm
    rw [hc, velocity_update]
  · funext ⟨j, s⟩
    rw [slotCoords_apply]
    refine (congrFun (su2CoordLin_familyVelocity hτd (letters a b j)
      (c := fun t => Φ (restriction w (c t))) j ?_) s).trans ?_
    · filter_upwards [hSopen.mem_nhds hS0] with t ht
      exact (congrFun (hτS t ht) j).symm
    · refine Eq.trans ?_ (congrFun (slotBlock_mulVec (letterTuple a b ρ) _ j) s).symm
      rw [hc0, ← hx, mulVec_single_one]
      rfl
  · have h1 := hΓ₁.mfderiv_of_family hSopen (fun δ p q => (hσs δ p q).contDiffOn) hLS hS0
      (hσ0 ▸ hρA) (1 : ℝ)
    have h2 := hΓ.mfderiv_of_family hSopen hτs hMS hS0 (hτ0 ▸ hρ) (1 : ℝ)
    have hrs : ContMDiff (𝓡 m) (𝓡 n) ∞ (h ∘ r) := hh.comp (contMDiff_of_isRestriction hr)
    have hL' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 m) L 0 :=
      (contMDiffAt_of_family (n := m) hSopen (fun δ p q => (hσs δ p q).contDiffOn) hLS
        hS0).mdifferentiableAt (by simp)
    rw [show h ∘ r ∘ L = (h ∘ r) ∘ L from rfl,
      mfderiv_comp (0 : ℝ) (hrs.mdifferentiableAt (by simp)) hL'] at h2
    replace h2 := (congrArg (mfderiv (𝓡 m) (𝓡 n) (h ∘ r) (L 0)) h1).symm.trans h2
    revert h2
    generalize familyVelocity σ 0 1 = f
    generalize familyVelocity τ 0 1 = G
    generalize hσ0 ▸ hρA = p1
    generalize hτ0 ▸ hρ = p2
    revert p1 p2
    rw [hσ0, hτ0, hL0]
    intro p1 p2 h2
    exact h2

/-- The differential of a moved restriction in coordinates. -/
theorem exists_mfderiv_cocycle (hΓ₁ : HasTangentCharts Γ₁ m) (hΓ : HasTangentCharts Γ n)
    (hab : IsStandardGenerators a b)
    (hw : ∀ k, x₁.repr (φ (letters a b k)) = w k)
    (hr : ∀ y, RepSpace.IsRestriction φ y.1 (r y).1) (hh : ContMDiff (𝓡 n) (𝓡 n) ∞ h)
    {F : (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hFΦ : ∀ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ, RepSpace.mk σ ∈ irreducibleLocus Γ →
      F (entries (letterTuple a b σ)) = entries (Φ (letterTuple a b σ)))
    (hΦ : ∀ (σ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (hσ : RepSpace.mk σ ∈ irreducibleLocus Γ),
      ∃ (σ' : Γ →* specialUnitaryGroup (Fin 2) ℂ) (hσ' : RepSpace.mk σ' ∈ irreducibleLocus Γ),
        h ⟨RepSpace.mk σ, hσ⟩ = ⟨RepSpace.mk σ', hσ'⟩ ∧
          letterTuple a b σ' = Φ (letterTuple a b σ))
    {ρA : Γ₁ →* specialUnitaryGroup (Fin 2) ℂ} (hρA : RepSpace.mk ρA ∈ irreducibleLocus Γ₁)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (hx : letterTuple a b ρ = Φ (restriction w fun k => ρA (x₁ k))) (ξ : Fin g × Fin 3 → ℝ) :
    ∃ f ∈ cocycles ρA, ∃ G ∈ cocycles ρ,
      (fun p : Fin g × Fin 3 => su2CoordLin p.2 (f (x₁ p.1))) =
          slotBlock (fun j => ρA (x₁ j)) *ᵥ ξ ∧
        slotCoords a b G = slotBlock (letterTuple a b ρ) *ᵥ
          (differentialMatrix (Φ ∘ restriction w) (fun j => ρA (x₁ j)) *ᵥ ξ) ∧
        mfderiv (𝓡 m) (𝓡 n) (h ∘ r) ⟨RepSpace.mk ρA, hρA⟩ (tangentOfCocycle hρA f) =
          tangentOfCocycle (n := n) hρ G := by
  choose f hf G hG hfc hGc hd using fun p : Fin g × Fin 3 =>
    exists_mfderiv_cocycle_single x₁ hΓ₁ hΓ hab hw hr hh hF hFΦ hΦ hρA hρ hx p.1 p.2
  have hξ : ξ = ∑ p, ξ p • Pi.single p (1 : ℝ) := by
    funext q
    simp [Pi.single_apply]
  refine ⟨∑ p, ξ p • f p, Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hf p),
    ∑ p, ξ p • G p, Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hG p), ?_, ?_, ?_⟩
  · conv_rhs => rw [hξ]
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, mulVec_sum, mulVec_smul,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => congrArg (ξ p * ·) (congrFun (hfc p) q)
  · conv_rhs => rw [hξ]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, hGc]
  · simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun p _ => congrArg (ξ p • ·) (hd p)

end Casson.HeegaardSign

end
