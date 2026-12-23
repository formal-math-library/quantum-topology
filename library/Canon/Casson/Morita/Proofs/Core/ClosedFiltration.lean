/-
The third term of the filtration of a closed surface and the core.
-/
import Canon.Casson.Morita.Proofs.Core.ClosedHomomorphisms
import Canon.Casson.Morita.Proofs.Core.ClosedMappingClasses

/-!
# The third term of the filtration of a closed surface

An automorphism fixing the surface word that is trivial modulo the third term of the lower central
series and the word is trivial modulo the third term: its second order tensor would be `γ ⊗ Ω`,
whose two contractions `2 g γ` and `-γ` agree.  So when the automorphisms trivial modulo the third
term are products of conjugates of twists of handles, the third term of the filtration in outer
automorphisms lies in the image `K` of the twists, and the third lower central term of the Torelli
group has infinite index in it, the core of the closed surface separating the two.

## Main results

* `FiniteTypeFoundations.MoritaCore.mem_secondTrivial_of_sup`: no multiple of the word remains.
* `FiniteTypeFoundations.MoritaCore.exists_closedFiltration`: the closed surface, given `K`.
-/

open Matrix Function
open scoped commutatorElement Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)
open JohnsonKernel (Realises wordClosure)

variable {g : ℕ}

/-- Modulo the third term the closure of the surface word consists of its powers. -/
theorem wordClosure_le_zpowers_sup (g : ℕ) :
    wordClosure g ≤ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 ⊔
      Subgroup.zpowers (Surface.surfaceRelator g) := by
  refine (Subgroup.closure_le _).2 fun x hx => ?_
  obtain ⟨r, hr, hrx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
  rw [Set.mem_singleton_iff] at hr
  subst hr
  obtain ⟨u, rfl⟩ := isConj_iff.1 hrx
  rw [show u * Surface.surfaceRelator g * u⁻¹ =
    ⁅Surface.surfaceRelator g, u⁆⁻¹ * Surface.surfaceRelator g by
      rw [commutatorElement_inv, commutatorElement_def]; group]
  refine mul_mem (Subgroup.mem_sup_left (inv_mem ?_))
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  exact Subgroup.commutator_mem_commutator
    (JohnsonKernel.mem_commutator_of_cl_eq_zero cl_surfaceRelator) (Subgroup.mem_top u)

/-- The second order function at a power of the surface word. -/
theorem secondFun_relator_zpow (m : ℤ) :
    secondFun (Surface.surfaceRelator g ^ m) = (2 * m) • omegaMatrix g := by
  have hR : ∀ i : ℤ, cl (Surface.surfaceRelator g ^ i) = 0 := fun i =>
    (secondFun_of_mem_normalClosure
      (Subgroup.zpow_mem (Subgroup.normalClosure {Surface.surfaceRelator g})
        (Subgroup.subset_normalClosure (Set.mem_singleton _)) i)).1
  have h1 : secondFun (Surface.surfaceRelator g) = (2 : ℤ) • omegaMatrix g := by
    have h := secondFun_surfaceRelator (1 : Aut g)
    rw [MulAut.one_apply, classMatrix_one, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one] at h
    rw [h]
    simp only [omegaMatrix]
    module
  have hstep : ∀ i : ℤ, secondFun (Surface.surfaceRelator g ^ (i + 1)) =
      secondFun (Surface.surfaceRelator g ^ i) + (2 : ℤ) • omegaMatrix g := fun i => by
    rw [_root_.zpow_add_one, secondFun_mul, hR, h1, map_zero, LinearMap.zero_apply, add_zero]
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, mul_zero, zero_smul]; exact quadraticLift_one _ _
  | succ i ih => rw [hstep, ih, mul_add, mul_one, add_smul]
  | pred i ih =>
    refine add_right_cancel ((hstep (-(i : ℤ) - 1)).symm.trans ?_)
    rw [sub_add_cancel, ih, mul_sub, mul_one, ← add_smul, sub_add_cancel]

/-- **No multiple of the surface word remains.**  An automorphism fixing the surface word that is
trivial modulo the third term and the word is trivial modulo the third term. -/
theorem mem_secondTrivial_of_sup (hg : 1 ≤ g) {α : wordStabilizer g}
    (h : ∀ z, (α : Aut g) z * z⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 ⊔ wordClosure g) :
    α ∈ secondTrivial g := by
  set L := (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2
  have hdec : ∀ a, ∃ (y : FreeGroup (Fin g ⊕ Fin g)) (m : ℤ), y ∈ L ∧
      (α : Aut g) (FreeGroup.of a) = y * Surface.surfaceRelator g ^ m * FreeGroup.of a := by
    intro a
    obtain ⟨y, hy, r, hr, e⟩ := Subgroup.mem_sup_of_normal_left.1
      (sup_le le_sup_left (wordClosure_le_zpowers_sup g) (h (FreeGroup.of a)))
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hr
    exact ⟨y, m, hy, by rw [e, inv_mul_cancel_right]⟩
  choose y m hy hα using hdec
  have hR : ∀ i : ℤ, cl (Surface.surfaceRelator g ^ i) = 0 := fun i =>
    (secondFun_of_mem_normalClosure
      (Subgroup.zpow_mem (Subgroup.normalClosure {Surface.surfaceRelator g})
        (Subgroup.subset_normalClosure (Set.mem_singleton _)) i)).1
  have hval : ∀ a, cl ((α : Aut g) (FreeGroup.of a)) = Pi.single a 1 ∧
      secondFun ((α : Aut g) (FreeGroup.of a)) = (2 * m a) • omegaMatrix g := fun a => by
    obtain ⟨h1, h2, -⟩ := thirdLift_of_mem_two (hy a)
    replace h2 : secondFun (y a) = 0 := by
      rw [← thirdLift_second, h2, Matrix.transpose_zero, sub_zero]
    refine ⟨?_, ?_⟩
    · rw [hα, cl_mul, cl_mul, h1, hR, cl_of, zero_add, zero_add]
    · rw [hα, secondFun_mul, secondFun_mul, cl_mul, h1, h2, hR,
        show secondFun (FreeGroup.of a) = 0 from quadraticLift_of _ _ a, secondFun_relator_zpow]
      simp
  have hM : classMatrix (α : Aut g) = 1 := by
    ext p a
    simp [classMatrix, (hval a).1, Matrix.one_apply, Pi.single_apply]
  let γ : Vec g := Sum.elim (fun i => -(2 * m (.inr i))) fun i => 2 * m (.inl i)
  have ht : tensor (α : Aut g) = outer γ := by
    refine eq_of_pairing_eq fun a => ?_
    have h0 : secondFun ((α : Aut g) (FreeGroup.of a)) =
        -pairing (tensor (α : Aut g)) (cl ((α : Aut g) (FreeGroup.of a))) := by
      rw [pairing_tensor, displacement, MulAut.inv_apply_self,
        show secondFun (FreeGroup.of a) = 0 from quadraticLift_of _ _ a]
      simp
    rw [(hval a).1, (hval a).2] at h0
    rw [← neg_eq_iff_eq_neg] at h0
    rw [← h0]
    rcases a with i | i <;> simp [outer, γ, -zsmul_eq_mul]
  have hγ : γ = 0 := by
    have h1 := contractFirst_tensor α
    have h2 := contractSecond_tensor α
    rw [hM, Matrix.one_mulVec, sub_self, smul_zero, add_zero, ← h1, ht] at h2
    funext p
    have h3 := congrFun h2 p
    have e1 : contractFirst (outer γ) p = 2 * (g : ℤ) * γ p := by
      show contractForm (γ p • omegaMatrix g) = _
      rw [map_smul, contractForm_omegaMatrix, smul_eq_mul, mul_comm]
    have e2 : contractSecond (outer γ) p = -γ p := by
      have : (omegaMatrix g * omegaMatrix g) *ᵥ γ = -γ := by
        rw [omegaMatrix_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec]
      rw [← Pi.neg_apply, ← this, ← Matrix.mulVec_mulVec]
      simp only [contractSecond, outer, Matrix.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
    rw [e1, e2] at h3
    have : (2 * (g : ℤ) + 1) * γ p = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by omega)
  have hm : ∀ a, m a = 0 := fun a => by
    rcases a with i | i
    · have := congrFun hγ (.inr i)
      simp only [γ, Sum.elim_inr, Pi.zero_apply] at this
      omega
    · have := congrFun hγ (.inl i)
      simp only [γ, Sum.elim_inl, Pi.zero_apply] at this
      omega
  intro z
  induction z using FreeGroup.induction_on with
  | C1 => simp
  | of a => rw [hα, hm, zpow_zero, mul_one, mul_inv_cancel_right]; exact hy a
  | inv_of a ih =>
    rw [map_inv, inv_inv]
    exact (Subgroup.Normal.mem_comm_iff inferInstance).1 (by simpa using inv_mem ih)
  | mul u v hu hv =>
    rw [map_mul, _root_.mul_inv_rev, show (α : Aut g) u * (α : Aut g) v * (v⁻¹ * u⁻¹) =
      (α : Aut g) u * u⁻¹ * (u * ((α : Aut g) v * v⁻¹) * u⁻¹) by group]
    exact mul_mem hu (Subgroup.Normal.conj_mem inferInstance _ hv u)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {x₀ : S}
  {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x₀}
  {Φ : wordStabilizer g →* Surface.Mod o (∅ : Set S)}

/-- **The closed surface, given the image of the twists.**  With `K` the image of the twists and
the automorphisms trivial modulo the third term among their products: the invariant homomorphisms,
a generator up to commensurability with the values `12 h (g - h)`, and the filtration. -/
theorem exists_closedFiltration (hg : 2 ≤ g) [PathConnectedSpace S] (hsurj : Surjective η)
    (hker : η.ker = wordClosure g) (hΦ : Surjective Φ)
    (hind : ∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
      Φ α = QuotientGroup.mk f ∧ (f : S ≃ₜ S).Induces η (α : Aut g))
    (hΦker : ∀ α, Φ α = 1 ↔ ∃ w, Realises α w)
    (hT : secondTrivial g ≤ Subgroup.normalClosure (blockTwists g))
    {K : Subgroup (Surface.Mod o (∅ : Set S))}
    (hK : K = (Subgroup.normalClosure (blockTwists g)).map Φ) :
    (∃ f₀ : K →* Multiplicative ℤ, f₀ ≠ 1 ∧
      K.conjInvariantHoms (Multiplicative ℤ) = Subgroup.zpowers f₀) ∧
    ∃ D ∈ K.conjInvariantHoms (Multiplicative ℤ),
      (∀ f ∈ K.conjInvariantHoms (Multiplicative ℤ), ∃ m n : ℤ, m ≠ 0 ∧ f ^ m = D ^ n) ∧
      (∀ (k : K) (q : wordStabilizer g) (h : ℕ) (hh : 0 + h ≤ g) (s : ℤ),
        (k : Surface.Mod o (∅ : Set S)) = Φ (q * blockTwist 0 h hh ^ s * q⁻¹) →
          Multiplicative.toAdd (D k) = s * (12 * h * ((g : ℤ) - h))) ∧
      Surface.outerJohnsonFiltration o x₀ 3 ≤ K ∧
      (∃ a : K, (a : Surface.Mod o (∅ : Set S)) ∈ Surface.outerJohnsonFiltration o x₀ 3 ∧
        D a ≠ 1) ∧
      (∀ a : K, (a : Surface.Mod o (∅ : Set S)) ∈ (Surface.torelliGroup o).lowerCentralSeries 2 →
        D a = 1) ∧
      (Surface.torelliGroup o).lowerCentralSeries 2 ≤ Surface.outerJohnsonFiltration o x₀ 3 ∧
      ((Surface.torelliGroup o).lowerCentralSeries 2).relIndex
        (Surface.outerJohnsonFiltration o x₀ 3) = 0 := by
  obtain ⟨hcyc, D, hD, hpow, hval, ⟨a, k, hk, hne, ha3⟩, hvan⟩ :=
    exists_closedHomomorphisms hg hΦ hΦker hK
  have hmem := mem_outerJohnsonFiltration_iff_exists hg hsurj hker hΦ hind hΦker 3
  let T : Subgroup (wordStabilizer g) := (classHom.comp (wordStabilizer g).subtype).ker
  have hT1 : ∀ b ∈ T, classMatrix (b : Aut g) = 1 := fun b hb => MonoidHom.mem_ker.1 hb
  have htor : Surface.torelliGroup o = T.map Φ := by
    refine le_antisymm (fun φ hφ => ?_) ?_
    · obtain ⟨b, rfl⟩ := hΦ φ
      exact ⟨b, MonoidHom.mem_ker.2 ((apply_mem_torelliGroup_iff hsurj hker hind b).1 hφ), rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact (apply_mem_torelliGroup_iff hsurj hker hind b).2 (hT1 b hb)
  have hlcs : ∀ φ ∈ (Surface.torelliGroup o).lowerCentralSeries 2,
      ∃ b ∈ T.lowerCentralSeries 2, Φ b = φ := fun φ hφ => by
    rw [htor, ← Subgroup.map_lowerCentralSeries] at hφ
    exact hφ
  have hle : (Surface.torelliGroup o).lowerCentralSeries 2 ≤
      Surface.outerJohnsonFiltration o x₀ 3 := fun φ hφ => by
    obtain ⟨b, hb, rfl⟩ := hlcs φ hφ
    exact (hmem _).2 ⟨b, rfl, fun z => Subgroup.mem_sup_left
      (trivial_of_mem_lowerCentralSeries hT1 2 b hb z)⟩
  have hkM : (k : Surface.Mod o (∅ : Set S)) ∈ Surface.outerJohnsonFiltration o x₀ 3 :=
    (hmem _).2 ⟨a, hk.symm, fun z => Subgroup.mem_sup_left (ha3 z)⟩
  have hzero : ∀ c : K,
      (c : Surface.Mod o (∅ : Set S)) ∈ (Surface.torelliGroup o).lowerCentralSeries 2 →
      D c = 1 := fun c hc => by
    obtain ⟨b, hb, hbc⟩ := hlcs _ hc
    exact hvan T hT1 c b hb hbc.symm
  refine ⟨hcyc, D, hD, hpow, hval, fun φ hφ => ?_, ⟨k, hkM, hne⟩, hzero, hle,
    by_contra fun hidx => ?_⟩
  · obtain ⟨b, rfl, hb⟩ := (hmem φ).1 hφ
    rw [hK]
    exact Subgroup.mem_map_of_mem Φ (hT (mem_secondTrivial_of_sup (by omega) fun z =>
      sup_le_sup_right (Subgroup.lowerCentralSeries_antitone _ (by omega)) _ (hb z)))
  · obtain ⟨n, hn, -, hn'⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hidx hkM
    have h := hzero (k ^ n) (by simpa using hn'.1)
    rw [map_pow, pow_eq_one_iff_left (by omega)] at h
    exact hne h

end FiniteTypeFoundations.MoritaCore
