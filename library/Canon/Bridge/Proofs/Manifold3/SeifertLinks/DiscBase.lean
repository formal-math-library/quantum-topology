import Canon.Bridge.Proofs.Manifold3.SeifertLinks.OrbifoldHom
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.GroupTheory.NoncyclicPair

/-!
# At most one exceptional fibre over a plane with a cyclic group

A Seifert fibration over the plane whose space has cyclic fundamental group has at most one
exceptional fibre.  Were there two, there would be a representation of the group in the
permutations of a group with two torsion elements in no common cyclic subgroup, taking parallels
of the two fibres to conjugates of nontrivial powers of these.

* `Manifold3.SeifertFibration.subsingleton_compl_regularPart`.
-/

open Set Topology unitInterval VanKampen
open scoped Real OnePoint

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A Seifert fibration over the plane with cyclic fundamental group has at most one exceptional
fibre. -/
theorem SeifertFibration.subsingleton_compl_regularPart (S : SeifertFibration M)
    (hM : TopManifold.boundary 3 M = ∅) [LocallyPathConnectedSpace M]
    (hcyc : ∀ x : M, IsCyclic (FundamentalGroup M x)) (ψ₀ : Quotient S.fibres ≃ₜ ℂ) :
    (S.regularPartᶜ : Set (Quotient S.fibres)).Subsingleton := by
  intro a ha b hb
  by_contra hab
  have hz : ψ₀ b - ψ₀ a ≠ 0 := sub_ne_zero.2 fun e => hab (ψ₀.injective e).symm
  let ψ : Quotient S.fibres → OnePoint ℂ :=
    ((↑) : ℂ → OnePoint ℂ) ∘ (ψ₀.trans ((Homeomorph.addRight (-ψ₀ a)).trans
      (Homeomorph.mulRight₀ (ψ₀ b - ψ₀ a)⁻¹ (inv_ne_zero hz))))
  have hψ : IsOpenEmbedding ψ := OnePoint.isOpenEmbedding_coe.comp (Homeomorph.isOpenEmbedding _)
  have hψa : ψ a = ((0 : ℂ) : OnePoint ℂ) := by simp [ψ]
  have hψb : ψ b = ((1 : ℂ) : OnePoint ℂ) := by simp [ψ, ← sub_eq_add_neg, hz]
  set s : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞}ᶜ with hs
  have hso : IsOpen s := (((finite_singleton _).insert _).insert _).isClosed.isOpen_compl
  have hsc : IsPreconnected (s ∩ range ψ) := by
    have h1 : IsPathConnected ({0, 1}ᶜ : Set ℂ) := by
      refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_ (Set.toFinite _).countable
      rw [Complex.rank_real_complex]
      exact Nat.one_lt_ofNat
    have h2 : s ∩ range ψ = ((↑) : ℂ → OnePoint ℂ) '' ({0, 1}ᶜ : Set ℂ) := by
      rw [show range ψ = range ((↑) : ℂ → OnePoint ℂ) from
        (Homeomorph.surjective _).range_comp _]
      ext y
      induction y using OnePoint.rec with
      | infty => simp [hs]
      | coe z => simp [hs, OnePoint.coe_injective.mem_set_image]
    rw [h2]
    exact h1.isConnected.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  let pr : C(M, OnePoint ℂ) := ⟨fun x => ψ (S.fibreMk x), hψ.continuous.comp S.continuous_fibreMk⟩
  let B : Fin 2 → Quotient S.fibres := ![a, b]
  have hBne : ∀ i, B i ∉ S.regularPart := fun i => by
    fin_cases i
    exacts [ha, hb]
  have hψB : ∀ i, ψ (B i) = ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] i.castSucc :=
    fun i => by fin_cases i; exacts [hψa, hψb]
  have hnh : ∀ i, s ∪ {ψ (B i)} ∈ 𝓝 (ψ (B i)) := fun i => by
    have hfin : (sᶜ \ {ψ (B i)}).Finite := by
      rw [hs, compl_compl]
      exact (((finite_singleton _).insert _).insert _).sdiff
    refine Filter.mem_of_superset (hfin.isClosed.isOpen_compl.mem_nhds (by simp)) fun y hy => ?_
    by_cases h : y ∈ s
    · exact Or.inl h
    · exact Or.inr (not_not.1 fun e => hy ⟨h, e⟩)
  choose p q φ C hφ hC hprφ hC0 hCs hq using
    fun i => S.exists_tube_irregular hM hψ (hnh i) (hBne i)
  -- the group
  obtain ⟨P₀, hP₀, hd₀⟩ := Nat.exists_prime_and_dvd (show q 0 ≠ 1 by have := hq 0; omega)
  obtain ⟨P₁, hP₁, hd₁⟩ := Nat.exists_prime_and_dvd (show q 1 ≠ 1 by have := hq 1; omega)
  obtain ⟨G, _, g, h, hg1, hh1, hg, hh, hnc⟩ := Group.exists_pair_not_mem_zpowers hP₀ hP₁
  obtain ⟨Φ, d, hd, e, hΦ, hd0, hds, hval⟩ := exists_isCocycleOn_thricePunctured g h
  let F : Fin 2 → G := fun i =>
    Φ _ _ ((Path.segment 0 (0 + 2 * π * Complex.I)).map (chartExp (hC i).continuous).continuous)
  have hgen : ∀ i : Fin 2, ![g, h] i ^ q i = 1 ∧ ![g, h] i ≠ 1 := by
    intro i
    fin_cases i
    · exact ⟨pow_eq_one_iff_modEq.2 ((Nat.modEq_zero_iff_dvd).2
        ((orderOf_dvd_of_pow_eq_one hg).trans hd₀)), hg1⟩
    · exact ⟨pow_eq_one_iff_modEq.2 ((Nat.modEq_zero_iff_dvd).2
        ((orderOf_dvd_of_pow_eq_one hh).trans hd₁)), hh1⟩
  have hval' : ∀ i : Fin 2, ![g, h, (h * g)⁻¹] i.castSucc = ![g, h] i := fun i => by
    fin_cases i <;> rfl
  have hCd : ∀ i : Fin 2, C i 0 = d i.castSucc 0 := fun i => by rw [hC0, hd0, hψB]
  have hF : ∀ i : Fin 2, ∃ (u : G) (n : ℤ), F i = u * ![g, h] i ^ n * u⁻¹ := fun i => by
    obtain ⟨u, n, hu⟩ := hΦ.exists_turn_eq_conj (hC i) (hd _) (hCd i) (hCs i) (hds _) 0
      (e i.castSucc)
    exact ⟨u, n, hu.trans (by rw [hval, hval'])⟩
  choose u n hu using hF
  have hFq : ∀ i, F i ^ q i = 1 := fun i => by
    rw [hu, conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm (n i), zpow_mul, zpow_natCast,
      (hgen i).1, one_zpow, mul_one, mul_inv_cancel]
  have hF0 : ∀ i, F i ≠ 1 := fun i h1 => by
    obtain ⟨v, m, hv⟩ := hΦ.exists_turn_eq_conj (hd i.castSucc) (hC i) (hCd i).symm (hds _)
      (hCs i) (e i.castSucc) 0
    rw [hval, hval', show Φ _ _ ((Path.segment 0 (0 + 2 * π * Complex.I)).map
      (chartExp (hC i).continuous).continuous) = 1 from h1] at hv
    simp at hv
    exact (hgen i).2 hv
  have hP : ∀ i, C i 0 ∉ s := fun i => by
    rw [hC0, hψB]
    fin_cases i <;> simp [hs]
  have hPs : ∀ x, pr x ∉ s → ∃ i, pr x = C i 0 := fun x hx => by
    simp only [hs, mem_compl_iff, not_not, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with hx | hx | hx
    · exact ⟨0, hx.trans (hψa.symm.trans (hC0 0).symm)⟩
    · exact ⟨1, hx.trans (hψb.symm.trans (hC0 1).symm)⟩
    · exact absurd hx (OnePoint.coe_ne_infty _)
  have hbase : ∀ i, pr (φ i (1, 1)) ∈ s := fun i => by
    rw [show pr (φ i (1, 1)) = _ from hprφ i _]
    exact hCs i _ fun h0 => one_ne_zero ((tubeProj_eq_zero_iff (p := p i) (hφ i).ne_zero).1 h0)
  have hpc := S.isPathConnected_preimage pr hψ (fun _ => rfl) hso hsc (hbase 0)
  obtain ⟨Ψ, hΨ⟩ := S.exists_perm_hom_of_cocycle hM pr hψ (fun _ => rfl) hso hsc hΦ hφ hC
    hprφ hP hCs hPs hFq (φ 0 (1, 1)) (hbase 0)
  -- parallels of the two fibres
  have hloop : ∀ i, ∃ (l : Path (φ 0 (1, 1)) (φ 0 (1, 1))) (v : G), (∀ t, pr (l t) ∈ s) ∧
      (Φ _ _ (l.map pr.continuous))⁻¹ = v * ![g, h] i ^ (n i * p i) * v⁻¹ ∧
        ![g, h] i ^ (n i * p i) ≠ 1 := by
    intro i
    let w : I → Circle := fun t => Circle.exp (2 * π * t)
    let l : Path (φ i (1, 1)) (φ i (1, 1)) :=
      { toFun := fun t => φ i (1, w t)
        continuous_toFun := (hφ i).isOpenEmbedding.continuous.comp
          (continuous_const.prodMk (Circle.exp.continuous.comp (by fun_prop)))
        source' := congrArg (φ i) (Prod.ext rfl (by simp [w]))
        target' := congrArg (φ i) (Prod.ext rfl (by simp [w])) }
    have hls : ∀ t, pr (l t) ∈ s := fun t => by
      rw [show pr (l t) = _ from hprφ i _]
      exact hCs i _ fun h0 => one_ne_zero ((tubeProj_eq_zero_iff (p := p i) (hφ i).ne_zero).1 h0)
    obtain ⟨c, hc⟩ := hpc.joinedIn _ (hbase 0) _ (hbase i)
    refine ⟨(c.trans l).trans c.symm, Φ _ _ (c.map pr.continuous) *
      Φ _ _ ((Path.segment (0 : ℂ) 0).map (chartExp (hC i).continuous).continuous) * u i,
      Path.trans_mem (Path.trans_mem hc hls) (Path.symm_mem hc), ?_, ?_⟩
    · rw [Path.map_trans, Path.map_trans, ← Path.map_symm,
        hΦ.1 _ _ (Path.trans_mem hc hls) (Path.symm_mem hc), hΦ.1 _ _ hc hls,
        hΦ.symm _ hc, congr_of_forall_eq Φ (l.map pr.continuous)
          ((Path.segment 0 (0 + ((-(p i)) : ℤ) * (2 * π * Complex.I))).map
            (chartExp (hC i).continuous).continuous) fun t => ?_,
        hΦ.segment_int_period (fun z => hCs i _ (Complex.exp_ne_zero _)) (fun z => by
          simp [Complex.exp_add, Complex.exp_two_pi_mul_I]) 0 0 (-(p i))]
      · simp only [show Φ _ _ ((Path.segment (0 : ℂ) (0 + 2 * π * Complex.I)).map
          (chartExp (hC i).continuous).continuous) = F i from rfl, hu, conj_zpow, ← zpow_mul]
        group
      · change pr (φ i (1, w t)) = C i (Complex.exp _)
        rw [show pr (φ i (1, w t)) = _ from hprφ i _]
        congr 1
        simp only [tubeProj, w, one_pow, one_mul, ← Circle.exp_zsmul, Circle.coe_exp,
          Path.segment_apply, AffineMap.lineMap_apply_module]
        congr 1
        simp
        ring
    · intro h1
      refine hF0 i (eq_one_of_zpow_eq_one (hφ i).isCoprime ?_
        (by rw [zpow_natCast]; exact hFq i))
      rw [hu, conj_zpow, ← zpow_mul, h1, mul_one, mul_inv_cancel]
  choose l v hls hlv hl1 using hloop
  -- their classes lie in one cyclic subgroup
  let ρ : G →* Equiv.Perm G := MonoidHom.mk' (fun x => Equiv.mulRight x⁻¹) fun x y =>
    Equiv.ext fun z => by simp [mul_assoc]
  have hρ : Function.Injective ρ := fun x y hxy => by
    simpa [ρ] using congrArg (fun f : Equiv.Perm G => f 1) hxy
  obtain ⟨Γ, hΓ⟩ := (hcyc (φ 0 (1, 1))).exists_generator
  let K := (Subgroup.zpowers (Ψ Γ)).comap ρ
  have : IsCyclic K := isCyclic_of_injective (ρ.subgroupComap (Subgroup.zpowers (Ψ Γ)))
    fun x y hxy => Subtype.ext (hρ (congrArg Subtype.val hxy))
  obtain ⟨⟨x, hx⟩, hxK⟩ := IsCyclic.exists_generator (α := K)
  have hmem : ∀ i, v i * ![g, h] i ^ (n i * p i) * (v i)⁻¹ ∈ Subgroup.zpowers x := fun i => by
    have hK : v i * ![g, h] i ^ (n i * p i) * (v i)⁻¹ ∈ K := by
      rw [Subgroup.mem_comap, ← hlv]
      have h1 := hΨ (l i) (hls i)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
        (hΓ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l i))))
      rw [← hk, map_zpow] at h1
      exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa [ρ] using h1⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hxK ⟨_, hK⟩)
    exact Subgroup.mem_zpowers_iff.2 ⟨k, congrArg Subtype.val hk⟩
  exact (hnc x (v 0) (v 1) _ _ (hmem 0) (hmem 1)).elim (hl1 0) (hl1 1)

end Manifold3
