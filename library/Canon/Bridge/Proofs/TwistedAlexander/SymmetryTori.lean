/-
A class with finite-dimensional cyclic cover homology is non-trivial on every boundary torus.
-/
import Canon.Alexander.Module
import Canon.Lemmas.Alexander.Module
import Canon.Lemmas.Manifold3.BoundaryTori
import Canon.Lemmas.Manifold3.Hyperbolisation.ClassVanishingOnTorus
import Canon.Lemmas.Manifold3.VirtualFibring.Cover
import Canon.Manifold3.Hyperbolisation.Proofs.ReductionCover

/-!
# Classes on the boundary tori

Let `ψ` map the fundamental group of a compact oriented 3-manifold bounded by tori onto the
integers, with kernel of finite first rational Betti number `n`.  A torus on which `ψ` vanishes
lifts to `m` tori in the cyclic cover of degree `m`, whose first Betti number is at most `n + 1`;
by half lives it has at most `n + 1` boundary tori, so there is no such torus.

## Main results

* `Manifold3.BoundaryTori.exists_map_ne_one_of_finiteDimensional`
-/

open AlgebraicTopology Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Alexander

/-- The rational characters of a subgroup between the kernel of a surjection onto the integers
and the group are at most one more than those of the kernel. -/
theorem finrank_addMonoidHom_le {G : Type*} [Group G] (ψ : G →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) [FiniteDimensional ℚ (Alexander.Module ψ hψ →+ ℚ)]
    (K : Subgroup G) {g₁ : G} (hg₁ : g₁ ∈ K) (hle : ψ.ker ≤ K)
    (hK : ∀ x ∈ K, ∃ j : ℤ, ψ x = ψ g₁ ^ j) :
    ∃ _ : FiniteDimensional ℚ (Additive K →+ ℚ),
      finrank ℚ (Additive K →+ ℚ) ≤ finrank ℚ (Alexander.Module ψ hψ →+ ℚ) + 1 := by
  let A : (Additive K →+ ℚ) → (Alexander.Module ψ hψ →+ ℚ) := fun f =>
    (MonoidHom.toAdditiveLeft (Abelianization.lift
      (f.toMultiplicativeRight.comp (Subgroup.inclusion hle))) :
        Additive (Abelianization ψ.ker) →+ ℚ)
  have hA : ∀ f k, A f (Module.mk ψ hψ k) = f (Additive.ofMul (Subgroup.inclusion hle k)) :=
    fun f k => rfl
  let L : (Additive K →+ ℚ) →ₗ[ℚ] (Alexander.Module ψ hψ →+ ℚ) × ℚ :=
    { toFun := fun f => (A f, f (Additive.ofMul ⟨g₁, hg₁⟩))
      map_add' := fun f f' => Prod.ext (AddMonoidHom.ext fun x => by
        obtain ⟨k, rfl⟩ := Module.mk_surjective ψ hψ x
        simp [hA]) rfl
      map_smul' := fun c f => Prod.ext (AddMonoidHom.ext fun x => by
        obtain ⟨k, rfl⟩ := Module.mk_surjective ψ hψ x
        simp [hA]) rfl }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Additive.ofMul.surjective x
    obtain ⟨j, hj⟩ := hK x hx
    have hker : x * (g₁ ^ j)⁻¹ ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hj, mul_inv_cancel]
    have h1 : f (Additive.ofMul (Subgroup.inclusion hle ⟨_, hker⟩)) = 0 := by
      rw [← hA, show A f = 0 from congrArg Prod.fst hf]
      rfl
    have hx' : (⟨x, hx⟩ : K) = Subgroup.inclusion hle ⟨_, hker⟩ * ⟨g₁, hg₁⟩ ^ j :=
      Subtype.ext (by simp)
    rw [hx', ofMul_mul, map_add, h1, ofMul_zpow, map_zsmul,
      show f (Additive.ofMul ⟨g₁, hg₁⟩) = 0 from congrArg Prod.snd hf, smul_zero, add_zero]
    rfl
  refine ⟨FiniteDimensional.of_injective L hL, ?_⟩
  refine (LinearMap.finrank_le_finrank_of_injective hL).trans_eq ?_
  rw [finrank_prod, finrank_self]

end Alexander

namespace Manifold3

/-- Boundary tori are a toroidal boundary. -/
theorem BoundaryTori.hasToroidalBoundary {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ} (τ : BoundaryTori M k) :
    HasToroidalBoundary M := by
  let e : Fin k × (Circle × Circle) → M := fun v => τ.torus v.1 v.2
  have hc : Continuous e :=
    continuous_prod_of_discrete_left.2 fun i => (τ.isEmbedding i).continuous
  have hi : Function.Injective e := fun ⟨i, a⟩ ⟨j, b⟩ h => by
    obtain rfl : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (τ.disjoint hne) (mem_range_self a) ⟨b, h.symm⟩
    exact Prod.ext rfl ((τ.isEmbedding i).injective h)
  have hr : range e = TopManifold.boundary 3 M := by
    rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range]
    exact Set.ext fun x => ⟨fun ⟨v, hv⟩ => mem_iUnion.2 ⟨v.1, v.2, hv⟩,
      fun hx => let ⟨i, a, ha⟩ := mem_iUnion.1 hx; ⟨(i, a), ha⟩⟩
  exact ⟨k, ⟨((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)).symm⟩⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Half lives bounds the tori.**  A compact oriented 3-manifold has at most as many boundary
tori as independent rational characters. -/
theorem BoundaryTori.le_finrank_addMonoidHom (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) (x : M)
    [FiniteDimensional ℚ (Additive (FundamentalGroup M x) →+ ℚ)] :
    k ≤ finrank ℚ (Additive (FundamentalGroup M x) →+ ℚ) := by
  classical
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.pathConnectedSpace
  obtain ⟨hhalf, hfd⟩ := τ.finrank_le_two_mul_finrank_range_restrict o
  let e := singularCohomologyOneTorusEquiv ℚ ℚ
  have : FiniteDimensional ℚ (singularCohomologyB ℚ (Circle × Circle) ℚ 1) :=
    Module.Finite.equiv e.symm
  have htwo : finrank ℚ (singularCohomologyB ℚ (Circle × Circle) ℚ 1) = 2 := by
    rw [e.finrank_eq, finrank_prod, finrank_self]
  have hbig : k * 2 ≤ finrank ℚ (singularCohomologyB ℚ (Fin k × (Circle × Circle)) ℚ 1) := by
    have h := LinearMap.finrank_range_le (LinearMap.pi fun i : Fin k =>
      singularCohomologyB.map ℚ ℚ 1 (finTorusIncl i))
    rwa [range_restrict_finTori_eq_top k, finrank_top, finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, htwo, smul_eq_mul] at h
  let ev := singularCohomologyOneEquivHom ℚ M ℚ x
  have : FiniteDimensional ℚ (singularCohomologyB ℚ M ℚ 1) := Module.Finite.equiv ev.symm
  have h1 := LinearMap.finrank_range_le (singularCohomologyB.map ℚ ℚ 1 τ.toriMap)
  have h2 := ev.finrank_eq
  omega

omit [SecondCountableTopology M] in
/-- **The class on a torus.**  If the kernel of a class onto the integers has finitely many
independent rational characters, the class does not vanish on the loops of any boundary torus. -/
theorem BoundaryTori.exists_map_ne_one_of_finiteDimensional (o : Manifold.Orientation (𝓡∂ 3) M)
    {k : ℕ} (τ : BoundaryTori M k) {x₀ : M} (ψ : FundamentalGroup M x₀ →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) [FiniteDimensional ℚ (Alexander.Module ψ hψ →+ ℚ)] (i₀ : Fin k)
    (η : Path (τ.torus i₀ (1, 1)) x₀) :
    ∃ δ : FundamentalGroup (Circle × Circle) (1, 1),
      ψ (FundamentalGroup.fundamentalGroupMulEquivOfPath η
        (FundamentalGroup.map ⟨τ.torus i₀, (τ.isEmbedding i₀).continuous⟩ (1, 1) δ)) ≠ 1 := by
  by_contra hall
  push Not at hall
  set m : ℕ := finrank ℚ (Alexander.Module ψ hψ →+ ℚ) + 2 with hm
  -- the cover of degree `m`
  let β := (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))).comp ψ
  have hmem : ∀ x, x ∈ β.ker ↔ (m : ℤ) ∣ (ψ x).toAdd := fun x => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl
  obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd 1)
  have hgm : ∀ j : ℕ, (ψ (g ^ j)).toAdd = j := fun j => by
    rw [map_pow, hg, toAdd_pow, toAdd_ofAdd, nsmul_one]
  have : NeZero m := ⟨by omega⟩
  have : β.ker.FiniteIndex := Subgroup.finiteIndex_ker β
  obtain ⟨M', _, _, _, p, y, hy, hcon, hcpt, ht2, hsc, hp, -, hfin, hloc, hrange, hinj⟩ :=
    exists_finite_cover_of_normal x₀ β.ker
  have hbd := hasToroidalBoundary_of_isCoveringMap hp hfin τ.hasToroidalBoundary
  obtain ⟨k', τ', hcount⟩ := exists_boundaryTori hbd
  obtain ⟨o'⟩ := Manifold.nonempty_orientation_of_isLocalDiffeomorph hloc o
  -- loops fixing the base point
  have hfix : ∀ γ : FundamentalGroup M x₀, hp.monodromyPerm x₀ γ ⟨y, hy⟩ = ⟨y, hy⟩ →
      (m : ℤ) ∣ (ψ γ).toAdd := fun γ hγ => by
    rw [← hmem, ← hrange]
    refine ⟨(hp.liftPathQuotient γ ⟨y, hy⟩).cast rfl congr($hγ.symm.1), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast,
      show Path.Homotopic.Quotient.map (hp.liftPathQuotient γ ⟨y, hy⟩) p = _ from
        hp.map_liftPathQuotient γ ⟨y, hy⟩]
    exact ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
      (Path.Homotopic.Quotient.cast_cast γ _ _ _ _)).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl γ)
  -- the points over the torus
  set T : C(Circle × Circle, M) := ⟨τ.torus i₀, (τ.isEmbedding i₀).continuous⟩
  let η' := Path.Homotopic.Quotient.mk η.symm
  let A : Fin m → p ⁻¹' {x₀} := fun j => hp.monodromyPerm x₀ (g ^ (j : ℕ)) ⟨y, hy⟩
  let B : Fin m → p ⁻¹' {τ.torus i₀ (1, 1)} := fun j => hp.monodromy η' (A j)
  have hB : ∀ j, (B j : M') ∈ TopManifold.boundary 3 M' := fun j => by
    rw [← TopManifold.mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph,
      TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range, show p (B j) = _ from (B j).2]
    exact mem_iUnion.2 ⟨i₀, mem_range_self _⟩
  have hsep : Pairwise fun i j =>
      ¬ Joined (⟨B i, hB i⟩ : TopManifold.boundary 3 M') ⟨B j, hB j⟩ := by
    rintro i j hij ⟨w⟩
    let w' : Path (B i : M') (B j) := w.map continuous_subtype_val
    let l : Path (τ.torus i₀ (1, 1)) (τ.torus i₀ (1, 1)) :=
      (w'.map p.continuous).cast (B i).2.symm (B j).2.symm
    -- the loop stays on the torus
    have hl : range l ⊆ range (τ.torus i₀) := by
      obtain ⟨i', hi'⟩ := exists_subset_of_subset_iUnion_of_isClosed
        (isPreconnected_range l.continuous) (range_nonempty l)
        (fun i => isClosed_range_torus (τ.isEmbedding i).continuous) τ.disjoint (by
          rintro _ ⟨t, rfl⟩
          rw [τ.iUnion_range, ← TopManifold.boundary_eq_modelBoundary]
          exact (TopManifold.mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph _).2
            (w t).2)
      have hii : i' = i₀ := by
        by_contra hne
        exact Set.disjoint_left.1 (τ.disjoint hne) (hi' ⟨0, l.source⟩) (mem_range_self _)
      exact hii ▸ hi'
    let e := (τ.isEmbedding i₀).toHomeomorph
    let l' : Path ((1, 1) : Circle × Circle) (1, 1) :=
      { toFun := fun t => e.symm ⟨l t, hl (mem_range_self t)⟩
        continuous_toFun := by fun_prop
        source' := e.injective (by
          rw [e.apply_symm_apply]
          exact Subtype.ext l.source)
        target' := e.injective (by
          rw [e.apply_symm_apply]
          exact Subtype.ext l.target) }
    let δ : FundamentalGroup (Circle × Circle) (1, 1) :=
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l')
    have hδ : FundamentalGroup.map T (1, 1) δ =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) := by
      show Path.Homotopic.Quotient.mk (l'.map T.continuous) = _
      exact congrArg _ (Path.ext (funext fun t => congrArg Subtype.val (e.apply_symm_apply _)))
    have hlB : hp.monodromy (Path.Homotopic.Quotient.mk l) (B i) = B j :=
      hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk w') rfl
    set c := FundamentalGroup.fundamentalGroupMulEquivOfPath η (FundamentalGroup.map T (1, 1) δ)
    have hc : hp.monodromyPerm x₀ c (A i) = A j := by
      show hp.monodromy ((Path.Homotopic.Quotient.mk η.symm).trans
        ((FundamentalGroup.map T (1, 1) δ).trans (Path.Homotopic.Quotient.mk η))) (A i) = A j
      rw [hp.monodromy_trans_apply, hp.monodromy_trans_apply, hδ]
      show hp.monodromy _ (hp.monodromy (Path.Homotopic.Quotient.mk l) (B i)) = _
      rw [hlB]
      show hp.monodromy (Path.Homotopic.Quotient.mk η) (hp.monodromy η' (A j)) = A j
      rw [← hp.monodromy_trans_apply,
        show η' = (Path.Homotopic.Quotient.mk η).symm from Path.Homotopic.Quotient.mk_symm η,
        Path.Homotopic.Quotient.symm_trans, hp.monodromy_refl]
      rfl
    have h := hfix ((g ^ (j : ℕ))⁻¹ * c * g ^ (i : ℕ)) (by
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      show (hp.monodromyPerm x₀ (g ^ (j : ℕ)))⁻¹ (hp.monodromyPerm x₀ c (A i)) = _
      rw [hc, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    rw [ψ.map_mul, ψ.map_mul, ψ.map_inv, show ψ c = 1 from hall δ, mul_one, toAdd_mul, toAdd_inv,
      hgm, hgm] at h
    refine hij (Fin.ext ?_)
    obtain ⟨z, hz⟩ := h
    have hi := i.2
    have hj := j.2
    have hz' : -(m : ℤ) < m * z ∧ m * z < m := by omega
    have hz0 : z = 0 := by
      rcases lt_trichotomy z 0 with hneg | h0 | hpos
      · nlinarith
      · exact h0
      · nlinarith
    subst hz0
    omega
  have hk' : m ≤ k' := by
    simpa using hcount (fun j => (⟨B j, hB j⟩ : TopManifold.boundary 3 M')) hsep
  -- the characters of the cover
  have hgker : g ^ m ∈ β.ker := (hmem _).2 (by rw [hgm])
  obtain ⟨hfd, hrank⟩ := Alexander.finrank_addMonoidHom_le ψ hψ β.ker hgker
    (fun x hx => by rw [MonoidHom.mem_ker] at hx ⊢; simp [β, hx]) fun x hx => by
      obtain ⟨j, hj⟩ := (hmem x).1 hx
      exact ⟨j, Multiplicative.toAdd.injective (by
        rw [toAdd_zpow, hgm, hj, smul_eq_mul, mul_comm])⟩
  let ε : FundamentalGroup M' y ≃* β.ker :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
  let εh : (Additive β.ker →+ ℚ) ≃ₗ[ℚ] (Additive (FundamentalGroup M' y) →+ ℚ) :=
    { (MulEquiv.toAdditive ε).symm.addMonoidHomCongrLeft with map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℚ (Additive (FundamentalGroup M' y) →+ ℚ) := Module.Finite.equiv εh
  have h1 := τ'.le_finrank_addMonoidHom o' y
  rw [← εh.finrank_eq] at h1
  omega

end Manifold3
