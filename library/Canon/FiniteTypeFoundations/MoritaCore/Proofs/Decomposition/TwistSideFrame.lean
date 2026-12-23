import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.TwistTypes
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistFrame
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistTwoBoundary
import Canon.Lemmas.Surface.OneBoundaryType

/-!
# A separating twist on the group of a bordered surface

Let a band with a height separate a surface with one boundary circle `δ`, whose heights on `δ` are
at most `0`.  At a point of `δ` there is a frame of `n + k` handles, `δ` being its relator, whose
first `n` handles, `n` the genus of the side away from `δ`, have as relator the core of the band,
up to a sign `ς`, and in which the twist of the band by `s` turns is the conjugation of these
handles by the `- ς s`-th power of that relator and fixes the others.  In every abelian quotient
of the group of the side of `δ` the class of `δ` is the `ς`-th power of that of the core, which
has infinite order there.

## Main results

* `FiniteTypeFoundations.BandTwist.exists_separating_frame_carried`: the frame, with the loops
  of the two sides.
* `FiniteTypeFoundations.BandTwist.exists_separating_frame`: the frame.
-/

open Set Topology Function Surface FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.BandTwist

open SeparatingFrame

variable {X : Type*} [TopologicalSpace X]

/-- A map which fixes a path pointwise commutes with the change of base point along it. -/
theorem mapOfEq_mulEquivOfPath (f : C(X, X)) {x y : X} (P : Path x y) (hP : ∀ t, f (P t) = P t)
    (hx : f x = x) (hy : f y = y) (g : FundamentalGroup X x) :
    mapOfEq f hy (fundamentalGroupMulEquivOfPath P g) =
      fundamentalGroupMulEquivOfPath P (mapOfEq f hx g) := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  simp only [fundamentalGroupMulEquivOfPath_apply, mapOfEq_apply, toPath, toArrow,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
  split_ifs <;> simp [hP]

/-- A map fixes the classes of the loops in a part which it fixes pointwise. -/
theorem mapOfEq_map_val_eq_self (f : C(X, X)) {A : Set X} (hA : ∀ x ∈ A, f x = x) (a : A)
    (ha : f a = a) (g : FundamentalGroup A a) :
    mapOfEq f ha (map ⟨Subtype.val, continuous_subtype_val⟩ a g) =
      map ⟨Subtype.val, continuous_subtype_val⟩ a g := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  rw [mapOfEq_apply]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  exact hA _ (q t).2

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- **A separating twist and the two sides on the fundamental group.**  The first handles are the
loops of the side away from the boundary, and an abelian character which kills the last handles
kills the side of the boundary. -/
theorem exists_separating_frame_carried (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g 1 0)
    {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ} (hb : IsHeight b h)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) b p))
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0)
    (δA : C(Circle, {x | h x ≤ 1 / 6})) (hδi : Injective δA)
    (hδb : ∀ z, (δA z : S) ∈ (𝓡∂ 2).boundary S) :
    ∃ (n k : ℕ) (e : FreeGroup (Fin (n + k) ⊕ Fin (n + k)) ≃*
        FundamentalGroup S (δA 1 : S)) (ς : ℤˣ) (P : Path (lowerCore hb 1) (δA 1)),
      g = n + k ∧ IsOfType ↥{x | 1 / 6 ≤ h x} n 1 0 ∧
      e (surfaceRelator (n + k)) = circleClass ((⟨Subtype.val, continuous_subtype_val⟩ :
        C({x | h x ≤ 1 / 6}, S)).comp δA) ∧
      e (firstHandles n k (surfaceRelator n)) =
        map ⟨Subtype.val, continuous_subtype_val⟩ (δA 1)
          (fundamentalGroupMulEquivOfPath P (circleClass (lowerCore hb))) ^ (ς : ℤ) ∧
      (∀ (H : Type) [CommGroup H] (χ : FundamentalGroup {x | h x ≤ 1 / 6} (δA 1) →* H),
        χ (circleClass δA) =
          χ (fundamentalGroupMulEquivOfPath P (circleClass (lowerCore hb))) ^ (ς : ℤ)) ∧
      (∃ χ : FundamentalGroup {x | h x ≤ 1 / 6} (δA 1) →* Multiplicative ℤ,
        χ (fundamentalGroupMulEquivOfPath P (circleClass (lowerCore hb))) =
          Multiplicative.ofAdd 1) ∧
      (∀ (H : Type) [CommGroup H] (χ : FundamentalGroup S (δA 1 : S) →* H),
        (∀ a, χ (e (lastHandles n k a)) = 1) → ∀ y : FundamentalGroup {x | h x ≤ 1 / 6} (δA 1),
          χ (map ⟨Subtype.val, continuous_subtype_val⟩ (δA 1) y) = 1) ∧
      (∀ a, ∃ y : FundamentalGroup {x | 1 / 6 ≤ h x}
          ⟨b (1, coreHeight), (hb.apply_band (1, coreHeight)).ge⟩,
        e (firstHandles n k a) = fundamentalGroupMulEquivOfPath (P.map continuous_subtype_val)
          (map ⟨Subtype.val, continuous_subtype_val⟩ _ y)) ∧
      (∀ y : FundamentalGroup {x | 1 / 6 ≤ h x}
          ⟨b (1, coreHeight), (hb.apply_band (1, coreHeight)).ge⟩,
        ∃ a, fundamentalGroupMulEquivOfPath (P.map continuous_subtype_val)
          (map ⟨Subtype.val, continuous_subtype_val⟩ _ y) = e (firstHandles n k a)) ∧
      ∀ (s : ℤ) (f : C(S, S)), (∀ p, f (b p) = b (Surface.AnnulusTwist.twist s p)) →
        (∀ x, x ∉ range b → f x = x) → ∀ hfx : f (δA 1) = δA 1,
        (∀ a, mapOfEq f hfx (e (firstHandles n k a)) = e (firstHandles n k
          (surfaceRelator n ^ (-((ς : ℤ) * s)) * a * (surfaceRelator n ^ (-((ς : ℤ) * s)))⁻¹))) ∧
        ∀ a, mapOfEq f hfx (e (lastHandles n k a)) = e (lastHandles n k a) := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨n, k, hg, hB, hA⟩ := exists_types_of_height o hS hb hsm hbij hbd
  -- the circle of the core in the two sides
  let γA := lowerCore hb
  let γB : C(Circle, {x | 1 / 6 ≤ h x}) :=
    ⟨fun z => ⟨b (z, coreHeight), (hb.apply_band (z, coreHeight)).ge⟩,
      (hb.isEmbedding.continuous.comp (Continuous.prodMk continuous_id continuous_const)).subtype_mk
        _⟩
  have hγh : ∀ z, h (b (z, coreHeight)) = 1 / 6 := fun z => hb.apply_band _
  have hγplanar : ∀ z, IsPlanarAt (b (z, coreHeight)) := fun z => by
    by_contra hp
    have hz : b (z, coreHeight) ∈ (𝓡∂ 2).boundary S := by
      rw [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin]
      exact hp
    have := hbd _ hz
    rw [hγh] at this
    norm_num at this
  have hlim : ∀ (z : Circle) (c : ℝ), (∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      b (z, projIcc 0 1 zero_le_one (1 / 6 + c * ε)) ∈ {x | 1 / 6 < h x}) →
      b (z, coreHeight) ∈ closure {x | 1 / 6 < h x} := fun z c hc => by
    refine mem_closure_of_tendsto (f := fun ε : ℝ => b (z, projIcc 0 1 zero_le_one (1 / 6 + c * ε)))
      (b := nhdsWithin (0 : ℝ) (Ioi 0)) ?_ ?_
    · have hc : Continuous fun ε : ℝ => b (z, projIcc 0 1 zero_le_one (1 / 6 + c * ε)) :=
        hb.isEmbedding.continuous.comp (continuous_const.prodMk (continuous_projIcc.comp
          (by fun_prop)))
      convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      rw [mul_zero, add_zero, projIcc_of_mem zero_le_one (by norm_num)]
      rfl
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)] with ε hε
      exact hc ε hε.1 hε.2
  have hγA : ∀ z, ¬ IsPlanarAt (γA z) := fun z => by
    refine not_isPlanarAt_of_mem_closure_compl (A := {x | h x ≤ 1 / 6}) _ (hγplanar z) ?_
    rw [show {x | h x ≤ 1 / 6}ᶜ = {x | 1 / 6 < h x} from Set.ext fun x => by simp]
    refine hlim z 1 fun ε h0 h1 => ?_
    change 1 / 6 < h _
    rw [hb.apply_band, projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
    simp [h0]
  have hγB : ∀ z, ¬ IsPlanarAt (γB z) := fun z => by
    refine not_isPlanarAt_of_mem_closure_compl (A := {x | 1 / 6 ≤ h x}) _ (hγplanar z) ?_
    refine mem_closure_of_tendsto (f := fun ε : ℝ => b (z, projIcc 0 1 zero_le_one (1 / 6 - ε)))
      (b := nhdsWithin (0 : ℝ) (Ioi 0)) ?_ ?_
    · have hc : Continuous fun ε : ℝ => b (z, projIcc 0 1 zero_le_one (1 / 6 - ε)) :=
        hb.isEmbedding.continuous.comp (continuous_const.prodMk (continuous_projIcc.comp
          (by fun_prop)))
      convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      rw [sub_zero, projIcc_of_mem zero_le_one (by norm_num)]
      rfl
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)] with ε hε
      change ¬ 1 / 6 ≤ h _
      rw [hb.apply_band, projIcc_of_mem zero_le_one ⟨by linarith [hε.2], by linarith [hε.1]⟩]
      simp [hε.1]
  have hδA : ∀ z, ¬ IsPlanarAt (δA z) := fun z hp => by
    have hz := hδb z
    rw [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hz
    have hint : (δA z : S) ∈ interior {x | h x ≤ 1 / 6} := by
      refine interior_maximal (fun x (hx : h x < 1 / 6) => le_of_lt hx)
        (isOpen_lt hb.continuous continuous_const) ?_
      exact (hbd _ (hδb z)).trans_lt (by norm_num)
    have hemb : IsOpenEmbedding
        (inclusion (interior_subset : interior {x | h x ≤ 1 / 6} ⊆ {x | h x ≤ 1 / 6})) := by
      refine ⟨IsEmbedding.inclusion _, ?_⟩
      rw [range_inclusion]
      exact isOpen_interior.preimage continuous_subtype_val
    exact hz ((isPlanarAt_subtype_iff isOpen_interior (x := ⟨_, hint⟩)).2
      (IsPlanarAt.comap hemb (x := ⟨_, hint⟩) hp))
  have hγAi : Injective γA := fun z w hzw =>
    congrArg Prod.fst (hb.isEmbedding.injective (congrArg Subtype.val hzw))
  have hγBi : Injective γB := fun z w hzw =>
    congrArg Prod.fst (hb.isEmbedding.injective (congrArg Subtype.val hzw))
  have hdisj : Disjoint (range γA) (range δA) := disjoint_left.2 fun y ⟨z, hz⟩ ⟨w, hw⟩ => by
    have h1 : h (δA w : S) = 1 / 6 := by rw [hw, ← hz]; exact hγh z
    have := hbd _ (hδb w)
    rw [h1] at this
    norm_num at this
  -- the groups of the sides
  obtain ⟨eB, heB⟩ := hB.exists_mulEquiv_circleClass γB hγBi hγB
  obtain ⟨jA, σ, s₀, P, hD, hjA⟩ := exists_frame_twoBoundary hA γA δA hγAi hδi hγA hδA hdisj
  let iA : C({x | h x ≤ 1 / 6}, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let iB : C({x | 1 / 6 ≤ h x}, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let mA : FundamentalGroup {x | h x ≤ 1 / 6} (γA 1) →*
      FundamentalGroup S (b (1, coreHeight)) := FundamentalGroup.map iA (γA 1)
  let jB : FreeGroup (Fin n ⊕ Fin n) →* FundamentalGroup S (b (1, coreHeight)) :=
    (FundamentalGroup.map iB (γB 1)).comp eB.symm.toMonoidHom
  let jA' : FreeGroup (Fin k ⊕ Fin k) →* FundamentalGroup S (b (1, coreHeight)) :=
    mA.comp jA
  have hjBR : jB (surfaceRelator n) = mA (circleClass γA) := by
    simp only [jB, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← heB,
      MulEquiv.symm_apply_apply]
    rfl
  -- van Kampen
  obtain ⟨U, Ψ, hΨ⟩ := exists_diffeomorph_lowerThird hb.isEmbedding hsm hbij
  have hht : ∀ u : U, h u = lowerHeight (Ψ.symm u).2 := fun u => by
    conv_lhs => rw [← Ψ.apply_symm_apply u, hΨ, hb.apply_band, lowerThird_snd]
  have hcoreU : ∀ z, (Ψ (z, 0) : S) = b (z, coreHeight) := fun z => by
    rw [hΨ]
    refine congrArg b (Prod.ext rfl (Subtype.ext ?_))
    rw [lowerThird_snd]
    simp [lowerHeight, coreHeight]
  have huniv : ∀ (H : Type) [Group H] (φ : FreeGroup (Fin n ⊕ Fin n) →* H)
      (φ' : FreeGroup (Fin k ⊕ Fin k) →* H),
      ∃! Θ : FundamentalGroup S (b (1, coreHeight)) →* H, Θ.comp jB = φ ∧ Θ.comp jA' = φ' := by
    intro H _ φ φ'
    obtain ⟨ΘA, ⟨hΘA, hΘC⟩, hAu⟩ := hjA H φ' (φ (surfaceRelator n))
    obtain ⟨Θ, ⟨h1, h2⟩, hu⟩ := Surface.FiniteOrderSimple.existsUnique_monoidHom_sides
      (U := (U : Set S)) U.2 Ψ.toHomeomorph.symm (A := {x | h x ≤ 1 / 6})
      (B := {x | 1 / 6 ≤ h x}) (isClosed_le hb.continuous continuous_const)
      (isClosed_le continuous_const hb.continuous)
      (isConnected_iff_connectedSpace.2 hA.connectedSpace)
      (isConnected_iff_connectedSpace.2 hB.connectedSpace)
      (eq_univ_of_forall fun x => le_total (h x) (1 / 6))
      (fun x hx => by
        have hx' : h x = 1 / 6 := le_antisymm hx.1 hx.2
        obtain ⟨p, rfl⟩ := hb.mem_range x (by rw [hx']; norm_num)
        rw [hb.apply_band] at hx'
        rw [show p = (p.1, coreHeight) from Prod.ext rfl (Subtype.ext hx'), ← hcoreU]
        exact Subtype.coe_prop _)
      (fun u => by
        change h u ≤ 1 / 6 ↔ _
        rw [hht, lowerHeight_le_iff]
        rfl)
      (fun u => by
        change 1 / 6 ≤ h u ↔ _
        rw [hht]
        refine Iff.trans ?_ ((lowerHeight_le_iff (-(Ψ.symm u).2)).trans neg_nonpos)
        simp only [lowerHeight, Real.arctan_neg, neg_div]
        constructor <;> intro hh <;> linarith)
      (γA := γA) (γB := γB) (b := b (1, coreHeight)) (fun z => (hcoreU z).symm) rfl rfl
      (fun z => rfl) ΘA (φ.comp eB.toMonoidHom)
      (by rw [hΘC, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, heB])
    have hA' : ∀ a, mapOfEq iA (rfl : iA (γA 1) = _) a = mA a :=
      mapOfEq_rfl_apply iA
    have hB' : ∀ a, mapOfEq iB (rfl : iB (γB 1) = _) a = FundamentalGroup.map iB (γB 1) a :=
      mapOfEq_rfl_apply iB
    refine ⟨Θ, ⟨?_, ?_⟩, fun Θ' hΘ' => hu Θ' ⟨?_, ?_⟩⟩
    · refine MonoidHom.ext fun a => ?_
      refine ((congrArg Θ (hB' (eB.symm a))).symm.trans
        (DFunLike.congr_fun h2 (eB.symm a))).trans ?_
      simp
    · refine MonoidHom.ext fun a => ?_
      exact ((congrArg Θ (hA' (jA a))).symm.trans (DFunLike.congr_fun h1 (jA a))).trans
        (DFunLike.congr_fun hΘA a)
    · refine hAu _ ⟨?_, ?_⟩
      · refine MonoidHom.ext fun a => ?_
        rw [← hΘ'.2]
        exact congrArg Θ' (hA' _)
      · refine (congrArg Θ' ((hA' _).trans hjBR.symm)).trans ?_
        exact DFunLike.congr_fun hΘ'.1 (surfaceRelator n)
    · refine MonoidHom.ext fun a => ?_
      refine (congrArg Θ' (hB' a)).trans ?_
      rw [← hΘ'.1]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, jB, MulEquiv.symm_apply_apply]
  -- the frame at the core, carried to the boundary
  let P' : Path (b (1, coreHeight)) (δA 1 : S) := P.map iA.continuous
  let τ := fundamentalGroupMulEquivOfPath P'
  have hτ : ∀ x, τ (mA x) =
      FundamentalGroup.map iA (δA 1) (fundamentalGroupMulEquivOfPath P x) := fun x =>
    (map_fundamentalGroupMulEquivOfPath iA P x).symm
  obtain ⟨e, m, heR, hefirst, heB', heA', hjBe, hjAe⟩ := exists_frame jB jA' huniv
    (τ.symm (circleClass (iA.comp δA))) σ s₀ (by
      have h1 : mA
          ((fundamentalGroupMulEquivOfPath P).symm (circleClass δA)) =
            τ.symm (circleClass (iA.comp δA)) := by
        rw [MulEquiv.eq_symm_apply, hτ, MulEquiv.apply_symm_apply]
        rfl
      rw [← h1, ← map_zpow, hD, map_mul, map_zpow, hjBR]
      rfl)
  refine ⟨n, k, e.trans τ, σ * s₀, P, hg, hB, ?_, ?_, ?_, ?_, ?_, fun a => ?_, fun y => ?_,
    fun s f hfe hfo hfx => ?_⟩
  · rw [MulEquiv.trans_apply, heR, MulEquiv.apply_symm_apply]
  · rw [MulEquiv.trans_apply, hefirst, hjBR, map_zpow, hτ]
  · intro H _ χ
    have hR : χ (fundamentalGroupMulEquivOfPath P (jA (surfaceRelator k))) = 1 := by
      let χ' : FreeGroup (Fin k ⊕ Fin k) →* H :=
        χ.comp ((fundamentalGroupMulEquivOfPath P).toMonoidHom.comp jA)
      change χ' (surfaceRelator k) = 1
      simp [surfaceRelator, map_list_prod, Function.comp_def]
    have h1 := congrArg (fun x => χ (fundamentalGroupMulEquivOfPath P x)) hD
    simp only [map_zpow, MulEquiv.apply_symm_apply, map_mul, hR, one_mul] at h1
    rw [mul_comm σ s₀, Units.val_mul, zpow_mul, ← h1, ← zpow_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, zpow_one]
  · obtain ⟨Θ, ⟨-, hΘ⟩, -⟩ := hjA (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)
    refine ⟨Θ.comp (fundamentalGroupMulEquivOfPath P).symm.toMonoidHom, ?_⟩
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hΘ
  · intro H _ χ hlast y
    let χ' : FundamentalGroup S (b (1, coreHeight)) →* H := χ.comp τ.toMonoidHom
    have hC : χ' (jB (surfaceRelator n)) = 1 := by
      have key : ∀ φ : FreeGroup (Fin n ⊕ Fin n) →* H, φ (surfaceRelator n) = 1 := fun φ => by
        simp [surfaceRelator, map_list_prod, Function.comp_def]
      exact key (χ'.comp jB)
    have hA' : ∀ a, χ' (jA' a) = 1 := fun a => by
      obtain ⟨a', ha'⟩ := hjAe a
      rw [ha', map_mul, map_mul, map_inv, map_zpow, hC]
      simpa [χ'] using hlast a'
    have h1 : χ'.comp mA = 1 := (hjA H 1 1).unique
      ⟨MonoidHom.ext fun a => hA' a, by
        rw [MonoidHom.comp_apply, ← hjBR]; exact hC⟩
      ⟨MonoidHom.one_comp jA, rfl⟩
    obtain ⟨x, rfl⟩ := (fundamentalGroupMulEquivOfPath P).surjective y
    rw [← hτ]
    exact DFunLike.congr_fun h1 x
  · obtain ⟨x, hx⟩ := heB' a
    exact ⟨eB.symm x, (congrArg τ hx).symm⟩
  · obtain ⟨a', ha'⟩ := hjBe (eB y)
    refine ⟨a', ?_⟩
    rw [MulEquiv.trans_apply, ← ha']
    change _ = τ (FundamentalGroup.map iB (γB 1) (eB.symm (eB y)))
    rw [MulEquiv.symm_apply_apply]
    rfl
  -- the twist
  have hfix : ∀ x ∈ {x : S | h x ≤ 1 / 6}, f x = x := fun x hx =>
    map_eq_self hb hfe hfo (.inl (le_trans hx (by norm_num)))
  have hq : f (b (1, coreHeight)) = b (1, coreHeight) := hfix _ (γA 1).2
  have hAfix : ∀ a, mapOfEq f hq (jA' a) = jA' a := fun a =>
    mapOfEq_map_val_eq_self f hfix (γA 1) hq (jA a)
  have hCfix : mapOfEq f hq (jB (surfaceRelator n)) = jB (surfaceRelator n) := by
    rw [hjBR]
    exact mapOfEq_map_val_eq_self f hfix (γA 1) hq _
  have hcore : coreClass hb coreHeight 1 = jB (surfaceRelator n) := by
    rw [hjBR]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    rw [coreLoop_apply]
    change b (_, coreHeight) = b (Circle.exp (2 * Real.pi * t), coreHeight)
    rw [Int.cast_one, mul_one]
  have hBconj : ∀ a, mapOfEq f hq (jB a) = jB (surfaceRelator n) ^ (-s) * jB a *
      (jB (surfaceRelator n) ^ (-s))⁻¹ := fun a => by
    rw [← hcore, zpow_neg, inv_inv]
    simp only [jB, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    obtain ⟨q, hq'⟩ := Path.Homotopic.Quotient.mk_surjective (eB.symm a)
    rw [← hq']
    exact map_eq_conj_of_ge hb hfe hfo (by norm_num [coreHeight]) (q.map iB.continuous)
      (fun u => (q u).2) hq
  have hP' : ∀ t, f (P' t) = P' t := fun t => hfix _ (P t).2
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := map_frame_left (φ := mapOfEq f hq) (e := e) hBconj hefirst heB' a
    rw [MulEquiv.symm_apply_eq, mul_neg] at h1
    rw [MulEquiv.trans_apply, mapOfEq_mulEquivOfPath f P' hP' hq hfx, h1]
    rfl
  · have h1 := map_frame_right (φ := mapOfEq f hq) (e := e) hAfix hCfix heA' a
    rw [MulEquiv.symm_apply_eq] at h1
    rw [MulEquiv.trans_apply, mapOfEq_mulEquivOfPath f P' hP' hq hfx, h1]

/-- **A separating twist on the fundamental group.** -/
theorem exists_separating_frame (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g 1 0)
    {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ} (hb : IsHeight b h)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) b p))
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0)
    (δA : C(Circle, {x | h x ≤ 1 / 6})) (hδi : Injective δA)
    (hδb : ∀ z, (δA z : S) ∈ (𝓡∂ 2).boundary S) :
    ∃ (n k : ℕ) (e : FreeGroup (Fin (n + k) ⊕ Fin (n + k)) ≃*
        FundamentalGroup S (δA 1 : S)) (ς : ℤˣ) (P : Path (lowerCore hb 1) (δA 1)),
      g = n + k ∧ IsOfType ↥{x | 1 / 6 ≤ h x} n 1 0 ∧
      e (surfaceRelator (n + k)) = circleClass ((⟨Subtype.val, continuous_subtype_val⟩ :
        C({x | h x ≤ 1 / 6}, S)).comp δA) ∧
      e (firstHandles n k (surfaceRelator n)) =
        map ⟨Subtype.val, continuous_subtype_val⟩ (δA 1)
          (fundamentalGroupMulEquivOfPath P (circleClass (lowerCore hb))) ^ (ς : ℤ) ∧
      (∀ (H : Type) [CommGroup H] (χ : FundamentalGroup {x | h x ≤ 1 / 6} (δA 1) →* H),
        χ (circleClass δA) =
          χ (fundamentalGroupMulEquivOfPath P (circleClass (lowerCore hb))) ^ (ς : ℤ)) ∧
      (∃ χ : FundamentalGroup {x | h x ≤ 1 / 6} (δA 1) →* Multiplicative ℤ,
        χ (fundamentalGroupMulEquivOfPath P (circleClass (lowerCore hb))) =
          Multiplicative.ofAdd 1) ∧
      ∀ (s : ℤ) (f : C(S, S)), (∀ p, f (b p) = b (Surface.AnnulusTwist.twist s p)) →
        (∀ x, x ∉ range b → f x = x) → ∀ hfx : f (δA 1) = δA 1,
        (∀ a, mapOfEq f hfx (e (firstHandles n k a)) = e (firstHandles n k
          (surfaceRelator n ^ (-((ς : ℤ) * s)) * a * (surfaceRelator n ^ (-((ς : ℤ) * s)))⁻¹))) ∧
        ∀ a, mapOfEq f hfx (e (lastHandles n k a)) = e (lastHandles n k a) := by
  obtain ⟨n, k, e, ς, P, hg, hn, heR, hfirst, hς, hχ, -, -, -, htw⟩ :=
    exists_separating_frame_carried o hS hb hsm hbij hbd δA hδi hδb
  exact ⟨n, k, e, ς, P, hg, hn, heR, hfirst, hς, hχ, htw⟩

end FiniteTypeFoundations.BandTwist
