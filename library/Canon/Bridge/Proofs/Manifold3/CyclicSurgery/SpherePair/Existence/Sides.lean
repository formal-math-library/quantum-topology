import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Existence.Points
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Faces.Types
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSides
import Canon.Other.Proofs.Lemmas.Topology.CollaredComplement
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# The complement of a nonseparating sphere in a manifold with infinite cyclic group

Loops off the sphere die in the manifold, as the sphere gives a map to the circle that turns along
some loop and along none that misses it. The complement is injective on fundamental groups, the
sphere being simply connected, so it is simply connected.

## Main results

* `Canon.SpherePair.isSimplyConnected_compl_sphere`
* `Canon.SpherePair.SphereLevel.hasSimplyConnectedSides`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold unitInterval

namespace Canon.SpherePair

universe u

variable {W : Type u} [TopologicalSpace W] [T2Space W]

omit [T2Space W] in
/-- If a circle valued map has a lift along a loop that does not close, the loop is not trivial
in the image of the fundamental group. -/
theorem map_ne_one_of_lift (φ : C(W, Circle)) {x : W} (γ : Path x x) (θ : C(I, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = φ (γ t)) (hne : θ 0 ≠ θ 1) :
    FundamentalGroup.map φ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ≠ 1 := by
  intro h
  have hom : (γ.map φ.continuous).Homotopic (Path.refl (φ x)) := Path.Homotopic.Quotient.eq.1 h
  have hs : (γ.map φ.continuous).toContinuousMap 0 = Circle.exp (θ 0) := (hθ 0).symm
  have hs' : (Path.refl (φ x)).toContinuousMap 0 = Circle.exp (θ 0) := by simpa using hs
  have h₂ := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hom (θ 0) hs hs'
  have h₃ : θ = Circle.isCoveringMap_exp.liftPath (γ.map φ.continuous).toContinuousMap (θ 0) hs :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr ⟨funext hθ, rfl⟩
  have h₄ : ContinuousMap.const I (θ 0) =
      Circle.isCoveringMap_exp.liftPath (Path.refl (φ x)).toContinuousMap (θ 0) hs' :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr ⟨funext fun _ => hs'.symm, rfl⟩
  rw [← h₃, ← h₄] at h₂
  exact hne h₂.symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [ConnectedSpace W]
  {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → W}

/-- A loop off a nonseparating sphere is null-homotopic in a space with infinite cyclic group. -/
theorem homotopic_refl_of_avoids_sphere (hc : IsOpenEmbedding c)
    (hn : IsPathConnected (range fun y => c (y, 0))ᶜ) {x₀ : W}
    (e : FundamentalGroup W x₀ ≃* Multiplicative ℤ) {x : W}
    (hx : x ∉ range fun y => c (y, 0)) (γ : Path x x)
    (hγ : ∀ t, γ t ∉ range fun y => c (y, 0)) : γ.Homotopic (Path.refl x) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : LocallyPathConnectedSpace W :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) W
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨s⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hoff : ∀ t : ℝ, t ≠ 0 → c (s, t) ∉ range fun y => c (y, 0) := fun t ht ⟨y, hy⟩ =>
    ht (congrArg Prod.snd (hc.injective hy)).symm
  obtain ⟨β₁, hβ₁⟩ := hn.joinedIn x hx _ (hoff (-1) (by norm_num))
  obtain ⟨β₂, hβ₂⟩ := hn.joinedIn _ (hoff 1 one_ne_zero) x hx
  obtain ⟨b, hb, hband⟩ := exists_band_disjoint hc (K := range γ ∪ range β₁ ∪ range β₂)
    ((((isCompact_range γ.continuous).union (isCompact_range β₁.continuous)).union
      (isCompact_range β₂.continuous)).isClosed) fun y hy => by
        rcases hy with (⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩
        exacts [hγ t ⟨y, ht.symm⟩, hβ₁ t ⟨y, ht.symm⟩, hβ₂ t ⟨y, ht.symm⟩]
  set a := min b 1
  have ha : 0 < a := lt_min hb one_pos
  obtain ⟨φ, hφ, hout⟩ := FundamentalGroup.exists_circle_map_of_collar hc ha
  have hout' : ∀ p ∈ range γ ∪ range β₁ ∪ range β₂, φ p = 1 := fun p hp =>
    hout p fun ⟨q, hq, hqp⟩ =>
      hband q.1 q.2 ((abs_le.2 hq.2).trans (min_le_left _ _)) (hqp ▸ hp)
  -- a loop that crosses once
  let seg : Path (c (s, -1)) (c (s, 1)) :=
    { toFun := fun t => c (s, 2 * (t : ℝ) - 1)
      continuous_toFun := hc.continuous.comp (by fun_prop)
      source' := by norm_num
      target' := by norm_num }
  let L : ℝ → ℝ := fun v => Real.pi * (max (-1) (min 1 (v / a)) + 1)
  have hL₀ : L (-1) = 0 := by
    have : (-1 : ℝ) / a ≤ -1 := by rw [div_le_iff₀ ha]; linarith [min_le_right b 1]
    simp only [L]
    rw [min_eq_right (by linarith), max_eq_left this, neg_add_cancel, mul_zero]
  have hL₁ : L 1 = 2 * Real.pi := by
    have : 1 ≤ 1 / a := (one_le_div ha).2 (min_le_right b 1)
    simp only [L]
    rw [min_eq_left this, max_eq_right (by norm_num)]
    ring
  let θ₁ : Path (0 : ℝ) (2 * Real.pi) :=
    { toFun := fun t => L (2 * (t : ℝ) - 1)
      continuous_toFun := by fun_prop
      source' := by norm_num [hL₀]
      target' := by norm_num [hL₁] }
  let θ : Path (0 : ℝ) (2 * Real.pi) := (Path.refl 0).trans (θ₁.trans (Path.refl _))
  have hθ : ∀ t, Circle.exp (θ t) = φ ((β₁.trans (seg.trans β₂)) t) := fun t => by
    simp only [θ, Path.trans_apply]
    split_ifs
    · simp [hout' _ (.inl (.inr (mem_range_self _)))]
    · exact (hφ _ _).symm
    · simp [hout' _ (.inr (mem_range_self _))]
  have hh := map_ne_one_of_lift φ (β₁.trans (seg.trans β₂)) θ.toContinuousMap hθ
    (by simp [Real.pi_pos.ne'])
  set h := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (β₁.trans (seg.trans β₂)))
  set g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have hg : FundamentalGroup.map φ x g = 1 := by
    refine Path.Homotopic.Quotient.eq.2 ?_
    have : γ.map φ.continuous = Path.refl (φ x) := Path.ext <| funext fun t => by
      show φ (γ t) = φ x
      rw [hout' _ (.inl (.inl (mem_range_self t))), ← γ.source,
        hout' _ (.inl (.inl (mem_range_self 0)))]
    exact this ▸ Path.Homotopic.refl _
  -- so it is trivial in the cyclic group
  let ψ : FundamentalGroup W x ≃* Multiplicative ℤ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x x₀).trans e
  have hgh : g ^ (ψ h).toAdd = h ^ (ψ g).toAdd := ψ.injective (Multiplicative.toAdd.injective (by
    simp only [map_zpow, toAdd_zpow, smul_eq_mul]
    ring))
  have : (ψ g).toAdd = 0 := by
    have := Circle.isMulTorsionFree_fundamentalGroup (φ x)
    have h1 : FundamentalGroup.map φ x h ^ (ψ g).toAdd = 1 := by
      rw [← map_zpow, ← hgh, map_zpow, hg, one_zpow]
    by_contra h0
    exact hh ((IsMulTorsionFree.zpow_eq_one_iff_left h0).1 h1)
  have hg1 : g = 1 := ψ.injective (Multiplicative.toAdd.injective (by rw [this, map_one]; rfl))
  exact Path.Homotopic.Quotient.eq.1 hg1

/-- **The complement of a nonseparating sphere** in a manifold with infinite cyclic group is
simply connected. -/
theorem isSimplyConnected_compl_sphere (hc : IsOpenEmbedding c)
    (hn : IsPreconnected (range fun y => c (y, 0))ᶜ) {x₀ : W}
    (e : FundamentalGroup W x₀ ≃* Multiplicative ℤ) :
    IsSimplyConnected (range fun y => c (y, 0))ᶜ := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : LocallyPathConnectedSpace W :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) W
  set A := range fun y => c (y, 0)
  have hcont : Continuous fun y => c (y, 0) := hc.continuous.comp (by fun_prop)
  have hA : IsClosed A := (isCompact_range hcont).isClosed
  have hne : Aᶜ.Nonempty :=
    ⟨c (⟨EuclideanSpace.single 0 1, by simp⟩, 1), fun ⟨y, hy⟩ =>
      zero_ne_one (congrArg Prod.snd (hc.injective hy))⟩
  have hpc : IsPathConnected Aᶜ :=
    (hA.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨hne, hn⟩
  let φA : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ A :=
    (hcont.isClosedEmbedding fun y y' h => congrArg Prod.fst (hc.injective h)).isEmbedding
      |>.toHomeomorph
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; norm_num)
  have : SimplyConnectedSpace A := φA.toHomotopyEquiv.symm.simplyConnectedSpace
  let k : ↥(univ : Set (A × ℝ)) → W := fun q => c (φA.symm q.1.1, q.1.2)
  have hk : IsOpenEmbedding k := hc.comp
    ((φA.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding.comp
      (Homeomorph.Set.univ (A × ℝ)).isOpenEmbedding)
  have hinj : ∀ y : ↥Aᶜ, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Aᶜ, W)) y) :=
    injective_map_compl_of_collar hA exists_simplyConnected_nhds
      (fun y => Function.injective_of_subsingleton _) isOpen_univ (fun _ => mem_univ _)
      (fun _ _ _ _ => mem_univ _) hk
      (fun q => congrArg Subtype.val (φA.apply_symm_apply q))
  rw [IsSimplyConnected, simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1 hpc, fun y γ =>
    Path.Homotopic.Quotient.eq.1 (hinj y (a₁ := FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ)) (a₂ := 1) ?_)⟩
  rw [map_one]
  exact Path.Homotopic.Quotient.eq.2 (homotopic_refl_of_avoids_sphere hc hpc e y.2
    (γ.map continuous_subtype_val) fun t => (γ t).2)

/-- In a manifold with infinite cyclic group a level by a sphere that does not separate has simply
connected sides. -/
theorem SphereLevel.hasSimplyConnectedSides {f : Circle × ℂ → W} (L : SphereLevel f)
    (hn : IsPreconnected (range fun y => L.collar (y, 0))ᶜ) {x₀ : W}
    (e : FundamentalGroup W x₀ ≃* Multiplicative ℤ) : L.HasSimplyConnectedSides := fun x hx => by
  rw [hn.connectedComponentIn hx]
  exact isSimplyConnected_compl_sphere L.collar_isOpenEmbedding hn e

end Canon.SpherePair

end
