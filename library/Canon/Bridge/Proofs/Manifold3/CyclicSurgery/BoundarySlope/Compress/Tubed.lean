/-
The surface with one tube compressed as long as possible.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.PushedTube
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.SmoothLevel
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Split
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.Surface
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Surface.BordismModel

/-!
# The tubed surface compressed

The path connected surface of a flat split tubed along an annulus of the first piece (the
surface itself may be disconnected) is pushed off the torus, made smooth and
compressed as long as possible.  The result is a π₁-injective surface whose trace on the torus
consists of circles deformed within the torus to the circles left.  The group of the tubed surface
maps onto the free product of the groups of its components and a free group, over the group of
the manifold, and a circle left goes to a conjugate of the circle of the trace it is deformed to.
The two sides of the pushed surface leave two colours of the complement.

## Main results

* `CyclicSurgery.Split.exists_tubedAt_compressed`
-/

open Set Function Topology Real Canon FundamentalGroup
open CyclicSurgery.Compress
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

section

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- The circles left by a tube do not lie on its annulus. -/
theorem rimAngle_notMem_band {l k : ℕ} (hk : k ∈ S.otherCircles l) :
    S.rimAngle k ∉ S.band l := by
  rintro ⟨t, ht, he⟩
  obtain ⟨m, rfl⟩ := S.rimAngle_eq_iff.1 he
  have h1 : (l : ℤ) ≤ k + m * (2 * S.num) := by exact_mod_cast ht.1
  have h2 : (k : ℤ) + m * (2 * S.num) ≤ l + 1 := by exact_mod_cast ht.2
  obtain h | h : (k : ℤ) + m * (2 * S.num) = l ∨ (k : ℤ) + m * (2 * S.num) = (l + 1 : ℕ) := by
    omega
  · exact hk.1 (Nat.modEq_iff_dvd.2 ⟨m, by push_cast at h ⊢; linarith⟩)
  · exact hk.2 (Nat.modEq_iff_dvd.2 ⟨m, by push_cast at h ⊢; linarith⟩)

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))

include hor hbd hflat

/-- **The tubed surface compressed.** -/
theorem exists_tubedAt_compressed {l : ℕ} (hl : Odd l) (hpc : IsPathConnected (S.tubedAt l))
    (x : S.tubedAt l) :
    ∃ T : Set M, IsSmoothTwoSidedSurface T ∧ Canon.IsPi1Injective T ∧
      IsTwoColoured T (range S.torus) ∧
      ∃ (x' : M) (q : Path (x : M) x') (P : Pinned T x') (n : ℕ)
        (letter : Fin n → FundamentalGroup M x')
        (Φ : FundamentalGroup (S.tubedAt l) x →* P.Group (Fin n))
        (γ : S.otherCircles l → C(Circle, T)),
        Surjective Φ ∧
        (∀ g, P.toM letter (Φ g) = fundamentalGroupMulEquivOfPath q
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.tubedAt l, M)) x g)) ∧
        (∀ a : T, (a : M) ∈ range S.torus ↔ ∃ k, a ∈ range (γ k)) ∧
        (∀ k, Injective (γ k)) ∧
        (∀ k k', ∀ u v, γ k u = γ k' v → (k : ℕ) ≡ k' [MOD 2 * S.num]) ∧
        (∀ k k' : S.otherCircles l, (k : ℕ) ≡ k' [MOD 2 * S.num] → γ k = γ k') ∧
        (∀ k : S.otherCircles l, ∃ L : C(I × Circle, M),
          (∀ u, L (0, u) = S.circle k u ∧ L (1, u) = γ k u) ∧ ∀ p, L p ∈ range S.torus) ∧
        ∀ (k : S.otherCircles l) (f : C(Circle, S.tubedAt l)), (∀ u, (f u : M) = S.circle k u) →
          ∀ y, RepresentsLoop y f →
            ∃ (g : P.Group (Fin n))
              (z : FundamentalGroup T (P.base (ConnectedComponents.mk (γ k 1)))),
              RepresentsLoop z (γ k) ∧
                Φ y = g * Monoid.Coprod.inl (P.factor _ z) * g⁻¹ := by
  have hbd' : range S.torus = (𝓡∂ 3).boundary M := hbd.trans TopManifold.boundary_eq_modelBoundary
  have hpbd : Canon.manifoldBoundary 3 M = range S.torus :=
    Canon.manifoldBoundary_eq_boundary.trans hbd'.symm
  have : PathConnectedSpace (S.tubedAt l) := isPathConnected_iff_pathConnectedSpace.1 hpc
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  -- the smooth model, pushed and bicollared
  obtain ⟨g, hg, hnp⟩ := S.exists_isOfType_tubedAt_odd hor hbd hflat hl hpc
  obtain ⟨N, W, ⟨θ⟩⟩ := hg.exists_bordism
  have hW : ∀ z : W.carrier, z ∈ (𝓡∂ 2).boundary W.carrier ↔
      ∃ k ∈ S.otherCircles l, ∃ u, S.circle k u = θ z := fun z => by
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin,
      mem_ofPred_eq, ← Surface.isPlanarAt_homeomorph_iff θ, hnp]
    exact ⟨fun ⟨k, u, h, hk⟩ => ⟨k, hk, u, h⟩, fun ⟨k, hk, u, h⟩ => ⟨k, u, h, hk⟩⟩
  obtain ⟨E, K₁, hK0, hK1, -, hfix⟩ := S.exists_tubedAt_homeomorph_pushedTube hl
  obtain ⟨e₀, he₀, he₀z⟩ := S.exists_pushedTube_bicollar
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace hl hflat
  let e : W.carrier × ℝ → M := e₀ ∘ ((θ.trans E).prodCongr (Homeomorph.refl ℝ))
  have he : IsOpenEmbedding e := he₀.comp (Homeomorph.isOpenEmbedding _)
  obtain ⟨h, K₂, L₂, hh, hS', hbdh, hK₂, hL₂, Q, hQ, hQside⟩ := exists_smooth_level he
  have hez : ∀ z, e (z, 0) = (E (θ z) : M) := fun z => he₀z _
  let ψ : S.tubedAt l ≃ₜ range h := θ.symm.trans hh.toHomeomorph
  have : PathConnectedSpace (range h) :=
    ψ.surjective.pathConnectedSpace ψ.continuous
  -- the compressed surface
  obtain ⟨T, hT, htr, hinj, ⟨P, n, letter, Φ₀, hsurj, hover, htrace⟩, hcol⟩ :=
    exists_splitsOnto hS' (ψ x)
  have : PreconnectedSpace W.carrier :=
    θ.symm.surjective.denseRange.preconnectedSpace θ.symm.continuous
  have hlev : range (fun z => e (z, 0)) = S.pushedTube l := ext fun y =>
    ⟨fun ⟨z, hy⟩ => ((hez z).symm.trans hy) ▸ (E (θ z)).2,
      fun hy => ⟨θ.symm (E.symm ⟨y, hy⟩), by simp [hez]⟩⟩
  have hTcol : IsTwoColoured T (range S.torus) := hpbd ▸ hcol (isTwoColoured_of_bicollar he
    (S.isClosed_pushedTwo l).isOpen_compl (S.isClosed_pushedOne l).isOpen_compl
    (disjoint_compl_left_iff_subset.2 fun y hy => ((S.pushedOne_union_pushedTwo hl).ge
      (mem_univ y)).resolve_left hy) (by rw [hlev, pushedTube, compl_inter, union_comm])
    ⟨θ.symm x, by rw [hez]; exact S.pushedTube_subset_closure_inter hl hflat (E (θ (θ.symm x))).2⟩
    hQ (range_subset_iff.2 hQside) _)
  let ψC : C(S.tubedAt l, range h) := ⟨ψ, ψ.continuous⟩
  let incl : C(S.tubedAt l, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let hθ : C(S.tubedAt l, M) := h.comp ⟨θ.symm, θ.symm.continuous⟩
  let mid : C(S.tubedAt l, M) :=
    ⟨fun y => (E y : M), continuous_subtype_val.comp E.continuous⟩
  let H : incl.Homotopy hθ :=
    ({ toContinuousMap := K₁
       map_zero_left := fun y => hK0 y
       map_one_left := fun y => hK1 y } : incl.Homotopy mid).trans
      { toContinuousMap :=
          K₂.comp ((ContinuousMap.id I).prodMap ⟨θ.symm, θ.symm.continuous⟩)
        map_zero_left := fun y => by
          show K₂ (0, θ.symm y) = (E y : M)
          rw [(hK₂ _).1, hez, θ.apply_symm_apply]
        map_one_left := fun y => (hK₂ _).2 }
  -- the circles of the trace
  have hmem : ∀ (k : S.otherCircles l) (u : Circle), S.circle k u ∈ S.tubedAt l :=
    fun k u => Or.inl (S.circle_mem_surface k u)
  let c : S.otherCircles l → C(Circle, S.tubedAt l) := fun k =>
    ⟨fun u => ⟨S.circle k u, hmem k u⟩, (S.circle k).continuous.subtype_mk _⟩
  have hcb : ∀ k u, θ.symm (c k u) ∈ (𝓡∂ 2).boundary W.carrier := fun k u =>
    (hW _).2 ⟨k, k.2, u, by rw [θ.apply_symm_apply]; rfl⟩
  have hcT : ∀ k u, h (θ.symm (c k u)) ∈ T := fun k u => (htr.ge
    ⟨mem_range_self _, Canon.manifoldBoundary_eq_boundary.ge ((hbdh _).2 (hcb k u))⟩).1
  let γ : S.otherCircles l → C(Circle, T) := fun k =>
    ⟨fun u => ⟨h (θ.symm (c k u)), hcT k u⟩,
      (h.continuous.comp (θ.symm.continuous.comp (c k).continuous)).subtype_mk _⟩
  refine ⟨T, hT, hinj, hTcol, (ψ x : M), H.evalAt x, P, n, letter,
    Φ₀.comp (FundamentalGroup.map ψC x), γ,
    hsurj.comp (FundamentalGroup.map_homeomorph_bijective ψ x).surjective, fun y => ?_,
    fun a => ⟨fun ha => ?_, ?_⟩, fun k u v huv => ?_, fun k k' u v huv => ?_,
    fun k k' hkk => ?_, fun k => ?_, ?_⟩
  · show P.toM letter (Φ₀ (FundamentalGroup.map ψC x y)) = _
    refine (DFunLike.congr_fun hover _).trans (Eq.trans ?_ (map_eq_mulEquivOfPath_evalAt H x y))
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
    rfl
  · obtain ⟨⟨z, hz⟩, hzb⟩ := htr.le ⟨a.2, hpbd.ge ha⟩
    obtain ⟨k, hk, u, hu⟩ := (hW z).1 ((hbdh z).1 (hz ▸ Canon.manifoldBoundary_eq_boundary.le hzb))
    refine ⟨⟨k, hk⟩, u, Subtype.ext ?_⟩
    show h (θ.symm _) = _
    rw [show c ⟨k, hk⟩ u = θ z from Subtype.ext hu, θ.symm_apply_apply, hz]
  · rintro ⟨k, u, rfl⟩
    exact hbd'.ge ((hbdh _).2 (hcb k u))
  · have e₁ := θ.symm.injective (hh.injective (congrArg Subtype.val huv))
    exact congrArg (fun p : (Circle × Circle) × NNReal => p.1.1)
      (S.isOpenEmbedding_collar.injective (congrArg Subtype.val e₁))
  · exact S.modEq_of_circle_eq
      (congrArg Subtype.val (θ.symm.injective (hh.injective (congrArg Subtype.val huv))))
  · refine ContinuousMap.ext fun u => Subtype.ext (congrArg (fun y => h (θ.symm y))
      (Subtype.ext (?_ : (c k u : M) = c k' u)))
    exact DFunLike.congr_fun (S.circle_eq_of_modEq hkk) u
  · refine ⟨L₂.comp ((ContinuousMap.id I).prodMap
        ⟨fun u => ⟨θ.symm (c k u), hcb k u⟩,
          (θ.symm.continuous.comp (c k).continuous).subtype_mk _⟩),
      fun u => ⟨?_, (hL₂ _).2.1⟩, fun p => hbd'.ge ((hL₂ _).2.2 _)⟩
    show L₂ (0, ⟨θ.symm (c k u), hcb k u⟩) = S.circle k u
    rw [(hL₂ _).1, hez, θ.apply_symm_apply]
    exact (hK1 _).symm.trans (hfix u k (S.rimAngle_notMem_band k.2) 1 _ rfl)
  intro k f hf y hy
  obtain rfl : f = c k := ContinuousMap.ext fun u => Subtype.ext (hf u)
  obtain ⟨q, hq⟩ := hy.map ψC
  obtain ⟨g, τ, hτ⟩ := htrace ((ψC.comp (c k)) 1) (γ k 1) rfl
    (Canon.manifoldBoundary_eq_boundary.ge ((hbdh _).2 (hcb k 1))) (qmk q)
  obtain ⟨τ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective τ
  refine ⟨g, FundamentalGroup.fromPath (qmk ((τ.trans (circleLoop (γ k))).trans τ.symm)),
    ⟨τ, ?_⟩, ?_⟩
  · rw [mk_trans_trans_symm]
    have := fundamentalGroupMulEquivOfPath_symm_apply τ.symm
      (fromPath (qmk (circleLoop (γ k))))
    rwa [Path.symm_symm] at this
  · show Φ₀ (FundamentalGroup.map ψC x y) = _
    have hy' : FundamentalGroup.map ψC x y =
        fromPath (qmk ((q.trans (circleLoop (ψC.comp (c k)))).trans q.symm)) := by
      rw [mk_trans_trans_symm, ← hq, fundamentalGroupMulEquivOfPath_symm_apply]
    rw [hy']
    exact hτ (circleLoop (ψC.comp (c k))) (circleLoop (γ k)) (fun t => rfl)
      (fun t => Canon.manifoldBoundary_eq_boundary.ge ((hbdh _).2 (hcb k _)))

end CyclicSurgery.Split

end
