import Canon.Bridge.Proofs.Export.Skein.ClassicalLoopPower
import Canon.Bridge.Proofs.Export.Skein.LoopPowerModel
import Canon.Export.Skein.ClassicalPowerLoop.Statements
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Lemmas.MarkedSurface.NullSegment

/-!
# A loop that winds along a simple loop: proof

The older theorem on loops without null segments, applied on a small model of the surface.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

/-- The statement for loops given by periodic functions on the line, with their velocities
written out. -/
theorem mk_eq_chebyshev_of_conj_zpow_of_periodic {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (M : Set S) (hM : M.Finite)
    (U : Set S) (hU : U = (𝓡∂ 2).interior S \ M) (α γ : ℝ → U)
    (hαs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => (α t : S)) (hαp : Function.Periodic α 1)
    (hαi : ∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => (α u : S)) t))
    (hα2 : ∀ s t, α s = α t → (¬ ∃ m : ℤ, t = s + m) → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => (α u : S)) s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => (α u : S)) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2))])
    (hα3 : ∀ r s t, α r = α s → α s = α t →
      (∃ m : ℤ, s = r + m) ∨ (∃ m : ℤ, t = s + m) ∨ ∃ m : ℤ, t = r + m)
    (hnull : ∀ s t, s < t → t ≤ s + 1 → ∀ P : Path (α s) (α s),
      (∀ u : unitInterval, P u = α (s + u * (t - s))) → ¬ P.Homotopic (Path.refl (α s)))
    (hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => (γ t : S)) (hγp : Function.Periodic γ 1)
    (hγi : ∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => (γ u : S)) t))
    (hγe : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m)
    (a : Path (α 0) (α 0)) (ha : ∀ u : unitInterval, a u = α u)
    (b : Path (γ 0) (γ 0)) (hb : ∀ u : unitInterval, b u = γ u)
    (hγn : ¬ b.Homotopic (Path.refl (γ 0)))
    (x₀ : U) (p : Path x₀ (α 0)) (q : Path x₀ (γ 0)) (k : ℤ) (hk : k ≠ 0)
    (hconj : IsConj (FundamentalGroup.fromPath ⟦(p.trans a).trans p.symm⟧)
      (FundamentalGroup.fromPath ⟦(q.trans b).trans q.symm⟧ ^ k)) :
    MarkedSurface.SkeinAlgebra.mk M (Set.range fun t => (α t : S)) =
      aeval (MarkedSurface.SkeinAlgebra.mk M (Set.range fun t => (γ t : S)))
        (Chebyshev.C ℤ k.natAbs) := by
  obtain ⟨T, Φ, hΦ⟩ := Skein.exists_markedSurface_diffeomorph o hM
  have hfree : Φ ⁻¹' U = T.freePoints := by
    have h : Φ ⁻¹' M = (T.marked : Set T.carrier) := by
      rw [← hΦ]
      exact Set.preimage_image_eq _ Φ.injective
    rw [hU, Set.preimage_sdiff, h, Φ.preimage_interior (by simp)]
    rfl
  let e : T.freePoints ≃ₜ U := (Homeomorph.setCongr hfree.symm).trans
    (Φ.toHomeomorph.sets (s := Φ ⁻¹' U) (t := U) rfl)
  let f : C(U, T.freePoints) := ⟨e.symm, e.symm.continuous⟩
  let A : C(ℝ, T.freePoints) := ⟨fun t => e.symm (α t),
    e.symm.continuous.comp (hαs.continuous.subtype_mk fun t => (α t).2)⟩
  let G : C(ℝ, T.freePoints) := ⟨fun t => e.symm (γ t),
    e.symm.continuous.comp (hγs.continuous.subtype_mk fun t => (γ t).2)⟩
  -- derivatives in the model
  have hd : ∀ (c : ℝ → S), ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c → ∀ t,
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => Φ.symm (c u)) t (1 : ℝ) =
        Φ.symm.mfderivToContinuousLinearEquiv (by simp) (c t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c t (1 : ℝ)) := fun c hc t => by
    rw [show (fun u => Φ.symm (c u)) = Φ.symm ∘ c from rfl,
      mfderiv_comp t (Φ.symm.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) t)]
    rfl
  have hne : ∀ (c : ℝ → S), ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c →
      (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c t)) → ∀ t,
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => Φ.symm (c u)) t (1 : ℝ) ≠ 0 := fun c hc hi t h => by
    rw [hd c hc t] at h
    exact one_ne_zero (α := ℝ) (hi t (((EmbeddingLike.map_eq_zero_iff).1 h).trans
      (map_zero _).symm))
  have htA : Canon.MarkedSurface.IsTransverseMulticurve T (fun _ : Fin 1 => false)
      fun _ => fun t => (A t : T.carrier) := by
    refine Skein.isTransverseMulticurve_single (fun t => congrArg (fun z => (e.symm z : T.carrier))
      (hαp t)) (Φ.symm.contMDiff.comp hαs) (hne _ hαs hαi) (fun t => (A t).2)
      (fun s t hst hk => ?_) fun r s t hrs hst => hα3 r s t
        (e.symm.injective (Subtype.ext hrs)) (e.symm.injective (Subtype.ext hst))
    have hst' : α s = α t := e.symm.injective (Subtype.ext hst)
    show LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => Φ.symm (α u : S)) s
        (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => Φ.symm (α u : S)) t (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))]
    rw [hd _ hαs s, hd _ hαs t]
    have hx : (α s : S) = α t := congrArg Subtype.val hst'
    generalize hu : (α t : S) = x at hx ⊢
    rw [hx]
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.toLinearMap
    have hL : LinearMap.ker L = ⊥ := LinearEquiv.ker _
    have key : ∀ u v : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![u, v] →
        LinearIndependent ℝ ![L u, L v] := fun u v h => by
      rw [LinearIndependent.pair_iff] at h ⊢
      exact fun a b hab => h a b (LinearMap.ker_eq_bot.1 hL (by simpa using hab))
    exact key _ _ (hα2 s t hst' hk)
  have htG : Canon.MarkedSurface.IsTransverseMulticurve T (fun _ : Fin 1 => false)
      fun _ => fun t => (G t : T.carrier) :=
    Skein.isTransverseMulticurve_single (fun t => congrArg (fun z => (e.symm z : T.carrier))
      (hγp t)) (Φ.symm.contMDiff.comp hγs) (hne _ hγs hγi) (fun t => (G t).2)
      (fun s t hst hk => absurd (hγe s t (e.symm.injective (Subtype.ext hst))) hk)
      fun r s t hrs _ => Or.inl (hγe r s (e.symm.injective (Subtype.ext hrs)))
  -- segments which contract in neither set
  have hns : ∀ (c : ℝ → U) (hc : Continuous fun t => e.symm (c t)) (s t : ℝ),
      (∀ P : Path (c s) (c s), (∀ u : unitInterval, P u = c (s + u * (t - s))) →
        ¬P.Homotopic (Path.refl (c s))) →
      ¬Canon.IsNullSegment T.freePoints (fun r => (e.symm (c r) : T.carrier)) s t := by
    intro c hc s t h
    refine Skein.not_isNullSegment_of_not_homotopic ⟨fun r => e.symm (c r), hc⟩ fun P hP hh => ?_
    let P' : Path (c s) (c s) := (P.map e.continuous).cast (e.apply_symm_apply _).symm
      (e.apply_symm_apply _).symm
    refine h P' (fun u => ?_) ?_
    · show e (P u) = _
      rw [hP]
      exact e.apply_symm_apply _
    · have := (hh.map ⟨e, e.continuous⟩).pathCast (e.apply_symm_apply (c s)).symm
        (e.apply_symm_apply (c s)).symm
      convert this using 1
      ext u
      exact (congrArg Subtype.val (e.apply_symm_apply (c s))).symm
  have hnG : ¬Canon.IsNullSegment T.freePoints (fun r => (G r : T.carrier)) 0 1 :=
    hns γ G.continuous 0 1 fun P hP hh => hγn <| by
      rwa [show b = P from Path.ext (funext fun u => by rw [hP, hb]; congr 1; ring)]
  -- the conjugation
  have hX := Skein.isConj_inv_segmentValue (x₀ := e.symm x₀) A (p.map f.continuous)
    (a.map f.continuous) fun u => congrArg e.symm (ha u)
  have hY := Skein.isConj_inv_segmentValue (x₀ := e.symm x₀) G (q.map f.continuous)
    (b.map f.continuous) fun u => congrArg e.symm (hb u)
  have hloop : ∀ {y : U} (r : Path x₀ y) (l : Path y y),
      FundamentalGroup.map f x₀ (FundamentalGroup.fromPath ⟦(r.trans l).trans r.symm⟧) =
        FundamentalGroup.fromPath ⟦((r.map f.continuous).trans (l.map f.continuous)).trans
          (r.map f.continuous).symm⟧ := fun r l => by
    rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans]
    rfl
  have hc := (FundamentalGroup.map f x₀).map_isConj hconj
  rw [map_zpow, hloop p a, hloop q b] at hc
  obtain ⟨c, hc'⟩ := (hX.symm.trans hc).trans (Skein.isConj_zpow hY k)
  have hsc : IsConj (Canon.segmentValue (e.symm x₀) (fun r => (A r : T.carrier)) 0 1)
      (Canon.segmentValue (e.symm x₀) (fun r => (G r : T.carrier)) 0 1 ^ k) :=
    ⟨c, by simpa using hc'.inv_right⟩
  -- the theorem on the model, carried back
  have h := Skein.mk_range_eq_aeval_chebyshev htA htG
    (fun s t hst hts => hns α A.continuous s t (hnull s t hst hts))
    (fun s t hst => hγe s t (e.symm.injective (Subtype.ext hst))) hnG
    (Skein.runsIn_val A ⟨p.map f.continuous⟩) (Skein.runsIn_val G ⟨q.map f.continuous⟩) hk hsc
  obtain ⟨φ, hφ⟩ := MarkedSurface.SkeinAlgebra.exists_ringEquiv_image Φ.toHomeomorph
    (T.marked : Set T.carrier)
  replace h := congrArg φ h
  have hev : ∀ z, φ (aeval z (Chebyshev.C ℤ k.natAbs)) =
      aeval (φ z) (Chebyshev.C ℤ k.natAbs) := fun z =>
    (aeval_algHom_apply φ.toRingHom.toIntAlgHom z _).symm
  rw [hev, hφ, hφ, ← Set.range_comp, ← Set.range_comp] at h
  have hr : ∀ c : ℝ → U, (Φ.toHomeomorph ∘ fun t => (e.symm (c t) : T.carrier)) =
      fun t => (c t : S) := fun c => funext fun t => Φ.apply_symm_apply _
  rw [show (Φ.toHomeomorph ∘ fun t => (A t : T.carrier)) = _ from hr α,
    show (Φ.toHomeomorph ∘ fun t => (G t : T.carrier)) = _ from hr γ] at h
  have hM' : Φ.toHomeomorph '' (T.marked : Set T.carrier) = M := hΦ
  revert h
  generalize Φ.toHomeomorph '' (T.marked : Set T.carrier) = N at hM'
  subst hM'
  exact fun h => h

/-- A loop without null segments whose class is conjugate to the `k`-th power of a simple loop
which does not contract is the Chebyshev polynomial `C_|k|` of the simple loop.

Route: the loops are unrolled to periodic functions on the line and the surface is read on a
diffeomorphic marked surface of the older part of the library (`Export.Skein.exists_markedSurface_diffeomorph`),
where the theorem `HasNoNullSegment.mk_single_eq_chebyshev` holds
(`Export.Skein.mk_range_eq_aeval_chebyshev`); classes of based loops become values of segments up to
conjugation and one inversion on both sides, and the result returns by naturality of the skein
algebra.  Departures: none. -/
theorem mk_eq_chebyshev_of_conj_zpow_proved {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (Sg : _root_.Skein.PointedSurface S) (U : Set S)
    (hU : U = (𝓡∂ 2).interior S \ (Sg.marked : Set S)) (α γ : C(AddCircle (1 : ℝ), U))
    (hα : Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp α))
    (hnull : MarkedSurface.HasNoNullSegment α)
    (hγ : Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp γ))
    (hγe : Function.Injective γ)
    (a : Path (α 0) (α 0)) (ha : ∀ u : unitInterval, a u = α (u : ℝ))
    (b : Path (γ 0) (γ 0)) (hb : ∀ u : unitInterval, b u = γ (u : ℝ))
    (hγn : ¬ b.Homotopic (Path.refl (γ 0)))
    (x₀ : U) (p : Path x₀ (α 0)) (q : Path x₀ (γ 0)) (k : ℤ) (hk : k ≠ 0)
    (hconj : IsConj (FundamentalGroup.fromPath ⟦(p.trans a).trans p.symm⟧)
      (FundamentalGroup.fromPath ⟦(q.trans b).trans q.symm⟧ ^ k)) :
    MarkedSurface.SkeinAlgebra.mk (Sg.marked : Set S) (Set.range fun θ => (α θ : S)) =
      aeval (MarkedSurface.SkeinAlgebra.mk (Sg.marked : Set S) (Set.range fun θ => (γ θ : S)))
        (Chebyshev.C ℤ k.natAbs) := by
  have hcoe : ∀ {s t : ℝ}, (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) →
      ∃ m : ℤ, t = s + m := fun {s t} h => by
    have h0 : ((t - s : ℝ) : AddCircle (1 : ℝ)) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
    exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; linarith⟩
  have hinj : ∀ (c : C(AddCircle (1 : ℝ), U)),
      Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp c) → ∀ t : ℝ,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u : ℝ => (c u : S)) t) := fun c hc t => by
    have hv := hc.2.1 t
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u : ℝ => (c u : S)) t
    show Function.Injective L
    refine (injective_iff_map_eq_zero L).2 fun v hv0 => ?_
    by_contra hne
    refine hv ?_
    show L 1 = 0
    rw [show v = v • (1 : ℝ) by simp, map_smul] at hv0
    exact (smul_eq_zero.1 hv0).resolve_left hne
  have hrange : ∀ c : C(AddCircle (1 : ℝ), U),
      (Set.range fun θ => (c θ : S)) = Set.range fun t : ℝ => (c t : S) := fun c =>
    (QuotientAddGroup.mk_surjective.range_comp fun θ => (c θ : S)).symm
  rw [hrange α, hrange γ]
  exact mk_eq_chebyshev_of_conj_zpow_of_periodic Sg.orientation (Sg.marked : Set S)
    Sg.marked.finite_toSet U hU (fun t : ℝ => α t) (fun t : ℝ => γ t) hα.1
    (fun t => by simp) (hinj α hα)
    (fun s t hst hk => hα.2.2.2 s t (fun h => hk (hcoe h)) (congrArg Subtype.val hst))
    (fun r s t hrs hst => by
      rcases hα.2.2.1 r s t (congrArg Subtype.val hrs) (congrArg Subtype.val hst) with h | h | h
      · exact Or.inl (hcoe h)
      · exact Or.inr (Or.inl (hcoe h))
      · exact Or.inr (Or.inr (hcoe h)))
    ((MarkedSurface.hasNoNullSegment_iff_of_isGenericLoop
      (hU ▸ ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).sdiff Sg.marked.finite_toSet.isClosed)
      (hU ▸ Set.sdiff_subset) hα).1 hnull) hγ.1 (fun t => by simp) (hinj γ hγ)
    (fun s t h => hcoe (hγe h)) a ha b hb hγn x₀ p q k hk hconj

end Export
