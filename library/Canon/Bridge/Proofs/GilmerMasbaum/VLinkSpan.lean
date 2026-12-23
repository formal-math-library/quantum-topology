/-
The span of the vectors of connected fillings is the image of the span of the v-coloured links.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.StateSpace
import Canon.Bridge.Proofs.GilmerMasbaum.VColourVector
import Canon.Bridge.Proofs.GilmerMasbaum.VLinks
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.SingleSurgery
import Canon.Lemmas.WRT.KirbyColourIntegral

/-!
# Connected fillings and the `v`-coloured links of a handlebody

Let `p` be an odd prime, `a` a primitive `2p`-th root of unity and `O` a subring of `ℂ` with `a`,
and with `i` when `p ≡ 1 (mod 4)`.  In a filling with interior modelled on the standard handlebody
the links coloured by powers of `v` give combinations over `O` of the vectors of connected
fillings.  Conversely every connected filling is surgery on the given one, so its vector is a
power of `κ` times a link coloured by `z = h v - 2` and by `η ω`, both in `O[v]`.

## Main results

* `Canon.WeightedBordism.exists_vector_eq_smul_threadEach`: a connected filling as one surgery;
* `Canon.InteriorModel.map_vLattice_eq`: the span of the connected fillings.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S : ExtendedSurface}

/-- Up to `η ^ n κ ^ s`, the vector of a connected filling is that of one link of a given one, on
each component of which the colour is `X` or the Kirby colour, which is on `n` of them. -/
theorem WeightedBordism.exists_vector_eq_smul_threadEach [Nonempty S.surface.carrier]
    (x : WeightedBordism ExtendedSurface.empty S) [ConnectedSpace x.bordism.carrier]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Nonempty M] {o : ManifoldOrientation (𝓡 3) M}
    {f : M → x.bordism.carrier} (hf : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ f)
    (hfi : Injective f) (hfr : range f = (collarModel 2).interior x.bordism.carrier)
    (hfo : IsOrientationPreserving o x.bordism.orientation f)
    (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S)
    (hq : ∀ L hL, q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a L) =
      bhmvSpace.vector θ (x.withLink L hL))
    (y : LinkedBordism ExtendedSurface.empty S) [ConnectedSpace y.bordism.carrier] :
    ∃ (L C : FramedLink (𝓡 3) M) (hd : Disjoint L.image C.image) (s : ℤ),
      bhmvSpace.vector θ y =
        (LinkDiagram.so3Eta p a ^ C.numComponents * LinkDiagram.bhmvKappa p a ^ s) •
          q (SkeinModule.map ℂ a hf.contMDiff hfi hfo (SkeinModule.threadEach o a (L.union C hd)
            (Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p))) := by
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  obtain ⟨n, τ, σ, ψ, h⟩ := Bordism.exists_isSurgeryAlong_of_connected x.bordism y.bordism
  have hinvf : ∀ u ∈ range f, _ := fun u hu =>
    isLocalDiffeomorphAt_and_preservesOrientationAt_invFun hfi hf hfo hu
  have hτr : ∀ i, range (τ i) ⊆ range f := fun i => hfr ▸ h.range_subset i
  let τM : Fin n → Circle × ℂ → M := fun i => invFun f ∘ τ i
  have hfτ : ∀ i r, f (τM i r) = τ i r := fun i r => invFun_eq (hτr i (mem_range_self r))
  have hτM : IsFramedLinkTubes o τM := by
    refine ⟨fun i => (h.gluing.link.tube i).comp_of_range_subset (hτr i)
      (fun u hu v hv huv => ?_) (fun u hu => (hinvf u hu).1) (fun u hu => (hinvf u hu).2),
      fun i j hij => ?_, h.gluing.link.finite⟩
    · rw [← invFun_eq hu, ← invFun_eq hv, huv]
    · refine disjoint_left.2 fun z ⟨r, hr⟩ ⟨r', hr'⟩ => ?_
      exact disjoint_left.1 (h.gluing.link.disjoint hij)
        ⟨r, (hfτ i r).symm.trans (congrArg f hr)⟩ ⟨r', (hfτ j r').symm.trans (congrArg f hr')⟩
  obtain ⟨C, ec, hC, hCi⟩ := hτM.exists_straightCores
  obtain ⟨L₁, hψ, hL₁, hiso⟩ := h.exists_pulledLink y.link fun i t =>
    y.link_subset_interior (y.link.proj_band_mem_image i t)
  obtain ⟨b, hb, hbf⟩ := L₁.exists_band_eq_of_injOn (I := 𝓡 3) isOpen_univ (fun z _ => hf z)
    hfi.injOn (by
      rw [image_univ, hfr]
      rintro _ hz
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hz
      exact (hL₁ i t).1)
  let L : FramedLink (𝓡 3) M := ⟨L₁.numComponents, b, hb⟩
  have hLoff : ∀ i t, f (L.band i t).proj ∈ coresExterior τ := fun i t => by
    rw [show f (L.band i t).proj = (L₁.band i t).proj from
      congrArg Bundle.TotalSpace.proj (hbf i t).2]
    exact (hL₁ i t).2
  have hd : Disjoint L.image C.image := disjoint_left.2 fun z hz hz' => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hz
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 (hCi.subset hz')
    exact hLoff i t (mem_iUnion.2 ⟨j, u, (hfτ j _).symm.trans (congrArg f hu)⟩)
  let L'' : FramedLink (collarModel 2) y.bordism.carrier := ⟨L₁.numComponents, _, hψ⟩
  have hL'' : ∀ i t, (L''.band i t).proj ∈ (collarModel 2).interior y.bordism.carrier :=
    fun i t => by
      have hU := h.gluing.link.isEmbeddedTubeFamily.isOpen_coresExterior.mem_nhds (hL₁ i t).2
      exact ((h.gluing.contMDiffOn.mdifferentiableOn (by simp) _ (hL₁ i t).2).mdifferentiableAt
        hU).isInteriorPoint_of_surjective_mfderiv (PreservesOrientation.bijective
          (h.gluing.orientation _ fun j hj => (hL₁ i t).2 (mem_iUnion.2 ⟨j, hj⟩))).2 (hL₁ i t).1
  have hLL' : L''.support = tangentMap (collarModel 2) (collarModel 2) ψ ''
      (tangentMap (𝓡 3) (collarModel 2) f '' L.support) := by
    simp only [FramedLink.support, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext fun t =>
      congrArg (tangentMap (collarModel 2) (collarModel 2) ψ) (hbf i t).2.symm)
  obtain ⟨s, hs⟩ := exists_vector_withLink_eq_smul (x' := y.toWeightedBordism) hp ha hθ
    hf.contMDiff hfi hfo hτM hfτ h
  refine ⟨L, C, hd, s, ?_⟩
  have hn : n = C.numComponents := by simpa using Fintype.card_congr ec
  refine ((bhmvSpace.vector_congr hinv (y.toWeightedBordism.isEquivalent_withLink hiso
    (fun i t => y.link_subset_interior (y.link.proj_band_mem_image i t)) hL'')).trans
    (hs L hLoff C ec hC hCi hd L'' hL'' hLL' q hq)).trans ?_
  rw [← congrArg (LinkDiagram.so3Eta p a ^ ·) hn]

namespace InteriorModel

open BHMVPlanar

variable {g : ℕ} {H : WeightedBordism ExtendedSurface.empty S}
  {j : standardHandlebodyUnion [g] → H.bordism.carrier}

/-- For a filling with interior modelled on the standard handlebody, the links coloured by powers
of `v` span over `O` what the connected fillings span. -/
theorem map_vLattice_eq [Fact p.Prime] [Nonempty S.surface.carrier]
    [Nonempty (standardHandlebodyUnion [g])] [ConnectedSpace H.bordism.carrier]
    (hp2 : p ≠ 2) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) (hj : IsModel H.bordism j)
    {O : Subring ℂ} (haO : (a : ℂ) ∈ O) (hI : p % 4 = 1 → Complex.I ∈ O)
    (Θ : bhmvStateSpace ℂ a [g] →ₗ[ℂ] bhmvSpace θ S)
    (hΘ : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      Θ (bhmvStateSpace.vector ℂ a L) =
        bhmvSpace.vector θ (H.withLink (modelLink hj L) (modelLink_mem_interior hj L))) :
    (vLattice O a g).map (Θ.restrictScalars O) =
      Submodule.span O {v | ∃ y : LinkedBordism ExtendedSurface.empty S,
        ConnectedSpace y.bordism.carrier ∧ v = bhmvSpace.vector θ y} := by
  classical
  have hpp : p.Prime := Fact.out
  obtain ⟨d, hd⟩ := hpp.odd_of_ne_two hp2
  have hp : 3 ≤ p := by have := hpp.two_le; omega
  have hlin : ∀ B : ClosedOrientedManifold 3, ConnectedSpace B.carrier →
      ∃ Φ : SkeinModule B.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) B.carrier) v,
        B.IsPairValue p a K v → v = Φ (SkeinModule.mk B.orientation ℂ a K) := fun B _ =>
    (B.exists_pairFunctional hp ha).imp fun _ hΦ => hΦ.1
  obtain ⟨q, hq⟩ := H.exists_skeinVector hθ
    (fun _ _ h => LinkedBordism.thetaValue_congr hp ha hθ h) hlin
  have hΘq : ∀ z, Θ (Submodule.mkQ _ z) = q (SkeinModule.map ℂ a hj.isLocalDiffeomorph.contMDiff
      hj.injective hj.isOrientationPreserving z) := fun z => by
    refine LinearMap.congr_fun (f := Θ.comp (Submodule.mkQ _)) (g := q.comp (SkeinModule.map ℂ a
      hj.isLocalDiffeomorph.contMDiff hj.injective hj.isOrientationPreserving))
      (SkeinModule.hom_ext fun L => ?_) z
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      H.skeinVector_map_mk hj.isLocalDiffeomorph.contMDiff hj.injective
        hj.isOrientationPreserving q hq L]
    exact hΘ L
  rw [vLattice, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨L, m, rfl⟩, rfl⟩
    exact (hΘq _).symm ▸ H.skeinVector_vColour_mem_span hj.isLocalDiffeomorph hj.injective
      hj.isOrientationPreserving hd ha hθ haO hI q hq L m
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨L, C', hd', s, hs⟩ := H.exists_vector_eq_smul_threadEach hj.isLocalDiffeomorph
      hj.injective hj.range_eq hj.isOrientationPreserving hp ha hθ q hq y
    obtain ⟨u, hu⟩ := KirbyColour.exists_unit_eq_eta_mul hp2 ha haO hI
    obtain ⟨κ, hκ⟩ := KirbyColour.exists_unit_eq_kappa hp2 ha haO hI
    have hκs : LinkDiagram.bhmvKappa p a ^ s ∈ O := by
      rw [← WRT.kappa_eq_bhmvKappa, ← hκ]
      have h := congrArg Units.val (map_zpow (Units.map (O.subtype : O →* ℂ)) κ s)
      rw [Units.val_zpow_eq_zpow_val] at h
      exact (show _ = (((κ : O) : ℂ)) ^ s from h) ▸ ((κ ^ s : Oˣ) : O).2
    have hh : (1 - (a : ℂ) ^ 2) ≠ 0 :=
      sub_ne_zero.2 ((ha.pow (by omega) rfl).ne_one hpp.one_lt).symm
    -- the two colours in the powers of `v`
    obtain ⟨b, hbO, hb⟩ := KirbyColour.exists_eta_mul_twistedColor_eq_sum hpp hp2 a
      (ha.pow (by omega) rfl) O haO (hu ▸ (u : O).2) 0
    have hX : ∃ e : Fin (p - 1) → ℂ, (∀ k, e k ∈ O) ∧
        (X : ℂ[X]) = ∑ k, C (e k) * vColour a ^ (k : ℕ) := by
      obtain ⟨r, hr⟩ : ∃ r, p - 1 = r + 2 := ⟨p - 3, by omega⟩
      refine ⟨fun k => if (k : ℕ) = 0 then -2 else if (k : ℕ) = 1 then 1 - (a : ℂ) ^ 2 else 0,
        fun k => ?_, ?_⟩
      · beta_reduce
        split_ifs
        exacts [O.neg_mem (ofNat_mem O 2), O.sub_mem O.one_mem (O.pow_mem haO 2), O.zero_mem]
      · rw [Fin.sum_univ_eq_sum_range (fun k => C (if k = 0 then (-2 : ℂ) else
          if k = 1 then 1 - (a : ℂ) ^ 2 else 0) * vColour a ^ k), hr, Finset.sum_range_succ',
          Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by simp]
        simp only [zero_add, if_pos, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false, pow_one,
          pow_zero, mul_one]
        rw [vColour, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hh, C_1, one_mul, C_neg]
        ring
    obtain ⟨e, heO, he⟩ := hX
    let Q : Fin (L.union C' hd').numComponents → Fin (p - 1) → ℂ :=
      Fin.append (fun _ => e) fun _ k => b k
    have hQ : ∀ i k, Q i k ∈ O := Fin.addCases (fun i k => by simpa [Q] using heO k)
      fun i k => by simpa [Q] using hbO k
    let P : Fin (L.union C' hd').numComponents → ℂ[X] := fun i =>
      ∑ k, Q i k • vColour a ^ (k : ℕ)
    have hP : SkeinModule.threadEach (standardHandlebodyOrientation [g]) a (L.union C' hd') P =
        LinkDiagram.so3Eta p a ^ C'.numComponents •
          SkeinModule.threadEach (standardHandlebodyOrientation [g]) a (L.union C' hd')
            (Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p) := by
      have hη : C (WRT.eta p a) * Skein.levelKirbyColour a p =
          ∑ k : Fin (p - 1), C (b k) * vColour a ^ (k : ℕ) := by
        rw [show Skein.levelKirbyColour a p = WRT.twistedColor a (WRT.levelColours p) 0 from ?_,
          hb, Fin.sum_univ_eq_sum_range (fun k => C (b k) * vColour a ^ k)]
        · rfl
        · rw [Skein.twistedColor_levelColours_eq_sum hd, Skein.levelKirbyColour,
            Finset.sum_range]
          exact Finset.sum_congr rfl fun i _ => by rw [zpow_zero, Units.val_one, mul_one,
            smul_eq_C_mul]
      let c : Fin (L.union C' hd').numComponents → ℂ :=
        Fin.append (fun _ => 1) fun _ => LinkDiagram.so3Eta p a
      let K : Fin (L.union C' hd').numComponents → ℂ[X] :=
        Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p
      have hPc : P = fun i => ∑ _k : Unit, c i • K i := funext fun i => by
        rw [Fintype.sum_unique]
        revert i
        refine Fin.addCases (fun i => ?_) fun i => ?_
        · simp only [P, Q, c, K, Fin.append_left, one_smul]
          simpa only [smul_eq_C_mul] using he.symm
        · simp only [P, Q, c, K, Fin.append_right, smul_eq_C_mul, ← WRT.eta_eq_so3Eta]
          exact hη.symm
      rw [hPc, SkeinModule.threadEach_sum, Fintype.sum_unique]
      congr 1
      exact (Fin.prod_univ_add c).trans (by simp [c])
    have hmem : q (SkeinModule.map ℂ a hj.isLocalDiffeomorph.contMDiff hj.injective
        hj.isOrientationPreserving (SkeinModule.threadEach (standardHandlebodyOrientation [g]) a
          (L.union C' hd') P)) ∈
        Submodule.span O ((Θ.restrictScalars O) '' vLinkVectors a g) := by
      rw [SkeinModule.threadEach_sum, map_sum, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ (⟨_, O.prod_mem fun i _ => hQ i (k i)⟩ : O)
        (Submodule.subset_span ⟨_, ⟨L.union C' hd', fun i => (k i : ℕ), rfl⟩, hΘq _⟩)
    rw [hP, map_smul, map_smul] at hmem
    rw [hs, mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ (⟨_, hκs⟩ : O) hmem

end InteriorModel

end Canon

end
