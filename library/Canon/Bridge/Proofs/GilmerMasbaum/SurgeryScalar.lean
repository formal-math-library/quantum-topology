/-
The vectors of connected fillings over a subring, up to powers of the two constants.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Values

/-!
# Connected fillings over a subring

By the surgery formula the vector of a connected filling with a link is a product of powers of
`η` and `κ`, free of the link, times a combination of the links of any other connected filling
with coefficients in every subring that holds those of the Kirby colour of the level.

## Main results

* `Canon.Skein.coeff_levelKirbyColour_mem`: these coefficients lie in a subring with `A`, `A⁻¹`;
* `Canon.WeightedBordism.vector_withLink_mem_smul_span`: one surgery;
* `Canon.bhmvSpace.exists_smul_span_of_connected`: two connected fillings.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

/-- The coefficients of the Kirby colour of a level lie in every subring with the parameter and
its inverse. -/
theorem Skein.coeff_levelKirbyColour_mem {R : Subring ℂ} {a : ℂˣ} (ha : (a : ℂ) ∈ R)
    (ha' : ((a⁻¹ : ℂˣ) : ℂ) ∈ R) (p i : ℕ) : (Skein.levelKirbyColour a p).coeff i ∈ R := by
  have hw : ∀ j : ℤ, ProductToSum.circleWeight a j ∈ R := fun j => by
    have h : -((a ^ (2 : ℤ) : ℂˣ) : ℂ) - ((a ^ (-2 : ℤ) : ℂˣ) : ℂ) ∈ R := by
      rw [show (a ^ (2 : ℤ) : ℂˣ) = a ^ 2 from zpow_natCast a 2,
        show (a ^ (-2 : ℤ) : ℂˣ) = (a⁻¹) ^ 2 by rw [zpow_neg, zpow_ofNat, inv_pow]]
      simp only [Units.val_pow_eq_pow_val]
      exact sub_mem (neg_mem (pow_mem ha _)) (pow_mem ha' _)
    have e : (((Chebyshev.S R j).eval (⟨_, h⟩ : R) : R) : ℂ) = ProductToSum.circleWeight a j := by
      rw [ProductToSum.circleWeight, ← Chebyshev.map_S R.subtype j, eval_map]
      exact (eval₂_at_apply R.subtype (⟨_, h⟩ : R)).symm
    exact e ▸ SetLike.coe_mem _
  have e : (∑ k ∈ Finset.range ((p - 1) / 2), C (⟨_, hw (bhmvColour p k : ℤ)⟩ : R) *
      Chebyshev.S R (bhmvColour p k : ℤ)).map R.subtype = Skein.levelKirbyColour a p := by
    simp [Skein.levelKirbyColour, Polynomial.map_sum, Polynomial.map_mul]
  rw [← e, coeff_map]
  exact SetLike.coe_mem _

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S : ExtendedSurface} {R : Subring ℂ}

/-- A change of the weight of a filling multiplies its vectors by a power of `κ`. -/
theorem WeightedBordism.vector_withLink_eq_zpow_smul (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (B : Bordism ExtendedSurface.empty.surface S.surface) (w w' : ℤ)
    (L : FramedLink (collarModel 2) B.carrier) (hL hL') :
    bhmvSpace.vector θ ((⟨B, w'⟩ : WeightedBordism ExtendedSurface.empty S).withLink L hL') =
      LinkDiagram.bhmvKappa p a ^ (w' - w) •
        bhmvSpace.vector θ ((⟨B, w⟩ : WeightedBordism ExtendedSurface.empty S).withLink L hL) := by
  refine bhmvSpace.ext_evaluate fun y => ?_
  rw [map_smul, bhmvSpace.evaluate_vector, bhmvSpace.evaluate_vector, smul_eq_mul]
  set W := ((⟨B, w⟩ : WeightedBordism ExtendedSurface.empty S).withLink L hL).comp y
  set W' := ((⟨B, w'⟩ : WeightedBordism ExtendedSurface.empty S).withLink L hL').comp y
  have h : W'.IsEquivalent { W with weight := W.weight + (w' - w) } := by
    refine LinkedBordism.isEquivalent_of_support_eq ?_ (Diffeomorph.refl _ _ _)
      (isOrientationPreserving_id _) (fun _ => .rfl) (fun _ => .rfl) ?_
    · have key : ∀ k : ℤ, w' + y.weight - k = w + y.weight - k + (w' - w) := fun k => by ring
      exact key _
    · exact (image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _)
  rw [LinkedBordism.thetaValue_congr hp ha hθ h]
  exact LinkedBordism.IsThetaValue.unique (fun A hA L s t hs ht => by
    obtain ⟨Φ, hΦ, -⟩ := A.exists_pairFunctional hp ha
    exact (hΦ L s hs).trans (hΦ L t ht).symm) (hθ _)
    ((hθ W).add_weight (LinkDiagram.bhmvKappa_ne_zero ha hp) _)

/-- The vectors of the links of a filling. -/
def WeightedBordism.linkVectors (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ)
    (H : WeightedBordism ExtendedSurface.empty S) : Set (bhmvSpace θ S) :=
  range fun L : {L : FramedLink (collarModel 2) H.bordism.carrier //
    ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior H.bordism.carrier} =>
    bhmvSpace.vector θ (H.withLink L.1 L.2)

namespace WeightedBordism

variable {x x' : WeightedBordism ExtendedSurface.empty S} {n : ℕ}
  {τ : Fin n → Circle × ℂ → x.bordism.carrier} {σ : Fin n → Circle × ℂ → x'.bordism.carrier}
  {ψ : x.bordism.carrier → x'.bordism.carrier}

/-- The vectors of a surgered filling are, up to one scalar `η ^ n κ ^ s`, combinations over the
subring of those of the filling. -/
theorem vector_withLink_mem_smul_span (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hR : ∀ i, (Skein.levelKirbyColour a p).coeff i ∈ R) [ConnectedSpace x.bordism.carrier]
    (h : x.bordism.IsSurgeryAlong x'.bordism τ σ ψ) :
    ∃ s : ℤ, ∀ (L' : FramedLink (collarModel 2) x'.bordism.carrier) (hL' : _),
      ∃ z ∈ Submodule.span R (x.linkVectors θ), bhmvSpace.vector θ (x'.withLink L' hL') =
        (LinkDiagram.so3Eta p a ^ n * LinkDiagram.bhmvKappa p a ^ s) • z := by
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  have hlin : ∀ B : ClosedOrientedManifold 3, ConnectedSpace B.carrier →
      ∃ Φ : SkeinModule B.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) B.carrier) v,
        B.IsPairValue p a K v → v = Φ (SkeinModule.mk B.orientation ℂ a K) := fun B _ =>
    (B.exists_pairFunctional hp ha).imp fun _ hΦ => hΦ.1
  -- the interior, with the tubes in it
  obtain ⟨M, _, _, _, _, o, f, hf, hfe, hfr, hfo⟩ := exists_interiorModel_of_equiv
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin 3)) (by simp)) x.bordism.orientation
  obtain ⟨w, hw⟩ := (MorseExample.dense_interior (collarModel 2) (M := x.bordism.carrier)).nonempty
  obtain ⟨w₀, -⟩ : w ∈ range f := by rwa [hfr]
  have : Nonempty M := ⟨w₀⟩
  have hinvf : ∀ u ∈ range f, _ := fun u hu =>
    isLocalDiffeomorphAt_and_preservesOrientationAt_invFun hfe.injective hf hfo hu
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
  obtain ⟨q, hq⟩ := x.exists_skeinVector hθ (fun _ _ => hinv) hlin
  obtain ⟨s, hs⟩ := exists_vector_withLink_eq_smul hp ha hθ hf.contMDiff
    hfe.injective hfo hτM hfτ h
  refine ⟨s, fun L' hL' => ?_⟩
  -- the link pulled back
  obtain ⟨L₁, hψ, hL₁, hiso⟩ := h.exists_pulledLink L' hL'
  obtain ⟨b, hb, hbf⟩ := L₁.exists_band_eq_of_injOn (I := 𝓡 3) isOpen_univ (fun z _ => hf z)
    hfe.injective.injOn (by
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
  let L'' : FramedLink (collarModel 2) x'.bordism.carrier := ⟨L₁.numComponents, _, hψ⟩
  have hL'' : ∀ i t, (L''.band i t).proj ∈ (collarModel 2).interior x'.bordism.carrier :=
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
  refine ⟨q (SkeinModule.map ℂ a hf.contMDiff hfe.injective hfo
    (SkeinModule.threadEach o a (L.union C hd)
      (Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p))), ?_, ?_⟩
  · -- the threaded link is a combination over the subring
    set P : Fin (L.union C hd).numComponents → ℂ[X] :=
      Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p
    have hP : ∀ c i, (P c).coeff i ∈ R := Fin.addCases
      (fun k i => by
        simp only [P, Fin.append_left, coeff_X]
        split_ifs <;> simp [one_mem, zero_mem])
      (fun k i => by simpa only [P, Fin.append_right] using hR i)
    rw [SkeinModule.threadEach, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul, x.skeinVector_map_mk hf.contMDiff hfe.injective hfo q hq]
    exact Submodule.smul_mem _ (⟨_, Subring.prod_mem _ fun c _ => hP c (i c)⟩ : R)
      (Submodule.subset_span (mem_range_self (⟨((L.union C hd).parallel i).map hf.contMDiff
        hfe.injective hfo.injective_mfderiv, fun _ _ => x.isInteriorPoint_of_embedding hf.contMDiff
          hfo _⟩ : {K : FramedLink (collarModel 2) x.bordism.carrier //
            ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior x.bordism.carrier})))
  · rw [bhmvSpace.vector_congr (fun h => hinv h) (x'.isEquivalent_withLink hiso hL' hL''),
      hs L hLoff C ec hC hCi hd L'' hL'' hLL' q hq]

end WeightedBordism

/-- The vectors of the links of a connected filling are, up to one scalar `η ^ N κ ^ s`,
combinations over the subring of those of any connected filling that miss a given point. -/
theorem bhmvSpace.exists_smul_span_of_connected (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hR : ∀ i, (Skein.levelKirbyColour a p).coeff i ∈ R) [Nonempty S.surface.carrier]
    (H : WeightedBordism ExtendedSurface.empty S) [ConnectedSpace H.bordism.carrier]
    (z₀ : H.bordism.carrier) (x : LinkedBordism ExtendedSurface.empty S)
    [ConnectedSpace x.bordism.carrier] :
    ∃ (N : ℕ) (s : ℤ), ∃ z ∈ Submodule.span R
      {u | ∃ (L : FramedLink (collarModel 2) H.bordism.carrier)
        (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior H.bordism.carrier),
        (∀ i t, (L.band i t).proj ≠ z₀) ∧ u = vector θ (H.withLink L hL)},
      vector θ x = (LinkDiagram.so3Eta p a ^ N * LinkDiagram.bhmvKappa p a ^ s) • z := by
  have hκ := LinkDiagram.bhmvKappa_ne_zero ha hp
  have hchain : ∀ (B : Bordism ExtendedSurface.empty.surface S.surface),
      Relation.ReflTransGen (fun W W' : Bordism ExtendedSurface.empty.surface S.surface =>
        ∃ (n : ℕ) (τ : Fin n → Circle × ℂ → W.carrier) (σ : Fin n → Circle × ℂ → W'.carrier)
          (ψ : W.carrier → W'.carrier), W.IsSurgeryAlong W' τ σ ψ) H.bordism B →
      ∀ w : ℤ, ∃ (N : ℕ) (s : ℤ), ∀ L hL, ∃ z ∈ Submodule.span R (H.linkVectors θ),
        vector θ ((⟨B, w⟩ : WeightedBordism ExtendedSurface.empty S).withLink L hL) =
          (LinkDiagram.so3Eta p a ^ N * LinkDiagram.bhmvKappa p a ^ s) • z := by
    intro B hB
    induction hB with
    | refl =>
      refine fun w => ⟨0, w - H.weight, fun L hL => ?_⟩
      refine ⟨_, Submodule.subset_span (mem_range_self ⟨L, hL⟩), ?_⟩
      rw [pow_zero, one_mul]
      exact WeightedBordism.vector_withLink_eq_zpow_smul hp ha hθ H.bordism H.weight w L hL hL
    | @tail B W hHB hBW ih =>
      intro w
      have hB : ConnectedSpace B.carrier := by
        clear hBW ih
        induction hHB with
        | refl => infer_instance
        | tail _ hBC ih =>
          have := ih
          obtain ⟨_, _, _, _, hs⟩ := hBC
          exact hs.gluing.connectedSpace
      obtain ⟨n, τ, σ, ψ, hs⟩ := hBW
      obtain ⟨s, hstep⟩ := WeightedBordism.vector_withLink_mem_smul_span (R := R) hp ha hθ hR
        (x := (⟨B, 0⟩ : WeightedBordism ExtendedSurface.empty S)) (x' := ⟨W, w⟩) hs
      obtain ⟨N, s', hN⟩ := ih 0
      refine ⟨n + N, s + s', fun L hL => ?_⟩
      obtain ⟨z, hz, e⟩ := hstep L hL
      suffices h : ∀ z ∈ Submodule.span R
          ((⟨B, 0⟩ : WeightedBordism ExtendedSurface.empty S).linkVectors θ),
          ∃ z' ∈ Submodule.span R (H.linkVectors θ),
            z = (LinkDiagram.so3Eta p a ^ N * LinkDiagram.bhmvKappa p a ^ s') • z' by
        obtain ⟨z', hz', rfl⟩ := h z hz
        refine ⟨z', hz', e.trans ?_⟩
        rw [smul_smul, pow_add, zpow_add₀ hκ]
        ring_nf
      intro z hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨⟨K, hK⟩, rfl⟩ := hu
        exact hN K hK
      | zero => exact ⟨0, zero_mem _, by rw [smul_zero]⟩
      | add u u' _ _ hu hu' =>
        obtain ⟨z, hz, rfl⟩ := hu
        obtain ⟨z', hz', rfl⟩ := hu'
        exact ⟨z + z', add_mem hz hz', (smul_add _ _ _).symm⟩
      | smul r u _ hu =>
        obtain ⟨z, hz, rfl⟩ := hu
        exact ⟨r • z, Submodule.smul_mem _ r hz, smul_comm _ _ _⟩
  obtain ⟨N, s, hN⟩ := hchain x.bordism (Bordism.reflTransGen_isSurgeryAlong _ _) x.weight
  obtain ⟨z, hz, e⟩ := hN x.link fun i t =>
    x.link_subset_interior (x.link.proj_band_mem_image i t)
  refine ⟨N, s, z, Submodule.span_le.2 ?_ hz, e⟩
  rintro _ ⟨⟨L, hL⟩, rfl⟩
  obtain ⟨L', hiso, hL', hd⟩ := Skein.exists_isotopic_disjoint (I := collarModel 2)
    (M := H.bordism.carrier) (by simp) L (k := fun (_ : Unit) (_ : ℝ) => z₀)
    (fun _ => contMDiff_const) (fun _ _ => rfl)
    ((collarModel 2).isOpen_interior (n := ∞) (M := H.bordism.carrier) (by simp))
    (H.withLink L hL).link_subset_interior
  exact Submodule.subset_span ⟨L', fun i t => hL' (L'.proj_band_mem_image i t),
    fun i t h => disjoint_left.1 (hd ()) (L'.proj_band_mem_image i t) ⟨0, h.symm⟩,
    vector_congr (fun h => LinkedBordism.thetaValue_congr hp ha hθ h)
      (WeightedBordism.isEquivalent_withLink _ hiso _ _)⟩

end Canon

end
