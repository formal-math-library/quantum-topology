/-
Inversion and uniqueness of the spin pair value.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Readings

/-!
# Inversion and uniqueness of the spin value

On a gluing with loops off the links whose images generate the homology modulo two, a spin value
is the mean over the sets of loops of the normalised brackets with these loops in the fermion and
the surgery link in the Kirby colour, weighted by the signs of the class on the loops.  As such
brackets do not depend on the gluing, neither does the spin value.

## Main results

* `Canon.SpinModular.IsSpinRoot.two_pow_mul_threadValue_eq_sum`
* `Canon.SpinModular.IsSpinPairValue.unique`
-/

noncomputable section

open Polynomial Function Set
open scoped Manifold ContDiff

namespace Canon.SpinModular

open Canon.Skein Canon.Skein.SpaceBracket

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two links that miss a third one miss it together. -/
theorem isApart_join {R K F : SpatialFramedLink} (hRK : R.IsApart K) (hRF : R.IsApart F)
    (hKF : K.IsApart F) : (R.join K hRK).IsApart F := fun i j s t e => by
  change Fin (R.numComponents + K.numComponents) at i
  induction i using Fin.addCases with
  | left i => exact hRF i j s t ((congrFun (SpatialFramedLink.join_curve_left hRK i) s).symm.trans e)
  | right i =>
    exact hKF i j s t ((congrFun (SpatialFramedLink.join_curve_right hRK i) s).symm.trans e)

/-- The products of signs over all subsets single out equality. -/
theorem sum_prod_paritySign_mul {n : ℕ} (x y : Fin n → ZMod 2) :
    ∑ S : Finset (Fin n), (∏ c ∈ S, paritySign (x c)) * ∏ c ∈ S, paritySign (y c) =
      if x = y then (2 : ℂ) ^ n else 0 := by
  simp only [← Finset.prod_mul_distrib, ← AddChar.map_add_eq_mul]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with h
  · subst h
    simp [CharTwo.add_self_eq_zero, one_add_one_eq_two]
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    rw [(by decide : ∀ p q : ZMod 2, p ≠ q → p + q = 1) _ _ hc, paritySign_one, add_neg_cancel]

variable {M : ClosedOrientedManifold 3} {F R K : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → M.carrier} {a : ℂˣ} {r : ℕ}

/-- **Inversion.** Loops that generate single out the bracket of one admissible family of
parities. -/
theorem IsSpinRoot.two_pow_mul_threadValue_eq_sum [ConnectedSpace M.carrier]
    (ha : IsSpinRoot r a) (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ) (hRF : R.IsApart F) (hRK : R.IsApart K)
    (hKF : K.IsApart F) (hgen : LoopsGenerate ψ K) {e : Fin R.numComponents → ZMod 2}
    {P : Fin R.numComponents → ℂ[X]} (hP : ∀ c, HasParity (e c) (P c))
    {v : Fin F.numComponents → ZMod 2} (hv : IsAdmissibleBeside hRF v e) :
    (2 : ℂ) ^ K.numComponents * threadValue a (R.join F hRF).toFramedLink
        (Fin.append P fun i => spinKirbyColour a r (v i) :
          Fin (R.numComponents + F.numComponents) → ℂ[X]) =
      ∑ S : Finset (Fin K.numComponents), (∏ c ∈ S, paritySign (loopParity hKF hRK v e c)) *
        threadValue a ((R.join K hRK).join F (isApart_join hRK hRF hKF)).toFramedLink
          (Fin.append (Fin.append P fun c => if c ∈ S then fermionColour r else 1)
              fun _ => levelKirbyColour a (2 * r) :
            Fin (R.numComponents + K.numComponents + F.numComponents) → ℂ[X]) := by
  classical
  simp only [ha.threadValue_fermionLoops hRF hRK hKF (isApart_join hRK hRF hKF) hP, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, sum_prod_paritySign_mul]
  rw [Fintype.sum_eq_single v fun u hu => ?_, if_pos rfl]
  rcases Classical.em (IsAdmissibleBeside hRF u e) with hadm | hadm
  · rw [if_neg fun hpar => hu (eq_of_loopParity_eq hτ g hRK hKF hgen hadm hv
      fun c => (congrFun hpar c).symm), zero_mul]
  · rw [ha.threadValue_eq_zero_of_not_isAdmissibleBeside hRF hP hadm, mul_zero]

/-- **A manifold with a coloured link and a class has at most one spin value.** -/
theorem IsSpinPairValue.unique [ConnectedSpace M.carrier] (ha : IsSpinRoot r a)
    {L : FramedLink (𝓡 3) M.carrier} {P : Fin L.numComponents → ℂ[X]}
    {e : Fin L.numComponents → ZMod 2} (hP : ∀ c, HasParity (e c) (P c))
    {s : OffClass M.orientation L.image} {z z' : ℂ}
    (hz : IsSpinPairValue r a M.orientation L P e s z)
    (hz' : IsSpinPairValue r a M.orientation L P e s z') : z = z' := by
  classical
  obtain ⟨F, R, hRF, τ, ψ, σ, ι, v, hτ, g, hR, hs, hv, rfl⟩ := hz
  obtain ⟨F', R', hRF', τ', ψ', σ', ι', v', hτ', g', hR', hs', hv', rfl⟩ := hz'
  -- meridians of the first link, off the cores and the pole of the second and off `L`
  let k : Fin F'.numComponents ⊕ Fin L.numComponents ⊕ Unit → ℝ → M.carrier :=
    Sum.elim (fun j t => σ' j (t, 0))
      (Sum.elim (fun j t => (L.band j t).proj) fun _ _ => ψ' SphereThree.northPole)
  have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
    rintro (j | j | -)
    · exact (g'.isSurgeryExchange.target_tubes.isLocalDiffeomorph j).contMDiff.comp
        (contMDiff_id.prodMk_space contMDiff_const)
    · exact L.isFramedLinkBand.contMDiff_proj j
    · exact contMDiff_const
  have hper : ∀ j, Periodic (k j) 1 := by
    rintro (j | j | -) t
    · exact g'.solid_periodic j t 0
    · exact congrArg Bundle.TotalSpace.proj (L.isFramedLinkBand.periodic j t)
    · rfl
  obtain ⟨K, hKF, ν, ε, hε, hlk, hav⟩ := exists_meridians_avoiding g hk hper
  have hgen := loopsGenerate_of_meridians hτ g hKF ν hε hlk
  have hRpt : ∀ j t, (L.band j t).proj = ψ (toSphereThree (R.curve (ι j) t)) := fun j t =>
    congrArg Bundle.TotalSpace.proj (hR j t)
  have hRpt' : ∀ j t, (L.band j t).proj = ψ' (toSphereThree (R'.curve (ι' j) t)) := fun j t =>
    congrArg Bundle.TotalSpace.proj (hR' j t)
  have hRK : R.IsApart K := fun j i u t hu => hav i t (.inr (.inl (ι.symm j))) u (by
    show (L.band (ι.symm j) u).proj = _
    rw [hRpt, ι.apply_symm_apply, hu])
  have hKoff : ∀ i t, K.curve i t ∉ F.toLink.image := fun i t hm => by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    exact hKF i j t u hu.symm
  obtain ⟨K', hKF', eK, hcar⟩ := exists_carried_loops g g' K hKoff
    (fun i t j u => hav i t (.inl j) u) (fun i t => hav i t (.inr (.inr ())) 0)
  have hKpt : ∀ i t, ψ' (toSphereThree (K'.curve (eK i) t)) = ψ (toSphereThree (K.curve i t)) :=
    fun i t => congrArg Bundle.TotalSpace.proj (hcar i t).1
  have hRK' : R'.IsApart K' := fun j i u t hu =>
    hav (eK.symm i) t (.inr (.inl (ι'.symm j))) u (by
      show (L.band (ι'.symm j) u).proj = _
      rw [hRpt', ι'.apply_symm_apply, hu, ← hKpt, eK.apply_symm_apply])
  have hgen' : LoopsGenerate ψ' K' := fun φ hφ => hgen φ fun c γ hγ =>
    hφ (eK c) γ fun t => (hγ t).trans (hKpt c t).symm
  have hpar : ∀ c, loopParity hKF hRK v (e ∘ ι.symm) c =
      loopParity hKF' hRK' v' (e ∘ ι'.symm) (eK c) := fun c => by
    obtain ⟨γ₀, hγ₀⟩ := SpatialFramedLink.exists_isFrameCurve g K c (hKoff c)
    have hX : ∀ t, ψ (toSphereThree (K.curve c t)) ∉ L.image := fun t hm => by
      obtain ⟨j, u, hu⟩ := FramedLink.mem_image.1 hm
      exact hav c t (.inr (.inl j)) u hu
    obtain ⟨γ, rfl⟩ := exists_offLift hγ₀ hX
    rw [hs.loopParity_eq hKF hRK c γ hγ₀, hs'.loopParity_eq hKF' hRK' (eK c) γ
      ((isFrameCurve_iff_of_carried (hcar c) _).2 hγ₀)]
  have key : ∀ S : Finset (Fin K.numComponents),
      surgeryNorm a (2 * r) F * threadValue a
          ((R.join K hRK).join F (isApart_join hRK hRF hKF)).toFramedLink
          (Fin.append (Fin.append (P ∘ ι.symm) fun c => if c ∈ S then fermionColour r else 1)
              fun _ => levelKirbyColour a (2 * r) :
            Fin (R.numComponents + K.numComponents + F.numComponents) → ℂ[X]) =
        surgeryNorm a (2 * r) F' * threadValue a
          ((R'.join K' hRK').join F' (isApart_join hRK' hRF' hKF')).toFramedLink
          (Fin.append (Fin.append (P ∘ ι'.symm)
              fun c => if c ∈ S.map eK.toEmbedding then fermionColour r else 1)
              fun _ => levelKirbyColour a (2 * r) :
            Fin (R'.numComponents + K'.numComponents + F'.numComponents) → ℂ[X]) := fun S => by
    let eR : Fin (R.numComponents + K.numComponents) ≃ Fin (R'.numComponents + K'.numComponents) :=
      finSumFinEquiv.symm.trans (((ι.symm.trans ι').sumCongr eK).trans finSumFinEquiv)
    have heRl : ∀ j, eR (Fin.castAdd _ j) = Fin.castAdd _ (ι' (ι.symm j)) := fun j => by simp [eR]
    have heRr : ∀ j, eR (Fin.natAdd _ j) = Fin.natAdd _ (eK j) := fun j => by simp [eR]
    let P' : Fin (R'.numComponents + K'.numComponents) → ℂ[X] :=
      Fin.append (P ∘ ι'.symm) fun c => if c ∈ S.map eK.toEmbedding then fermionColour r else 1
    have hP' : (Fin.append (P ∘ ι.symm) fun c => if c ∈ S then fermionColour r else 1 :
        Fin (R.numComponents + K.numComponents) → ℂ[X]) = P' ∘ eR := funext fun c => by
      induction c using Fin.addCases with
      | left j => simp [P', heRl]
      | right j => simp [P', heRr]
    rw [hP']
    refine surgeryNorm_mul_threadValue_eq_of_readings ha hτ g hτ' g'
      (isApart_join hRK hRF hKF) (isApart_join hRK' hRF' hKF') eR (fun c t => ?_) P'
    change Fin (R.numComponents + K.numComponents) at c
    have hband : ∀ {A B : SpatialFramedLink} (hAB : A.IsApart B) (t : ℝ),
        (∀ j, (A.join B hAB).toFramedLink.band (Fin.castAdd B.numComponents j) t =
          A.toFramedLink.band j t) ∧
        ∀ j, (A.join B hAB).toFramedLink.band (Fin.natAdd A.numComponents j) t =
          B.toFramedLink.band j t := fun {A B} hAB t =>
      ⟨fun j => congrArg₂ (fun p w => (⟨p, w⟩ : TangentBundle (𝓡 3) E3))
        (congrFun (SpatialFramedLink.join_curve_left hAB j) t)
        (congrFun (SpatialFramedLink.join_framing_left hAB j) t),
       fun j => congrArg₂ (fun p w => (⟨p, w⟩ : TangentBundle (𝓡 3) E3))
        (congrFun (SpatialFramedLink.join_curve_right hAB j) t)
        (congrFun (SpatialFramedLink.join_framing_right hAB j) t)⟩
    induction c using Fin.addCases with
    | left j =>
      erw [heRl, (hband hRK t).1 j, (hband hRK' t).1 (ι' (ι.symm j))]
      rw [← hR', hR, ι.apply_symm_apply]
    | right j =>
      erw [heRr, (hband hRK t).2 j, (hband hRK' t).2 (eK j)]
      exact (hcar j t).2.symm
  refine mul_left_cancel₀ (pow_ne_zero K.numComponents (two_ne_zero' ℂ)) ?_
  have hn : K.numComponents = K'.numComponents := by simpa using Fintype.card_congr eK
  conv_rhs => rw [hn]
  rw [mul_left_comm, mul_left_comm _ (surgeryNorm a (2 * r) F'),
    ha.two_pow_mul_threadValue_eq_sum (P := P ∘ ι.symm) (e := e ∘ ι.symm) hτ g hRF hRK hKF hgen
      (fun c => hP _) hv,
    ha.two_pow_mul_threadValue_eq_sum (P := P ∘ ι'.symm) (e := e ∘ ι'.symm) hτ' g' hRF' hRK' hKF'
      hgen' (fun c => hP _) hv',
    Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv eK.finsetCongr _ _ fun S => ?_
  rw [mul_left_comm, mul_left_comm (surgeryNorm a (2 * r) F'), key S]
  rw [Equiv.finsetCongr_apply, Finset.prod_map]
  exact congrArg (· * _) (Finset.prod_congr rfl fun c _ => congrArg paritySign (hpar c))

end Canon.SpinModular

end
