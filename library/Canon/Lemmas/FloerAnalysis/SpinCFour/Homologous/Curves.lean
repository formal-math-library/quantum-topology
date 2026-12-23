/-
Pairs whose structures are joined off curves are homologous.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.CurveFrame
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Family
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Punctures
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.TransporterCompl
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Boundary

/-!
# Structures joined off curves

Let the almost complex structures of two pairs on a compact four-manifold be joined by a family off
a closed set `K` that lies on smooth curves.  Then the pairs are homologous.  The family is stopped
away from `K`, and in a frame near `K` the structures are made standard, so that they are given by
imaginary units there.  A field of quaternions carries those of the first pair to those of the
second one, and it is contracted off an embedded one-manifold.

## Main results

* `FloerAnalysis.AlmostComplexPair.homologous_of_liesOnSmoothCurves`: the pairs are homologous.
-/

open Set Function Module
open FloerAnalysis.LoopSurgery
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FloerAnalysis

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Unit vectors and imaginary units -/

/-- A vector of `ℝ³` as an imaginary quaternion. -/
private def toQuaternion (e : E3) : ℍ[ℝ] :=
  e 0 • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + e 1 • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) + e 2 • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])

/-- The imaginary part of a quaternion as a vector of `ℝ³`. -/
private def toVector (q : ℍ[ℝ]) : E3 := WithLp.toLp 2 ![q.imI, q.imJ, q.imK]

private theorem continuous_toQuaternion : Continuous toQuaternion :=
  (((PiLp.continuous_apply 2 _ 0).smul continuous_const).add
    ((PiLp.continuous_apply 2 _ 1).smul continuous_const)).add
      ((PiLp.continuous_apply 2 _ 2).smul continuous_const)

private theorem toQuaternion_re (e : E3) : (toQuaternion e).re = 0 := by simp [toQuaternion]

private theorem toQuaternion_imI (e : E3) : (toQuaternion e).imI = e 0 := by simp [toQuaternion]

private theorem toQuaternion_imJ (e : E3) : (toQuaternion e).imJ = e 1 := by simp [toQuaternion]

private theorem toQuaternion_imK (e : E3) : (toQuaternion e).imK = e 2 := by simp [toQuaternion]

private theorem continuous_toVector : Continuous toVector := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Quaternion.continuous_imI, Quaternion.continuous_imJ, Quaternion.continuous_imK]

private theorem toVector_toQuaternion (e : E3) : toVector (toQuaternion e) = e := by
  ext i
  fin_cases i
  exacts [toQuaternion_imI e, toQuaternion_imJ e, toQuaternion_imK e]

private theorem toQuaternion_mul_self {e : E3} (he : ‖e‖ = 1) :
    toQuaternion e * toQuaternion e = -1 := by
  have h : e 0 * e 0 + e 1 * e 1 + e 2 * e 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq e
    rw [he, one_pow, Fin.sum_univ_three] at this
    linarith
  ext <;> simp [toQuaternion_re, toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK]
  · linarith
  all_goals ring

private theorem norm_toVector {q : ℍ[ℝ]} (hq : q * q = -1) : ‖toVector q‖ = 1 := by
  have h := congrArg QuaternionAlgebra.re hq
  simp [re_eq_zero_of_mul_self hq] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [toVector]
  linarith

private theorem conj_mul_self {a u : ℍ[ℝ]} (ha : a ≠ 0) (hu : u * u = -1) :
    a * u * a⁻¹ * (a * u * a⁻¹) = -1 := by
  simp only [mul_assoc, inv_mul_cancel_left₀ ha]
  rw [← mul_assoc u u, hu]
  simp [ha]

/-! ### Deformed structures -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {K L N U : Set X}
  {A : ∀ x : X, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x}
  {c : ℝ × (TubeVector →L[ℝ] TubeVector) → TubeVector →L[ℝ] TubeVector}
  {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

open Classical in
/-- The structure `J` at `x`, deformed by `c` for the time `s` in the frame `A` if `x` is in `N`. -/
private def relax (N : Set X) (A : ∀ x : X, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (c : ℝ × (TubeVector →L[ℝ] TubeVector) → TubeVector →L[ℝ] TubeVector) (s : ℝ) (x : X)
    (J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) :
    TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  if x ∈ N then tubeWrite (A x) (c (s, tubeRead (A x) J)) else J

/-- A family of structures deformed for times that are zero away from a closed subset of `N`. -/
private theorem isAlmostComplexFamilyOn_relax (hH : IsAlmostComplexFamilyOn oX U H)
    (hN : IsOpen N) (hA : IsTubeReading oX (fun x : N => (x : X)) fun x => A x)
    (hc : ContinuousOn c (univ ×ˢ positiveStructures))
    (hcp : ∀ s, ∀ M ∈ positiveStructures, c (s, M) ∈ positiveStructures)
    (hc0 : ∀ M ∈ positiveStructures, c (0, M) = M) (hL : IsClosed L) (hLN : L ⊆ N)
    {σ : ℝ × X → ℝ} (hσ : Continuous σ) (hσ0 : ∀ t, ∀ x ∉ L, σ (t, x) = 0) :
    IsAlmostComplexFamilyOn oX U fun t x => relax N A c (σ (t, x)) x (H t x) := by
  have hA' := hA.mono (inter_subset_right (s := U))
  obtain ⟨hR, hRp⟩ := hA'.continuousOn_read (hH.mono inter_subset_left)
  refine .union hN hL.isOpen_compl (fun x _ => (em (x ∈ L)).imp (@hLN x) id) ?_ ?_
  · exact hA'.isAlmostComplexFamilyOn (M := fun p => c (σ p, tubeRead (A p.2) (H p.1 p.2)))
      (hc.comp (hσ.continuousOn.prodMk hR) fun p hp => ⟨trivial, hRp _ hp.1 _ hp.2⟩)
      (fun t ht x hx => hcp _ _ (hRp t ht x hx)) fun t ht x hx => if_pos hx.2
  · refine (hH.mono inter_subset_left).congr fun t ht x hx => ?_
    simp only [relax, hσ0 t x hx.2]
    split_ifs with h
    · rw [hc0 _ (hRp t ht x ⟨hx.1, h⟩)]
      exact hA.tubeWrite_tubeRead ⟨x, h⟩ _
    · rfl

/-- **Structures joined off curves.** Two pairs whose structures are joined by a family off a closed
set that lies on smooth curves are homologous. -/
theorem AlmostComplexPair.homologous_of_liesOnSmoothCurves [CompactSpace X] [T2Space X]
    {S S' : AlmostComplexPair oX} (hK : IsClosed K) (hKc : LiesOnSmoothCurves (𝓡∂ 4) K)
    (hP : (S.punctures : Set X) ∪ S'.punctures ⊆ K) (hH : IsAlmostComplexFamilyOn oX Kᶜ H)
    (hH01 : ∀ x ∉ K, H 0 x = S.J x ∧ H 1 x = S'.J x) : S.Homologous S' := by
  classical
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨N, A, hN, hKN, hA⟩ := hKc.exists_isTubeReading hK oX
  obtain ⟨c, hc, hcp, hc01⟩ := exists_deformation
  -- the deformation to standard structures is complete in `N₁`, the family moves within `N₁`
  obtain ⟨N₁, hN₁, hKN₁, hN₁N⟩ := normal_exists_closure_subset hK hN hKN
  obtain ⟨N₀, hN₀, hKN₀, hN₀N₁⟩ := normal_exists_closure_subset hK hN₁ hKN₁
  obtain ⟨σ, hσN, hσ1, hσI⟩ := exists_tsupport_one_of_isOpen_isClosed hN
    isClosed_closure.isCompact isClosed_closure hN₁N
  obtain ⟨τ, hτN, hτ1, hτI⟩ := exists_tsupport_one_of_isOpen_isClosed hN₁
    isClosed_closure.isCompact isClosed_closure hN₀N₁
  replace hσ1 : ∀ x ∈ N₁, σ x = 1 := fun x hx => hσ1 (subset_closure hx)
  replace hτ1 : ∀ x ∈ N₀, τ x = 1 := fun x hx => hτ1 (subset_closure hx)
  have hσ0 : ∀ x ∉ tsupport σ, σ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hτ0 : ∀ x ∉ tsupport τ, τ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hrelax : ∀ {U : Set X} {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x},
      IsAlmostComplexFamilyOn oX U H → ∀ {a : ℝ → ℝ}, Continuous a →
        IsAlmostComplexFamilyOn oX U fun t x => relax N A c (a t * σ x) x (H t x) := by
    intro U H h a ha
    exact isAlmostComplexFamilyOn_relax h hN hA hc hcp (fun M hM => (hc01 M hM).1)
      (isClosed_tsupport σ) hσN (σ := fun p => a p.1 * σ p.2) (by fun_prop) fun t x hx => by
        rw [hσ0 x hx, mul_zero]
  have hrelax1 : ∀ x ∈ N₁, ∀ J, tubeRead (A x) J ∈ positiveStructures →
      relax N A c (σ x) x J = tubeWrite (A x) (standardStructure (direction (tubeRead (A x) J))) :=
    fun x hx J hJ => by
      rw [relax, if_pos (hN₁N (subset_closure hx)), hσ1 x hx, (hc01 _ hJ).2]
  -- the second structure, with the family stopped away from `K`
  let J₀ : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun t x =>
    if x ∈ K then S'.J x else H (max (τ x) t) x
  have hJ₀K : ∀ t, ∀ x ∉ K, J₀ t x = H (max (τ x) t) x := fun t x hx => if_neg hx
  have hJ₀ : IsAlmostComplexFamilyOn oX (S'.punctures : Set X)ᶜ J₀ := by
    refine .union hN₀ hK.isOpen_compl (fun x _ => (em (x ∈ K)).imp (@hKN₀ x) id) ?_ ?_
    · refine (S'.isAlmostComplex.mono inter_subset_left).congr fun t ht x hx => ?_
      by_cases hxK : x ∈ K
      · exact if_pos hxK
      · rw [hJ₀K t x hxK, hτ1 x hx.2, max_eq_left ht.2, (hH01 x hxK).2]
    · exact ((hH.mono inter_subset_right).reparam (τ := fun p => max (τ p.2) p.1) (by fun_prop)
        fun t ht x _ => ⟨le_max_of_le_right ht.1, max_le (hτI x).2 ht.2⟩).congr
          fun t _ x hx => hJ₀K t x hx.2
  have hJ₀1 : ∀ x, J₀ 1 x = S'.J x := fun x => by
    by_cases hxK : x ∈ K
    · exact if_pos hxK
    · rw [hJ₀K 1 x hxK, max_eq_right (hτI x).2, (hH01 x hxK).2]
  have h1 := hrelax S.isAlmostComplex (a := fun t => t) (by fun_prop)
  have h3 := hrelax hJ₀ (a := fun t => 1 - t) (by fun_prop)
  -- the imaginary units of the directions
  let q : (ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) → ℝ × X → ℍ[ℝ] :=
    fun G p => toQuaternion (direction (tubeRead (A p.2) (G p.1 p.2)))
  have hN₁N' : N₁ ⊆ N := subset_closure.trans hN₁N
  have hq : ∀ {V : Set X} {G : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x},
      V ⊆ N → IsAlmostComplexFamilyOn oX V G → ContinuousOn (q G) (Icc 0 1 ×ˢ V) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, tubeRead (A x) (G t x) ∈ positiveStructures ∧
          q G (t, x) * q G (t, x) = -1 := fun hV hG => by
    obtain ⟨hR, hRp⟩ := (hA.mono hV).continuousOn_read hG
    exact ⟨continuous_toQuaternion.comp_continuousOn (continuousOn_direction.comp hR
      fun p hp => hRp _ hp.1 _ hp.2), fun t ht x hx => ⟨hRp t ht x hx,
        toQuaternion_mul_self (norm_direction (hRp t ht x hx).1)⟩⟩
  let F : Finset X := S.punctures ∪ S'.punctures
  have hF : (F : Set X) = (S.punctures : Set X) ∪ S'.punctures := Finset.coe_union ..
  have hFK : (F : Set X) ⊆ K := hF ▸ hP
  have hqS := hq (sdiff_subset.trans hN₁N' : N₁ \ F ⊆ N) (S.isAlmostComplex.mono fun x hx h =>
    hx.2 (hF ▸ Or.inl h))
  have hqJ := hq (sdiff_subset.trans hN₁N' : N₁ \ F ⊆ N) (hJ₀.mono fun x hx h =>
    hx.2 (hF ▸ Or.inr h))
  have hqH := hq (sdiff_subset.trans hN₁N' : N₁ \ K ⊆ N) ((hH.mono fun x hx => hx.2).reparam
    (τ := fun p => p.1 * τ p.2) (by fun_prop) fun t ht x _ =>
      ⟨mul_nonneg ht.1 (hτI x).1, mul_le_one₀ ht.2 (hτI x).1 (hτI x).2⟩)
  have hslice : ∀ {V : Set X} {f : ℝ × X → ℍ[ℝ]}, ContinuousOn f (Icc 0 1 ×ˢ V) →
      ContinuousOn (fun x => f (0, x)) V := fun hf =>
    hf.comp (by fun_prop) fun x hx => ⟨h0I, hx⟩
  let u : X → ℍ[ℝ] := fun x => q (fun _ => S.J) (0, x)
  let v : X → ℍ[ℝ] := fun x => q J₀ (0, x)
  have hKτ : K ⊆ interior (tsupport τ) := hKN₀.trans (interior_maximal (fun x hx =>
    subset_tsupport τ (by rw [mem_support, hτ1 x hx]; exact one_ne_zero)) hN₀)
  have hJ₀0 : ∀ x ∉ K, J₀ 0 x = H (τ x) x := fun x hx => by rw [hJ₀K 0 x hx, max_eq_left (hτI x).1]
  have hJ₀τ : ∀ x ∉ tsupport τ, J₀ 0 x = S.J x := fun x hx => by
    have hxK : x ∉ K := fun h => hx (interior_subset (hKτ h))
    rw [hJ₀0 x hxK, hτ0 x hx, (hH01 x hxK).1]
  have hU01 : ∀ x ∈ N₁ \ K, q (fun t x => H (t * τ x) x) (0, x) = u x ∧
      q (fun t x => H (t * τ x) x) (1, x) = v x := fun x hx => by
    simp only [q, u, v, zero_mul, one_mul, hJ₀0 x hx.2, (hH01 x hx.2).1, and_self]
  have hUτ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N₁ \ tsupport τ,
      q (fun t x => H (t * τ x) x) (t, x) = u x := fun t _ x hx => by
    simp only [q, u, hτ0 x hx.2, mul_zero, (hH01 x fun h => hx.2 (interior_subset (hKτ h))).1]
  -- quaternions that carry the first structure to the second one, contracted off a one-manifold
  obtain ⟨w, hw, hw0, hwu, hw1⟩ := hKc.exists_transporter hK (by simp) F.finite_toSet.isClosed hN₁
    (isClosed_tsupport τ) hτN hKτ (u := u) (v := v) (hslice hqS.1) (hslice hqJ.1)
    (fun x hx => (hqS.2 0 h0I x hx).2) (fun x hx => (hqJ.2 0 h0I x hx).2) hqH.1
    (fun t ht x hx => (hqH.2 t ht x hx).2) hU01 hUτ
  obtain ⟨C, hCN, hC, hFC, K', Q, hK', hK'N, hQ, hQC⟩ := exists_joinedOff_one_of_punctures oX hN₁
    (hFK.trans hKN₁) (fun p hp => (Finset.mem_union.1 hp).elim (S.isInterior p) (S'.isInterior p))
    hw hw0 (isClosed_tsupport τ).isCompact hτN hw1
  have hSC : (S.punctures : Set X) ∪ S'.punctures ⊆ C := hF ▸ hFC
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let g : ℝ × X → ℍ[ℝ] := fun p => Q (1 - p.1, p.2) * u p.2 * (Q (1 - p.1, p.2))⁻¹
  have hNC : N₁ \ C ⊆ N₁ \ F := sdiff_subset_sdiff_right hFC
  have hg : ContinuousOn g (Icc 0 1 ×ˢ (N₁ \ C)) := by
    have h1 : ContinuousOn (fun p : ℝ × X => Q (1 - p.1, p.2)) (Icc 0 1 ×ˢ (N₁ \ C)) :=
      hQ.comp (by fun_prop) fun p hp => ⟨hI _ hp.1, hp.2.2⟩
    exact (h1.mul (((hslice hqS.1).mono hNC).comp continuousOn_snd fun p hp => hp.2)).mul
      (h1.inv₀ fun p hp => ((hQC _ hp.2.2).2.2 _ (hI _ hp.1)).1)
  have hg2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N₁ \ C, g (t, x) * g (t, x) = -1 := fun t ht x hx =>
    conj_mul_self ((hQC _ hx.2).2.2 _ (hI _ ht)).1 (hqS.2 0 h0I x (hNC hx)).2
  let G : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun t x =>
    if x ∈ N₁ then tubeWrite (A x) (standardStructure (toVector (g (t, x))))
      else relax N A c (σ x) x (S.J x)
  have hGN : ∀ t, ∀ x ∈ N₁, G t x = tubeWrite (A x) (standardStructure (toVector (g (t, x)))) :=
    fun t x hx => if_pos hx
  have hGQ : ∀ t, ∀ x ∉ C, Q (1 - t, x) = 1 → G t x = relax N A c (σ x) x (S.J x) :=
    fun t x hxC h => by
      by_cases hx : x ∈ N₁
      · rw [hGN t x hx, hrelax1 x hx _ (hqS.2 0 h0I x (hNC ⟨hx, hxC⟩)).1]
        simp only [g, h, one_mul, inv_one, mul_one, u, q, toVector_toQuaternion]
      · exact if_neg hx
  have hG : IsAlmostComplexFamilyOn oX Cᶜ G := by
    refine .union hN₁ hK'.isClosed.isOpen_compl (fun x _ => (em (x ∈ K')).imp (@hK'N x) id) ?_ ?_
    · have hs : Cᶜ ∩ N₁ ⊆ N₁ \ C := fun x hx => ⟨hx.2, hx.1⟩
      exact (hA.mono (hs.trans (sdiff_subset.trans hN₁N'))).isAlmostComplexFamilyOn
        (M := fun p => standardStructure (toVector (g p)))
        ((continuous_standardStructure.comp continuous_toVector).comp_continuousOn
          (hg.mono (prod_mono_right hs)))
        (fun t ht x hx => ⟨standardStructure_sq (norm_toVector (hg2 t ht x (hs hx))),
          FurtherNotions.QuadraticCorrection.isPositiveTubeMap_standardStructure
            (norm_toVector (hg2 t ht x (hs hx)))⟩) fun t _ x hx => hGN t x hx.2
    · refine ((h1.mono fun x hx h => hx.1 (hSC (Or.inl h))).reparam (τ := fun _ => 1)
        continuousOn_const fun _ _ _ _ => h1I).congr fun t ht x hx => ?_
      have h2 := (hQC x hx.1).2.2
      rw [hGQ t x hx.1 (((h2 _ (hI t ht)).2 hx.2).trans
        (((h2 1 h1I).2 hx.2).symm.trans (hQC x hx.1).2.1)), one_mul]
  have hG1 : ∀ x ∉ C, G 1 x = relax N A c (σ x) x (J₀ 0 x) := fun x hxC => by
    by_cases hx : x ∈ N₁
    · have hxF := hNC ⟨hx, hxC⟩
      rw [hGN 1 x hx, hrelax1 x hx _ (hqJ.2 0 h0I x hxF).1]
      simp only [g, sub_self, (hQC x hxC).1, hwu x hxF, mul_inv_cancel_right₀ (hw0 x hxF.2)]
      simp only [v, q, toVector_toQuaternion]
    · rw [hJ₀τ x fun h => hx (hτN h)]
      exact if_neg hx
  obtain ⟨G₁, hG₁, hG₁e⟩ := (h1.mono (V := Cᶜ) fun x hx h => hx (hSC (Or.inl h))).exists_trans hG
    fun x hx => by rw [hGQ 0 x hx (by rw [sub_zero]; exact (hQC x hx).2.1), one_mul]
  obtain ⟨G₂, hG₂, hG₂e⟩ := hG₁.exists_trans (h3.mono fun x hx h => hx (hSC (Or.inr h)))
    fun x hx => by rw [(hG₁e x hx).2, hG1 x hx, sub_zero, one_mul]
  have hrelax0 : ∀ (T : AlmostComplexPair oX), ∀ x ∉ T.punctures,
      relax N A c 0 x (T.J x) = T.J x := fun T x hx => by
    by_cases hxN : x ∈ N
    · have hT := (hq (sdiff_subset : N \ T.punctures ⊆ N)
        (T.isAlmostComplex.mono fun y hy => hy.2)).2 0 h0I x ⟨hxN, hx⟩
      rw [relax, if_pos hxN, (hc01 _ hT.1).1]
      exact hA.tubeWrite_tubeRead ⟨x, hxN⟩ _
    · exact if_neg hxN
  refine ⟨C, G₂, hC, hSC, hG₂, fun x hx => ⟨?_, ?_⟩⟩
  · rw [(hG₂e x hx).1, (hG₁e x hx).1, zero_mul, hrelax0 S x fun h => hx (hSC (Or.inl h))]
  · rw [(hG₂e x hx).2, sub_self, zero_mul, hJ₀1, hrelax0 S' x fun h => hx (hSC (Or.inr h))]

end FloerAnalysis
