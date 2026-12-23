/-
Intersection numbers exist, add up over disjoint sets and are symmetric.
-/
import Canon.Lemmas.EmbeddedContact.Index.Pieces
import Canon.Lemmas.EmbeddedContact.Index.Transverse
import Canon.Lemmas.Manifold.SignedZeros.Homeomorph

/-!
# Existence, additivity and symmetry of intersection numbers

Smooth surfaces in `ℝ × M` have an intersection number over every open set of pairs of points that
contains a compact set of common points only.  Numbers over disjoint sets add up, and the number
does not depend on the order of the surfaces.

## Main results

* `EmbeddedContact.exists_transverse_homotopy`: surfaces become transverse by a small homotopy.
* `EmbeddedContact.exists_hasIntersectionNumber`: intersection numbers exist.
* `EmbeddedContact.HasIntersectionNumber.add`: they are additive.
* `EmbeddedContact.HasIntersectionNumber.swap`: they are symmetric.
-/

open Filter Manifold3 Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']
  {Ω Ω' : Set (D × D')} {g : D → ℝ × M} {g' : D' → ℝ × M} {n n' : ℤ}

section Existence

variable [T2Space M] [T2Space D] [T2Space D'] [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D']
  {U : Set D} {U' : Set D'} {C : Set (D × D')}

/-- **Transverse approximation**: by a small homotopy of the second one, two surfaces become
transverse over a compact set, and no common points come from outside. -/
theorem exists_transverse_homotopy (hα : IsContactForm o α) (hU : IsOpen U) (hU' : IsOpen U')
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U)
    (hg' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g' U') (hC : IsCompact C)
    (hCU : C ⊆ U ×ˢ U') (hint : ∀ r ∈ C, g r.1 = g' r.2 → r ∈ interior C)
    {W : Set ((ℝ × M) × ℝ × M)} (hW : W ∈ 𝓝ˢ (diagonal (ℝ × M))) :
    ∃ H : ℝ → D' → ℝ × M, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : ℝ × D' => H q.1 q.2) (univ ×ˢ U') ∧ H 0 = g' ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ U', (g' w, H t w) ∈ W) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ C, g r.1 = H t r.2 → r ∈ interior C) ∧
      TransverseOn α g (H 1) C := by
  let Q : Set ((ℝ × M) × ℝ × M) := (fun r : D × D' => (g' r.2, g r.1)) '' (C \ interior C)
  have hQ : IsCompact Q := (hC.diff isOpen_interior).image_of_continuousOn
    ((hg'.continuousOn.comp continuousOn_snd fun r hr => (hCU hr.1).2).prodMk
      (hg.continuousOn.comp continuousOn_fst fun r hr => (hCU hr.1).1))
  have hQd : Qᶜ ∈ 𝓝ˢ (diagonal (ℝ × M)) := by
    refine hQ.isClosed.isOpen_compl.mem_nhdsSet.2 ?_
    rintro q hq ⟨r, hr, rfl⟩
    exact hr.2 (hint r hr.1 hq.symm)
  obtain ⟨H, hH, hH0, -, hHW, htr⟩ := exists_transverseOn hα hU hU' hg hg' hC hCU (K := univ)
    (fun r _ => by simp) (inter_mem hW hQd)
  refine ⟨H, hH, funext hH0, fun t ht w hw => (hHW t ht w hw).1, fun t ht r hr h => ?_, htr⟩
  by_contra hri
  exact (hHW t ht r.2 (hCU hr).2).2 ⟨r, ⟨hr, hri⟩, congrArg (g' r.2, ·) h⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [T2Space D'] [IsManifold 𝓘(ℂ) ω D'] in
/-- A smooth homotopy is smooth at every time. -/
theorem contMDiffOn_of_homotopy {H : ℝ → D' → ℝ × M}
    (hH : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × D' => H q.1 q.2) (univ ×ˢ U')) (t : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (H t) U' :=
  hH.comp (f := fun w => (t, w)) (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    fun _ hw => ⟨mem_univ _, hw⟩

/-- The intersection number of surfaces that have a transverse approximation. -/
theorem hasIntersectionNumber_of_approximation (hU : IsOpen U) (hU' : IsOpen U')
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U) (hC : IsCompact C)
    (hCU : C ⊆ U ×ˢ U') {H : ℝ → D' → ℝ × M}
    (hH : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × D' => H q.1 q.2) (univ ×ˢ U'))
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ C, g r.1 = H t r.2 → r ∈ interior C)
    (htr : TransverseOn α g (H 1) C) :
    HasIntersectionNumber α (interior C) g (H 0) (intersectionCount α g (H 1) (interior C)) := by
  have hCi : interior C ⊆ U ×ˢ U' := interior_subset.trans hCU
  have h1s := contMDiffOn_of_homotopy hH 1
  have hgC : ContinuousOn (fun q : ℝ × D => g q.2) (Icc 0 1 ×ˢ U) :=
    hg.continuousOn.comp continuousOn_snd fun q hq => hq.2
  have hHC : ContinuousOn (fun q : ℝ × D' => H (1 - q.1) q.2) (Icc 0 1 ×ˢ U') :=
    hH.continuousOn.comp (f := fun q : ℝ × D' => (1 - q.1, q.2)) (by fun_prop)
      fun q hq => ⟨mem_univ _, hq.2⟩
  have hc := isCompact_common (G := fun _ => g) (H := fun t => H (1 - t)) hgC hHC hC hCU
    fun t ht r hr h => hint (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ r hr h
  have hn : HasIntersectionNumber α (interior C) g (H (1 - 0))
      (intersectionCount α g (H 1) (interior C)) := by
    rw [sub_zero]
    refine hasIntersectionNumber_of_transverse isOpen_interior
      ((hg.continuousOn.comp continuousOn_fst fun r hr => (hCi hr).1).prodMk
        (h1s.continuousOn.comp continuousOn_snd fun r hr => (hCi hr).2)) ?_
      (fun r hr _ => ⟨?_, ?_⟩) fun r hr => htr r (interior_subset hr)
    · convert (hc.inter_right ((isClosed_singleton (x := (0 : ℝ))).preimage continuous_fst)).image
        continuous_snd using 1
      ext r
      refine ⟨fun h => ⟨(0, r), ⟨⟨left_mem_Icc.2 zero_le_one, h.1, ?_⟩, rfl⟩, rfl⟩, ?_⟩
      · rw [sub_zero]
        exact h.2
      · rintro ⟨⟨t, r⟩, ⟨h, rfl⟩, rfl⟩
        exact ⟨h.2.1, by simpa using h.2.2⟩
    · filter_upwards [hU.mem_nhds (hCi hr).1] with z hz using hg.contMDiffAt (hU.mem_nhds hz)
    · filter_upwards [hU'.mem_nhds (hCi hr).2] with z hz using h1s.contMDiffAt (hU'.mem_nhds hz)
  have h := hn.of_homotopy isOpen_interior hCi (G := fun _ => g) (H := fun t => H (1 - t)) hgC hHC
    hc
  rwa [sub_self] at h

/-- **Intersection numbers exist**, for smooth surfaces with a compact set of common points. -/
theorem exists_hasIntersectionNumber (hα : IsContactForm o α) (hU : IsOpen U) (hU' : IsOpen U')
    (hΩ : IsOpen Ω) (hΩU : Ω ⊆ U ×ˢ U') (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U)
    (hg' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g' U')
    (hc : IsCompact {r ∈ Ω | g r.1 = g' r.2}) : ∃ n, HasIntersectionNumber α Ω g g' n := by
  obtain ⟨C, hC, hZC, hCΩ⟩ := isOrientedAtlas_pairChart.exists_isCompact_between hc hΩ fun r hr =>
    hr.1
  obtain ⟨H, hH, rfl, -, hint, htr⟩ := exists_transverse_homotopy hα hU hU' hg hg' hC
    (hCΩ.trans hΩU) (fun r hr h => hZC ⟨hCΩ hr, h⟩) univ_mem
  exact ⟨_, (hasIntersectionNumber_of_approximation hU hU' hg hC (hCΩ.trans hΩU) hH hint htr).mono
    (interior_subset.trans hCΩ) fun r hr h => hZC ⟨hr, h⟩⟩

end Existence

/-- **Additivity** of intersection numbers over disjoint sets of pairs of points. -/
theorem HasIntersectionNumber.add [T2Space D] [T2Space D'] [IsManifold 𝓘(ℂ) ω D]
    [IsManifold 𝓘(ℂ) ω D'] (hd : Disjoint Ω Ω') (h : HasIntersectionNumber α Ω g g' n)
    (h' : HasIntersectionNumber α Ω' g g' n') :
    HasIntersectionNumber α (Ω ∪ Ω') g g' (n + n') := by
  have h1 := HasIntersectionNumber.biUnion (α := α) (g := g) (g' := g') (s := Finset.univ)
    (Ω := fun b : Bool => cond b Ω Ω') (n := fun b => cond b n n')
    (fun i _ j _ hij => by cases i <;> cases j <;> simp_all [Function.onFun, hd.symm])
    (by simp [h, h'])
  rwa [show (⋃ i ∈ Finset.univ, cond i Ω Ω') = Ω ∪ Ω' by ext r; simp [or_comm],
    Fintype.sum_bool] at h1

section Swap

/-- An even permutation does not change an alternating form. -/
theorem alternating_swap {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (a b c d : E) : f ![c, d, a, b] = f ![a, b, c, d] := by
  have h := f.map_perm ![a, b, c, d] (Equiv.addRight 2)
  have h1 : (![a, b, c, d] : Fin 4 → E) ∘ Equiv.addRight 2 = ![c, d, a, b] := by
    funext i; fin_cases i <;> rfl
  have h2 : Equiv.Perm.sign (Equiv.addRight (2 : Fin 4)) = 1 := by decide
  rwa [h1, h2, one_smul] at h

/-- The exchange of two complex numbers keeps the orientation. -/
theorem det_prodComm : (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ : ℂ × ℂ →L[ℝ] ℂ × ℂ).det = 1 := by
  have h := pairBasis.det_comp (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toLinearEquiv.toLinearMap
    pairBasis
  rw [pairBasis.det_self, mul_one] at h
  refine h.symm.trans ?_
  rw [← pairBasis.det_self, pairBasis_eq, ← alternating_swap pairBasis.det]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The sign of an intersection does not depend on the order of the surfaces. -/
theorem intersectionSign_comm {z : D} {w : D'} (h : g z = g' w) :
    intersectionSign α g g' z w = intersectionSign α g' g w z := by
  rw [intersectionSign, intersectionSign, h, ← volumeForm_apply, ← volumeForm_apply]
  exact congrArg (fun x : ℝ => (SignType.sign x : ℤ))
    (alternating_swap (volumeForm α (g' w).2).toAlternatingMap _ _ _ _)

/-- A difference stays one when its arguments change places. -/
theorem IsDifference.swap {Δ : ℝ × M → ℝ × M → ℂ × ℂ} (hΔ : IsDifference α Δ) :
    IsDifference α fun q q' => Δ q' q where
  contMDiff := hΔ.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)
  self q := hΔ.self q
  eventually_eq := by
    have h := (continuous_swap (X := ℝ × M) (Y := ℝ × M)).tendsto_nhdsSet (s := diagonal (ℝ × M))
      (t := diagonal (ℝ × M)) fun q hq => hq.symm
    filter_upwards [h.eventually hΔ.eventually_eq] with q hq h0 using (hq h0).symm
  sign_det {f f' z w} hf hf' h := by
    rw [intersectionSign_comm h, ← hΔ.sign_det hf' hf h.symm]
    have h1 : (fun p : ℂ × ℂ => Δ (f' p.2) (f p.1)) =
        (fun p : ℂ × ℂ => Δ (f' p.1) (f p.2)) ∘ ContinuousLinearEquiv.prodComm ℝ ℂ ℂ := rfl
    rw [h1, ContinuousLinearEquiv.comp_right_fderiv]
    refine congrArg (fun x : ℝ => (SignType.sign x : ℤ)) ((map_mul LinearMap.det _ _).trans ?_)
    exact (congrArg (_ * ·) det_prodComm).trans (mul_one _)

/-- Maps of a product of surfaces with exchanged factors have the same number of zeros. -/
theorem hasZeroNumber_swap {V : Set (D × D')} {f : D × D' → ℂ × ℂ}
    (h : HasZeroNumber pairChart V f n) :
    HasZeroNumber pairChart (Prod.swap ⁻¹' V) (f ∘ Prod.swap) n := by
  have h1 := h.comp_homeomorph (κ' := pairChart) (Homeomorph.prodComm D' D)
    (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ) 0 (fun r p => by rw [add_zero]; rfl)
    fun r => by rw [add_zero]; rfl
  rwa [det_prodComm, sign_one, SignType.coe_one, one_mul] at h1

/-- **Symmetry** of intersection numbers. -/
theorem HasIntersectionNumber.swap (h : HasIntersectionNumber α Ω g g' n) :
    HasIntersectionNumber α (Prod.swap ⁻¹' Ω) g' g n := fun Δ hΔ => by
  have h1 : detected (fun q q' => Δ q' q) = Prod.swap ⁻¹' detected Δ := by
    refine Eq.trans ?_ ((Homeomorph.prodComm (ℝ × M) (ℝ × M)).preimage_interior _).symm
    exact congrArg interior (ext fun q => imp_congr_right fun _ => eq_comm)
  have h2 := hasZeroNumber_swap (h _ hΔ.swap)
  rw [h1] at h2
  exact h2

end Swap

end EmbeddedContact
