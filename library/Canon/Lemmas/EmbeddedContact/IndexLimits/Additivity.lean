/-
The index of holomorphic currents is additive in broken limits.
-/
import Canon.Lemmas.EmbeddedContact.IndexLimits.ChernNumbers
import Canon.Lemmas.EmbeddedContact.IndexLimits.Intersections
import Canon.Lemmas.EmbeddedContact.IndexLimits.MultiplePoints
import Canon.Lemmas.EmbeddedContact.IndexLimits.OtherFrame
import Canon.Lemmas.EmbeddedContact.IndexLimits.TransverseSection
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The index in broken limits

The relative Chern numbers of curves and their intersections with the cylinders over closed orbits
are linear in the curves and additive in broken limits.  The relative intersection numbers of the
curves with each other are quadratic, but they come from those with the cylinders over the orbits at
the ends.  Since they are symmetric, the mixed terms of two different levels cancel, so that the
index is additive.

## Main results

* `EmbeddedContact.sum_relativeIntersection_eq`: the relative intersection numbers of two families
  of surfaces from those with cylinders.
* `EmbeddedContact.IsBrokenLimit.eventually_index_eq`: the index of the curves is the sum of the
  indices of the levels.
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Arithmetic

variable {ι β : Type*} [Fintype ι]

/-- The sum of a function over an orbit set is linear in the orbit set. -/
theorem sum_smul_mul (d : ι → ℕ) (P : ι → β →₀ ℕ) (f : β → ℤ) :
    (∑ i, d i • P i).sum (fun C k => (k : ℤ) * f C) =
      ∑ i, (d i : ℤ) * (P i).sum fun C k => (k : ℤ) * f C := by
  rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; push_cast; exact add_mul _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun C _ => by push_cast; exact mul_assoc _ _ _

/-- The sum of a function over an orbit set is linear in the function. -/
theorem sum_mul_sum_mul (p : β →₀ ℕ) (d : ι → ℕ) (x : ι → β → ℤ) :
    p.sum (fun C k => (k : ℤ) * ∑ i, (d i : ℤ) * x i C) =
      ∑ i, (d i : ℤ) * p.sum fun C k => (k : ℤ) * x i C := by
  simp only [Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun C _ => mul_left_comm _ _ _

/-- Differences of neighbours add up to the difference of the ends. -/
theorem sum_succ_sub_castSucc {l : ℕ} (f : Fin (l + 1) → ℤ) :
    ∑ i : Fin l, (f i.succ - f i.castSucc) = f (Fin.last l) - f 0 := by
  have h1 := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib]
  linear_combination h1

/-- If the differences of neighbours are symmetric, then the values at the ends have the same sum as
those at the neighbours of the diagonal. -/
theorem sum_zero_add_last_eq : ∀ {l : ℕ} {f : Fin l → Fin (l + 1) → ℤ},
    (∀ i j, f i j.succ + f j i.castSucc = f i j.castSucc + f j i.succ) →
      ∑ i, (f i 0 + f i (Fin.last l)) = ∑ i, (f i i.castSucc + f i i.succ)
  | 0, _, _ => by simp
  | l + 1, f, hf => by
    have h1 := sum_zero_add_last_eq (f := fun i j : Fin _ => f i.castSucc j.castSucc)
      fun i j => by simpa using hf i.castSucc j.castSucc
    have h2 := sum_succ_sub_castSucc fun j => f (Fin.last l) j.castSucc
    have h3 := Finset.sum_congr rfl fun (i : Fin l) (_ : i ∈ Finset.univ) =>
      (sub_eq_sub_iff_add_eq_add.2 (hf i.castSucc (Fin.last l)))
    simp only [Fin.sum_univ_castSucc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Fin.succ_last, Fin.castSucc_zero, Fin.succ_castSucc] at h1 h2 h3 ⊢
    linear_combination h1 + h2 + h3

end Arithmetic

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **The relative intersection numbers of two families** from those with the cylinders. -/
theorem sum_relativeIntersection_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    {K K' : Type*} [Fintype K] [Fintype K'] {u : K → Parametrisation M}
    {u' : K' → Parametrisation M} {d : K → ℕ} {d' : K' → ℕ} {p m p' m' : Set M →₀ ℕ}
    (hu : HasFamilyEnds α u d p m)
    (hu' : HasFamilyEnds α u' d' p' m') {q : K → K' → ℤ}
    (hq : ∀ k k', HasRelativeIntersection α ψ (u k) (u' k') (q k k')) {x : K → Set M → ℤ}
    {x' : K' → Set M → ℤ}
    (hx : ∀ k, ∀ C ∈ reebOrbits α, ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧
      HasRelativeIntersection α ψ (u k) (orbitCylinder γ T) (x k C))
    (hx' : ∀ k, ∀ C ∈ reebOrbits α, ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧
      HasRelativeIntersection α ψ (u' k) (orbitCylinder γ T) (x' k C)) :
    ∑ k, ∑ k', (d k : ℤ) * d' k' * q k k' = m'.sum (fun C a => (a : ℤ) * ∑ k, (d k : ℤ) * x k C) +
      p.sum fun C a => (a : ℤ) * ∑ k, (d' k : ℤ) * x' k C := by
  obtain ⟨P, N, hPN, rfl, rfl⟩ := hu
  obtain ⟨P', N', hPN', rfl, rfl⟩ := hu'
  have h1 (k k') := (hq k k').eq_sum hα hJ he hψ (hPN k) (hPN' k')
    (fun C hC => hx k C ((hPN' k').isOrbitSet.2 C hC))
    fun C hC => hx' k' C ((hPN k).isOrbitSet.1 C hC)
  rw [sum_smul_mul, sum_smul_mul]
  simp only [h1, mul_add, Finset.sum_add_distrib, sum_mul_sum_mul]
  simp only [Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => mul_assoc _ _ _

variable {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {K : ℕ → Type*} [∀ n, Fintype (K n)]
  {u : ∀ n, K n → Parametrisation M} {d : ∀ n, K n → ℕ} {l : ℕ} {a : ℕ → Fin l → ℝ}
  {𝒞 : Fin l → Set (ℝ × M) →₀ ℕ} {r : Fin (l + 1) → Set M →₀ ℕ}
  {v : ∀ i, ↥(𝒞 i).support → Parametrisation M}

/-- **The index is additive in broken limits.** -/
theorem IsBrokenLimit.eventually_index_eq (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : IsBrokenLimit α (complexStructure α J) Z c a 𝒞 r)
    (hv : ∀ i, Parametrises α J (r i.succ) (r i.castSucc) (𝒞 i) (v i))
    (hZ : ∀ n k, (u n k).image ⊆ Z n) (hc : ∀ n, CountsDiscs α (u n) (d n) (c n))
    (hd : ∀ n k, 0 < d n k) (hr : ∀ n, HasFamilyEnds α (u n) (d n) (r (Fin.last l)) (r 0))
    {I' : Fin l → ℤ}
    (hI' : ∀ i, HasFamilyIndex α J ψ (v i) (fun k : ↥(𝒞 i).support => 𝒞 i (k : Set (ℝ × M)))
      (r i.succ) (r i.castSucc) (I' i)) :
    ∀ᶠ n in atTop, ∀ I, HasFamilyIndex α J ψ (u n) (d n) (r (Fin.last l)) (r 0) I →
      I = ∑ i, I' i := by
  have hX := isTamedStructure_complexStructure hα hJ
  have hres (i : Fin l) : IsResolution α (complexStructure α J) (r i.succ) (r i.castSucc) (𝒞 i)
      (v i) := isResolution_of_isTamedCurve hα he hX hn
    (fun k => ⟨((hv i).isCurve k).isTamedCurve hα hJ, (hv i).image_eq k⟩) (hv i).exists_ends
  have hrα (j : Fin (l + 1)) : IsOrbitSet α (r j) :=
    Fin.cases (hr 0).isOrbitSet.2 (fun i => (hv i).isOrbitSet.1) j
  -- a section with transverse zeros along the levels
  obtain ⟨ψ', hψ, hψα, hψ0, hψB, hψt⟩ := exists_section_zeroSign_ne_zero hα hJ
    (v := fun p : Σ i, ↥(𝒞 i).support => v p.1 p.2) (fun p => (hv p.1).isCurve p.2)
    (countable_reebOrbits hα hn) subset_rfl
    (B := ⋃ i, Prod.snd '' {q | ¬(fibre (v i) q).Subsingleton})
    (countable_iUnion fun i => (hres i).finite_multiple.countable.image _)
  have hψC (C) (hC : C ∈ reebOrbits α) : IsFrameOn α ψ' C := fun y hy => ⟨hψα y, hψ0 C hC y hy⟩
  have hvf (i k) : IsFramedSurface α ψ' (v i k) := ((hv i).isCurve k).isFramedSurface hψ hψC
  -- the numbers of the levels
  obtain ⟨n₀, hn₀⟩ := exists_forall_hasOrbitIndex hα hn hJ hψ hψC
  choose γ T hγ hγC using fun C : ↥(reebOrbits α) => C.2
  have hcyl {w : Parametrisation M} (hw : IsFramedSurface α ψ' w) (C : Set M) : ∃ x : ℤ,
      ∀ hC : C ∈ reebOrbits α,
        HasRelativeIntersection α ψ' w (orbitCylinder (γ ⟨C, hC⟩) (T ⟨C, hC⟩)) x := by
    by_cases hC : C ∈ reebOrbits α
    · obtain ⟨x, hx⟩ := exists_hasRelativeIntersection hα he hψ hw
        ((isCurve_orbitCylinder hα hJ (hγ ⟨C, hC⟩)).1.isFramedSurface hψ hψC)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose x hx using fun i k => hcyl (hvf i k)
  choose c' hc' using fun i k => exists_hasRelativeChernNumber hα hψ hψα (hvf i k)
  choose q hq using fun i k j k' => exists_hasRelativeIntersection hα he hψ (hvf i k) (hvf j k')
  have h1 := h.eventually_sum_chern_eq hα hJ he hψ hψα (fun j C hC => hψ0 C (hrα j C hC)) hres
    (fun i k => hψt ⟨i, k⟩) (fun i q hq => by_contra fun h =>
      hψB q.2 (mem_iUnion.2 ⟨i, q, h, rfl⟩) hq) hZ hc hc'
  have h2 : ∀ᶠ n in atTop, ∀ j, ∀ C ∈ (r j).support, ∀ (hC : C ∈ reebOrbits α) (y : K n → ℤ),
      (∀ k, HasRelativeIntersection α ψ' (u n k) (orbitCylinder (γ ⟨C, hC⟩) (T ⟨C, hC⟩)) (y k)) →
        ∑ k, d n k * y k = ∑ i, ∑ k : ↥(𝒞 i).support, 𝒞 i (k : Set (ℝ × M)) * x i k C :=
    eventually_all.2 fun j => (Finset.eventually_all _).2 fun C hC =>
      (h.eventually_sum_intersection_eq hα hJ he hψ (hγ ⟨C, hrα j C hC⟩)
        ((isCurve_orbitCylinder hα hJ (hγ ⟨C, hrα j C hC⟩)).1.isFramedSurface hψ hψC) hres hZ hc hd
          hr fun i k => hx i k C (hrα j C hC)).mono fun n h _ => h
  filter_upwards [h1, h2] with n h1 h2 I hI
  have huf (k : K n) : IsFramedSurface α ψ' (u n k) := by
    obtain ⟨_, -, -, hc, -⟩ := hI
    exact (hc k).1.of_isFrameOn hψ hψC
  choose y hy using fun k => hcyl (huf k)
  choose cu hcu using fun k => exists_hasRelativeChernNumber hα hψ hψα (huf k)
  choose qu hqu using fun k k' => exists_hasRelativeIntersection hα he hψ (huf k) (huf k')
  have hidx {j j'} (C) (hC : C ∈ (r j).support ∪ (r j').support) (k)
      (hk : k ∈ Finset.Icc 1 (max (r j C) (r j' C))) : HasOrbitIndex α J ψ' C k (n₀ C k) :=
    hn₀ C ((Finset.mem_union.1 hC).elim (hrα j C) (hrα j' C)) k (Finset.mem_Icc.1 hk).1
  have h3 : I = indexValue (d n) cu qu n₀ (r (Fin.last l)) (r 0) :=
    HasFamilyIndex.unique hα hJ he (hr n) ⟨cu, qu, n₀, hcu, hqu, hidx, rfl⟩ hI
  have h4 (i : Fin l) : I' i = indexValue (fun k : ↥(𝒞 i).support => 𝒞 i (k : Set (ℝ × M))) (c' i)
      (fun k => q i k i) n₀ (r i.succ) (r i.castSucc) :=
    HasFamilyIndex.unique hα hJ he (hv i).exists_ends
      ⟨c' i, fun k => q i k i, n₀, hc' i, fun k => hq i k i, hidx, rfl⟩ (hI' i)
  -- the intersections with the cylinders over the orbits
  have hγx {w : Parametrisation M} {x : Set M → ℤ} (h : ∀ C (hC : C ∈ reebOrbits α),
      HasRelativeIntersection α ψ' w (orbitCylinder (γ ⟨C, hC⟩) (T ⟨C, hC⟩)) (x C)) (C)
      (hC : C ∈ reebOrbits α) : ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧
        HasRelativeIntersection α ψ' w (orbitCylinder γ T) (x C) :=
    ⟨_, _, hγ ⟨C, hC⟩, hγC ⟨C, hC⟩, h C hC⟩
  let f (i : Fin l) (j : Fin (l + 1)) : ℤ := (r j).sum fun C b =>
    (b : ℤ) * ∑ k : ↥(𝒞 i).support, (𝒞 i (k : Set (ℝ × M)) : ℤ) * x i k C
  have h5 (i j : Fin l) := sum_relativeIntersection_eq hα hJ he hψ (hv i).exists_ends
    (hv j).exists_ends (fun k k' => hq i k j k') (fun k => hγx (hx i k)) fun k => hγx (hx j k)
  have h6 (i j : Fin l) : f i j.succ + f j i.castSucc = f i j.castSucc + f j i.succ := by
    have h6 := sum_relativeIntersection_eq hα hJ he hψ (hv j).exists_ends (hv i).exists_ends
      (fun k' k => (hq i k j k').symm hα hJ he hψ) (fun k => hγx (hx j k)) fun k => hγx (hx i k)
    rw [Finset.sum_comm] at h6
    refine (add_comm _ _).trans (h6.symm.trans (Eq.trans ?_ (h5 i j)))
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  have h7 := sum_relativeIntersection_eq hα hJ he hψ (hr n) (hr n) hqu (fun k => hγx (hy k))
    fun k => hγx (hy k)
  have h8 (j : Fin (l + 1)) : ((r j).sum fun C b => (b : ℤ) * ∑ k, (d n k : ℤ) * y k C) =
      ∑ i, f i j := by
    simp only [f, Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [← Finset.mul_sum, h2 j C hC (hrα j C hC) (fun k => y k C) fun k => hy k C _]
  have h9 := sum_zero_add_last_eq h6
  have h10 := sum_succ_sub_castSucc fun j => coverSum n₀ (r j)
  have h11 (i : Fin l) : I' i = ∑ k : ↥(𝒞 i).support, (𝒞 i (k : Set (ℝ × M)) : ℤ) * c' i k +
      (f i i.castSucc + f i i.succ) + (coverSum n₀ (r i.succ) - coverSum n₀ (r i.castSucc)) := by
    rw [h4, indexValue, h5]
  rw [h3, indexValue, h1 cu hcu, h7, h8, h8, Finset.sum_congr rfl fun i _ => h11 i,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← h9, h10, Finset.sum_add_distrib]

end EmbeddedContact
