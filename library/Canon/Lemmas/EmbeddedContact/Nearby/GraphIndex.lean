/-
The index of holomorphic curves that tend to one of index one, together with cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Index.Unique
import Canon.Lemmas.EmbeddedContact.IndexLimits.Additivity
import Canon.Lemmas.EmbeddedContact.Nearby.FamilyCurrents
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderEnds
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FarCurve
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SumLimits
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The index of curves with cylinders

Holomorphic curves for structures that tend to a symplectisation may tend to one curve which has
index one together with some cylinders over closed orbits.  Then the curves have index one together
with the same cylinders.

## Main results

* `EmbeddedContact.TendstoCurve.of_forall_raise_mem_iff`: limits of a set that is invariant under
  translations.
* `EmbeddedContact.TendstoCurrent.eventually_hasTamedIndex`: the index of the curves with the
  cylinders is one.
-/

open Filter Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- **A set that is invariant under translations** tends at all heights to the same limit. -/
theorem TendstoCurve.of_forall_raise_mem_iff {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}
    {m : ℝ × M → ℕ} (hc : IsDiscCount Z c) (hZ : ∀ s p, raise s p ∈ Z ↔ p ∈ Z)
    (h : TendstoCurve α X univ (fun _ => Z) (fun _ => c) a m) (b : ℕ → ℝ) :
    TendstoCurve α X univ (fun _ => Z) (fun _ => c) b m where
  eventually_notMem K hK _ hm := by
    obtain ⟨n, hn⟩ := (h.eventually_notMem K hK (subset_univ K) hm).exists
    exact .of_forall fun _ p hp h => hn p hp ((hZ _ p).2 ((hZ _ p).1 h))
  eventually_eq φ D hφ hD hDΩ h0 hr hm hs := by
    have h1 (z : ℂ) (hz : ‖z‖ = 1) : D z ∉ Z := fun h1 => by
      obtain ⟨n, hn⟩ := (h.eventually_notMem {D z} isCompact_singleton (subset_univ _)
        fun p (hp : p = D z) => hp ▸ by_contra fun h2 => by
          rw [(hm z (mem_closedBall_zero_iff.2 hz.le)).1 h2, norm_zero] at hz
          exact zero_ne_one hz).exists
      exact hn _ rfl ((hZ _ _).2 h1)
    obtain ⟨n, hn⟩ := (h.eventually_eq φ D hφ hD hDΩ h0 hr hm hs).exists
    refine .of_forall fun i => Eq.trans ?_ hn
    have h2 := hc.eq_of_homotopy (fun q => raise (b i + q.1 * (a n - b i)) (D q.2)) (by
      have h4 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun q : ℝ × ℂ => D q.2 :=
        hD.comp contDiff_snd.contMDiff
      exact (h4.fst.add (ContDiff.contMDiff (by fun_prop))).prodMk h4.snd)
      fun t _ z hz h => h1 z hz ((hZ _ _).1 h)
    simpa using h2

variable [T2Space M] [CompactSpace M]
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N q : Set M →₀ ℕ} {v : ℕ → Parametrisation M}
  {u : Parametrisation M}

/-- **The index** of the curves with the cylinders is one. -/
theorem TendstoCurrent.eventually_hasTamedIndex (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hs : IsNearSequence o α J L α' X')
    (hI : HasECHIndex α J (P + q) (N + q) (.single u.image 1 + cylinderCurrent q) 1)
    (h : TendstoCurrent α J α' X' v P N (.single u.image 1)) (hL : action α (P + q) < L) :
    ∀ᶠ n in atTop, HasTamedIndex α J (α' n) (X' n) (P + q) (N + q)
      (.single (v n).image 1 + cylinderCurrent q) 1 := by
  classical
  obtain ⟨hJ, ψ₀, -, -, u₀, hu₀, hI₀⟩ := hI
  have hX := isTamedStructure_complexStructure hα hJ
  obtain ⟨ψ, hψ, hψα, hψC⟩ := exists_isFrameOn_reebOrbits hα hn
  obtain ⟨c, hc, hlim⟩ := h.exists_isBrokenLimit
  have hPN : IsOrbitSet α P ∧ IsOrbitSet α N := (hlim.isTamedCurrent 0).isOrbitSet
  have hact : action α N < action α P := hlim.action_lt 0
  rw [action_add] at hL
  have hP : action α P < L := (le_add_of_nonneg_right (action_nonneg (α := α) (q := q))).trans_lt hL
  -- the closed orbits of the cylinders
  have hq (C : ↥q.support) : ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧ T < L := by
    obtain ⟨γ, T, hγ, hC⟩ := hu₀.isOrbitSet.1 C (Finsupp.mem_support_iff.2 fun h₁ =>
      Finsupp.mem_support_iff.1 C.2 (Nat.add_eq_zero_iff.1 h₁).2)
    refine ⟨γ, T, hγ, hC, ?_⟩
    have h₁ := sInf_period_le_action (α := α) C.2
    rw [← hC, sInf_period_eq hα hγ] at h₁
    exact (le_add_of_nonneg_of_le (action_nonneg (α := α) (q := P)) h₁).trans_lt hL
  choose γ T hγ hC hT using hq
  have hcyl {o : Manifold.Orientation (𝓡 3) M} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
      {Y : M → ℝ × Space →L[ℝ] ℝ × Space} (hβ : IsContactForm o β) (hY : IsTamedStructure β Y)
      (C : ↥q.support) (h₁ : IsReebOrbit β (γ C) (T C)) :
      (orbitCylinder (γ C) (T C)).IsTamedCurve β Y ∧
        (orbitCylinder (γ C) (T C)).image = univ ×ˢ (C : Set M) ∧
        (orbitCylinder (γ C) (T C)).HasEnds β (.single C 1) (.single C 1) := by
    simpa only [hC] using isTamedCurve_orbitCylinder hβ hY h₁
  have hcyl' (n) (C : ↥q.support) := hcyl (hs.isContactForm n) (hs.isTamedStructure n) C
    ((hs.isReebOrbit_iff n _ _ (hT C)).2 (hγ C))
  choose cq hcq using fun C => exists_isIntersectionCount hα he (hcyl hα hX C (hγ C)).1
  have hcq' (C : ↥q.support) (b : ℕ → ℝ) : TendstoCurve α (complexStructure α J) univ
      (fun _ => (orbitCylinder (γ C) (T C)).image) (fun _ => cq C) b
      (cylinderWeight (.single C 1)) := by
    obtain ⟨h₁, h₂, h₃⟩ := hcyl hα hX C (hγ C)
    have h₄ := tendstoCurve_cylinderWeight hα he hX h₁ h₃ (hcq C).1 (hcq C).2 1
      tendsto_natCast_atTop_atTop
    rw [if_pos rfl] at h₄
    exact h₄.of_forall_raise_mem_iff (hcq C).2 (fun s p => by rw [h₂]; simp [raise]) b
  let w (n : ℕ) (k : Option ↥q.support) : Parametrisation M :=
    k.elim (v n) fun C => orbitCylinder (γ C) (T C)
  let d (k : Option ↥q.support) : ℕ := k.elim 1 fun C => q C
  have hd (k) : 0 < d k := by
    cases k
    exacts [one_pos, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (Subtype.property _))]
  have hw (n k) : (w n k).IsTamedCurve (α' n) (X' n) := by
    cases k
    exacts [h.isTamedCurve n, (hcyl' n _).1]
  have hsum (Q : Set M →₀ ℕ) : Q + q = ∑ k, d k •
      (k.elim Q fun C : ↥q.support => Finsupp.single (C : Set M) 1 : Set M →₀ ℕ) := by
    rw [Fintype.sum_option]
    simp only [Option.elim, one_smul, d, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finset.sum_coe_sort q.support fun C => Finsupp.single C (q C)]
    exact congrArg _ q.sum_single.symm
  have hends {n} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h₁ : (v n).HasEnds β P N)
      (h₂ : ∀ C : ↥q.support, (orbitCylinder (γ C) (T C)).HasEnds β (.single C 1) (.single C 1)) :
      HasFamilyEnds β (w n) d (P + q) (N + q) :=
    ⟨_, _, fun k => by cases k; exacts [h₁, h₂ _], hsum P, hsum N⟩
  have hv (n) : (v n).HasEnds α P N := (h.hasEnds n).of_isReebOrbit_iff hα (hs.isContactForm n)
    (hs.isReebOrbit_iff n) ⟨hPN.1, hP⟩ ⟨hPN.2, hact.trans hP⟩
  have horb (C : ↥q.support) : IsOrbitSet α (.single (C : Set M) 1) := fun D hD => by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hD)
    exact ⟨γ C, T C, hγ C, hC C⟩
  -- the limit of the curves with the cylinders
  let cw (k : Option ↥q.support) (i : ℕ) : (ℂ → ℝ × M) → ℤ := k.elim (c i) cq
  have hcw (k i) : IsDiscCount (w i k).image (cw k i) := by
    cases k
    exacts [(hc i).2, (hcq _).2]
  have hlim' : IsBrokenLimit α (complexStructure α J) (fun i => ⋃ k, (w i k).image)
      (fun i D => ∑ k, d k * cw k i D) (k := 1) (fun _ _ => 0)
      (fun _ => .single u.image 1 + cylinderCurrent q) ![N + q, P + q] := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij.ne,
      fun i => ?_, fun φ b j hφ h₁ h₂ => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact (isTamedCurrent_complexStructure hα hJ).2 ⟨u₀, hu₀⟩
    · rw [Subsingleton.elim i 0]
      change action α (N + q) < action α (P + q)
      simpa only [action_add, add_lt_add_iff_right] using hact
    · have h₁ := TendstoCurve.sum (α := α) (X := complexStructure α J) (a := fun _ => 0)
        (m := fun k => k.elim (currentWeight (.single u.image 1)) fun C : ↥q.support =>
          cylinderWeight (.single C 1)) hd (fun k x hx => ?_) hcw fun k => ?_
      · convert h₁ using 1
        funext p
        have h₂ := cylinderWeight_sum (n := d)
          (fun k => k.elim 0 fun C : ↥q.support => .single C 1) p
        rw [← hsum, zero_add, Fintype.sum_option] at h₂
        rw [currentWeight_add, currentWeight_cylinderCurrent, Fintype.sum_option, h₂]
        simp [d, cylinderWeight]
      · cases k with
        | none =>
          have h₂ {y} (hy : currentWeight (.single u.image 1) y ≠ 0) :
              currentWeight (.single u.image 1) y = 1 := by
            obtain ⟨S, hS, hy⟩ := currentWeight_ne_zero_iff.1 hy
            obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hS)
            exact currentWeight_single hy
          exact .of_forall fun y hy => (h₂ hy).trans (h₂ hx).symm
        | some C => exact eventually_cylinderWeight_eq hα (horb C) hx
      · cases k
        exacts [hlim.tendstoCurve 0, hcq' _ _]
    · have h₃ := tendstoCurve_sum (α := α) (X := complexStructure α J) hα hd (a := b)
        (q := fun k => k.elim (![N, P] j) fun C : ↥q.support => .single C 1) (fun k => ?_)
        (fun k i => hcw k (φ i)) fun k => ?_
      · have h₄ : ![N + q, P + q] j = ![N, P] j + q := by fin_cases j <;> rfl
        rw [← hsum, ← h₄] at h₃
        exact h₃
      · cases k
        · fin_cases j
          exacts [hPN.2, hPN.1]
        · exact horb _
      · cases k
        exacts [hlim.tendstoCurve_between φ b j hφ h₁ h₂, hcq' _ _]
  have hI' := HasFamilyIndex.of_isFrameOn hα hn hJ he hψ hψα hψC hu₀.exists_ends hI₀
  have hE (n) : HasFamilyEnds α (w n) d (P + q) (N + q) :=
    hends (hv n) fun C => (hcyl hα hX C (hγ C)).2.2
  have hev := hlim'.eventually_index_eq (u := w) (d := fun _ => d) (v := fun _ => u₀)
    (I' := fun _ => 1) hα hn hJ he (fun i => by rw [Subsingleton.elim i 0]; exact hu₀)
    (fun n k => subset_iUnion (fun k => (w n k).image) k)
    (fun n => countsDiscs_of_isIntersectionCount hα (β := fun k => k.elim (α' n) fun _ => α)
      (fun k => by cases k; exacts [hs.isContactForm n, hα])
      fun k => by cases k; exacts [(hc n).1, (hcq _).1]) (fun _ => hd) hE
    (fun i => by rw [Subsingleton.elim i 0]; exact hI')
  filter_upwards [hev] with n hn'
  obtain ⟨I, hI⟩ := exists_hasFamilyIndex_of_isFramedSurface hα hn hJ he hψ hψα hψC (u := w n)
    (fun k => by
      cases k
      exacts [(hw n none).isFramedSurface (hv n) hψ hψC,
        (hw n (some _)).isFramedSurface (hcyl hα hX _ (hγ _)).2.2 hψ hψC]) d hu₀.isOrbitSet.1
    hu₀.isOrbitSet.2
  obtain rfl : I = 1 := by simpa using hn' I hI
  have h₁ : ∑ k, Finsupp.single (w n k).image (d k) =
      .single (v n).image 1 + cylinderCurrent q := by
    rw [Fintype.sum_option, cylinderCurrent, Finsupp.mapDomain, Finsupp.sum,
      ← Finset.sum_coe_sort q.support]
    exact congrArg _ (Finset.sum_congr rfl fun C _ => by
      rw [← (hcyl hα hX C (hγ C)).2.1]
      rfl)
  rw [← h₁]
  refine hI.hasTamedIndex hψ hψα (hw n) ?_ (fun k => (hd k).ne')
    (hends (h.hasEnds n) fun C => (hcyl' n C).2.2)
  have h₂ (C : ↥q.support) : (v n).image ≠ (orbitCylinder (γ C) (T C)).image := fun h₂ => by
    have h₃ := (h.hasEnds n).unique ((h.isTamedCurve n).hasEnds_of_image_eq (hs.isContactForm n)
      (hs.isTamedStructure n) ⟨γ C, T C, (hs.isReebOrbit_iff n _ _ (hT C)).2 (hγ C), hC C⟩
      (h₂.trans (hcyl' n C).2.1))
    exact hact.ne (by rw [h₃.1, h₃.2])
  rintro (_ | C) (_ | D) h₃
  · rfl
  · exact absurd h₃ (h₂ D)
  · exact absurd h₃.symm (h₂ C)
  · have h₄ : univ ×ˢ (C : Set M) = (univ : Set ℝ) ×ˢ (D : Set M) :=
      (hcyl' n C).2.1.symm.trans (h₃.trans (hcyl' n D).2.1)
    have h₅ := congrArg (Prod.snd '' ·) h₄
    simp only [snd_image_prod univ_nonempty] at h₅
    exact congrArg some (Subtype.ext h₅)

end EmbeddedContact
