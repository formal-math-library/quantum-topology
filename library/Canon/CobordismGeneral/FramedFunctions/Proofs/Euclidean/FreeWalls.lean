import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.SmallPerturbation
import Canon.Lemmas.CobordismGeneral.Walls.Bands
import Canon.Lemmas.CobordismGeneral.Walls.ColouredCover
import Canon.Lemmas.CobordismLow.SmoothSeparation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Free walls along one axis

Linear terms with small coefficients, cut off in bands along an axis and in coloured parameters,
free a Euclidean family of critical points on periodic walls: each member of a partition of unity
of the parameters has a phase whose walls meet no critical point over its support.  At one
parameter a translation does this, as the walls have one dimension less than the differential has
values; the bands of different phases are disjoint, so the colours do not interfere.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_colourVector`: one small vector a colour.
* `CobordismGeneral.FramedFunctions.Euclidean.exists_freeWalls`: the change and the walls.
-/

open Set Filter Module Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n l : ℕ} {f : Point n l → ℝ} {lab : Label n l} {U : Set (Point n l)}
  {O : Set (stdSimplex ℝ (Fin (l + 1)))}

/-- The covectors on `n` variables have dimension `n`. -/
theorem finrank_covector : finrank ℝ ((Fin n → ℝ) →L[ℝ] ℝ) = n := by
  rw [← (LinearMap.toContinuousLinearMap :
    ((Fin n → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)).finrank_eq]
  exact Subspace.dual_finrank_eq.trans (Module.finrank_fin_fun ℝ)

/-- At one parameter an arbitrarily small translation of the differential has no zero on the walls
along an axis in any of finitely many phases. -/
theorem exists_small_wallTranslation (hs : IsSetting f lab U O) (i : Fin n) {T : ℝ} (hT : T ≠ 0)
    (φ : ℝ) (p : stdSimplex ℝ (Fin (l + 1))) {η : ℝ} (hη : 0 < η) :
    ∃ c : (Fin n → ℝ) →L[ℝ] ℝ, ‖c‖ ≤ η ∧
      ∀ (k : ℤ) (e : Fin n → ℝ), (e, p) ∈ U → e i / T = φ + k → fibreDeriv f (e, p) + c ≠ 0 := by
  classical
  let ins : ℤ → ({j : Fin n // j ≠ i} → ℝ) → Fin n → ℝ := fun k y j ↦
    if h : j = i then T * (φ + k) else y ⟨j, h⟩
  have hins : ∀ k, ContDiff ℝ 1 (ins k) := fun k ↦ contDiff_pi.2 fun j ↦ by
    by_cases h : j = i
    · simpa [ins, h] using contDiff_const
    · simpa [ins, h] using contDiff_apply ℝ ℝ (⟨j, h⟩ : {j : Fin n // j ≠ i})
  have hdim : finrank ℝ ({j : Fin n // j ≠ i} → ℝ) < finrank ℝ ((Fin n → ℝ) →L[ℝ] ℝ) := by
    rw [finrank_covector, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq]
    exact Nat.sub_lt (i.pos) one_pos
  have hdense := CobordismGeneral.Walls.dense_setOf_forall_add_ne_zero
    (fun k y ↦ fibreDeriv f (ins k y, p)) (fun k ↦ {y | (ins k y, p) ∈ U}) hdim fun k y hy ↦ by
      exact (((hs.smooth.fibreDeriv hs.isOpen).1 (ins k y, p) hy).of_le
        (by exact_mod_cast le_top)).comp (g := fun e ↦ fibreDeriv f (e, p)) y (hins k).contDiffAt
  obtain ⟨c, hc, hcball⟩ := hdense.exists_dist_lt 0 hη
  refine ⟨c, by simpa [dist_eq_norm] using hcball.le, fun k e he hwall ↦ ?_⟩
  have hi : ins k (fun j ↦ e j) = e := funext fun j ↦ by
    by_cases h : j = i
    · subst h
      simp only [ins, dif_pos rfl, ← hwall]
      field_simp
    · simp [ins, h]
  have := hc k (fun j ↦ e j) (by change (ins k (fun j ↦ e j), p) ∈ U; rwa [hi])
  rwa [hi] at this

/-- The points of a set on the walls of a phase along an axis form a closed set. -/
theorem isClosed_setOf_wall (i : Fin n) (T φ : ℝ) :
    IsClosed {q : Point n l | ∃ k : ℤ, q.1 i / T = φ + k} := by
  have : {q : Point n l | ∃ k : ℤ, q.1 i / T = φ + k} =
      (fun q : Point n l ↦ q.1 i / T - φ) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext q
    simp [eq_sub_iff_add_eq, eq_comm, add_comm]
  rw [this]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

/-- A smooth function of the variables and the coordinates of the parameter, one on a compact set
and zero outside an open one. -/
theorem exists_cutoff {C V : Set (Point n l)} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ χ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ q : Point n l, q ∉ V → χ (q.1, q.2.1) = 0) ∧
      ∀ q : Point n l, q ∈ C → χ (q.1, q.2.1) = 1 := by
  have he : Topology.IsClosedEmbedding
      (Prod.map id Subtype.val : Point n l → (Fin n → ℝ) × (Fin (l + 1) → ℝ)) :=
    Topology.IsClosedEmbedding.id.prodMap
      (isClosed_stdSimplex ℝ (Fin (l + 1))).isClosedEmbedding_subtypeVal
  obtain ⟨χ, hχ, h0, h1, -⟩ := CobordismLow.exists_smooth_separating
    (he.isClosedMap _ hV.isClosed_compl) (he.isClosedMap _ hC.isClosed)
    ((disjoint_compl_left_iff_subset.2 hCV).image he.injective.injOn (subset_univ _)
      (subset_univ _))
  exact ⟨χ, hχ, fun q hq ↦ h0 ⟨q, hq, rfl⟩, fun q hq ↦ h1 ⟨q, hq, rfl⟩⟩

/-- Vectors of norm at most `η`, one in each window, weighted by functions with values in `[0, 1]`
whose supports are disjoint within a colour, give a continuous family with one such vector for
each colour, which on the support of a weight is the weighted vector in that colour. -/
theorem exists_colourVector {X E ι : Type*} [TopologicalSpace X] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℕ} (colour : ι → Fin R) (a : ι → C(X, ℝ))
    (ha : ∀ j p, a j p ∈ Icc (0 : ℝ) 1) (had : ∀ j' j, j' ≠ j → colour j' = colour j →
      Disjoint (tsupport (a j')) (tsupport (a j)))
    (v : ι → E) {η : ℝ} (hη : 0 ≤ η) (hv : ∀ j, ‖v j‖ ≤ η) :
    ∃ V : C(X, Fin R → E), (∀ p, ‖V p‖ ≤ η) ∧
      ∀ p j, p ∈ tsupport (a j) → V p (colour j) = a j p • v j := by
  classical
  let V : C(X, Fin R → E) :=
    ⟨fun p κ ↦ ∑ j, if colour j = κ then a j p • v j else 0, continuous_pi fun κ ↦
      continuous_finsetSum _ fun j _ ↦ by split_ifs <;> fun_prop⟩
  have hsingle : ∀ p j, p ∈ tsupport (a j) → V p (colour j) = a j p • v j := fun p j hp ↦ by
    refine (Finset.sum_eq_single j (fun j' _ hne ↦ ?_) (by simp)).trans (if_pos rfl)
    split_ifs with hκ
    · rw [image_eq_zero_of_notMem_tsupport fun hp' ↦
        (Set.disjoint_left.1 (had j' j hne hκ) hp') hp, zero_smul]
    · rfl
  refine ⟨V, fun p ↦ (pi_norm_le_iff_of_nonneg hη).2 fun κ ↦ ?_, hsingle⟩
  by_cases hex : ∃ j, colour j = κ ∧ p ∈ tsupport (a j)
  · obtain ⟨j, rfl, hp⟩ := hex
    rw [hsingle p j hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha j p).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha j p).2).trans (hv j)
  · push Not at hex
    rw [show V p κ = 0 from Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hκ
      · rw [image_eq_zero_of_notMem_tsupport (hex j hκ), zero_smul]
      · rfl]
    simpa using hη

/-- Near a point where a cut-off is one, one band is one and the others vanish, the cut-off sum of
linear terms in the bands is the linear term of that band. -/
theorem sum_bands_eventuallyEq {R : ℕ} {β : Fin R → ℝ → ℝ} {κ₀ : Fin R} {x₀ : Fin n → ℝ}
    {i : Fin n} {T : ℝ} (hb1 : β κ₀ =ᶠ[𝓝 (x₀ i / T)] 1)
    (hb0 : ∀ κ, κ ≠ κ₀ → β κ =ᶠ[𝓝 (x₀ i / T)] 0) {χ : (Fin n → ℝ) → ℝ}
    (hχ : ∀ᶠ x in 𝓝 x₀, χ x = 1) (c : Fin R → (Fin n → ℝ) →L[ℝ] ℝ) :
    (fun x ↦ χ x * ∑ κ, β κ (x i / T) * c κ x) =ᶠ[𝓝 x₀] fun x ↦ c κ₀ x := by
  have hdiv : Tendsto (fun x : Fin n → ℝ ↦ x i / T) (𝓝 x₀) (𝓝 (x₀ i / T)) :=
    (show Continuous fun x : Fin n → ℝ ↦ x i / T by fun_prop).tendsto _
  filter_upwards [hχ, hdiv.eventually hb1, eventually_all.2 fun κ ↦
    (show ∀ᶠ x : Fin n → ℝ in 𝓝 x₀, κ ≠ κ₀ → β κ (x i / T) = 0 by
      by_cases hκ : κ = κ₀
      · simp [hκ]
      · exact (hdiv.eventually (hb0 κ hκ)).mono fun x hx _ ↦ hx)] with x h1 h2 h3
  rw [h1, one_mul, Finset.sum_eq_single κ₀ (fun κ _ hκ ↦ by rw [h3 κ hκ, zero_mul]) (by simp), h2]
  simp

set_option maxSynthPendingDepth 3 in
/-- **Free walls along an axis.** A small change supported in a compact set `Z` keeps an open
condition on the jets at the points of a compact set and another compact set free of critical
points, and gives weights on the parameters with phases along the axis such that over the
support of a weight its walls meet no critical point in a compact set inside `Z`. -/
theorem exists_freeWalls (hs : IsSetting f lab U O) (i : Fin n) {T : ℝ} (hT : T ≠ 0)
    {Z : Set (Point n l)} (hZ : IsCompact Z) (hZU : Z ⊆ U ∩ Prod.snd ⁻¹' O)
    {C : Set (Point n l)} (hC : IsCompact C) (hCZ : C ⊆ interior Z)
    {W : Set (Point n l × FlagJet n)} (hW : IsOpen W)
    {D : Set (Point n l)} (hD : IsCompact D) (hDU : D ⊆ U)
    (hfW : ∀ q ∈ D, (q, jetAt f lab q) ∈ W)
    {S : Set (Point n l)} (hS : IsCompact S) (hSU : S ⊆ U) (hfS : ∀ q ∈ S, fibreDeriv f q ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Point n l → ℝ, IsSmallChange U O h 0 ε ∧ (∀ q ∉ Z, h q = 0) ∧
      (∀ q ∈ D, (q, jetAt (f + h) lab q) ∈ W) ∧
      (∀ q ∈ S, fibreDeriv (f + h) q ≠ 0) ∧
      ∃ (N : ℕ) (w : Fin N → C(stdSimplex ℝ (Fin (l + 1)), ℝ)) (φ : Fin N → ℝ),
        (∀ p, ∑ j, w j p = 1) ∧ (∀ j, φ j ∈ Icc (0 : ℝ) 1) ∧
        ∀ j, ∀ q ∈ C, q.2 ∈ tsupport (w j) → ∀ k : ℤ, q.1 i / T = φ j + k →
          fibreDeriv (f + h) q ≠ 0 := by
  classical
  obtain ⟨R, ⟨colours⟩⟩ : ∃ R, Nonempty ((Fin (l + 1) → ZMod 3) ≃ Fin R) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨β, hβ, hband⟩ := CobordismGeneral.Walls.exists_bands R
  let phase : Fin R → ℝ := fun κ ↦ ((κ : ℕ) : ℝ) / R
  obtain ⟨Z', hZ', hCZ', hZ'Z⟩ := exists_compact_between hC isOpen_interior hCZ
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_cutoff hZ' isOpen_interior hZ'Z
  -- the perturbations: linear terms in the bands
  let g : (Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × (Fin R → (Fin n → ℝ) →L[ℝ] ℝ)) → ℝ :=
    fun y ↦ χ (y.1, y.2.1.1) * ∑ κ, β κ (y.1 i / T) * y.2.2 κ y.1
  have hg : IsSmoothAlongFibres g univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun y : (Fin n → ℝ) × ((Fin (l + 1) → ℝ) × (Fin R → (Fin n → ℝ) →L[ℝ] ℝ)) ↦
        χ (y.1, y.2.1) * ∑ κ, β κ (y.1 i / T) * y.2.2 κ y.1)
      ((hχ.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul (ContDiff.sum fun κ _ ↦
        ((hβ κ).comp (((contDiff_apply ℝ ℝ i).comp contDiff_fst).div_const T)).mul
          (((contDiff_apply ℝ _ κ).comp contDiff_snd.snd).clm_apply contDiff_fst)))
      (φ := fun y : stdSimplex ℝ (Fin (l + 1)) × (Fin R → (Fin n → ℝ) →L[ℝ] ℝ) ↦ (y.1.1, y.2))
      (by fun_prop) univ
  obtain ⟨η, hη, hbound⟩ := exists_forall_isSmallChange hs hg (fun e p ↦ by simp [g]) hZ hZU
    (fun q hq c ↦ by simp [g, hχ0 q fun h ↦ hq (interior_subset h)]) hW hD hDU hfW hS hSU hfS hε
  -- the translations at single parameters, and where they work
  choose c hc hcfree using fun (p : stdSimplex ℝ (Fin (l + 1))) (κ : Fin R) ↦
    exists_small_wallTranslation hs i hT (phase κ) p hη
  let bad : stdSimplex ℝ (Fin (l + 1)) → Fin R → Set (Point n l) := fun p κ ↦
    {q ∈ C | (∃ k : ℤ, q.1 i / T = phase κ + k) ∧ fibreDeriv f q + c p κ = 0}
  have hCU : C ⊆ U := fun q hq ↦ (hZU (interior_subset (hCZ hq))).1
  have hbad : ∀ p κ, IsCompact (bad p κ) := fun p κ ↦ by
    refine hC.of_isClosed_subset ?_ fun q hq ↦ hq.1
    have hcl := (((hs.smooth.fibreDeriv hs.isOpen).continuousOn.mono hCU).add
      (continuousOn_const (c := c p κ))).preimage_isClosed_of_isClosed hC.isClosed
      (isClosed_singleton (x := (0 : (Fin n → ℝ) →L[ℝ] ℝ)))
    convert hcl.inter (isClosed_setOf_wall (l := l) i T (phase κ)) using 1
    ext q
    simp only [bad, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, Pi.add_apply]
    tauto
  have hnhds : ∀ p, (⋂ κ, (Prod.snd '' bad p κ)ᶜ) ∈ 𝓝 p := fun p ↦
    iInter_mem.2 fun κ ↦ ((hbad p κ).image continuous_snd).isClosed.isOpen_compl.mem_nhds
      (by rintro ⟨⟨e, p'⟩, ⟨hq, ⟨k, hk⟩, h0⟩, rfl⟩; exact hcfree p' κ k e (hCU hq) hk h0)
  obtain ⟨ι, _, colour, centre, w, a, -, hw1, ha, ha1, haU, had⟩ :=
    CobordismGeneral.Walls.exists_colouredWindows
      (⟨Subtype.val, continuous_subtype_val⟩ : C(stdSimplex ℝ (Fin (l + 1)), Fin (l + 1) → ℝ))
      Subtype.val_injective hnhds
  let κof : ι → Fin R := fun j ↦ colours (colour j)
  obtain ⟨coef, hcoef, hsingle⟩ := exists_colourVector κof a ha
    (fun j' j hne hκ ↦ had j' j hne (colours.injective hκ))
    (fun j ↦ c (centre j) (κof j)) hη.le fun j ↦ hc _ _
  obtain ⟨hsmall, hh0, hhW, hhS⟩ := hbound coef hcoef
  let e := Fintype.equivFin ι
  refine ⟨perturbation g coef, hsmall, hh0, hhW, hhS, Fintype.card ι, fun j ↦ w (e.symm j),
    fun j ↦ phase (κof (e.symm j)), fun p ↦ (Equiv.sum_comp e.symm fun j ↦ w j p).trans (hw1 p),
    fun j ↦ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (Fin.isLt _).le) (by positivity)⟩,
    fun j q hq hp k hk ↦ ?_⟩
  dsimp only at hp hk
  generalize e.symm j = j₀ at hp hk
  have hone := ha1 j₀ q.2 hp
  have hpa : q.2 ∈ tsupport (a j₀) := subset_tsupport _ (by simp [hone])
  have hco : coef q.2 (κof j₀) = c (centre j₀) (κof j₀) := by
    rw [hsingle q.2 j₀ hpa, hone, one_smul]
  have hq0 : fibreDeriv f q + c (centre j₀) (κof j₀) ≠ 0 := fun h0 ↦
    mem_iInter.1 (haU j₀ hpa) (κof j₀) ⟨q, ⟨hq, ⟨k, hk⟩, h0⟩, rfl⟩
  have hloc : (fun x ↦ perturbation g coef (x, q.2)) =ᶠ[𝓝 q.1] fun x ↦ coef q.2 (κof j₀) x := by
    obtain ⟨hb1, hb0⟩ := hband (κof j₀) k (q.1 i / T) hk
    refine sum_bands_eventuallyEq hb1 hb0 (χ := fun x ↦ χ (x, q.2.1)) ?_ (coef q.2)
    exact (((Continuous.prodMk_left q.2).tendsto q.1).eventually
      (isOpen_interior.eventually_mem (hCZ' hq))).mono fun x hx ↦
        hχ1 (x, q.2) (interior_subset hx)
  have hqU := hCU hq
  have hd : fibreDeriv (f + perturbation g coef) q =
      fibreDeriv f q + fibreDeriv (perturbation g coef) q :=
    ((hs.smooth.hasFDerivAt hqU).add (hsmall.smooth.hasFDerivAt (mem_univ q))).fderiv
  rw [hd, show fibreDeriv (perturbation g coef) q = coef q.2 (κof j₀) from
    hloc.fderiv_eq.trans (ContinuousLinearMap.fderiv _), hco]
  exact hq0

end CobordismGeneral.FramedFunctions.Euclidean
