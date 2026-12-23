/-
A further disc direction is wound up to a circle.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Joined

/-!
# Winding up a disc direction

A piecewise-linear homeomorphism of `[0, 1]^(j+1) × T^(q-1)` that fixes the boundary gives one of
`[0, 1]^j × T^q`, as the unit interval is part of a circle.

## Main definitions

* `KirbySiebenmann.wind i f`: the homeomorphism with the direction `i` wound up.
-/

open Function Set Topology unitInterval

namespace KirbySiebenmann

variable {ι : Type*} [DecidableEq ι]

/-- A selection among finitely many selections is a selection. -/
theorem isAffineSelectionAt_of_eventually_exists {X V W κ : Type*} [TopologicalSpace X]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [Finite κ] {j : X → V} {f : X → W}
    {x : X} {g : κ → X → W} (hg : ∀ k, PL.IsAffineSelectionAt j (g k) x)
    (h : ∀ᶠ y in 𝓝 x, ∃ k, f y = g k y) : PL.IsAffineSelectionAt j f x := by
  classical
  cases nonempty_fintype κ
  choose u hu A hA using hg
  refine ⟨{y | ∃ k, f y = g k y} ∩ ⋂ k, u k, Filter.inter_mem h (Filter.iInter_mem.2 hu),
    Finset.univ.biUnion A, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := hy.1
  obtain ⟨a, ha, h⟩ := hA k y (mem_iInter.1 hy.2 k)
  exact ⟨a, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, ha⟩, hk.trans h⟩

/-- The periodic extension in the direction `i` of what a map does over the unit interval. -/
noncomputable def windMap (i : ι) (F : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  x + (F (update x i (Int.fract (x i))) - update x i (Int.fract (x i)))

variable {i : ι}

theorem windMap_add_single {F : (ι → ℝ) → ι → ℝ} (hF : ∀ y, y i ∉ Ioo (0 : ℝ) 1 → F y = y)
    {y : ι → ℝ} (hy : y i ∈ Icc (0 : ℝ) 1) (n : ℤ) :
    windMap i F (y + Pi.single i (n : ℝ)) = F y + Pi.single i (n : ℝ) := by
  rcases hy.2.eq_or_lt with h | h
  · have e : update (y + Pi.single i (n : ℝ)) i (Int.fract ((y + Pi.single i (n : ℝ) : ι → ℝ) i)) =
        update y i 0 := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [h]
      · simp [hj]
    rw [windMap, e, hF y (by simp [h]), hF (update y i 0) (by simp), sub_self, add_zero]
  · have e : update (y + Pi.single i (n : ℝ)) i
        (Int.fract ((y + Pi.single i (n : ℝ) : ι → ℝ) i)) = y := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [Int.fract_eq_self.2 ⟨hy.1, h⟩]
      · simp [hj]
    rw [windMap, e]
    abel

theorem exists_eq_add_single (i : ι) (x : ι → ℝ) :
    ∃ y : ι → ℝ, y i ∈ Icc (0 : ℝ) 1 ∧ ∃ n : ℤ, x = y + Pi.single i (n : ℝ) :=
  ⟨update x i (Int.fract (x i)), by simp [Int.fract_nonneg, (Int.fract_lt_one (x i)).le], ⌊x i⌋, by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [Int.fract_add_floor]
    · simp [hj]⟩

theorem continuous_windMap {T : Type*} [TopologicalSpace T] {F : T → (ι → ℝ) → ι → ℝ}
    (hc : Continuous (uncurry F)) (hF : ∀ t y, y i ∉ Ioo (0 : ℝ) 1 → F t y = y) :
    Continuous fun p : T × (ι → ℝ) => windMap i (F p.1) p.2 := by
  refine continuous_snd.add (ContinuousOn.comp_fract (f := fun (p : T × (ι → ℝ)) (r : ℝ) =>
    F p.1 (update p.2 i r) - update p.2 i r) (s := fun p => p.2 i) (Continuous.continuousOn ?_)
      (by fun_prop) fun p => ?_)
  · have h : Continuous fun p : (T × (ι → ℝ)) × ℝ => update p.1.2 i p.2 :=
      (continuous_snd.comp continuous_fst).update i continuous_snd
    exact (hc.comp ((continuous_fst.comp continuous_fst).prodMk h)).sub h
  · rw [hF _ _ (by simp), hF _ _ (by simp), sub_self, sub_self]

omit [DecidableEq ι] in
/-- A homeomorphism that is the identity outside the unit interval preserves it. -/
theorem apply_mem_Icc {f : (ι → ℝ) ≃ₜ (ι → ℝ)} (hf : ∀ y, y i ∉ Ioo (0 : ℝ) 1 → f y = y)
    {y : ι → ℝ} (hy : y i ∈ Icc (0 : ℝ) 1) : f y i ∈ Icc (0 : ℝ) 1 := by
  by_cases h : f y i ∈ Ioo (0 : ℝ) 1
  · exact Ioo_subset_Icc_self h
  · rwa [f.injective (hf _ h)]

/-- **Winding up a disc direction**: the periodic extension of a homeomorphism that is the identity
outside the unit interval. -/
noncomputable def wind (i : ι) (f : (ι → ℝ) ≃ₜ (ι → ℝ))
    (hf : ∀ y, y i ∉ Ioo (0 : ℝ) 1 → f y = y) : (ι → ℝ) ≃ₜ (ι → ℝ) :=
  have hf' (y : ι → ℝ) (hy : y i ∉ Ioo (0 : ℝ) 1) : f.symm y = y := f.symm_apply_eq.2 (hf y hy).symm
  { toFun := windMap i f
    invFun := windMap i f.symm
    left_inv x := by
      obtain ⟨y, hy, n, rfl⟩ := exists_eq_add_single i x
      rw [windMap_add_single hf hy, windMap_add_single hf' (apply_mem_Icc hf hy),
        f.symm_apply_apply]
    right_inv x := by
      obtain ⟨y, hy, n, rfl⟩ := exists_eq_add_single i x
      rw [windMap_add_single hf' hy, windMap_add_single hf (apply_mem_Icc hf' hy),
        f.apply_symm_apply]
    continuous_toFun := (continuous_windMap (T := Unit) (F := fun _ => f)
      (f.continuous.comp continuous_snd) fun _ => hf).comp (.prodMk_right ())
    continuous_invFun := (continuous_windMap (T := Unit) (F := fun _ => f.symm)
      (f.symm.continuous.comp continuous_snd) fun _ => hf').comp (.prodMk_right ()) }

variable [Finite ι] {S : Set ι}

theorem wind_mem {f : (ι → ℝ) ≃ₜ (ι → ℝ)} (hf : f ∈ torusGroup (S \ {i})) (hi : i ∈ S) :
    wind i f (fun y => hf.2.2 y i fun h => h.2 rfl) ∈ torusGroup S := by
  have hf' (y : ι → ℝ) : y i ∉ Ioo (0 : ℝ) 1 → f y = y := hf.2.2 y i fun h => h.2 rfl
  refine ⟨fun x => ?_, fun v x hv => ?_, fun x j hj hx => ?_⟩
  · let g (k : ↥(Icc (⌊x i⌋ - 1) (⌊x i⌋ + 1))) (y : ι → ℝ) : ι → ℝ :=
      f (y - Pi.single i (k.1 : ℝ)) + Pi.single i (k.1 : ℝ)
    refine isAffineSelectionAt_of_eventually_exists (g := g) (fun k => ?_) ?_
    · have h (c z : ι → ℝ) : PL.IsAffineSelectionAt id (fun y : ι → ℝ => y + c) z :=
        PL.isAffineSelectionAt_of_eventually_eq_affine (.id ℝ _ + .const ℝ _ c)
          (.of_forall fun _ => rfl)
      have h0 : PL.IsAffineSelectionAt id (fun y => y - Pi.single i (k.1 : ℝ)) x := by
        simpa [sub_eq_add_neg] using h (-Pi.single i (k.1 : ℝ)) x
      have h1 : PL.IsAffineSelectionAt id (fun y => f (y - Pi.single i (k.1 : ℝ))) x :=
        .comp (κ := id) (g := f) (f' := fun y : ι → ℝ => y - Pi.single i (k.1 : ℝ)) (hf.1 _) h0
          (by fun_prop)
      exact (h (Pi.single i (k.1 : ℝ)) _).comp h1
        (f.continuous.comp (continuous_id.sub continuous_const)).continuousAt
    · have h : ∀ᶠ y : ι → ℝ in 𝓝 x, y i ∈ Ioo (x i - 1) (x i + 1) :=
        (continuous_apply i).continuousAt.eventually (Ioo_mem_nhds (by simp) (by simp))
      filter_upwards [h] with y hy
      refine ⟨⟨⌊y i⌋, ?_, ?_⟩, ?_⟩
      · rw [← Int.floor_sub_one]
        exact Int.floor_mono hy.1.le
      · rw [← Int.floor_add_one]
        exact Int.floor_mono hy.2.le
      · have e : update y i (Int.fract (y i)) = y - Pi.single i (⌊y i⌋ : ℝ) := by
          ext j
          by_cases hj : j = i
          · subst hj
            simp
          · simp [hj]
        show windMap i f y = _
        rw [windMap, e]
        simp only [g]
        abel
  · obtain ⟨y, hy, n, rfl⟩ := exists_eq_add_single i x
    have e : (y + Pi.single i (n : ℝ) + fun j => (v j : ℝ)) =
        (y + fun j => ((update v i 0 j : ℤ) : ℝ)) + Pi.single i ((n + v i : ℤ) : ℝ) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [add_assoc]
      · simp [hj]
    have h := hf.2.1 (update v i 0) y fun j hj => by
      by_cases h : j = i
      · simp [h]
      · simpa [h] using hv j fun h' => hj ⟨h', h⟩
    show windMap i f _ = windMap i f _ + _
    rw [e, windMap_add_single hf' (by simpa using hy), windMap_add_single hf' hy, h]
    ext j
    by_cases hj : j = i
    · subst hj
      simp [add_assoc]
    · simp [hj]
  · obtain ⟨y, hy, n, rfl⟩ := exists_eq_add_single i x
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    refine (windMap_add_single hf' hy n).trans (congrArg (· + _) ?_)
    exact hf.2.2 y j (fun h => hj h.1) (by simpa [hji] using hx)

end KirbySiebenmann
