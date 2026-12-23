/-
Residues of logarithmic forms along intersections of coordinate hyperplanes.
-/
import Canon.Lemmas.DeligneWeight.Crossing.MultiplePoint
import Canon.Lemmas.DeligneWeight.Log.Local

/-!
# Residues of logarithmic forms

Let `T` be a set of coordinates of `ℂ^d`.  A form with logarithmic poles along the hyperplanes
`z_i = 0` for `i ∈ T`, at most `m` at a time, has a residue on the intersection of each `m` of these
hyperplanes, in a given order: its values are those of the form when the first `m` vectors are the
fields `z_j ∂/∂z_j` of these hyperplanes.  The sign is chosen so that residues commute with the
exterior derivative.

## Main definitions

* `FurtherNotions.DeligneWeight.IsLogCoeffAt T m ω f x`: near `x` the values of the logarithmic form `ω`
  on the vector fields of the hyperplanes are given by the family `f`.
* `FurtherNotions.DeligneWeight.otherIndex T J`: the other hyperplanes.
* `FurtherNotions.DeligneWeight.IsResidueAt T J ω a u`: near `u` the form `a` is the residue of `ω` on
  the intersection of the hyperplanes `J`.

## Main results

* `FurtherNotions.DeligneWeight.IsResidueAt.extDeriv`: residues commute with the exterior derivative.
* `FurtherNotions.DeligneWeight.IsLogAt.sub_one`: a form with at most `m` poles at a time all of whose
  residues are zero has at most `m - 1` poles at a time.
-/

open Topology Filter

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d m k n : ℕ}

/-! ### Points off the hyperplanes -/

theorem eventually_add_ne_zero (c : ℂ) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), c + t ≠ 0 := by
  by_cases hc : c = 0
  · simp only [hc, zero_add]
    exact self_mem_nhdsWithin
  · exact (ContinuousAt.eventually_ne (by fun_prop) (by simpa using hc)).filter_mono
      nhdsWithin_le_nhds

/-- Near each point there are points off the hyperplanes. -/
theorem frequently_ne_zero (T : Finset (Fin d)) (z : Fin d → ℂ) :
    ∃ᶠ w in 𝓝 z, ∀ i ∈ T, w i ≠ 0 := by
  have h1 : Tendsto (fun t : ℂ => z + t • (1 : Fin d → ℂ)) (𝓝[≠] 0) (𝓝 z) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i ∈ T, z i + t ≠ 0 :=
    (Finset.eventually_all T).2 fun i _ => eventually_add_ne_zero (z i)
  exact h1.frequently (h2.frequently.mono fun t ht i hi => by simpa using ht i hi)

/-- Two functions that are continuous at `z` and agree near `z` off the hyperplanes agree at `z`. -/
theorem eq_of_eventually_ne_zero {F : Type*} [TopologicalSpace F] [T2Space F] {T : Finset (Fin d)}
    {z : Fin d → ℂ} {g g' : (Fin d → ℂ) → F} (hg : ContinuousAt g z) (hg' : ContinuousAt g' z)
    (h : ∀ᶠ w in 𝓝 z, (∀ i ∈ T, w i ≠ 0) → g w = g' w) : g z = g' z :=
  tendsto_nhds_unique_of_frequently_eq hg hg'
    (((frequently_ne_zero T z).and_eventually h).mono fun _ hw => hw.2 hw.1)

/-! ### The coefficients of a logarithmic form -/

/-- Near `x` the family `f` gives the values of the logarithmic form `ω` on the vector fields of the
hyperplanes.  This is the condition of `IsLogAt`. -/
def IsLogCoeffAt (T : Finset (Fin d)) (m : ℤ) (ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ)
    (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) (x : Fin d → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z ∧
    ((∀ i ∈ T, z i ≠ 0) → ∀ v : Fin n → Fin d → ℂ, ω z (fun j => anchor T z (v j)) = f z v) ∧
    ∀ (v : Fin n → Fin d → ℂ) (S : Finset (Fin n)), m < S.card →
      (∀ j ∈ S, anchor T z (v j) = 0) → f z v = 0

section

variable {T : Finset (Fin d)} {l l' : ℤ} {x : Fin d → ℂ}
  {ω ω' : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ}
  {f f' : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}

/-- **The coefficients of a logarithmic form are unique.** -/
theorem IsLogCoeffAt.eventuallyEq (h : IsLogCoeffAt T l ω f x) (h' : IsLogCoeffAt T l' ω f' x) :
    f =ᶠ[𝓝 x] f' := by
  filter_upwards [(h.and h').eventually_nhds] with z hz
  refine eq_of_eventually_ne_zero (T := T) hz.self_of_nhds.1.1.continuousAt
    hz.self_of_nhds.2.1.continuousAt (hz.mono fun w hw h0 => ?_)
  ext v
  rw [← hw.1.2.1 h0, hw.2.2.1 h0]

/-- The coefficients may be changed away from the point. -/
theorem IsLogCoeffAt.congr_coeff (h : IsLogCoeffAt T l ω f x) (hf : f =ᶠ[𝓝 x] f') :
    IsLogCoeffAt T l ω f' x := by
  filter_upwards [h, hf.eventually_nhds] with z hz hfz
  have h1 : f z = f' z := hfz.self_of_nhds
  exact ⟨hz.1.congr_of_eventuallyEq (hfz.mono fun _ h => h.symm), h1 ▸ hz.2⟩

theorem IsLogCoeffAt.mono (hl : l ≤ l') (h : IsLogCoeffAt T l ω f x) : IsLogCoeffAt T l' ω f x :=
  Eventually.mono h fun _ hz => ⟨hz.1, hz.2.1, fun v S hS => hz.2.2 v S (hl.trans_lt hS)⟩

theorem IsLogCoeffAt.add (h : IsLogCoeffAt T l ω f x) (h' : IsLogCoeffAt T l ω' f' x) :
    IsLogCoeffAt T l (ω + ω') (f + f') x :=
  (Eventually.and h h').mono fun _ hz => ⟨hz.1.1.add hz.2.1,
    fun h v => congrArg₂ (· + ·) (hz.1.2.1 h v) (hz.2.2.1 h v), fun v S hS h =>
      (congrArg₂ (· + ·) (hz.1.2.2 v S hS h) (hz.2.2.2 v S hS h)).trans (add_zero 0)⟩

theorem IsLogCoeffAt.smul (c : ℂ) (h : IsLogCoeffAt T l ω f x) :
    IsLogCoeffAt T l (c • ω) (c • f) x :=
  Eventually.mono h fun _ hz => ⟨hz.1.const_smul c,
    fun h v => congrArg (c • ·) (hz.2.1 h v), fun v S hS h =>
      (congrArg (c • ·) (hz.2.2 v S hS h)).trans (smul_zero c)⟩

/-- The coefficients of the exterior derivative. -/
protected theorem IsLogCoeffAt.extDeriv (h : IsLogCoeffAt T l ω f x) :
    IsLogCoeffAt T l (_root_.extDeriv ω) (frameDeriv T f) x := by
  obtain ⟨g, hg⟩ := IsLogAt.extDeriv (n := n) (m := l) ⟨f, h⟩
  refine IsLogCoeffAt.congr_coeff (f := g) hg ?_
  filter_upwards [Eventually.eventually_nhds hg, Eventually.eventually_nhds h,
    eventually_differentiableAt_frameDeriv T (Eventually.mono h fun _ h => h.1)] with z hz hfz hfz'
  refine eq_of_eventually_ne_zero (T := T) hz.self_of_nhds.1.continuousAt hfz'.continuousAt ?_
  filter_upwards [hz, hfz.eventually_nhds] with w hw hfw h0
  ext v
  rw [← hw.2.1 h0, extDeriv_anchor h0 hfw.self_of_nhds.1]
  filter_upwards [hfw, eventually_ne_zero h0] with u hu hu0 using hu.2.1 hu0

end

/-! ### Other orders of the hyperplanes -/

private theorem equivOfCardEq_congr {S S' : Set (Fin d)} (h : S = S')
    {_ : Fintype {k // k ∉ S}} {_ : Fintype {k // k ∉ S'}}
    (hc : Fintype.card (Fin (d - m)) = Fintype.card {k // k ∉ S})
    (hc' : Fintype.card (Fin (d - m)) = Fintype.card {k // k ∉ S'}) (i : Fin (d - m)) :
    (Fintype.equivOfCardEq hc i : Fin d) = Fintype.equivOfCardEq hc' i := by
  subst h
  congr!

/-- The numbering of the other coordinates depends only on the set of the coordinates in the
family. -/
theorem otherEquiv_congr {J J' : Fin m ↪ Fin d} (h : Set.range J = Set.range J') (i : Fin (d - m)) :
    (otherEquiv J i : Fin d) = otherEquiv J' i :=
  equivOfCardEq_congr h _ _ i

theorem extendCoord_congr {J J' : Fin m ↪ Fin d} (h : Set.range J = Set.range J') :
    extendCoord J = extendCoord J' := by
  ext u l
  by_cases hl : l ∈ Set.range J
  · obtain ⟨i, rfl⟩ := hl
    obtain ⟨i', hi'⟩ : J i ∈ Set.range J' := h ▸ Set.mem_range_self i
    rw [extendCoord_apply_column, ← hi', extendCoord_apply_column]
  · obtain ⟨i, hi⟩ := (otherEquiv J).surjective ⟨l, hl⟩
    obtain rfl : (otherEquiv J i : Fin d) = l := congrArg Subtype.val hi
    rw [extendCoord_apply_other, otherEquiv_congr h, extendCoord_apply_other]

/-! ### Values with the first vectors given -/

section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

omit [NormedAddCommGroup E] in
private theorem append_update [DecidableEq (Fin k)] (e : Fin m → E) (v : Fin k → E) (i : Fin k)
    (x : E) : Fin.append e (Function.update v i x) =
      Function.update (Fin.append e v) (Fin.natAdd m i) x := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left, Function.update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_left]
  · rw [Fin.append_right]
    rcases eq_or_ne j i with rfl | h
    · simp
    · rw [Function.update_of_ne h, Function.update_of_ne (by simpa [Fin.ext_iff] using h),
        Fin.append_right]

/-- The alternating map `g` with the first `m` vectors given. -/
def insertFirst (e : Fin m → E) (g : E [⋀^Fin (m + k)]→L[𝕜] F) : E [⋀^Fin k]→L[𝕜] F where
  toFun v := g (Fin.append e v)
  map_update_add' v i x y := by
    simp only [append_update, ContinuousAlternatingMap.map_update_add]
  map_update_smul' v i c x := by
    simp only [append_update, ContinuousAlternatingMap.map_update_smul]
  cont := g.cont.comp (continuous_pi fun j => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using continuous_const
    · simpa using continuous_apply j)
  map_eq_zero_of_eq' v i j h hij := g.map_eq_zero_of_eq _ (i := Fin.natAdd m i)
    (j := Fin.natAdd m j) (by simpa using h) (by simpa [Fin.ext_iff] using hij)

theorem insertFirst_apply (e : Fin m → E) (g : E [⋀^Fin (m + k)]→L[𝕜] F) (v : Fin k → E) :
    insertFirst e g v = g (Fin.append e v) := rfl

omit [NormedAddCommGroup E] in
private theorem removeNth_append (e : Fin m → E) (v : Fin (k + 1) → E) (i : Fin (k + 1)) :
    (Fin.natAdd m i).removeNth (n := m + k) (α := fun _ => E)
      (Fin.append e v : Fin (m + (k + 1)) → E) = Fin.append e (i.removeNth v) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have h : (Fin.natAdd m i).succAbove (Fin.castAdd k j) = Fin.castAdd (k + 1) j := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
      rfl
    rw [Fin.removeNth_apply, h, Fin.append_left, Fin.append_left]
  · have h : (Fin.natAdd m i).succAbove (Fin.natAdd m j) = Fin.natAdd m (i.succAbove j) := by
      rcases lt_or_ge j.castSucc i with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _
          (by simpa [Fin.lt_def] using h)]
        rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.succAbove_of_le_castSucc _ _
          (by simpa [Fin.le_def] using h)]
        rfl
    rw [Fin.removeNth_apply, h, Fin.append_right, Fin.append_right, Fin.removeNth_apply]

/-- The alternatisation with the first `m` vectors given, if the map vanishes on these. -/
theorem alternatizeUncurryFin_append {L : E →L[𝕜] E [⋀^Fin (m + k)]→L[𝕜] F} {e : Fin m → E}
    (hL : ∀ i, L (e i) = 0) (v : Fin (k + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L (Fin.append e v : Fin (m + (k + 1)) → E) =
      (-1) ^ m • ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) • L (v i) (Fin.append e (i.removeNth v)) := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine (Fin.sum_univ_add (a := m) (b := k + 1) _).trans ?_
  rw [Finset.sum_eq_zero fun i _ => by rw [Fin.append_left, hL]; exact smul_zero _, zero_add,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [removeNth_append, Fin.append_right, smul_smul, ← pow_add]
  rfl

end

/-- A family of distinct indices can be moved to the first places. -/
private theorem exists_perm_castAdd {g : Fin m → Fin (m + k)} (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin (m + k)), ∀ i, σ (Fin.castAdd k i) = g i := by
  classical
  let e : {x // x ∈ Set.range (Fin.castAdd k : Fin m → Fin (m + k))} ≃ {x // x ∈ Set.range g} :=
    (Equiv.ofInjective _ (Fin.castAdd_injective m k)).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
  simp [e, Equiv.ofInjective_symm_apply]

/-- An alternating map that vanishes when the first `m` vectors are distinct unit vectors with
indices in `B` vanishes when some `m` vectors are combinations of these unit vectors. -/
theorem apply_eq_zero_of_append {g : (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℂ] ℂ} {B : Set (Fin d)}
    (h : ∀ J : Fin m ↪ Fin d, (∀ i, J i ∈ B) → ∀ v,
      g (Fin.append (fun i => Pi.single (J i) 1) v) = 0) {v : Fin (m + k) → Fin d → ℂ}
    {S : Finset (Fin (m + k))} (hS : m ≤ S.card) (hv : ∀ j ∈ S, ∀ l ∉ B, v j l = 0) : g v = 0 := by
  have h1 : v = fun j => ∑ l, v j l • (Pi.single l 1 : Fin d → ℂ) := by
    funext j
    rw [← Finset.univ_sum_single (v j)]
    simp [← Pi.single_smul]
  rw [h1, ContinuousAlternatingMap.map_sum]
  refine Finset.sum_eq_zero fun κ _ => ?_
  rw [ContinuousAlternatingMap.map_smul_univ]
  by_cases hκ : ∃ j ∈ S, κ j ∉ B
  · obtain ⟨j, hj, hκj⟩ := hκ
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (hv j hj _ hκj), zero_smul]
  push Not at hκ
  by_cases hi : Function.Injective κ
  · obtain ⟨S', hS', hc⟩ := Finset.exists_subset_card_eq hS
    obtain ⟨σ, hσ⟩ := exists_perm_castAdd (k := k) (g := S'.orderEmbOfFin hc)
      (S'.orderEmbOfFin hc).injective
    have h2 := g.toAlternatingMap.map_perm (fun j => Pi.single (κ j) 1) σ
    have h3 : (fun j => (Pi.single (κ j) 1 : Fin d → ℂ)) ∘ σ =
        Fin.append (fun i => Pi.single (κ (S'.orderEmbOfFin hc i)) 1) fun j =>
          Pi.single (κ (σ (Fin.natAdd m j))) 1 := by
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [hσ]
    have h4 := h ⟨fun i => κ (S'.orderEmbOfFin hc i), hi.comp (S'.orderEmbOfFin hc).injective⟩
      (fun i => hκ _ (hS' (S'.orderEmbOfFin_mem hc i)))
        fun j => Pi.single (κ (σ (Fin.natAdd m j))) 1
    rw [h3] at h2
    have h5 := h2.symm.trans h4
    rw [smul_eq_zero_iff_eq] at h5
    exact (congrArg _ h5).trans (smul_zero _)
  · rw [ContinuousAlternatingMap.map_eq_zero_of_not_injective, smul_zero]
    exact fun h => hi fun i j hij => h (by simp [hij])

/-- The hyperplanes of the set `T` that do not belong to the family `J`, as hyperplanes of the
intersection of this family. -/
def otherIndex (T : Finset (Fin d)) (J : Fin m ↪ Fin d) : Finset (Fin (d - m)) :=
  {i | (otherEquiv J i : Fin d) ∈ T}

/-- The values of the residue on the intersection of the hyperplanes `J`, from the coefficients of a
logarithmic form: the first `m` vectors are the fields of these hyperplanes.  With the sign residues
commute with the exterior derivative. -/
def residueCoeff (J : Fin m ↪ Fin d) (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℂ] ℂ)
    (u : Fin (d - m) → ℂ) : (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℂ] ℂ :=
  (-1 : ℂ) ^ (m * k) • (insertFirst (fun i => Pi.single (J i) 1)
    (f (extendCoord J u))).compContinuousLinearMap (extendCoord J)

/-- Near `u₀` the form `a` on the intersection of the hyperplanes `J` is the **residue** of the
logarithmic form `ω`. -/
def IsResidueAt (T : Finset (Fin d)) (J : Fin m ↪ Fin d)
    (ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ)
    (a : (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (u₀ : Fin (d - m) → ℂ) : Prop :=
  ∃ f, IsLogCoeffAt T m ω f (extendCoord J u₀) ∧ ∀ᶠ u in 𝓝 u₀, ∀ v : Fin k → Fin (d - m) → ℂ,
    a u (fun j => anchor (otherIndex T J) u (v j)) = residueCoeff J f u v

section

variable {T : Finset (Fin d)} {J : Fin m ↪ Fin d}
  {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℂ] ℂ} {u : Fin (d - m) → ℂ}

theorem residueCoeff_apply (v : Fin k → Fin (d - m) → ℂ) : residueCoeff J f u v =
    (-1) ^ (m * k) * f (extendCoord J u)
      (Fin.append (fun i => Pi.single (J i) 1) fun j => extendCoord J (v j)) := rfl

/-- The coefficients of the residue as a linear function of the value of the coefficients. -/
def residueMap (J : Fin m ↪ Fin d) : ((Fin d → ℂ) [⋀^Fin (m + k)]→L[ℂ] ℂ) →L[ℂ]
    (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun g := (-1 : ℂ) ^ (m * k) • (insertFirst (fun i => Pi.single (J i) 1)
        g).compContinuousLinearMap (extendCoord J)
      map_add' g g' := by
        ext v
        simp [insertFirst_apply, mul_add]
      map_smul' c g := by
        ext v
        simp [insertFirst_apply, mul_left_comm] }

theorem hasFDerivAt_residueCoeff (hf : DifferentiableAt ℂ f (extendCoord J u)) :
    HasFDerivAt (residueCoeff J f)
      ((residueMap J).comp ((fderiv ℂ f (extendCoord J u)).comp (extendCoord J))) u :=
  (residueMap J).hasFDerivAt.comp u (hf.hasFDerivAt.comp u (extendCoord J).hasFDerivAt)

/-- The vector fields of the other hyperplanes on the intersection of the hyperplanes `J`. -/
theorem extendCoord_anchor (v : Fin (d - m) → ℂ) :
    extendCoord J (anchor (otherIndex T J) u v) = anchor T (extendCoord J u) (extendCoord J v) := by
  funext i
  rw [anchor_apply]
  by_cases hi : i ∈ Set.range J
  · obtain ⟨i, rfl⟩ := hi
    simp [extendCoord_apply_column]
  · obtain ⟨i', hi'⟩ := (otherEquiv J).surjective ⟨i, hi⟩
    obtain rfl : (otherEquiv J i' : Fin d) = i := congrArg Subtype.val hi'
    rw [extendCoord_apply_other, extendCoord_apply_other, extendCoord_apply_other, anchor_apply]
    simp [otherIndex]

/-- The vector fields of the hyperplanes `J` vanish on their intersection. -/
theorem anchor_single (hJ : ∀ i, J i ∈ T) (i : Fin m) :
    anchor T (extendCoord J u) (Pi.single (J i) 1) = 0 := by
  funext l
  rw [anchor_apply]
  rcases eq_or_ne l (J i) with rfl | h
  · simp [hJ, extendCoord_apply_column]
  · simp [h]

/-- The coefficients of the derivative of the residue are those of the residue of the derivative. -/
theorem frameDeriv_residueCoeff (hJ : ∀ i, J i ∈ T)
    (hf : DifferentiableAt ℂ f (extendCoord J u)) :
    frameDeriv (otherIndex T J) (residueCoeff J f) u =
      residueCoeff (k := k + 1) J (frameDeriv T f) u := by
  have hL (i : Fin m) : ((fderiv ℂ f (extendCoord J u)).comp (anchor T (extendCoord J u)))
      (Pi.single (J i) 1) = 0 := by
    rw [ContinuousLinearMap.comp_apply, anchor_single hJ, map_zero]
  ext v
  rw [residueCoeff_apply, frameDeriv, frameDeriv, alternatizeUncurryFin_append hL,
    (hasFDerivAt_residueCoeff hf).fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, extendCoord_anchor]
  have h1 : (-1 : ℂ) ^ (m * (k + 1)) * (-1) ^ m = (-1) ^ (m * k) := by
    rw [mul_add, mul_one, pow_add, mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
  have h2 (g : (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℂ] ℂ) (w : Fin k → Fin (d - m) → ℂ) :
      residueMap J g w = (-1) ^ (m * k) *
        g (Fin.append (fun i => Pi.single (J i) 1) fun j => extendCoord J (w j)) := rfl
  rw [h2]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← h1, mul_assoc]
  rw [mul_left_comm, mul_left_comm ((-1 : ℂ) ^ (i : ℕ))]
  rfl

end

namespace IsResidueAt

variable {T : Finset (Fin d)} {J : Fin m ↪ Fin d} {u₀ : Fin (d - m) → ℂ}
  {ω ω' : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ}
  {a a' : (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℝ] ℂ}

theorem add (h : IsResidueAt T J ω a u₀) (h' : IsResidueAt T J ω' a' u₀) :
    IsResidueAt T J (ω + ω') (a + a') u₀ := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f', hf', h'⟩ := h'
  refine ⟨f + f', hf.add hf', (h.and h').mono fun u hu v => ?_⟩
  refine (congrArg₂ (· + ·) (hu.1 v) (hu.2 v)).trans ?_
  exact (mul_add _ _ _).symm

theorem smul (c : ℂ) (h : IsResidueAt T J ω a u₀) : IsResidueAt T J (c • ω) (c • a) u₀ := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨c • f, hf.smul c, h.mono fun u hu v => (congrArg (c • ·) (hu v)).trans ?_⟩
  exact mul_left_comm _ _ _

/-- **The residue of the exterior derivative** is the exterior derivative of the residue. -/
protected theorem extDeriv (hJ : ∀ i, J i ∈ T) (h : IsResidueAt T J ω a u₀)
    (ha : ContDiffAt ℝ 1 a u₀) :
    IsResidueAt (k := k + 1) T J (_root_.extDeriv ω) (_root_.extDeriv a) u₀ := by
  obtain ⟨f, hf, h⟩ := h
  have hc := (extendCoord J).continuous.continuousAt (x := u₀)
  have hd := eventually_differentiableAt_frameDeriv T (Eventually.mono hf fun _ h => h.1)
  refine ⟨frameDeriv T f, hf.extDeriv, ?_⟩
  filter_upwards [h.eventually_nhds, ha.eventually (by simp), (hc.eventually hf).eventually_nhds,
    hc.eventually hd] with u hu hau hfu hdu v
  refine eq_of_eventually_ne_zero (T := otherIndex T J)
    (g := fun u => _root_.extDeriv a u fun j => anchor (otherIndex T J) u (v j))
    (g' := fun u => residueCoeff (k := k + 1) J (frameDeriv T f) u v) ?_ ?_ ?_
  · exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin (d - m) → ℂ)
      ℂ).continuous.continuousAt.comp (hau.continuousAt_fderiv one_ne_zero)).eval
        (continuousAt_pi.2 fun j =>
          ((differentiable_anchor _).continuous.clm_apply continuous_const).continuousAt)
  · exact (((residueMap (k := k + 1) J).continuous.continuousAt.comp
      hdu.continuousAt).comp (extendCoord J).continuous.continuousAt).eval_const v
  · filter_upwards [hu.eventually_nhds, hfu.eventually_nhds] with w hw hfw hw0
    rw [extDeriv_anchor hw0 (hasFDerivAt_residueCoeff hfw.self_of_nhds.1).differentiableAt
      (hw.mono fun w hw => hw), frameDeriv_residueCoeff hJ hfw.self_of_nhds.1]

/-- A form with fewer poles has no residue. -/
theorem eventuallyEq_zero (hJ : ∀ i, J i ∈ T) (h : IsResidueAt T J ω a u₀)
    (hω : IsLogAt T (m - 1) ω (extendCoord J u₀)) (ha : ∀ᶠ u in 𝓝 u₀, ContinuousAt a u) :
    a =ᶠ[𝓝 u₀] 0 := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f', hf'⟩ := hω
  have h1 := (extendCoord J).continuous.continuousAt.eventually
    ((Eventually.and hf' (IsLogCoeffAt.eventuallyEq hf hf')))
  filter_upwards [(h.and h1).eventually_nhds, ha] with u hu hau
  refine eq_of_eventually_ne_zero (T := otherIndex T J) hau continuousAt_const ?_
  filter_upwards [hu] with w hw hw0
  ext v
  have h2 := hw.1 fun j => frame (otherIndex T J) w (v j)
  simp only [anchor_frame hw0] at h2
  refine h2.trans ?_
  rw [residueCoeff_apply, hw.2.2, hw.2.1.2.2 _ (Finset.univ.map (Fin.castAddEmb k)) (by simp),
    mul_zero]
  · rfl
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    rw [Fin.castAddEmb_apply, Fin.append_left, anchor_single hJ]

/-- The residue for another order of the hyperplanes. -/
theorem perm (h : IsResidueAt T J ω a u₀) (σ : Equiv.Perm (Fin m)) :
    IsResidueAt T (σ.toEmbedding.trans J) ω ((Equiv.Perm.sign σ : ℤ) • a) u₀ := by
  have hr : Set.range J = Set.range (σ.toEmbedding.trans J) := by
    rw [Function.Embedding.coe_trans, Equiv.coe_toEmbedding, σ.surjective.range_comp]
  obtain ⟨f, hf, h⟩ := h
  have hT : otherIndex T (σ.toEmbedding.trans J) = otherIndex T J := by
    ext i
    simp [otherIndex, otherEquiv_congr hr]
  refine ⟨f, by rwa [← extendCoord_congr hr], h.mono fun u hu v => ?_⟩
  have h1 : (Fin.append (fun i => Pi.single (σ.toEmbedding.trans J i) (1 : ℂ)) fun j =>
      extendCoord J (v j)) =
        (Fin.append (fun i => Pi.single (J i) 1) fun j => extendCoord J (v j)) ∘
          finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ 1) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  have h2 := (f (extendCoord J u)).toAlternatingMap.map_perm
    (Fin.append (fun i => Pi.single (J i) 1) fun j => extendCoord J (v j))
      (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ 1))
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one] at h2
  rw [hT, residueCoeff_apply, ← extendCoord_congr hr, h1]
  refine (congrArg ((Equiv.Perm.sign σ : ℤ) • ·) (hu v)).trans ?_
  refine Eq.trans ?_ (congrArg _ h2.symm)
  exact (mul_smul_comm (Equiv.Perm.sign σ : ℤ) _ _).symm

end IsResidueAt

/-! ### Forms without residues -/

/-- When the first vectors are the unit vectors of the family `J`, only the other coordinates of the
remaining ones matter. -/
theorem insertFirst_comp_extendCoord (J : Fin m ↪ Fin d)
    (g : (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℂ] ℂ) :
    (insertFirst (fun i => Pi.single (J i) 1) g).compContinuousLinearMap
      ((extendCoord J).comp (restrictCoord J)) = insertFirst (fun i => Pi.single (J i) 1) g := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective <|
    (Pi.basisFun ℂ (Fin d)).ext_alternating fun κ _ => ?_
  simp only [Pi.basisFun_apply]
  show g (Fin.append _ fun j => extendCoord J (restrictCoord J (Pi.single (κ j) 1))) =
    g (Fin.append _ fun j => Pi.single (κ j) 1)
  by_cases h : ∃ j i, J i = κ j
  · obtain ⟨j, i, hi⟩ := h
    have h1 : extendCoord J (restrictCoord J (Pi.single (κ j) 1)) = 0 := by
      rw [show restrictCoord J (Pi.single (κ j) 1) = 0 from funext fun l => ?_, map_zero]
      exact Pi.single_eq_of_ne (fun h => (otherEquiv J l).2 ⟨i, hi.trans h.symm⟩) _
    rw [g.map_coord_zero (Fin.natAdd m j) (by simp [h1]),
      g.map_eq_zero_of_eq _ (i := Fin.castAdd k i) (j := Fin.natAdd m j) (by simp [hi])
        (by simp [Fin.ext_iff]; omega)]
  · refine congrArg g (congrArg _ (funext fun j => extendCoord_restrictCoord J fun i => ?_))
    exact Pi.single_eq_of_ne (fun hi => h ⟨j, i, hi⟩) _

section

variable {T : Finset (Fin d)} {x : Fin d → ℂ}
  {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ}

/-- **A logarithmic form without residues on the intersections of `m` hyperplanes** has at most
`m - 1` poles at a time. -/
theorem IsLogAt.sub_one (h : IsLogAt T m ω x) (h0 : ∀ J : Fin m ↪ Fin d, (∀ i, J i ∈ T) →
    (∀ i, x (J i) = 0) → IsResidueAt T J ω 0 (restrictCoord J x)) : IsLogAt T (m - 1) ω x := by
  obtain ⟨f, hf⟩ := h
  have key : ∀ J : Fin m ↪ Fin d, ∀ᶠ z in 𝓝 x, (∀ i, J i ∈ T ∧ z (J i) = 0) →
      ∀ v : Fin k → Fin d → ℂ, f z (Fin.append (fun i => Pi.single (J i) 1) v) = 0 := by
    intro J
    by_cases hJ : ∀ i, J i ∈ T ∧ x (J i) = 0
    · obtain ⟨f', hf', h'⟩ := h0 J (fun i => (hJ i).1) fun i => (hJ i).2
      rw [extendCoord_restrictCoord J fun i => (hJ i).2] at hf'
      filter_upwards [IsLogCoeffAt.eventuallyEq hf hf',
        (restrictCoord J).continuous.continuousAt.eventually h'] with z hz hu hzJ v
      have h1 := hu fun j => restrictCoord J (v j)
      rw [residueCoeff_apply, extendCoord_restrictCoord J fun i => (hzJ i).2, ← hz] at h1
      have h2 := DFunLike.congr_fun (insertFirst_comp_extendCoord J (f z)) v
      exact h2.symm.trans ((mul_eq_zero_iff_left (pow_ne_zero _ (by simp))).1 h1.symm)
    · obtain ⟨i, hi⟩ := not_forall.1 hJ
      by_cases hiT : J i ∈ T
      · filter_upwards [(continuous_apply (J i)).continuousAt.eventually_ne fun h => hi ⟨hiT, h⟩]
          with z hz h
        exact (hz (h i).2).elim
      · exact Eventually.of_forall fun z h => (hiT (h i).1).elim
  refine ⟨f, (Eventually.and hf (eventually_all.2 key)).mono fun z hz =>
    ⟨hz.1.1, hz.1.2.1, fun v S hS hv => ?_⟩⟩
  exact apply_eq_zero_of_append (B := {i | i ∈ T ∧ z i = 0}) (fun J hJ v => hz.2 J hJ v)
    (S := S) (by omega) fun j hj l hl => by
      have h1 := congrFun (hv j hj) l
      rw [anchor_apply] at h1
      refine (mul_eq_zero.1 h1).resolve_left fun h2 => hl ?_
      split_ifs at h2 with h3
      exacts [⟨h3, h2⟩, (one_ne_zero h2).elim]

end

end FurtherNotions.DeligneWeight

end
