import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarBelow
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarLift
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarSegment
import Canon.CobordismSingularities.Structured.Proofs.Excision.PushCollared

/-!
# Sliding the recorded classes of a band down the collar

The classes recorded by a band are not determined by the configuration.  Where the collar has one
width, the class recorded at a point may be replaced by that at a point further down the segment
to the wall, since the products are translations of each other.  Slid fully, the classes below
half the width are those of the deepest stratum below.

## Main definitions

* `CobordismSingularities.Structured.Excision.withRecord σ δ`: a configuration with classes.
* `CobordismSingularities.Structured.Excision.slidePoint u c p`: a point moved down by an amount.
* `CobordismSingularities.Structured.Excision.slideClass σ δ u c`: the slid classes.

## Main results

* `CobordismSingularities.Structured.Excision.IsCollared.slide`: slid classes are recorded
  products.
* `CobordismSingularities.Structured.Excision.slideClass_zero`, `slideClass_one`: the ends.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (coordPart fold collarPoint collarCoords belowPoint belowCoord
  deepStandIn collarPoint_eq coordPart_belowCoord setRadial continuous_setRadial
  belowPoint_eq_of_collarPoint_eq)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m : ℕ} {X : ConfigShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}

/-- A configuration with a class recorded at every point. -/
def withRecord (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (δ : σ.family.total → Option (StratumValue X (Fin.last k).succ)) :
    StructuredFamily (fieldStructure (collarType X)) m K a :=
  ⟨σ.family, ({
    value := fun p ↦ (value σ p, ⟨δ p⟩)
    continuous_value :=
      (σ.str : TangentField (configType X) σ.family.total).continuous_value.prodMk continuous_top
    isAdmissible := fun _ ↦ ⟨trivial, trivial⟩ } :
    TangentField (collarType X) σ.family.total)⟩

variable {σ : StructuredFamily (fieldStructure (configType X)) m K a}
  {δ : σ.family.total → Option (StratumValue X (Fin.last k).succ)}

/-- A configuration with classes has the band exactly when they record its products. -/
theorem isBand_withRecord_iff :
    IsBand (bandOver (withRecord σ δ)) ↔ IsCollared σ (Iic 1) (Iio 1) δ :=
  ⟨fun h ↦ h.collared, fun h ↦ ⟨h, fun _ ↦ rfl⟩⟩

/-- How far a radial is slid: fully below half the width, not at all beyond the width. -/
def slideProfile (c r : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * |r| / c))

/-- The slid radial. -/
def slideRadial {P : Type} (u : P → unitInterval) (c : ℝ) (s : P) (r : ℝ) : ℝ :=
  r * (1 - (u s : ℝ) * slideProfile c r)

/-- A slide brings a radial nearer to zero. -/
theorem abs_slideRadial_le {P : Type} (u : P → unitInterval) (c : ℝ) (s : P) (r : ℝ) :
    |slideRadial u c s r| ≤ |r| := by
  have h₀ : 0 ≤ (u s : ℝ) * slideProfile c r := mul_nonneg (u s).2.1 (le_max_left _ _)
  have h₁ : (u s : ℝ) * slideProfile c r ≤ 1 :=
    mul_le_one₀ (u s).2.2 (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
  rw [slideRadial, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)

/-- A slide treats both signs alike. -/
theorem abs_slideRadial_eq {P : Type} (u : P → unitInterval) (c : ℝ) (s : P) {r r' : ℝ}
    (h : |r| = |r'|) : |slideRadial u c s r| = |slideRadial u c s r'| := by
  simp only [slideRadial, slideProfile, abs_mul, h]

/-- Beyond the width nothing slides. -/
theorem slideRadial_of_le {P : Type} (u : P → unitInterval) {c : ℝ} (hc : 0 < c) (s : P) {r : ℝ}
    (h : c ≤ |r|) : slideRadial u c s r = r := by
  have : 2 - 2 * |r| / c ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hc]; linarith
  simp [slideRadial, slideProfile, max_eq_left ((min_le_right (1 : ℝ) _).trans this)]

/-- A point moved down the segment to the wall. -/
def slidePoint {l : ℕ} (k : ℕ) (u : TopologicalSimplex l → unitInterval) (c : ℝ) (p : Point n l) :
    Point n l :=
  ((setRadial n (k + 1) k p.1.1 (slideRadial u c p.2 (coordPart n p.1.1 0)), p.1.2), p.2)

/-- Setting the top radial sets that coordinate. -/
theorem setRadial_top (y : ℕ → ℝ) (r : ℝ) :
    setRadial n (k + 1) k y r = Function.update y (n + 2) r := by
  simp [setRadial, radialCoord]

/-- The top radial of a point with it set. -/
theorem coordPart_setRadial_top (y : ℕ → ℝ) (r : ℝ) :
    coordPart n (setRadial n (k + 1) k y r) = Function.update (coordPart n y) 0 r := by
  funext q
  rw [setRadial_top]
  by_cases hq : q = 0
  · subst hq; simp [coordPart]
  · simp [coordPart, hq]

/-- The point of the collar of a point with its top radial set. -/
theorem collarPoint_setRadial {l : ℕ} (p : Point n l) (r : ℝ) :
    collarPoint k ((((setRadial n (k + 1) k p.1.1 r, p.1.2), p.2)) : Point n l) =
      ((Function.update (collarPoint k p).1.1 0 |r|, p.1.2), p.2) := by
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
  show (collarCoords k).indicator (fold 1 (coordPart n (setRadial n (k + 1) k p.1.1 r))) q =
    Function.update (collarPoint k p).1.1 0 |r| q
  rw [coordPart_setRadial_top]
  by_cases hq : q = 0
  · subst hq
    simp [indicator_of_mem (show (0 : ℕ) ∈ collarCoords k from Or.inl rfl), fold]
  · rw [Function.update_of_ne hq]
    show _ = (collarCoords k).indicator (fold 1 (coordPart n p.1.1)) q
    by_cases hmem : q ∈ collarCoords k
    · simp [indicator_of_mem hmem, fold, hq]
    · simp [indicator_of_notMem hmem]

/-- The point of the wall below is not changed by setting the top radial. -/
theorem wallPoint_setRadial {l : ℕ} (p : Point n l) (r : ℝ) :
    wallPoint k ((((setRadial n (k + 1) k p.1.1 r, p.1.2), p.2)) : Point n l) = wallPoint k p := by
  rw [wallPoint, collarPoint_setRadial]
  simp only [Function.update_idem]
  rfl

/-- The point below is not changed by setting the top radial. -/
theorem belowPoint_setRadial {l : ℕ} (p : Point n l) (r : ℝ) :
    belowPoint k ((((setRadial n (k + 1) k p.1.1 r, p.1.2), p.2)) : Point n l) =
      belowPoint k p := by
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
  show belowCoord n k _ (setRadial n (k + 1) k p.1.1 r) q = belowCoord n k _ p.1.1 q
  unfold belowCoord
  split_ifs with h₁ h₂
  · rfl
  · rw [setRadial_top, Function.update_of_ne]
    rcases h₂ with ⟨_, h⟩ | ⟨h, -⟩ <;> omega
  · rfl

/-- A folded point with its top radial set. -/
theorem foldedPoint_setRadial {l : ℕ} (p : Point n l) (r : ℝ) {v : ConfigValue X}
    (hv : codim v ≤ k) :
    foldedPoint ((((setRadial n (k + 1) k p.1.1 r, p.1.2), p.2)) : Point n l) v =
      ((((Function.update (foldedPoint p v).1.1.1 0 |r|, p.1.2), p.2) : Point n l), v) := by
  refine Prod.ext (Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl) rfl
  show fold (k + 1 - codim v) (coordPart n (setRadial n (k + 1) k p.1.1 r)) q =
    Function.update (fold (k + 1 - codim v) (coordPart n p.1.1)) 0 |r| q
  rw [coordPart_setRadial_top]
  by_cases hq : q = 0
  · subst hq
    simp [fold, show 0 < k + 1 - codim v by omega]
  · simp [fold, hq]

/-- Sliding is continuous. -/
theorem continuous_slidePoint {l : ℕ} {u : TopologicalSimplex l → unitInterval}
    (hu : Continuous u) (c : ℝ) : Continuous (slidePoint (n := n) k u c) := by
  have hr : Continuous fun p : Point n l ↦ coordPart n p.1.1 0 :=
    (continuous_apply _).comp (continuous_fst.comp continuous_fst)
  have hy : Continuous fun p : Point n l ↦
      setRadial n (k + 1) k p.1.1 (slideRadial u c p.2 (coordPart n p.1.1 0)) := by
    simp only [setRadial_top]
    refine (continuous_fst.comp continuous_fst).update _ (hr.mul (continuous_const.sub
      ((continuous_subtype_val.comp (hu.comp continuous_snd)).mul ?_)))
    exact continuous_const.max (continuous_const.min
      (continuous_const.sub (((continuous_const.mul hr.abs)).div_const c)))
  exact (hy.prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd

/-- A point with its own radial is itself. -/
theorem setRadial_self {l : ℕ} (p : Point n l) :
    (((setRadial n (k + 1) k p.1.1 (coordPart n p.1.1 0), p.1.2), p.2) : Point n l) = p :=
  Prod.ext (Prod.ext (by rw [setRadial_top]; simp [coordPart]) rfl) rfl

open Classical in
/-- The classes at the slid points. -/
def slideClass (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (δ : σ.family.total → Option (StratumValue X (Fin.last k).succ))
    (u : Canon.TopologicalSimplex a.len → unitInterval) (c : ℝ) (p : σ.family.total) :
    Option (StratumValue X (Fin.last k).succ) :=
  if h : codim (value σ p) ≤ k ∧ slidePoint k u c p.1 ∈ σ.family.total then δ ⟨_, h.2⟩ else none

variable {c : ℝ}

/-- **Radials within a width.** Setting the top radial within the width, or leaving it, stays in
the part and keeps the value. -/
theorem IsConfig.exists_setRadial (hσ : IsConfig σ) (hk : k + 1 ≤ n) (hc : HasCollarWidth σ c)
    {p : σ.family.total} (hp : codim (value σ p) ≤ k) {r : ℝ}
    (hr : r = coordPart n p.1.1.1 0 ∨ |coordPart n p.1.1.1 0| < c ∧ |r| < c) :
    ∀ β, p.1 ∈ σ.family.part β →
      ∃ h : ((setRadial n (k + 1) k p.1.1.1 r, p.1.1.2), p.1.2) ∈ σ.family.part β,
        value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = value σ p := fun β hβ ↦ by
  rcases hr with rfl | ⟨hp', hr⟩
  · exact ⟨(setRadial_self p.1).symm ▸ hβ,
      congrArg (value σ) (Subtype.ext (setRadial_self p.1))⟩
  · have hrad : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := Nat.sub_self _
    exact (hσ β).exists_segment hk (i := Fin.last k) hβ hp
      (fun z hz hzi hzc ↦ hc.at_point hβ z hz hzi (by rwa [hrad] at hzc))
      (by rwa [hrad]) hr

/-- A slid point lies in the parts of the point and has its value. -/
theorem IsConfig.exists_slidePoint (hσ : IsConfig σ) (hk : k + 1 ≤ n) (hc : HasCollarWidth σ c)
    (hc₀ : 0 < c) (u : Canon.TopologicalSimplex a.len → unitInterval)
    {p : σ.family.total} (hp : codim (value σ p) ≤ k) :
    ∀ β, p.1 ∈ σ.family.part β → ∃ h : slidePoint k u c p.1 ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = value σ p := by
  refine hσ.exists_setRadial hk hc hp ?_
  rcases lt_or_ge |coordPart n p.1.1.1 0| c with h | h
  · exact Or.inr ⟨h, (abs_slideRadial_le u c _ _).trans_lt h⟩
  · exact Or.inl (slideRadial_of_le u hc₀ _ h)

/-- The class at a slid point. -/
theorem slideClass_eq {u : Canon.TopologicalSimplex a.len → unitInterval} {p : σ.family.total}
    (hp : codim (value σ p) ≤ k) (h : slidePoint k u c p.1 ∈ σ.family.total) :
    slideClass σ δ u c p = δ ⟨_, h⟩ :=
  dif_pos ⟨hp, h⟩

/-- Where a class is recorded after a slide, one is at the slid point. -/
theorem exists_of_slideClass_ne_none {u : Canon.TopologicalSimplex a.len → unitInterval}
    {p : σ.family.total} (h : slideClass σ δ u c p ≠ none) :
    ∃ h' : slidePoint k u c p.1 ∈ σ.family.total, slideClass σ δ u c p = δ ⟨_, h'⟩ := by
  unfold slideClass at h ⊢
  split_ifs at h ⊢ with h'
  · exact ⟨h'.2, rfl⟩
  · exact absurd rfl h

/-- **Slid classes.** Within a configuration with a collar of one width at most one, slid recorded
classes record the products of the band. -/
theorem IsCollared.slide (hδ : IsCollared σ (Iic 1) (Iio 1) δ) (hσ : IsConfig σ) (hk : k + 1 ≤ n)
    (hc : HasCollarWidth σ c) (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {u : Canon.TopologicalSimplex a.len → unitInterval} (hu : Continuous u) :
    IsCollared σ (Iic 1) (Iio 1) (slideClass σ δ u c) := by
  have hg : ∀ p : σ.family.total, codim (value σ p) ≤ k →
      ∃ h : slidePoint k u c p.1 ∈ σ.family.total, value σ ⟨_, h⟩ = value σ p := fun p hp ↦
    let ⟨β, hβ⟩ := mem_iUnion.1 p.2
    let ⟨h, hv⟩ := hσ.exists_slidePoint hk hc hc₀ u hp β hβ
    ⟨σ.family.mem_total_of_mem_part h, hv⟩
  have hrad : ∀ p : Point n a.len, coordPart n (slidePoint k u c p).1.1 0 =
      slideRadial u c p.2 (coordPart n p.1.1 0) := fun p ↦
    (congrFun (coordPart_setRadial_top _ _) 0).trans (Function.update_self ..)
  refine ⟨fun p hp hr ↦ ?_, hδ.part, fun q₀ hq₀ ↦ ?_, fun p hp ↦ ?_, ?_, fun j ↦ ?_,
    fun i' q₀ hq₀ ↦ ?_⟩
  · obtain ⟨hmem, hv⟩ := hg p hp
    let r₀ := coordPart n p.1.1.1 0
    let r₁ := slideRadial u c p.1.2 r₀
    have hle : |r₁| ≤ |r₀| := abs_slideRadial_le u c _ _
    obtain ⟨β, hβ, hw, hall, hex⟩ := hδ.product ⟨_, hmem⟩ (hv.symm ▸ hp)
      (by rw [hrad]; exact hle.trans hr)
    have hcol : collarPoint k (slidePoint k u c p.1) =
        ((Function.update (collarPoint k p.1).1.1 0 |r₁|, p.1.1.2), p.1.2) :=
      collarPoint_setRadial p.1 _
    have hp0 : (collarPoint k p.1).1.1 0 = |r₀| := collarPoint_apply_zero p.1
    refine ⟨β, hβ, hw, fun q e hq ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨hqm, hqv⟩ := hg q hq
      obtain ⟨-, er⟩ := belowPoint_eq_of_collarPoint_eq e
      have et : q.1.2 = p.1.2 := (congrArg Prod.snd e :)
      have eq₁ : |slideRadial u c q.1.2 (coordPart n q.1.1.1 0)| = |r₁| := by
        rw [et]; exact abs_slideRadial_eq u c _ er
      have e' : collarPoint k (slidePoint k u c q.1) = collarPoint k (slidePoint k u c p.1) := by
        rw [hcol]
        refine (collarPoint_setRadial q.1 _).trans ?_
        rw [eq₁, e, show q.1.1.2 = p.1.1.2 from (congrArg (fun w : Point n a.len ↦ w.1.2) e :), et]
      obtain ⟨hz, hrec⟩ := hall ⟨_, hqm⟩ e' (hqv.symm ▸ hq)
      refine ⟨?_, fun hE ↦ (slideClass_eq hq hqm).trans
        (hrec (by rw [hrad]; exact hle.trans_lt hE))⟩
      rw [hqv] at hz
      replace hz := Set.mem_of_eq_of_mem (foldedPoint_setRadial q.1 _ hq).symm hz
      have hpush := push_mem_productSet (fun _ _ ↦ |r₀|) (fun _ _ ↦ (1 : ℝ))
        (W' := {(collarPoint k p.1, β)}) (fun w hw' ↦ by
          obtain rfl := hw'
          refine ⟨hw.offsetsVanish, mem_singleton_iff.2 (Prod.ext ?_ (pushRep_one β))⟩
          show ((Function.update _ 0 |r₀|, _), _) = collarPoint k p.1
          rw [hcol]
          simp only [Function.update_idem]
          rw [← hp0, Function.update_eq_self]
          rfl) hz
      simp only [Function.update_idem] at hpush
      have hq0 : (foldedPoint q.1 (value σ q)).1.1.1 0 = |r₀| := by
        rw [← er]
        exact if_pos (show 0 < k + 1 - codim (value σ q) by omega)
      rw [← hq0, Function.update_eq_self] at hpush
      refine Set.mem_of_eq_of_mem ?_ hpush
      exact Prod.ext rfl (pushValue_one (value σ q)).symm
    · obtain ⟨hz0, -⟩ := coord_zero_of_mem_productSet hw.offsetsVanish hz
      replace hz0 : z.1.1.1 0 = |r₀| := hz0.trans hp0
      have hdown := push_mem_productSet (fun _ _ ↦ |r₁|) (fun _ _ ↦ (1 : ℝ))
        (W' := {(collarPoint k (slidePoint k u c p.1), β)}) (fun w hw' ↦ by
          obtain rfl := hw'
          exact ⟨hw.offsetsVanish, mem_singleton_iff.2 (Prod.ext hcol.symm (pushRep_one β))⟩) hz
      simp only [pushValue_one] at hdown
      obtain ⟨q₁, hq₁, hqz⟩ := hex _ hdown
      have hv₁ : value σ q₁ = z.2 := congrArg Prod.snd hqz
      have hle₁ : codim (value σ q₁) ≤ k := hv₁ ▸ codim_le_of_mem_productSet hz
      have h₁ : |coordPart n q₁.1.1.1 0| = |r₁| := by
        rw [← collarPoint_apply_zero (k := k), hq₁, collarPoint_apply_zero, hrad]
      have hcase : ∃ r, |r| = |r₀| ∧ (r = coordPart n q₁.1.1.1 0 ∨
          |coordPart n q₁.1.1.1 0| < c ∧ |r| < c) := by
        rcases lt_or_ge |r₀| c with h | h
        · exact ⟨r₀, rfl, Or.inr ⟨h₁ ▸ hle.trans_lt h, h⟩⟩
        · exact ⟨_, h₁.trans (congrArg abs (slideRadial_of_le u hc₀ _ h)), Or.inl rfl⟩
      obtain ⟨r, hr₀, hcase⟩ := hcase
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 q₁.2
      obtain ⟨hq, hqv⟩ := hσ.exists_setRadial hk hc hle₁ hcase γ hγ
      have et₁ : q₁.1.1.2 = p.1.1.2 := (congrArg (fun w : Point n a.len ↦ w.1.2) hq₁).trans rfl
      have et₂ : q₁.1.2 = p.1.2 := (congrArg (fun w : Point n a.len ↦ w.2) hq₁).trans rfl
      refine ⟨⟨_, σ.family.mem_total_of_mem_part hq⟩, ?_, ?_⟩
      · rw [collarPoint_setRadial, hq₁, hcol, et₁, et₂]
        simp only [Function.update_idem]
        rw [hr₀, ← hp0, Function.update_eq_self]
        rfl
      · rw [hqv, foldedPoint_setRadial _ _ hle₁, hqz]
        have e₁ : q₁.1.1.2 = z.1.1.2 :=
          congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.2) hqz
        have e₂ : q₁.1.2 = z.1.2 := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.2) hqz
        simp only [Function.update_idem, hr₀, ← hz0, Function.update_eq_self, e₁, e₂, hv₁]
  · obtain ⟨O, hO, hqO, ε, hε, hwall⟩ := hδ.wall q₀ hq₀
    refine ⟨O, hO, hqO, ε, hε, fun p q hpO hp hr e r hx ↦ ?_⟩
    obtain ⟨hmem, hv⟩ := hg p hp
    rw [slideClass_eq hp hmem]
    exact hwall ⟨_, hmem⟩ q hpO (hv.symm ▸ hp)
      (by rw [hrad]; exact (abs_slideRadial_le u c _ _).trans_lt hr)
      (e.trans (wallPoint_setRadial p.1 _).symm) r hx
  · by_contra h
    obtain ⟨hmem, he⟩ := exists_of_slideClass_ne_none h
    refine h (he.trans (hδ.off ⟨_, hmem⟩ ?_))
    rcases hp with hp | hp
    · refine absurd ?_ (not_le.2 hp)
      unfold slideClass at h
      split_ifs at h with h'
      · exact h'.1
      · exact absurd rfl h
    · refine Or.inr ?_
      rw [hrad, slideRadial_of_le u hc₀ _ (hc₁.trans (not_lt.1 hp))]
      exact hp
  · let g : {p // slideClass σ δ u c p ≠ none} → {p // δ p ≠ none} := fun p ↦
      ⟨⟨slidePoint k u c p.1.1, (exists_of_slideClass_ne_none p.2).fst⟩,
        fun h ↦ p.2 ((exists_of_slideClass_ne_none p.2).snd.trans h)⟩
    have hgc : Continuous g := (((continuous_slidePoint hu c).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
    refine (hδ.continuous_class.comp hgc).congr fun p ↦ ?_
    obtain ⟨_, he⟩ := exists_of_slideClass_ne_none p.2
    simp only [Function.comp_apply, g, he]
  · refine (hδ.regular_walls j).comap (continuous_slidePoint (k := k) hu c) ?_
    rintro w ⟨hp, r, hr, hf, hw⟩
    obtain ⟨hmem, he⟩ := exists_of_slideClass_ne_none (p := ⟨_, hp⟩)
      (fun h ↦ Option.some_ne_none _ (hr.symm.trans h))
    exact ⟨hmem, r, he.symm.trans hr, hf, hw⟩
  · obtain ⟨O, hO, hqO, ε, hε, htr⟩ := hδ.translated i' q₀ hq₀
    refine ⟨O, hO, hqO, ε, hε, fun p hpO r hr ↦ ?_⟩
    obtain ⟨hmem, he⟩ := exists_of_slideClass_ne_none (p := p)
      (fun h ↦ Option.some_ne_none _ (hr.symm.trans h))
    exact htr ⟨_, hmem⟩ hpO r (he.symm.trans hr)

/-- Without a slide the classes are unchanged. -/
theorem slideClass_zero {D E : Set ℝ} (hδ : IsCollared σ D E δ)
    {u : Canon.TopologicalSimplex a.len → unitInterval} (hu : ∀ s, u s = 0) :
    slideClass σ δ u c = δ := by
  funext p
  have h0 : slidePoint k u c p.1 = p.1 := by
    simp only [slidePoint, slideRadial, hu]
    simpa using setRadial_self p.1
  by_cases hp : codim (value σ p) ≤ k
  · exact (slideClass_eq hp (h0.symm ▸ p.2)).trans (congrArg δ (Subtype.ext h0))
  · rw [hδ.off p (Or.inl (not_le.1 hp))]
    exact dif_neg fun h ↦ hp h.1

/-- **A full slide.** Below half the width the classes slid fully are those below. -/
theorem slideClass_one {D E : Set ℝ} (hδ : IsCollared σ D E δ) (hσ : IsConfig σ)
    (hk : k + 1 ≤ n) (hc : HasCollarWidth σ c) (hc₀ : 0 < c)
    {u : Canon.TopologicalSimplex a.len → unitInterval} {p : σ.family.total}
    (hp : codim (value σ p) ≤ k) (hu : u p.1.2 = 1) (hr : |coordPart n p.1.1.1 0| ≤ c / 2) :
    slideClass σ δ u c p = belowClass σ c p := by
  have hrc : |coordPart n p.1.1.1 0| < c := lt_of_le_of_lt hr (half_lt_self hc₀)
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨hmem, hv⟩ := hσ.exists_slidePoint hk hc hc₀ u hp β hβ
  obtain ⟨hT, r, hx, -⟩ := hσ.exists_collarProduct hk hc p hp hrc
  have hψ : slideProfile c (coordPart n p.1.1.1 0) = 1 := by
    have : 2 * |coordPart n p.1.1.1 0| / c ≤ 1 := by rw [div_le_one hc₀]; linarith
    simp [slideProfile, min_eq_left (show (1 : ℝ) ≤ 2 - _ by linarith)]
  have hzero : coordPart n (slidePoint k u c p.1).1.1 0 = 0 := by
    rw [slidePoint, coordPart_setRadial_top, Function.update_self, slideRadial, hψ, hu]
    simp
  have hb : collarPoint k (belowPoint k p.1) = collarPoint k (slidePoint k u c p.1) := by
    rw [collarPoint_eq, collarPoint_eq, hzero,
      show belowPoint k (slidePoint k u c p.1) = belowPoint k p.1 from belowPoint_setRadial _ _]
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    show (Pi.single 0 |coordPart n (belowCoord n k _ p.1.1.1) 0| : ℕ → ℝ) q +
        coordPart n (belowCoord n k _ (belowCoord n k (deepStandIn k) p.1.1.1)) q =
      (Pi.single 0 |(0 : ℝ)| : ℕ → ℝ) q + coordPart n (belowCoord n k _ p.1.1.1) q
    simp only [coordPart_belowCoord]
    rw [if_neg fun h ↦ by rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> omega]
    split_ifs <;> rfl
  rw [slideClass_eq hp (σ.family.mem_total_of_mem_part hmem), belowClass_eq hp hrc hx]
  obtain ⟨O, -, hpO, ε, hε, hwall⟩ :=
    hδ.wall (timeParam p.1) ((σ.family.isBordismFamily β).mem_box _ hβ)
  refine hwall ⟨_, σ.family.mem_total_of_mem_part hmem⟩ ⟨_, hT⟩ hpO (hv.symm ▸ hp)
    (by rw [hzero, abs_zero]; exact hε) (hb.trans ?_) r hx
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  show _ = Function.update (collarPoint k (slidePoint k u c p.1)).1.1 0 0
  rw [eq_comm, Function.update_eq_self_iff, collarPoint_apply_zero, hzero, abs_zero]

end CobordismSingularities.Structured.Excision
