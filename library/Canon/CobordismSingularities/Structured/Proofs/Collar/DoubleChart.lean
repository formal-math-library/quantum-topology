import Canon.CobordismSingularities.Structured.Proofs.Collar.WallRays
import Canon.CobordismSingularities.Proofs.Excision.Product.ColourSplit
import Canon.CobordismSingularities.Proofs.Excision.Product.NormalDefect

/-!
# The doubles of a class configuration in a chart

The doubles of the stratum next to the wall lie in an open set of a chart which retracts onto
them smoothly along the coordinates and times and continuously in the parameter.  The class of
frames over a point of the double gives a continuous map of this open set to the classes.

## Main definitions

* `CobordismSingularities.Collar.chartPoint`, `pointChart`: points and charts.
* `CobordismSingularities.Collar.IsDoubleChart σ D π u`: such an open set, retraction and class.

## Main results

* `CobordismSingularities.Collar.IsClassConfig.exists_doubleChart`
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Structured.Excision (ConfigShape)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m N : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)

/-- The point of a chart. -/
def chartPoint (q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)) : Point n a.len :=
  inclPoint N (q.1, simplexRetract q.2)

/-- The chart of a point. -/
def pointChart (N : ℕ) (x : Point n a.len) : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) :=
  (projLinear n N x.1, simplexCoords x.2)

/-- An open set of a chart over the intervals containing the doubles of the stratum next to the
wall, with a retraction onto them, smooth along coordinates and times, and the class of frames. -/
structure IsDoubleChart (D : Set (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)))
    (π : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → (Fin N → ℝ) × (Fin n → ℝ))
    (u : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → FrameClass X) : Prop where
  pos : 0 < N
  base : ∀ x ∈ doubleOn σ univ, ∀ q, N ≤ q → x.1.1 q = 0
  isOpen : IsOpen D
  mem_box : ∀ q ∈ D, (q.1.2, q.2) ∈ chartBox σ
  mem : ∀ x ∈ doubleOn σ univ, pointChart N x ∈ D
  smooth : IsSmoothAlongFibres π D
  foot_mem : ∀ q ∈ D, chartPoint (π q, q.2) ∈ doubleOn σ univ
  eq_self : ∀ q ∈ D, chartPoint q ∈ doubleOn σ univ → π q = q.1
  continuous : ContinuousOn u D
  classes : ∀ q ∈ D, pointClasses σ (chartPoint (π q, q.2)) = {u q}

variable {σ}

/-- A point of the chart is the chart of a point read back. -/
theorem chartPoint_pointChart {x : Point n a.len} (hx : ∀ q, N ≤ q → x.1.1 q = 0) :
    chartPoint (pointChart N x) = x := by
  rw [chartPoint, pointChart, simplexRetract_simplexCoords]
  exact inclPoint_projLinear hx

/-- The point of a chart varies continuously with it. -/
theorem continuous_chartPoint : Continuous (chartPoint (n := n) (N := N) (a := a)) :=
  (continuous_inclPoint N).comp
    (continuous_fst.prodMk (continuous_simplexRetract.comp continuous_snd))

/-- Collapsing a point and its chart agree. -/
theorem pointChart_collapsePoint (hN : 0 < N) (c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ)
    (x : Point n a.len) :
    pointChart N (collapsePoint c x) = collapseChart hN c (pointChart N x) := by
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) rfl) rfl
  show Function.update x.1.1 0 _ (i : ℕ) = Function.update (fun q : Fin N ↦ x.1.1 q) ⟨0, hN⟩ _ i
  simp only [Function.update_apply, Fin.ext_iff]
  rfl

/-- The doubles of the stratum next to the wall form a family of bordisms. -/
theorem IsClassConfig.isBordismFamilyOfDim_doubleOn (hk : k ≤ n) (hσ : IsClassConfig σ) :
    IsBordismFamilyOfDim (n - k) σ.family.intervals (doubleOn σ univ) := by
  have h : doubleOn σ univ = Excision.placePoint k ⁻¹' σ.family.total := Set.ext fun x ↦
    ⟨fun ⟨_, β, hβ⟩ ↦ σ.family.mem_total_of_mem_part hβ, fun hx ↦ ⟨trivial, (mem_iUnion.1 hx :)⟩⟩
  rw [h]
  refine Excision.IsTurnable.isBordismFamilyOfDim
    ⟨fun p hp ↦ ?_, fun w hw y hy hcoord ↦ ?_⟩ σ.family.isBordismFamily_total hk
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact ((hσ β).isTurnable k).standIn p hβ
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hw
    exact σ.family.mem_total_of_mem_part (((hσ β).isTurnable k).turn w hβ y hy hcoord)

variable (σ) in
/-- The class of frames at a point of the family over the standard point of the sphere. -/
def placeClass :
    {x : Point n a.len // Excision.placePoint k x ∈ σ.family.total} → FrameClass X :=
  fun x ↦ classPointBase (X := pointShape n k) (P := X.Frame (Fin.last k).succ) (B := FrameClass X)
    ⟨Quotient.mk _, continuous_quotient_mk'⟩
    (fun g _ ↦ Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)) (value σ ⟨_, x.2⟩)

/-- The class varies continuously. -/
theorem continuous_placeClass : Continuous (placeClass σ) :=
  (ContinuousMap.continuous _).comp <|
    (σ.str : TangentField _ σ.family.total).continuous_value.comp
      (((Excision.continuous_placePoint k).comp continuous_subtype_val).subtype_mk fun p ↦ p.2)

/-- **The classes over a point of a double** are the one of its value. -/
theorem IsClassConfig.pointClasses_eq_placeClass (hk : k ≤ n) (hσ : IsClassConfig σ) {β : Fin m}
    {x : Point n a.len} (hx : x ∈ classDouble σ β k) :
    pointClasses σ x = {placeClass σ ⟨x, σ.family.mem_total_of_mem_part hx⟩} := by
  obtain ⟨v, u, he⟩ := exists_classMk_eq
    (value σ ⟨Excision.placePoint k x, σ.family.mem_total_of_mem_part hx⟩)
  have hc : Excision.codim v = k := by
    rw [← classCodim_classMk v u, he, (hσ β).classCodim_place hx]
  have hfold : Excision.fold (k + 1 - k) (foldOne x).1.1 = Excision.fold (k + 1 - k) x.1.1 :=
    funext fun q ↦ by
      simp only [foldOne, Excision.fold, Nat.add_sub_cancel_left]
      split_ifs <;> simp
  have hlift : (foldOne x, (v, u)) ∈ liftStrata σ β :=
    ⟨_, hx, he.symm, by
      simp [foldOne, Excision.foldedCoord, Excision.placePoint, Excision.coordPart_placeCoord, hc]⟩
  refine Set.ext fun b ↦ ⟨?_, ?_⟩
  · rintro ⟨β', ⟨y, v', u'⟩, hl, hv', rfl, rfl⟩
    obtain ⟨hw', hval'⟩ := (hσ β').exists_place_of_mem_liftStrata hk hl hv'
    obtain rfl : β' = β := by
      by_contra hne
      exact Set.disjoint_left.1 (σ.family.disjoint hne) hw'
        ((hσ β).mem_classDouble_of_fold hk hx rfl rfl hfold)
    obtain ⟨hw, hval⟩ := (hσ β').exists_place_of_mem_liftStrata hk hlift hc
    show Quotient.mk _ u' = classPointBase _ _ (value σ ⟨_, _⟩)
    rw [← he, classPointBase_classMk]
    obtain ⟨g, -, hg⟩ := classMk_eq_classMk_iff.1 (hval.symm.trans hval')
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, hg⟩)
  · rintro rfl
    refine ⟨β, (foldOne x, (v, u)), hlift, hc, rfl, ?_⟩
    show Quotient.mk _ u = classPointBase _ _ (value σ ⟨_, _⟩)
    rw [← he, classPointBase_classMk]
    rfl

/-- **Double charts exist.** -/
theorem IsClassConfig.exists_doubleChart [Nonempty (X.Frame (Fin.last k).succ)] (hk : k < n)
    (hσ : IsClassConfig σ) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ D π u, IsDoubleChart (N := N) σ D π u := by
  classical
  obtain ⟨N₀, hN₀⟩ := (hσ.isBordismFamilyOfDim_doubleOn hk.le).exists_chart_le
  refine ⟨N₀ + 1, fun N hN ↦ ?_⟩
  obtain ⟨hzero, hfam⟩ := hN₀ N (by omega)
  obtain ⟨g, W, hg, -⟩ := Product.exists_normalDefect
    (Product.dotForm_self_pos (α := Fin N) (γ := Fin n)) (hfam.preimage continuous_simplexRetract)
  let D := W ∩ {q | (q.1.2, q.2) ∈ chartBox σ}
  let π := fun q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) ↦ q.1 - g q
  have hDo : IsOpen D :=
    hg.isOpen.inter (isOpen_chartBox.preimage (continuous_fst.snd.prodMk continuous_snd))
  have hπ : IsSmoothAlongFibres π D :=
    ((IsSmoothAlongFibres.of_contDiff (g := fun v : (Fin N → ℝ) × (Fin n → ℝ) ↦ v)
      contDiff_id).add ((hg.isSmoothAlongFibres.mono inter_subset_left).comp_left
        (-ContinuousLinearMap.id ℝ _))).congr hDo fun q _ ↦ sub_eq_add_neg _ _
  have hfoot : ∀ q ∈ D, chartPoint (π q, q.2) ∈ doubleOn σ univ := fun q hq ↦ hg.foot_mem q hq.1
  have htot : ∀ q ∈ D, Excision.placePoint k (chartPoint (π q, q.2)) ∈ σ.family.total :=
    fun q hq ↦ let ⟨_, _, hβ⟩ := hfoot q hq; σ.family.mem_total_of_mem_part hβ
  let u : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → FrameClass X := fun q ↦
    if h : Excision.placePoint k (chartPoint (π q, q.2)) ∈ σ.family.total
    then placeClass σ ⟨_, h⟩ else Quotient.mk _ (Classical.arbitrary _)
  refine ⟨D, π, u, by omega, hzero, hDo, fun q hq ↦ hq.2, fun x hx ↦ ?_, hπ, hfoot,
    fun q hq h ↦ ?_, ?_, fun q hq ↦ ?_⟩
  · refine ⟨hg.subset ?_, mem_chartBox ((hσ.isBordismFamilyOfDim_doubleOn hk.le).mem_box x hx)⟩
    show chartPoint (pointChart N x) ∈ doubleOn σ univ
    rwa [chartPoint_pointChart (hzero x hx)]
  · show q.1 - g q = q.1
    rw [hg.eq_zero q h, sub_zero]
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_placeClass.comp ((continuous_chartPoint.comp
      ((continuousOn_iff_continuous_domRestrict.1 hπ.continuousOn).prodMk
        (continuous_snd.comp continuous_subtype_val))).subtype_mk
          fun q : D ↦ htot q q.2)).congr fun q ↦ ?_
    simp only [Set.domRestrict_apply, Function.comp_apply, u]
    rw [dif_pos (htot q q.2)]
  · obtain ⟨-, β, hβ⟩ := hfoot q hq
    rw [hσ.pointClasses_eq_placeClass hk.le hβ]
    simp only [u]
    rw [dif_pos (htot q hq)]

namespace IsDoubleChart

variable {D : Set (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ))}
  {π : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)}
  {u : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) → FrameClass X}
  (h : IsDoubleChart σ D π u)
include h

/-- On the doubles the map gives the class over the point. -/
theorem pointClasses_eq {x : Point n a.len} (hx : x ∈ doubleOn σ univ) :
    pointClasses σ x = {u (pointChart N x)} := by
  have hxc := chartPoint_pointChart (h.base x hx)
  have hc := h.classes _ (h.mem x hx)
  rwa [h.eq_self _ (h.mem x hx) (hxc.symm ▸ hx), Prod.eta, hxc] at hc

/-- **On the doubles the map does not see collapsing.** -/
theorem apply_collapseChart (hk : k < n) (hσ : IsClassConfig σ) (hN : 0 < N)
    {c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ} (hc : IsWallWidth σ c) {x : Point n a.len}
    (hx : x ∈ doubleOn σ univ) :
    u (collapseChart hN c (pointChart N x)) = u (pointChart N x) := by
  obtain ⟨-, β, hβ⟩ := hx
  have hbox := (hσ.isBordismFamilyOfDim_doubleOn hk.le).mem_box x ⟨trivial, β, hβ⟩
  have h₁ := h.pointClasses_eq (x := collapsePoint c x)
    ⟨trivial, β, (hc.collapsePoint_mem hk.le hσ hbox β).2 hβ⟩
  rw [hc.pointClasses_collapsePoint hbox, h.pointClasses_eq ⟨trivial, β, hβ⟩,
    Set.singleton_eq_singleton_iff, pointChart_collapsePoint hN] at h₁
  exact h₁.symm

end IsDoubleChart

end CobordismSingularities.Collar
