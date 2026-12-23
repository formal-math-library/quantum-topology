import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Collar
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassDoubles
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetPoints
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowUnique
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent

/-!
# The classes over the points of the double next to the wall

Over the folded point of a point of the double next to the wall lies one class of a frame of
vectors and a frame of the deepest bundle, continuously; its vectors span the tangent space of
the double, and near the wall it is the class of the top stratum below with the radial vector.

## Main definitions

* `CobordismSingularities.Collar.IsLiftOver σ x v u`: a representative over the folded point.
* `CobordismSingularities.Collar.headFlip`: the reflection of the radial coordinate of the wall.

## Main results

* `IsLiftOver.exists_smul_eq`, `IsLiftOver.pointClasses_eq`: one class over each point.
* `IsLiftOver.eventually`: it varies continuously.
* `IsLiftOver.span_eq`: the vectors span the tangent spaces.
* `exists_isLiftOver_of_top`, `exists_ray`: the points near the wall.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (placePoint fold)
open CobordismSingularities.Structured.Excision (ConfigShape)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)

/-- `v` and `u` represent the class over the folded point of `x`, next to the wall. -/
def IsLiftOver (x : Point n a.len) (v : Excision.ConfigValue (pointShape n k))
    (u : X.Frame (Fin.last k).succ) : Prop :=
  Excision.codim v = k ∧ ∃ β, (foldOne x, (v, u)) ∈ liftStrata σ β

/-- The vector with the radial coordinate of the wall negated. -/
def headFlip (n : ℕ) : Ambient n →L[ℝ] Ambient n :=
  (ContinuousLinearMap.pi fun q : ℕ ↦
      if q = 0 then -((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) q).comp
          (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ)))
      else (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) q).comp
          (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))).prod
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))

/-- The negated coordinates. -/
theorem headFlip_apply (w : Ambient n) :
    headFlip n w = (fun q ↦ if q = 0 then -w.1 q else w.1 q, w.2) :=
  Prod.ext (funext fun q ↦ by by_cases h : q = 0 <;> simp [headFlip, h]) rfl

/-- Negating twice changes nothing. -/
theorem headFlip_headFlip (w : Ambient n) : headFlip n (headFlip n w) = w := by
  simp only [headFlip_apply]
  exact Prod.ext (funext fun q ↦ by by_cases h : q = 0 <;> simp [h]) rfl

/-- The folded point is its own. -/
theorem foldOne_foldOne {l : ℕ} (x : Point n l) : foldOne (foldOne x) = foldOne x :=
  Prod.ext (Prod.ext (funext fun p ↦ by simp only [foldOne, fold]; split_ifs <;> simp) rfl) rfl

/-- Folding is continuous. -/
theorem continuous_foldOne {l : ℕ} : Continuous (foldOne (n := n) (a := SimplexCategory.mk l)) := by
  refine ((continuous_pi fun p ↦ ?_).prodMk (continuous_snd.comp continuous_fst)).prodMk
    continuous_snd
  show Continuous fun x : Point n l ↦ if p < 1 then |x.1.1 p| else x.1.1 p
  split_ifs <;> fun_prop

/-- A point with negative radial coordinate folds to its reflection. -/
theorem foldOne_of_neg {x : Point n a.len} (h : x.1.1 0 < 0) :
    foldOne x = (headFlip n x.1, x.2) := by
  rw [headFlip_apply]
  refine Prod.ext (Prod.ext (funext fun p ↦ ?_) rfl) rfl
  simp only [foldOne, fold]
  by_cases hp : p = 0
  · subst hp; simp [abs_of_neg h]
  · simp [hp]

variable {σ}

/-- Over every point of the double next to the wall there is a representative. -/
theorem exists_isLiftOver (hσ : IsClassConfig σ) {Q : Set (Canon.TopologicalSimplex a.len)}
    {x : Point n a.len} (hx : x ∈ doubleOn σ Q) : ∃ v u, IsLiftOver σ x v u := by
  obtain ⟨β, hβ⟩ := hx.2
  obtain ⟨v, u, hz, hc⟩ := (hσ β).exists_mem_liftStrata hβ
  rw [show k + 1 - k = 1 by omega] at hz
  exact ⟨v, u, hc, β, hz⟩

variable {x : Point n a.len} {v v' : Excision.ConfigValue (pointShape n k)}
  {u u' : X.Frame (Fin.last k).succ}

/-- A point with a representative lies in the double, with its folded point. -/
theorem IsLiftOver.exists_part (hk : k < n) (hσ : IsClassConfig σ) (h : IsLiftOver σ x v u) :
    ∃ β, x ∈ classDouble σ β k ∧ ∃ hw : foldOne x ∈ classDouble σ β k,
      (foldOne x, (v, u)) ∈ liftStrata σ β ∧
      value σ ⟨placePoint k (foldOne x), σ.family.mem_total_of_mem_part hw⟩ = classMk v u := by
  obtain ⟨hc, β, hz⟩ := h
  obtain ⟨hw, hv⟩ := (hσ β).exists_place_of_mem_liftStrata hk.le hz hc
  refine ⟨β, (hσ β).mem_classDouble_of_fold hk.le hw rfl rfl ?_, hw, hz, hv⟩
  rw [show k + 1 - k = 1 by omega]
  funext p
  simp only [foldOne, fold]
  split_ifs <;> simp

/-- A point with a representative lies in the double over its parameter. -/
theorem IsLiftOver.mem_doubleOn (hk : k < n) (hσ : IsClassConfig σ) (h : IsLiftOver σ x v u)
    {Q : Set (Canon.TopologicalSimplex a.len)} (hx : x.2 ∈ Q) : x ∈ doubleOn σ Q :=
  let ⟨β, hβ, _⟩ := h.exists_part hk hσ
  ⟨hx, β, hβ⟩

/-- The parts of the doubles are disjoint. -/
theorem eq_of_mem_classDouble {β β' : Fin m} (h : x ∈ classDouble σ β k)
    (h' : x ∈ classDouble σ β' k) : β = β' := by
  by_contra hne
  exact Set.disjoint_left.1 (σ.family.disjoint hne) h h'

/-- **One class over each point.** -/
theorem IsLiftOver.exists_smul_eq (hk : k < n) (hσ : IsClassConfig σ) (h : IsLiftOver σ x v u)
    (h' : IsLiftOver σ x v' u') :
    ∃ g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ, pointRotate g v = v' ∧ g • u = u' := by
  obtain ⟨β, -, hw, -, hv⟩ := h.exists_part hk hσ
  obtain ⟨β', -, hw', -, hv'⟩ := h'.exists_part hk hσ
  exact classMk_eq_classMk_iff.1 (hv.symm.trans hv')

/-- The classes of frames over a point are that of any representative. -/
theorem IsLiftOver.pointClasses_eq (hk : k < n) (hσ : IsClassConfig σ) (h : IsLiftOver σ x v u) :
    pointClasses σ x = {Quotient.mk _ u} := by
  refine eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
  · obtain ⟨hc, β, hz⟩ := h
    exact ⟨β, _, hz, hc, rfl, rfl⟩
  · rintro _ ⟨β, z, hz, hc, he, rfl⟩
    have h' : IsLiftOver σ x z.2.1 z.2.2 := ⟨hc, β, by rw [← he]; exact hz⟩
    obtain ⟨g, -, hg⟩ := h.exists_smul_eq hk hσ h'
    exact Quotient.sound ⟨g, hg⟩

/-- The doubles of the links over a point are those of the class of any representative. -/
theorem IsLiftOver.mem_pointLink_iff (hk : k < n) (hσ : IsClassConfig σ)
    (h : IsLiftOver σ x v u) {j : Fin (k + 1)} {M : ℕ} {e : Fin M → ℝ} :
    e ∈ pointLink σ j M x ↔
      HigherBord.extendZero M e ∈ linkDoubleSet X j (Quotient.mk _ u) := by
  simp [pointLink, h.pointClasses_eq hk hσ]

/-- The folded point of the folded point has the same representatives. -/
theorem isLiftOver_foldOne : IsLiftOver σ (foldOne x) v u ↔ IsLiftOver σ x v u := by
  simp [IsLiftOver, foldOne_foldOne]

/-- The moved folded point with the moved representative is a moved lift. -/
theorem IsLiftOver.exists_mem_movedLift (h : IsLiftOver σ x v u) :
    ∃ β, ((((collarMove k (fold 1 x.1.1), x.1.2), x.2) : Point n a.len),
      (moveFrame k v.2, u)) ∈ movedLift σ β k :=
  let ⟨hc, β, hz⟩ := h
  ⟨β, _, hz, hc, rfl, rfl⟩

/-- **The class varies continuously.** -/
theorem IsLiftOver.eventually (hk : k < n) (hσ : IsClassConfig σ)
    {Q : Set (Canon.TopologicalSimplex a.len)} (h : IsLiftOver σ x v u)
    {W : Set (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hW : W ∈ 𝓝 (v, u)) :
    ∀ᶠ x' in 𝓝[doubleOn σ Q] x, ∃ v' u', IsLiftOver σ x' v' u' ∧ (v', u') ∈ W := by
  obtain ⟨β, -, hw, -, hv⟩ := h.exists_part hk hσ
  have hcv := (σ.str : TangentField _ σ.family.total).continuous_value
  have : ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
      (X.Frame (Fin.last k).succ) := ⟨X.continuous_smul (Fin.last k).succ⟩
  have hopen := (isOpenQuotientMap_classMk (X := pointShape n k)
    (P := X.Frame (Fin.last k).succ)).isOpenMap
  have hev : ∀ᶠ p in 𝓝 (⟨placePoint k (foldOne x), σ.family.mem_total_of_mem_part hw⟩ :
      σ.family.total), value σ p ∈ (fun y ↦ classMk y.1 y.2) '' W := by
    refine hcv.continuousAt.preimage_mem_nhds ?_
    show (fun y ↦ classMk y.1 y.2) '' W ∈ 𝓝 (value σ _)
    rw [hv]
    exact hopen.image_mem_nhds hW
  rw [nhds_subtype_eq_comap, eventually_comap] at hev
  have hc : Continuous fun x : Point n a.len ↦ placePoint k (foldOne x) :=
    (Excision.continuous_placePoint k).comp continuous_foldOne
  filter_upwards [(hc.continuousAt.eventually hev).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x' hx' hd
  obtain ⟨v₀, u₀, h₀⟩ := exists_isLiftOver hσ hd
  obtain ⟨β', -, hw', hz', hv'⟩ := h₀.exists_part hk hσ
  obtain ⟨⟨v', u'⟩, hmem, he⟩ := hx' ⟨_, σ.family.mem_total_of_mem_part hw'⟩ rfl
  obtain ⟨g, hg, hgu⟩ := classMk_eq_classMk_iff.1 (hv'.symm.trans he.symm)
  refine ⟨v', u', ⟨?_, β', ?_⟩, hmem⟩
  · show Excision.codim (v', u').1 = k
    rw [← hg, codim_pointRotate]
    exact h₀.1
  · obtain ⟨p, hp, hpv, hpe⟩ := hz'
    exact ⟨p, hp, hpv.trans (classMk_eq_classMk_iff.2 ⟨g, hg, hgu⟩), hpe.trans (by
      show _ = (((Excision.foldedCoord p.1.1 (v', u').1, p.1.2), p.2) : Point n a.len)
      rw [← hg, foldedCoord_pointRotate])⟩

/-- Near a point of a part the double next to the wall is that of the part. -/
theorem eventually_mem_classDouble_iff {β : Fin m} (hx : x ∈ classDouble σ β k) :
    ∀ᶠ x' in 𝓝 x, x' ∈ classDouble σ β k ↔ x' ∈ doubleOn σ univ := by
  have h := ((σ.family.isOpenPullback_part β) _ hx).2
  simp only [Canon.TopologicalSimplex.map_id] at h
  filter_upwards [(Excision.continuous_placePoint k).continuousAt.eventually h] with x' hx'
  refine ⟨fun h' ↦ ⟨trivial, β, h'⟩, fun ⟨_, β', h'⟩ ↦ ?_⟩
  exact hx'.2 (σ.family.mem_total_of_mem_part h')

/-- Over a parameter of `Q` the tangent space of the double is that of the part. -/
theorem verticalTangent_doubleOn {β : Fin m} {Q : Set (Canon.TopologicalSimplex a.len)}
    (hx : x ∈ classDouble σ β k) (hQ : x.2 ∈ Q) :
    verticalTangent (doubleOn σ Q) x = verticalTangent (classDouble σ β k) x := by
  unfold verticalTangent
  congr 1
  refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_))
  filter_upwards [(Continuous.prodMk_left x.2).continuousAt.eventually
    (eventually_mem_classDouble_iff hx)] with e he
  exact ⟨fun h ↦ he.2 ⟨trivial, h.2⟩, fun h ↦ ⟨hQ, (he.1 h).2⟩⟩

/-- The double next to the wall is symmetric in the radial coordinate. -/
theorem headFlip_mem_classDouble (hk : k < n) (hσ : IsClassConfig σ) {β : Fin m}
    (hx : x ∈ classDouble σ β k) : (headFlip n x.1, x.2) ∈ classDouble σ β k := by
  refine (hσ β).mem_classDouble_of_fold hk.le hx (by rw [headFlip_apply]) rfl ?_
  rw [headFlip_apply, show k + 1 - k = 1 by omega]
  funext p
  simp only [fold]
  by_cases hp : p = 0
  · subst hp; simp
  · simp [hp]

/-- **The vectors span the tangent space** at the folded point. -/
theorem IsLiftOver.span_eq (hk : k < n) (hσ : IsClassConfig σ) (h : IsLiftOver σ x v u)
    {Q : Set (Canon.TopologicalSimplex a.len)} (hQ : x.2 ∈ Q) :
    LinearIndependent ℝ (fun d : Fin (n - k) ↦ v.2 (d.castLE (Nat.sub_le n k))) ∧
      Submodule.span ℝ (range v.2) = verticalTangent (doubleOn σ Q) (foldOne x) := by
  have hc := h.1
  obtain ⟨β, -, hw, hz, -⟩ := h.exists_part hk hσ
  obtain ⟨hli, hd⟩ := (hσ β).frame_mem_liftStrata hk.le hz hc
  refine ⟨hli, ?_⟩
  rw [verticalTangent_doubleOn hw (show (foldOne x).2 ∈ Q from hQ)]
  refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun d ↦ (hd d).1)) ?_
  have hbord := (hσ β).isBordismFamilyOfDim_classDouble (j := k) hk.le
  obtain ⟨N, hN, hfam⟩ := hbord.exists_chart
  obtain ⟨hfr, hfin⟩ := finrank_verticalTangent_of_isFibrewiseSubmanifold hN hfam hw
  have := hfin
  calc verticalTangent (classDouble σ β k) (foldOne x)
      = Submodule.span ℝ (range fun d : Fin (n - k) ↦ v.2 (d.castLE (Nat.sub_le n k))) :=
        (Submodule.eq_of_le_of_finrank_le
          (Submodule.span_le.2 (range_subset_iff.2 fun d ↦ (hd _).1))
          (by rw [hfr, finrank_span_eq_card hli, Fintype.card_fin])).symm
    _ ≤ _ := Submodule.span_mono (range_subset_iff.2 fun d ↦ mem_range_self _)

/-- The tangent space at a point is that at its folded point, reflected where it is negative. -/
theorem verticalTangent_doubleOn_of_neg (hk : k < n) (hσ : IsClassConfig σ)
    {Q : Set (Canon.TopologicalSimplex a.len)} (hneg : x.1.1 0 < 0) :
    verticalTangent (doubleOn σ Q) x =
      (verticalTangent (doubleOn σ Q) (foldOne x)).map (headFlip n).toLinearMap := by
  have hfib : fibre (doubleOn σ Q) x.2 = headFlip n '' fibre (doubleOn σ Q) x.2 := by
    have hsub : ∀ e ∈ fibre (doubleOn σ Q) x.2, headFlip n e ∈ fibre (doubleOn σ Q) x.2 :=
      fun e ⟨hQ, β, hβ⟩ ↦ ⟨hQ, β, headFlip_mem_classDouble hk hσ (x := (e, x.2)) hβ⟩
    exact subset_antisymm (fun e he ↦ ⟨_, hsub e he, headFlip_headFlip e⟩)
      (image_subset_iff.2 hsub)
  rw [verticalTangent, verticalTangent, foldOne_of_neg hneg, Submodule.map_span,
    ContinuousLinearMap.coe_coe, ← tangentConeAt_image _ _ headFlip_headFlip, ← hfib,
    headFlip_headFlip]

/-- A lift of the top stratum is one of the stratum next to it, with the radial vector. -/
theorem exists_isLiftOver_of_top (hk : k < n) (hσ : IsClassConfig σ) {β : Fin m}
    {zS : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : zS ∈ liftStrata σ β) (hc : Excision.codim zS.2.1 = k + 1) :
    zS.1.1.1 0 = 0 ∧ ∃ v, IsLiftOver σ zS.1 v zS.2.2 ∧ v.2 = coneFrame k zS.2.1.2 := by
  have hcn : k + 1 ≤ n := hk
  obtain ⟨hw, -⟩ := (hσ β).exists_place_of_mem_liftStrata hcn hz hc
  have h0 : zS.1.1.1 0 = 0 :=
    (hσ β).classDouble_support hw fun h' ↦ h'.elim (fun h ↦ by omega) fun h ↦ by omega
  let v : Excision.ConfigValue (pointShape n k) :=
    (WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, ⟨le_rfl⟩⟩, coneFrame k zS.2.1.2)
  refine ⟨h0, v, ⟨rfl, β, ?_⟩, rfl⟩
  have hq₀ : timeParam zS.1 ∈ σ.family.intervals.box := by
    obtain ⟨N, hN⟩ := (hσ β).isBordismFamilyOfDim_classDouble (j := k + 1) hcn
    exact hN.mem_box _ hw
  obtain ⟨O, -, hmem, c, hc₀, hcol⟩ := (hσ β).collar (Fin.last k) _ hq₀
  rw [foldOne_of_nonneg h0.ge]
  refine (hcol (zS.1, (v, zS.2.2)) hmem le_rfl ?_).2
    ((mem_coneSet_pointShape_iff hk).2 ⟨rfl, (zS.1, zS.2.1), hz, hc, 0, le_rfl, ?_, rfl⟩)
  · show zS.1.1.1 (radialCoord (k + 1) k) < c
    rw [show radialCoord (k + 1) k = 0 from Nat.sub_self _, h0]
    exact hc₀
  · simp

/-- **The rays near the wall.** -/
theorem exists_ray (hk : k < n) (hσ : IsClassConfig σ)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ (x : Point n a.len) v u, timeParam x ∈ O →
      |x.1.1 0| < c → IsLiftOver σ x v u →
      let x₀ : Point n a.len := ((Function.update x.1.1 0 0, x.1.2), x.2)
      IsLiftOver σ x₀ v u ∧ ∃ β, ∃ vW : Excision.ConfigValue (pointShape n k),
        (x₀, (vW, u)) ∈ liftStrata σ β ∧ Excision.codim vW = k + 1 ∧
          v.2 = coneFrame k vW.2 := by
  classical
  choose O hO hmem c hc hcol using fun β ↦ (hσ β).collar (Fin.last k) q₀ hq₀
  refine ⟨⋂ β, O β, isOpen_iInter_of_finite hO, mem_iInter.2 hmem,
    Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c),
    (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hc, fun x v u hxO hxc ⟨hcv, β, hz⟩ ↦ ?_⟩
  have hlt : |x.1.1 0| < c β :=
    hxc.trans_le (Finset.inf'_le _ (Finset.mem_univ (some β)))
  have hrad : radialCoord (k + 1) k = 0 := Nat.sub_self _
  obtain ⟨-, zW, hzW, hcW, r, hr, h₁, h₂⟩ := (mem_coneSet_pointShape_iff hk).1
    ((hcol β (foldOne x, (v, u)) (mem_iInter.1 hxO β) hcv.le
      (by simpa [hrad, foldOne, fold] using hlt)).1 hz)
  obtain ⟨h0, v', ⟨hc', β', hz'⟩, hv'⟩ :=
    exists_isLiftOver_of_top hk hσ (zS := (zW.1, (zW.2, u))) hzW hcW
  have hx₀ : ((Function.update x.1.1 0 0, x.1.2), x.2) = zW.1 := by
    have hy : fold 1 x.1.1 = Pi.single 0 r + zW.1.1.1 :=
      congrArg (fun z : Point n a.len ↦ z.1.1) h₁
    refine Prod.ext (Prod.ext (funext fun p ↦ ?_) (congrArg (fun z : Point n a.len ↦ z.1.2) h₁ :))
      (congrArg Prod.snd h₁ :)
    by_cases hp : p = 0
    · subst hp; simpa using h0.symm
    · have := congrFun hy p
      simpa [fold, hp] using this
  have hv : v = v' := by
    refine Prod.ext ?_ (h₂.trans hv'.symm)
    obtain ⟨⟨j, y⟩, f⟩ := v
    obtain ⟨⟨j', y'⟩, f'⟩ := v'
    obtain rfl : j = j' := Fin.ext (hcv.trans hc'.symm)
    obtain rfl : y = y' := Subsingleton.elim (α := PLift _) _ _
    rfl
  show IsLiftOver σ ((Function.update x.1.1 0 0, x.1.2), x.2) v u ∧ _
  rw [hx₀, hv]
  exact ⟨⟨hc', β', hz'⟩, β, zW.2, hzW, hcW, hv'⟩

/-- The double and the vectors of the classes lie in finitely many coordinates. -/
theorem exists_baseBound (hk : k < n) (hσ : IsClassConfig σ) :
    ∃ N, 0 < N ∧ (∀ x ∈ doubleOn σ univ, ∀ q, N ≤ q → x.1.1 q = 0) ∧
      ∀ x v u, IsLiftOver σ x v u → ∀ (d : Fin n) q, N ≤ q → (v.2 d).1 q = 0 := by
  classical
  choose N hN hfam using fun β ↦
    ((hσ β).isBordismFamilyOfDim_classDouble (j := k) hk.le).exists_chart
  refine ⟨Finset.univ.sup N + 1, Nat.succ_pos _, fun x ⟨_, β, hβ⟩ q hq ↦ hN β x hβ q ?_,
    fun x v u h d q hq ↦ ?_⟩
  · exact (Finset.le_sup (Finset.mem_univ β)).trans (Nat.le_of_succ_le hq)
  · have hc := h.1
    obtain ⟨β, -, hw, hz, -⟩ := h.exists_part hk hσ
    refine Excision.verticalTangent_apply_eq_zero (q := q) (fun p hp ↦ hN β p hp q ?_) hw
      (((hσ β).frame_mem_liftStrata hk.le hz hc).2 d).1
    exact (Finset.le_sup (Finset.mem_univ β)).trans (Nat.le_of_succ_le hq)

end CobordismSingularities.Collar
