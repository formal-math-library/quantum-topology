import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetBands
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingData
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandTangent

/-!
# The bands of offsets read from an identification

Where the walls move with the small radial coordinates, offsets and lifts read from them commute
with these moves and with the projections to the deeper strata, the lifts without radial
component.  The offsets of the other points stay off the corners, uniformly near each point of the
double, so that one continuous width serves as the width of the bands.

## Main results

* `CobordismSingularities.Collar.IsLiftOver.exists_boxComb_eq`: the tangent vectors of a double.
* `CobordismSingularities.Collar.IsPointReading.exists_lift_eq`: the lift of any vector.
* `CobordismSingularities.Collar.IsPointReading.isBandWidthAt`: the bands at a point.
* `CobordismSingularities.Collar.IsPointReading.bands`: the continuous width of the bands.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData IsLinkFamily boxComb
  boxCombₗ boxFrame)
open CobordismSingularities.StrataSmoothing (radialIndex extendZero_slide extendZero_proj
  standardCoords_radial exists_radialCoord_eq radialCoord_lt)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-! ### Moves of a radial coordinate -/

/-- A move sets one entry. -/
theorem linkStrataCoords_slide {k R : ℕ} (h : k ≤ R) (i : Fin k) (t : ℝ) (e : Fin R → ℝ) :
    (linkStrataCoords h).slide i t e = Function.update e (radialIndex h i) t := by
  funext p
  rw [StrataSmoothing.StrataCoords.slide, standardCoords_radial]
  show e p + (t - e (radialIndex h i)) • (Pi.single (radialIndex h i) (1 : ℝ) : Fin R → ℝ) p = _
  by_cases hp : p = radialIndex h i
  · subst hp
    simp
  · simp [hp]

/-- The radial coordinates have different indices. -/
theorem radialIndex_injective {k R : ℕ} (h : k ≤ R) :
    Function.Injective (radialIndex h : Fin k → Fin R) := fun i i' hi ↦ by
  have h' : radialCoord k i = radialCoord k i' := congrArg Fin.val hi
  have := i.isLt
  have := i'.isLt
  unfold radialCoord at h'
  exact Fin.ext (by omega)

/-- A move after a reflection. -/
theorem linkStrataCoords_slide_flip {k R : ℕ} (h : k ≤ R) (i i₁ : Fin k) (t : ℝ) (e : Fin R → ℝ) :
    (linkStrataCoords h).slide i t ((linkStrataCoords h).flip i₁ e) =
      if i₁ = i then (linkStrataCoords h).slide i t e
      else (linkStrataCoords h).flip i₁ ((linkStrataCoords h).slide i t e) := by
  simp only [linkStrataCoords_slide, linkStrataCoords_flip]
  split_ifs with hi
  · subst hi
    rw [Function.update_idem]
  · have hne := (radialIndex_injective h).ne hi
    rw [Function.update_of_ne hne, Function.update_comm hne]

/-- A move to a negative value is the reflection of one to a positive value. -/
theorem linkStrataCoords_slide_neg {k R : ℕ} (h : k ≤ R) (i : Fin k) (t : ℝ) (e : Fin R → ℝ) :
    (linkStrataCoords h).slide i (-t) e =
      (linkStrataCoords h).flip i ((linkStrataCoords h).slide i t e) := by
  simp [linkStrataCoords_slide, linkStrataCoords_flip]

/-- A vector without radial component is kept by the reflection. -/
theorem linkStrataCoords_flip_of_radial {k R : ℕ} (h : k ≤ R) {i : Fin k} {e : Fin R → ℝ}
    (he : (linkStrataCoords h).radial i e = 0) : (linkStrataCoords h).flip i e = e := by
  rw [StrataSmoothing.StrataCoords.flip_apply, he, mul_zero, zero_smul, sub_zero]

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}
  {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {hM : k ≤ M} {hr : k ≤ r}
  {x : Point n a.len} {v : Excision.ConfigValue (pointShape n k)}
  {u : X.Frame (Fin.last k).succ} {j : Fin (k + 1)}

/-- A property kept by the reflections holds on the double once it holds on the orthant. -/
theorem pointLink_induction (hu : pointClasses σ x = {Quotient.mk _ u}) (hM : k ≤ M)
    {P : (Fin M → ℝ) → Prop}
    (hflip : ∀ y ∈ pointLink σ j M x, P y → ∀ i₁ : Fin k, j ≤ i₁.castSucc →
      P ((linkStrataCoords hM).flip i₁ y))
    (horth : ∀ y ∈ pointLink σ j M x,
      (∀ i₁ : Fin k, j ≤ i₁.castSucc → 0 ≤ (linkStrataCoords hM).radial i₁ y) → P y)
    {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) : P e := by
  let e₀ : Fin M → ℝ := fun p ↦ if (p : ℕ) < k - j then |e p| else e p
  have hfold : fold (k - (j : ℕ)) (extendZero M e) = fold (k - (j : ℕ)) (extendZero M e₀) := by
    rw [fold_extendZero, fold_extendZero]
    congr 1
    funext p
    simp only [e₀]
    split_ifs <;> simp
  have he₀ : e₀ ∈ pointLink σ j M x := mem_pointLink_of_fold_eq hu he hfold.symm
  have hpos : ∀ i₁ : Fin k, j ≤ i₁.castSucc → 0 ≤ (linkStrataCoords hM).radial i₁ e₀ := by
    intro i₁ hi₁
    rw [standardCoords_radial]
    simp only [e₀]
    rw [if_pos (show ((radialIndex hM i₁ : Fin M) : ℕ) < k - j from radialCoord_lt hi₁)]
    exact abs_nonneg _
  refine (induction_sign (P := fun y ↦ y ∈ pointLink σ j M x ∧ P y) ?_
    ⟨he₀, horth e₀ he₀ hpos⟩ hfold).2
  rintro y ⟨hy, hPy⟩ p hp
  obtain ⟨i₁, hi₁, hp'⟩ := exists_radialCoord_eq hp
  rw [show p = radialIndex hM i₁ from Fin.ext hp'.symm, ← linkStrataCoords_flip hM i₁ y]
  exact ⟨flip_mem_pointLink hu hM hi₁ hy, hflip y hy hPy i₁ hi₁⟩

/-- The tangent vectors at a folded point are combinations of a frame with the box. -/
theorem IsLiftOver.exists_boxComb_eq (hk : k < n) (hσ : IsClassConfig σ)
    (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q) (hf : foldOne x = x) {t : Ambient n}
    (ht : t ∈ verticalTangent (doubleOn σ Q) x) :
    ∃ b : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → b d = 0) ∧ boxComb (k + 1) v.2 b = t := by
  obtain ⟨β, -, -, hz, -⟩ := hl.exists_part hk hσ
  let W : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {b | ∀ d : Fin n, (d : ℕ) < k → b d = 0}
      add_mem' := fun ha hb d hd ↦ by simp [ha d hd, hb d hd]
      zero_mem' := fun d _ ↦ rfl
      smul_mem' := fun c b hb d hd ↦ by simp [hb d hd] }
  refine (show Submodule.span ℝ (range v.2) ≤ W.map (boxCombₗ (k + 1) v.2) from
    Submodule.span_le.2 (range_subset_iff.2 fun d ↦ ?_)) ?_
  · rcases lt_or_ge (d : ℕ) (n - k) with hd | hd
    · have hsingle : ∀ d' : Fin n, k ≤ (d' : ℕ) → boxFrame (k + 1) v.2 d' = v.2 d →
          v.2 d ∈ W.map (boxCombₗ (k + 1) v.2) := fun d' hd' hv ↦
        ⟨Pi.single d' 1, fun d'' hd'' ↦
          Pi.single_eq_of_ne (fun h ↦ by rw [h] at hd''; omega) _, by
          show boxComb (k + 1) v.2 _ = _
          simp [boxComb, Pi.single_apply, hv]⟩
      rcases Nat.lt_or_ge ((d : ℕ) + 1) (n - k) with hd' | hd'
      · refine hsingle ⟨d + (k + 1), by omega⟩ (show k ≤ (d : ℕ) + (k + 1) by omega) ?_
        rw [boxFrame, if_pos (show k + 1 ≤ (d : ℕ) + (k + 1) by omega)]
        exact congrArg v.2 (Fin.ext (Nat.add_sub_cancel _ _))
      · refine hsingle ⟨k, hk⟩ le_rfl ?_
        rw [boxFrame, if_neg (show ¬k + 1 ≤ k by omega), dif_pos rfl]
        exact congrArg v.2 (Fin.ext (show n - (k + 1) = d by omega))
    · rw [(((hσ β).frame_mem_liftStrata hk.le hz hl.1).2 d).2 hd]
      exact Submodule.zero_mem _
  · rw [(hl.span_eq hk hσ hQ).2, hf]
    exact ht

/-- Any vector is a combination of a frame with the box up to a vector orthogonal to the tangent
vectors at a folded point. -/
theorem IsLiftOver.exists_orth_eq (hk : k < n) (hσ : IsClassConfig σ)
    (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q) (hf : foldOne x = x)
    (w : (Fin N → ℝ) × (Fin n → ℝ)) :
    ∃ b : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → b d = 0) ∧
      ∀ s ∈ verticalTangent (doubleOn σ Q) x, Product.dotForm (Fin N) (Fin n)
        (w - projLinear n N (boxComb (k + 1) v.2 b)) (projLinear n N s) = 0 := by
  let S := (verticalTangent (doubleOn σ Q) x).map (projLinear n N).toLinearMap
  let T : S →ₗ[ℝ] Module.Dual ℝ S :=
    LinearMap.mk₂ ℝ (fun p q : S ↦ Product.dotForm (Fin N) (Fin n) (p : _ × _) (q : _ × _))
      (fun p p' q ↦ by simp) (fun c p q ↦ by simp) (fun p q q' ↦ by simp) fun c p q ↦ by simp
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun p hp ↦ Subtype.ext ?_
    by_contra hne
    exact (Product.dotForm_self_pos _ hne).ne' (DFunLike.congr_fun hp p)
  obtain ⟨⟨p, t, ht, rfl⟩, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hT
      ((Product.dotForm (Fin N) (Fin n) w).toLinearMap.comp S.subtype)
  obtain ⟨b, hb, rfl⟩ := hl.exists_boxComb_eq hk hσ hQ hf ht
  refine ⟨b, hb, fun s hs ↦ ?_⟩
  have := DFunLike.congr_fun hp
    ⟨_, Submodule.mem_map_of_mem (f := (projLinear n N).toLinearMap) hs⟩
  simp only [map_sub, sub_apply]
  exact sub_eq_zero.2 this.symm

variable (H : IsPointReading σ ω Q ι h hM hr) (hω : IsIdentificationOn σ ω Q) (hk : k < n)
  (hσ : IsClassConfig σ) (hX : IsLinkData X)

/-! ### Values at the points of a link -/

include H

/-- The offset of a point of a link is that of any of its walls. -/
theorem IsPointReading.offset_eq (hω : IsIdentificationOn σ ω Q) (hk : k < n)
    (hσ : IsClassConfig σ) (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q) {e : Fin M → ℝ} {rep}
    (he : (extendZero M e, rep) ∈ X.link (Fin.last k) u j) {U : Ambient n}
    {o : (ℕ → ℝ) × (ℕ → ℝ)} (hw : ((extendZero M e, U), o) ∈ pointWalls ω x u j) :
    ι j x e = linkRead k r o.1 := by
  obtain ⟨pt, V, hw₀⟩ := hω.exists_pointWall hl hQ he (Submodule.zero_mem _)
  have h0 : (0 : Ambient n) = (extendZero M (0 : Fin M → ℝ), (0 : Fin n → ℝ)) :=
    Prod.ext (funext fun p ↦ by simp [extendZero]) rfl
  rw [hω.pointWall_point_eq hl hQ hw hw₀]
  exact ((H.offset j x (hl.mem_doubleOn hk hσ hQ)).2.2.2 v u hl e 0 _ (h0 ▸ hw₀)).1

/-- **The lift of any vector** is that of a combination of a frame with the box. -/
theorem IsPointReading.exists_lift_eq (hk : k < n) (hσ : IsClassConfig σ)
    (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q) (hf : foldOne x = x)
    (w : (Fin N → ℝ) × (Fin n → ℝ)) :
    ∃ b : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → b d = 0) ∧
      ∀ (j : Fin (k + 1)), ∀ y ∈ offsetImages σ Q ι j, y.1 = x →
        h j y w = h j y (projLinear n N (boxComb (k + 1) v.2 b)) := by
  obtain ⟨b, hb, horth⟩ := hl.exists_orth_eq hk hσ hQ hf w
  refine ⟨b, hb, fun j y hy hyx ↦ ?_⟩
  have h0 : h j y (w - projLinear n N (boxComb (k + 1) v.2 b)) = 0 :=
    H.lift_zero j y hy _ (by rw [hyx]; exact horth)
  rwa [map_sub, sub_eq_zero] at h0

/-! ### The bands -/

include hω hk hσ hX

/-- In the orthant over a folded point: the bands. -/
theorem IsPointReading.band_of_nonneg (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q)
    (hf : foldOne x = x) {c : ℝ} (hs : HasSlides ω x u c) {i : Fin k} (hji : j ≤ i.castSucc)
    {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x)
    (hpos : ∀ i₁ : Fin k, j ≤ i₁.castSucc → 0 ≤ (linkStrataCoords hM).radial i₁ e)
    (hlt : |(linkStrataCoords hM).radial i e| < c) :
    (linkStrataCoords hM).proj i.succ e ∈ pointLink σ i.succ M x ∧
    ι i.succ x ((linkStrataCoords hM).proj i.succ e) =
      (linkStrataCoords hr).proj i.succ (ι j x e) ∧
    (∀ b : ℝ, |b| < c → (linkStrataCoords hM).slide i b e ∈ pointLink σ j M x ∧
      ι j x ((linkStrataCoords hM).slide i b e) = (linkStrataCoords hr).slide i b (ι j x e) ∧
      h j (x, (linkStrataCoords hr).slide i b (ι j x e)) = h j (x, ι j x e)) ∧
    ∀ w, (linkStrataCoords hr).radial i (h j (x, ι j x e) w) = 0 ∧
      (linkStrataCoords hr).proj i.succ (h j (x, ι j x e) w) =
        h i.succ (x, (linkStrataCoords hr).proj i.succ (ι j x e)) w := by
  set BM := linkStrataCoords (k := k) hM
  set BR := linkStrataCoords (k := k) hr
  have hd := hl.mem_doubleOn hk hσ hQ
  have hu := hl.pointClasses_eq hk hσ
  have hnot : ¬ i.succ ≤ i.castSucc := by
    rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
  have hrad0 : ∀ {R : ℕ} (hR : k ≤ R) (y : Fin R → ℝ),
      extendZero R y (radialCoord k i) = (linkStrataCoords hR).radial i y := fun hR y ↦ by
    rw [StrataSmoothing.extendZero_radialCoord hR, standardCoords_radial]
  obtain ⟨rep, hrep⟩ := exists_link_of_nonneg hu hM he hpos
  have he0 : 0 ≤ BM.radial i e := hpos i hji
  rw [abs_of_nonneg he0] at hlt
  have hc : (0 : ℝ) < c := he0.trans_lt hlt
  have hec : extendZero M e (radialCoord k i) < c := by rwa [hrad0]
  -- the points with the coordinate moved
  have hlink : ∀ t, 0 ≤ t → t < c →
      ∃ rep', (extendZero M (BM.slide i t e), rep') ∈ X.link (Fin.last k) u j := fun t ht htc ↦ by
    rw [extendZero_slide hM]
    exact (hω.update_pointWall hl hQ hX hs hji hrep hec ht htc).1
  have hmem : ∀ t, 0 ≤ t → t < c → BM.slide i t e ∈ pointLink σ j M x := fun t ht htc ↦ by
    obtain ⟨rep', hrep'⟩ := hlink t ht htc
    exact (hl.mem_pointLink_iff hk hσ).2 (mem_linkDoubleSet_of_mem hX hrep')
  have hoff : ∀ t, 0 ≤ t → t < c → ι j x (BM.slide i t e) = BR.slide i t (ι j x e) ∧
      BR.radial i (ι j x e) = BM.radial i e := fun t ht htc ↦ by
    obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep (Submodule.zero_mem _)
    obtain ⟨rep', hrep'⟩ := hlink t ht htc
    obtain ⟨pt', V', hw'⟩ := hω.exists_pointWall hl hQ hrep' (Submodule.zero_mem _)
    obtain ⟨h₁, h₂⟩ := (hω.update_pointWall hl hQ hX hs hji hrep hec ht htc).2 _ _ hw
    have h₃ := h₂ _ _ (extendZero_slide hM _ i t e ▸ hw')
    rw [H.offset_eq hω hk hσ hl hQ hrep' hw', H.offset_eq hω hk hσ hl hQ hrep hw]
    refine ⟨funext fun p ↦ ?_, ?_⟩
    · rw [linkStrataCoords_slide]
      simp only [linkRead, h₃]
      by_cases hp : p = radialIndex hr i
      · subst hp
        simp [radialIndex]
      · rw [Function.update_of_ne
          (show (p : ℕ) ≠ radialCoord k i from fun h' ↦ hp (Fin.ext h')), Function.update_of_ne hp]
        rfl
    · rw [standardCoords_radial, ← hrad0 hM]
      exact h₁
  -- the point of the deeper stratum and the corner
  obtain ⟨rep₀, hrep₀⟩ := hlink 0 le_rfl hc
  set e₀ := BM.slide i 0 e
  have h0 : extendZero M e₀ (radialCoord k i) = 0 := by
    rw [extendZero_slide hM, Function.update_self]
  have hcol : InCollar u i j c (extendZero M e₀) :=
    hs.1 i j hji _ rep₀ hrep₀ (h0.symm ▸ hc)
  obtain ⟨r₁, hr₁, -⟩ := hcol.corner
  have hind : (stratumCoords k ((i : ℕ) + 1)).indicator (extendZero M e₀) =
      extendZero M (BM.proj i.succ e) := by
    rw [extendZero_slide hM, extendZero_proj hM _ i.succ fun p hp ↦ hp.elim, Fin.val_succ]
    funext p
    by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
    · have hne : p ≠ radialCoord k i := fun h' ↦
        Extend.radialCoord_notMem_stratumCoords i.isLt (h' ▸ hp)
      simp [hp, hne]
    · simp [hp]
  rw [hind] at hr₁
  have hpmem : BM.proj i.succ e ∈ pointLink σ i.succ M x :=
    (hl.mem_pointLink_iff hk hσ).2 (mem_linkDoubleSet_of_mem hX hr₁)
  have hι₀ : BR.proj i.succ (ι j x e₀) = BR.proj i.succ (ι j x e) := by
    rw [(hoff 0 le_rfl hc).1, BR.proj_slide, if_neg hnot]
  -- one combination of a frame with the box
  have key : ∀ b : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → b d = 0) →
      let V := projLinear n N (boxComb (k + 1) v.2 b)
      ι i.succ x (BM.proj i.succ e) = BR.proj i.succ (ι j x e) ∧
      BR.radial i (h j (x, ι j x e) V) = 0 ∧
      BR.proj i.succ (h j (x, ι j x e) V) = h i.succ (x, ι i.succ x (BM.proj i.succ e)) V ∧
      ∀ t, 0 ≤ t → t < c → h j (x, BR.slide i t (ι j x e)) V = h j (x, ι j x e) V := by
    intro b hb V
    obtain ⟨pt, W, hw⟩ := hω.exists_pointWall hl hQ hrep₀ (hX.exists_mem_span hrep₀ b hb)
    obtain ⟨pt₁, W₁, hw₁⟩ := hω.exists_pointWall hl hQ hr₁ (hX.exists_mem_span hr₁ b hb)
    obtain ⟨hW0, hcoords⟩ :=
      hω.corner_pointWall hl hQ hcol h0 hb hw (hind.symm ▸ hw₁)
    have hback : ∀ q : ℕ → ℝ, linkBack k (linkEmb (k + 1) k q) = q := fun q ↦
      funext fun p ↦ linkEmb_apply_linkCoord k.le_succ q p
    simp only [hback] at hW0 hcoords
    have hlift₀ : h j (x, ι j x e₀) V = linkRead k r (linkEmb (k + 1) k W) := by
      simpa only [hf] using H.lift j x v u hl hQ e₀ b _ hw
    have hlift₁ : h i.succ (x, ι i.succ x (BM.proj i.succ e)) V =
        linkRead k r (linkEmb (k + 1) k W₁) := by
      simpa only [hf] using H.lift i.succ x v u hl hQ _ b _ hw₁
    have hsup := (hω.pointWall_support hl hQ (j := i.succ) hw₁).2.2.1
    simp only [hback, Fin.val_succ] at hsup
    have hproj : ∀ q q₁ : ℕ → ℝ, (∀ p ∈ stratumCoords k ((i : ℕ) + 1), q p = q₁ p) →
        (∀ p, p ∉ stratumCoords k ((i : ℕ) + 1) → q₁ p = 0) →
        BR.proj i.succ (linkRead k r (linkEmb (k + 1) k q)) =
          linkRead k r (linkEmb (k + 1) k q₁) := by
      intro q q₁ h₁ h₂
      funext p
      show StrataSmoothing.coordinateProjections r k ∅ i.succ _ p = _
      simp only [StrataSmoothing.coordinateProjections_apply, Fin.val_succ, linkRead, hback]
      split_ifs with hp
      exacts [h₁ _ hp.1, (h₂ _ fun h' ↦ hp ⟨h', notMem_empty _⟩).symm]
    have hshift : ∀ t, 0 ≤ t → t < c → h j (x, BR.slide i t (ι j x e)) V = h j (x, ι j x e₀) V := by
      intro t ht htc
      rw [← (hoff t ht htc).1, hlift₀]
      have hwt := hs.2 i j hji _ _ pt W hw h0 t 0 ht htc
      rw [show (Pi.single (radialCoord k i) t + extendZero M e₀ : ℕ → ℝ) =
        extendZero M (BM.slide i t e) from funext fun p ↦ by
          simp only [e₀, BM, extendZero_slide hM]
          by_cases hp : p = radialCoord k i
          · subst hp; simp
          · simp [hp], Pi.single_zero, zero_add, show
        ((0 : ℕ → ℝ), (0 : Fin n → ℝ)) + ((0 : ℕ → ℝ), b) = ((0 : ℕ → ℝ), b) from zero_add _]
        at hwt
      simpa only [hf] using H.lift j x v u hl hQ _ b _ hwt
    have hself : h j (x, ι j x e) V = h j (x, ι j x e₀) V := by
      rw [← hshift _ he0 hlt, ← (hoff _ he0 hlt).2]
      simp [StrataSmoothing.StrataCoords.slide]
    refine ⟨?_, ?_, ?_, fun t ht htc ↦ (hshift t ht htc).trans hself.symm⟩
    · rw [← hι₀, H.offset_eq hω hk hσ hl hQ hrep₀ hw, H.offset_eq hω hk hσ hl hQ hr₁ hw₁]
      exact (hproj _ _ (fun p hp ↦ (hcoords p hp).1) fun p hp ↦ (hsup p hp).1).symm
    · rw [hself, hlift₀, standardCoords_radial]
      simp only [linkRead, hback]
      exact hW0
    · rw [hself, hlift₀, hlift₁]
      exact hproj _ _ (fun p hp ↦ (hcoords p hp).2) fun p hp ↦ (hsup p hp).2
  have hy : ∀ y ∈ pointLink σ j M x, (x, ι j x y) ∈ offsetImages σ Q ι j :=
    fun y hy ↦ ⟨hd, y, hy, rfl⟩
  have hy₁ : (x, ι i.succ x (BM.proj i.succ e)) ∈ offsetImages σ Q ι i.succ :=
    ⟨hd, _, hpmem, rfl⟩
  have hι₁ : ι i.succ x (BM.proj i.succ e) = BR.proj i.succ (ι j x e) :=
    (key 0 fun _ _ ↦ rfl).1
  have hrad : ∀ w, BR.radial i (h j (x, ι j x e) w) = 0 ∧
      BR.proj i.succ (h j (x, ι j x e) w) = h i.succ (x, BR.proj i.succ (ι j x e)) w ∧
      ∀ t, 0 ≤ t → t < c → h j (x, BR.slide i t (ι j x e)) w = h j (x, ι j x e) w := by
    intro w
    obtain ⟨b, hb, heq⟩ := H.exists_lift_eq hk hσ hl hQ hf w
    obtain ⟨-, hA, hB, hC⟩ := key b hb
    rw [heq j _ (hy e he) rfl]
    refine ⟨hA, ?_, fun t ht htc ↦ ?_⟩
    · rw [hB, ← hι₁, heq i.succ _ hy₁ rfl]
    · rw [← hC t ht htc, ← (hoff t ht htc).1, heq j _ (hy _ (hmem t ht htc)) rfl]
  refine ⟨hpmem, hι₁, fun b hb ↦ ?_, fun w ↦ ⟨(hrad w).1, (hrad w).2.1⟩⟩
  rcases le_or_gt 0 b with hb0 | hb0
  · rw [abs_of_nonneg hb0] at hb
    exact ⟨hmem b hb0 hb, (hoff b hb0 hb).1,
      ContinuousLinearMap.ext fun w ↦ (hrad w).2.2 b hb0 hb⟩
  · rw [abs_of_neg hb0] at hb
    have hb' : 0 ≤ -b := by linarith
    have eM : ∀ y, BM.slide i b y = BM.flip i (BM.slide i (-b) y) := fun y ↦ by
      rw [← linkStrataCoords_slide_neg hM, neg_neg]
    have eR : ∀ y, BR.slide i b y = BR.flip i (BR.slide i (-b) y) := fun y ↦ by
      rw [← linkStrataCoords_slide_neg hr, neg_neg]
    rw [eM, eR]
    refine ⟨flip_mem_pointLink hu hM hji (hmem _ hb' hb), ?_, ?_⟩
    · rw [(H.offset j x hd).2.2.1 i hji, (hoff _ hb' hb).1]
    · refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [← (hoff _ hb' hb).1, H.lift_flip i j hji x hd _ (hmem _ hb' hb), (hoff _ hb' hb).1,
        (hrad w).2.2 _ hb' hb, linkStrataCoords_flip_of_radial hr (hrad w).1]

/-- Over a folded point: the bands. -/
theorem IsPointReading.isBandWidthAt_of_folded (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q)
    (hf : foldOne x = x) {c : ℝ} (hs : HasSlides ω x u c) :
    IsBandWidthAt σ ι h hM hr x c := by
  intro i j hji e he
  set BM := linkStrataCoords (k := k) hM
  set BR := linkStrataCoords (k := k) hr
  have hd := hl.mem_doubleOn hk hσ hQ
  have hu := hl.pointClasses_eq hk hσ
  refine pointLink_induction hu hM (P := fun y ↦ |BM.radial i y| < c → _) ?_
    (fun y hy hpos ↦ H.band_of_nonneg hω hk hσ hX hl hQ hf hs hji hy hpos) he
  intro y hy hP i₁ hi₁ hlt
  have habs : |BM.radial i (BM.flip i₁ y)| = |BM.radial i y| :=
    (sq_eq_sq_iff_abs_eq_abs _ _).1 (BM.radial_flip_sq i i₁ y)
  obtain ⟨hpmem, hι₁, hslide, hlift⟩ := hP (habs ▸ hlt)
  have hflip : ι j x (BM.flip i₁ y) = BR.flip i₁ (ι j x y) := (H.offset j x hd).2.2.1 i₁ hi₁ y
  have hh : ∀ w, h j (x, BR.flip i₁ (ι j x y)) w = BR.flip i₁ (h j (x, ι j x y) w) :=
    H.lift_flip i₁ j hi₁ x hd y hy
  rw [hflip]
  refine ⟨?_, ?_, fun b hb ↦ ?_, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [BM.proj_flip]
    by_cases h₁ : i.succ ≤ i₁.castSucc
    · exact flip_mem_pointLink hu hM h₁ hpmem
    · rwa [BM.flip_proj_of_not_le h₁]
  · rw [BM.proj_flip, BR.proj_flip, ← hι₁]
    by_cases h₁ : i.succ ≤ i₁.castSucc
    · exact (H.offset i.succ x hd).2.2.1 i₁ h₁ _
    · rw [BM.flip_proj_of_not_le h₁, hι₁, BR.flip_proj_of_not_le h₁]
  · obtain ⟨hm, hι, hh'⟩ := hslide b hb
    rw [linkStrataCoords_slide_flip hM, linkStrataCoords_slide_flip hr]
    split_ifs with h₁
    · subst h₁
      refine ⟨hm, hι, ContinuousLinearMap.ext fun w ↦ ?_⟩
      rw [hh' , hh, linkStrataCoords_flip_of_radial hr (hlift w).1]
    · refine ⟨flip_mem_pointLink hu hM hi₁ hm, ?_, ContinuousLinearMap.ext fun w ↦ ?_⟩
      · rw [(H.offset j x hd).2.2.1 i₁ hi₁, hι]
      · rw [← hι, H.lift_flip i₁ j hi₁ x hd _ hm, hι, hh', hh]
  · rw [hh, ← sq_eq_zero_iff, BR.radial_flip_sq, (hlift w).1]
    norm_num
  · rw [hh, BR.proj_flip, BR.proj_flip, (hlift w).2]
    by_cases h₁ : i.succ ≤ i₁.castSucc
    · rw [← hι₁, H.lift_flip i₁ i.succ h₁ x hd _ hpmem]
    · rw [BR.flip_proj_of_not_le h₁, ← (hlift w).2, BR.flip_proj_of_not_le h₁]

/-- **The bands at a point.** -/
theorem IsPointReading.isBandWidthAt (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q) {c : ℝ}
    (hs : HasSlides ω x u c) : IsBandWidthAt σ ι h hM hr x c := by
  intro i j hji e he hlt
  have hd := hl.mem_doubleOn hk hσ hQ
  have hs' : HasSlides ω (foldOne x) u c := by
    have hp : pointWalls ω (foldOne x) u = pointWalls ω x u := by
      show ω ((collarMove k (fold 1 (foldOne x).1.1), _), _) u = _
      rw [show fold 1 (foldOne x).1.1 = fold 1 x.1.1 from
        congrArg (fun z : Point n a.len ↦ z.1.1) (foldOne_foldOne x)]
      rfl
    simpa only [HasSlides, hp] using hs
  have hlink : ∀ j, pointLink σ j M (foldOne x) = pointLink σ j M x := fun j ↦ by
    simp [pointLink, hl.pointClasses_eq hk hσ,
      (isLiftOver_foldOne.2 hl).pointClasses_eq hk hσ]
  obtain ⟨hpmem, hι, hslide, hlift⟩ := H.isBandWidthAt_of_folded hω hk hσ hX
    (isLiftOver_foldOne.2 hl) hQ (foldOne_foldOne x) hs' i j hji e (by rwa [hlink]) hlt
  rw [hlink] at hpmem
  simp only [← (H.offset _ x hd).1] at hι hslide hlift
  have hh : ∀ (j : Fin (k + 1)), ∀ y ∈ pointLink σ j M x, ∀ w,
      h j (x, ι j x y) w = h j (foldOne x, ι j x y)
        (fun q ↦ if (q : ℕ) = 0 ∧ x.1.1 0 < 0 then -w.1 q else w.1 q, w.2) :=
    fun j y hy w ↦ H.lift_fold j (x, ι j x y) ⟨hd, y, hy, rfl⟩ w
  refine ⟨hpmem, hι, fun b hb ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨hm, hι', hh'⟩ := hslide b hb
    rw [hlink] at hm
    refine ⟨hm, hι', ContinuousLinearMap.ext fun w ↦ ?_⟩
    rw [← hι', hh j _ hm, hι', hh', hh j e he]
  · rw [hh j e he, ← hι, hh i.succ _ hpmem, hι]
    exact hlift _

omit hX in
/-- A point off a corner has its offset off the corner. -/
theorem IsPointReading.radial_ne_zero (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q) {i : Fin k}
    (hji : j ≤ i.castSucc) {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x)
    (hne : (linkStrataCoords hM).radial i e ≠ 0) :
    (linkStrataCoords hr).radial i (ι j x e) ≠ 0 := by
  set BM := linkStrataCoords (k := k) hM
  set BR := linkStrataCoords (k := k) hr
  have hu := hl.pointClasses_eq hk hσ
  refine pointLink_induction hu hM (P := fun y ↦ BM.radial i y ≠ 0 → BR.radial i (ι j x y) ≠ 0)
    (fun y _ hP i₁ hi₁ hy' ↦ ?_) (fun y hy hpos hy0 ↦ ?_) he hne
  · rw [(H.offset j x (hl.mem_doubleOn hk hσ hQ)).2.2.1 i₁ hi₁, ← pow_ne_zero_iff two_ne_zero,
      BR.radial_flip_sq]
    refine pow_ne_zero _ (hP ?_)
    rw [← pow_ne_zero_iff two_ne_zero, ← BM.radial_flip_sq i i₁]
    exact pow_ne_zero _ hy'
  · obtain ⟨rep, hrep⟩ := exists_link_of_nonneg hu hM hy hpos
    obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep (Submodule.zero_mem _)
    rw [H.offset_eq hω hk hσ hl hQ hrep hw, standardCoords_radial]
    intro h0
    refine hy0 ?_
    rw [standardCoords_radial, ← StrataSmoothing.extendZero_radialCoord hM i y]
    exact (hω.pointWall_eq_zero_iff hl hQ hji hw).2 h0

omit hX in
/-- **Far points stay off the corners** uniformly near each point. -/
theorem IsPointReading.eventually_le_radial (hF : IsLinkFamily X) (hl : IsLiftOver σ x v u)
    (hQ : x.2 ∈ Q) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x' in 𝓝[doubleOn σ Q] x, ∀ (i : Fin k) (j : Fin (k + 1)),
      j ≤ i.castSucc → ∀ e ∈ pointLink σ j M x', c ≤ |(linkStrataCoords hM).radial i e| →
        δ ≤ |(linkStrataCoords hr).radial i (ι j x' e)| := by
  have hd := hl.mem_doubleOn hk hσ hQ
  obtain ⟨O, hO, huO, C, hC, hCO⟩ := hF.compact (Fin.last k) u
  choose B hB using fun p : Fin M ↦
    hC.exists_bound_of_continuousOn (continuous_apply (p : ℕ)).continuousOn
  let L : Set (Fin M → ℝ) := univ.pi fun p ↦ Icc (-B p) (B p)
  have hL : IsCompact L := isCompact_univ_pi fun p ↦ isCompact_Icc
  let F := (𝓝[doubleOn σ Q] x ×ˢ 𝓝 u) ×ˢ 𝓝[>] (0 : ℝ)
  have hfar : ∀ᶠ z in F, ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e ∈ L,
      (∃ rep, (fold (k - (j : ℕ)) (extendZero M e), rep) ∈ X.link (Fin.last k) z.1.2 j) →
        c ≤ |(linkStrataCoords hM).radial i e| →
          z.2 ≤ |(linkStrataCoords hr).radial i (ι j z.1.1 e)| := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hji : j ≤ i.castSucc
    swap
    · exact Eventually.of_forall fun z h' ↦ absurd h' hji
    let S : Set ((((Point n a.len) × X.Frame (Fin.last k).succ) × ℝ) × (Fin M → ℝ)) :=
      {w | (∃ rep, (fold (k - (j : ℕ)) (extendZero M w.2), rep) ∈ X.link (Fin.last k) w.1.1.2 j) →
        c ≤ |(linkStrataCoords hM).radial i w.2| →
          w.1.2 ≤ |(linkStrataCoords hr).radial i (ι j w.1.1.1 w.2)|}
    have hS : S ∈ F ×ˢ 𝓝ˢ L := hL.mem_prod_nhdsSet_of_forall fun e₀ _ ↦ by
      have hpt : Tendsto (fun w : ((Point n a.len × X.Frame (Fin.last k).succ) × ℝ) ×
          (Fin M → ℝ) ↦ (w.1.1.2, fold (k - (j : ℕ)) (extendZero M w.2))) (F ×ˢ 𝓝 e₀)
          (𝓝 (u, fold (k - (j : ℕ)) (extendZero M e₀))) := by
        refine ((tendsto_snd.comp tendsto_fst).comp tendsto_fst).prodMk_nhds
          (Tendsto.comp (g := fun e : Fin M → ℝ ↦ fold (k - (j : ℕ)) (extendZero M e))
            (Continuous.tendsto ?_ e₀) tendsto_snd)
        refine continuous_pi fun q ↦ ?_
        simp only [fold]
        unfold HigherBord.extendZero
        split_ifs <;> fun_prop
      by_cases hlink : ∃ rep,
          (fold (k - (j : ℕ)) (extendZero M e₀), rep) ∈ X.link (Fin.last k) u j
      swap
      · filter_upwards [hpt.eventually ((hF.isClosed (Fin.last k) j).isOpen_compl.mem_nhds
          hlink)] with w hw h'
        exact absurd h' hw
      by_cases hnear : |(linkStrataCoords hM).radial i e₀| < c
      · filter_upwards [(tendsto_snd (f := F) (g := 𝓝 e₀)).eventually
          ((((linkStrataCoords hM).radial i).continuous.abs.tendsto e₀).eventually
            (Iio_mem_nhds hnear))] with w hw _ h'
        exact absurd h' (not_le.2 hw)
      have hpos : 0 < |(linkStrataCoords hr).radial i (ι j x e₀)| := abs_pos.2
        (H.radial_ne_zero hω hk hσ hl hQ hji
          ((mem_pointLink_iff (hl.pointClasses_eq hk hσ)).2 hlink)
          fun h0 ↦ hnear (by rw [h0, abs_zero]; exact hc))
      obtain ⟨η, hη, hηlt⟩ := exists_between hpos
      have hval : ContinuousOn (fun p : Point n a.len × (Fin M → ℝ) ↦ ι j p.1 p.2)
          (doubleOn σ Q ×ˢ univ) := by
        simpa [Function.comp_def] using
          ((continuous_eval_const (F := (Fin M → ℝ) [×0]→L[ℝ] (Fin r → ℝ))
            (0 : Fin 0 → Fin M → ℝ)).comp_continuousOn ((H.smooth j).2 0))
      have hto : Tendsto (fun w : ((Point n a.len × X.Frame (Fin.last k).succ) × ℝ) ×
          (Fin M → ℝ) ↦ (w.1.1.1, w.2)) (F ×ˢ 𝓝 e₀) (𝓝[doubleOn σ Q ×ˢ univ] (x, e₀)) := by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact ((tendsto_fst.comp tendsto_fst).comp tendsto_fst).prodMk tendsto_snd
      have hsmall : ∀ᶠ w in F ×ˢ 𝓝 e₀, w.1.2 < η :=
        ((tendsto_snd.comp tendsto_fst).eventually
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)))
      have hbig := (((((linkStrataCoords hr).radial i).continuous.abs.tendsto _).comp
        (hval (x, e₀) ⟨hd, trivial⟩)).comp hto).eventually (Ioi_mem_nhds hηlt)
      filter_upwards [hsmall, hbig] with w h₁ h₂ _ _
      exact (h₁.trans h₂).le
    obtain ⟨A, hA, W, hW, hsub⟩ := mem_prod_iff.1 hS
    filter_upwards [hA] with z hz _ e he using hsub (mk_mem_prod hz (subset_of_mem_nhdsSet hW he))
  obtain ⟨A, hA, W, hW, hsub⟩ := mem_prod_iff.1 hfar
  obtain ⟨A₁, hA₁, A₂, hA₂, hsub'⟩ := mem_prod_iff.1 hA
  obtain ⟨δ, hδW, hδ⟩ := Filter.nonempty_of_mem (inter_mem hW self_mem_nhdsWithin)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hA₁, hl.eventually hk hσ (W := univ ×ˢ (A₂ ∩ O))
    (prod_mem_nhds univ_mem (inter_mem hA₂ (hO.mem_nhds huO)))] with x' hx' hx''
  obtain ⟨v', u', hl', -, hu', huO'⟩ := hx''
  intro i j hji e he hce
  have hlink := (mem_pointLink_iff (hl'.pointClasses_eq hk hσ)).1 he
  refine hsub (mk_mem_prod (hsub' (mk_mem_prod hx' hu')) hδW) i j hji e (fun p _ ↦ ?_) hlink hce
  obtain ⟨rep, hrep⟩ := hlink
  have hb := hB p _ (hCO u' huO' j _ hrep)
  rw [Real.norm_eq_abs] at hb
  refine abs_le.1 (le_trans (le_of_eq ?_) hb)
  simp only [fold, extendZero, p.isLt, dif_pos, Fin.eta]
  split_ifs <;> simp

/-- **The width of the bands.** -/
theorem IsPointReading.bands (hF : IsLinkFamily X) :
    ∃ ε : Point n a.len → ℝ, ContinuousOn ε (doubleOn σ Q) ∧
      (∀ x ∈ doubleOn σ Q, 0 < ε x) ∧
      ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ x ∈ doubleOn σ Q,
        ∀ e ∈ pointLink σ j M x,
        (ε x ≤ |(linkStrataCoords hM).radial i e| →
          ε x ≤ |(linkStrataCoords hr).radial i (ι j x e)|) ∧
        (|(linkStrataCoords hM).radial i e| < ε x →
          (linkStrataCoords hM).proj i.succ e ∈ pointLink σ i.succ M x ∧
          ι i.succ x ((linkStrataCoords hM).proj i.succ e) =
            (linkStrataCoords hr).proj i.succ (ι j x e) ∧
          (∀ c : ℝ, |c| < ε x → (linkStrataCoords hM).slide i c e ∈ pointLink σ j M x ∧
            ι j x ((linkStrataCoords hM).slide i c e) =
              (linkStrataCoords hr).slide i c (ι j x e) ∧
            h j (x, (linkStrataCoords hr).slide i c (ι j x e)) = h j (x, ι j x e)) ∧
          ∀ w, (linkStrataCoords hr).radial i (h j (x, ι j x e) w) = 0 ∧
            (linkStrataCoords hr).proj i.succ (h j (x, ι j x e) w) =
              h i.succ (x, (linkStrataCoords hr).proj i.succ (ι j x e)) w) := by
  let good : doubleOn σ Q → ℝ → Prop := fun x ε ↦
    IsBandWidthAt σ ι h hM hr (x : Point n a.len) ε ∧
      ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e ∈ pointLink σ j M (x : Point n a.len),
        ε ≤ |(linkStrataCoords hM).radial i e| →
          ε ≤ |(linkStrataCoords hr).radial i (ι j x e)|
  let t : doubleOn σ Q → Set ℝ := fun x ↦ {ε | 0 < ε ∧ ∀ ε', 0 < ε' → ε' ≤ ε → good x ε'}
  have hconv : ∀ x, Convex ℝ (t x) := fun x ↦ OrdConnected.convex
    ⟨fun a ha b hb ε hε ↦ ⟨ha.1.trans_le hε.1, fun ε' h0 h' ↦ hb.2 ε' h0 (h'.trans hε.2)⟩⟩
  have hlocal : ∀ x : doubleOn σ Q, ∃ ε, ∀ᶠ x' in 𝓝 x, ε ∈ t x' := by
    rintro ⟨x, hx⟩
    obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
    obtain ⟨β, hβ⟩ := hx.2
    obtain ⟨O, hO, hxO, c, hc, hslides⟩ := H.slides (timeParam x)
      (((hσ β).isBordismFamilyOfDim_classDouble hk.le).mem_box x hβ)
    obtain ⟨δ, hδ, hfar⟩ := H.eventually_le_radial hω hk hσ hF hl hx.1 hc
    refine ⟨min c δ, ?_⟩
    rw [nhds_subtype_eq_comap]
    refine eventually_comap.2 ?_
    filter_upwards [eventually_nhdsWithin_iff.1 hfar,
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt.eventually
        (hO.mem_nhds hxO)] with y hy hyO
    rintro ⟨x', hx'⟩ rfl
    refine ⟨lt_min hc hδ, fun ε' h0 hle ↦ ?_⟩
    obtain ⟨v', u', hl'⟩ := exists_isLiftOver hσ hx'
    have hband := H.isBandWidthAt hω hk hσ hX hl' hx'.1 (hslides x' v' u' hl' hx'.1 hyO)
    refine ⟨fun i j hji e he hlt ↦ ?_, fun i j hji e he hge ↦ ?_⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hband i j hji e he (hlt.trans_le (hle.trans (min_le_left _ _)))
      exact ⟨h₁, h₂, fun b hb ↦ h₃ b (hb.trans_le (hle.trans (min_le_left _ _))), h₄⟩
    · rcases lt_or_ge |(linkStrataCoords hM).radial i e| c with hlt | hlt
      · rwa [hband.radial_eq hji he hlt]
      · exact hle.trans ((min_le_right _ _).trans (hy hx' i j hji e he hlt))
  let := TopologicalSpace.metrizableSpaceMetric (doubleOn σ Q)
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hlocal
  classical
  let ε : Point n a.len → ℝ := fun x ↦ if hx : x ∈ doubleOn σ Q then g ⟨x, hx⟩ else 1
  have hε : ∀ x (hx : x ∈ doubleOn σ Q), ε x = g ⟨x, hx⟩ := fun x hx ↦ dif_pos hx
  refine ⟨ε, ?_, fun x hx ↦ hε x hx ▸ (hg ⟨x, hx⟩).1, fun i j hji x hx e he ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun x ↦ (hε x x.2).symm
  · rw [hε x hx]
    obtain ⟨h₁, h₂⟩ := (hg ⟨x, hx⟩).2 _ (hg ⟨x, hx⟩).1 le_rfl
    exact ⟨h₂ i j hji e he, h₁ i j hji e he⟩

end CobordismSingularities.Collar
