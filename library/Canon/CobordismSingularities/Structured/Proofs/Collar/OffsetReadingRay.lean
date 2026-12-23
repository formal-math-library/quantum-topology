import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingBands
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingPointwise

/-!
# The walls and the rays of offsets read from an identification

Offsets and lifts read from an identification give its walls back at every moved point.  On the
deepest stratum the lifts vanish on the radial vector, as the walls do, and near it the offsets
and lifts are constant along the rays, as the walls and the frames next to the wall are.

## Main results

* `CobordismSingularities.Collar.IsPointReading.lift_radial_eq_zero`: the radial vector.
* `CobordismSingularities.Collar.IsPointReading.mem_pointWalls_iff`: the walls over a point.
* `CobordismSingularities.Collar.IsPointReading.offsetWalls_eq`: the walls are given back.
* `CobordismSingularities.Collar.IsPointReading.ray`: the rays near the wall.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData boxComb)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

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
  {u : X.Frame (Fin.last k).succ}

/-- Over one point there is one representative with a given frame. -/
theorem IsLiftOver.eq_of_frame (hk : k < n) (hσ : IsClassConfig σ) (hX : IsLinkData X)
    {v' : Excision.ConfigValue (pointShape n k)} (hl : IsLiftOver σ x v u)
    (hl' : IsLiftOver σ x v' u) : v = v' := by
  obtain ⟨g, hg, hgu⟩ := hl.exists_smul_eq hk hσ hl'
  rw [hX.eq_one_of_smul_eq (Fin.last k).succ g u hgu] at hg
  exact (pointRotate_one v).symm.trans hg

variable (H : IsPointReading σ ω Q ι h hM hr) (hω : IsIdentificationOn σ ω Q) (hk : k < n)
  (hσ : IsClassConfig σ) (hX : IsLinkData X)
include H hω hk hσ hX

/-- On the deepest stratum the lifts vanish on the radial vector. -/
theorem IsPointReading.lift_radial_eq_zero {β : Fin m}
    {vW : Excision.ConfigValue (pointShape n k)} (hz : (x, (vW, u)) ∈ liftStrata σ β)
    (hc : Excision.codim vW = k + 1) (hQ : x.2 ∈ Q) {j : Fin (k + 1)} {e : Fin M → ℝ}
    (he : e ∈ pointLink σ j M x) {w : (Fin N → ℝ) × (Fin n → ℝ)} (hw₂ : w.2 = 0)
    (hw₁ : ∀ q : Fin N, (q : ℕ) ≠ 0 → w.1 q = 0) : h j (x, ι j x e) w = 0 := by
  obtain ⟨h0, v', hl, hv'⟩ := exists_isLiftOver_of_top hk hσ (zS := (x, (vW, u))) hz hc
  change x.1.1 0 = 0 at h0
  change IsLiftOver σ x v' u at hl
  have hf : foldOne x = x := foldOne_of_nonneg h0.ge
  have hd : x ∈ doubleOn σ Q := hl.mem_doubleOn hk hσ hQ
  suffices hrad : h j (x, ι j x e) (projLinear n N ((Pi.single 0 1, 0) : Ambient n)) = 0 by
    obtain ⟨c, hc'⟩ : ∃ c : ℝ, w = c • projLinear n N ((Pi.single 0 1, 0) : Ambient n) := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · exact ⟨0, Prod.ext (funext fun q ↦ absurd q.isLt (by omega)) (by simp [hw₂])⟩
      · refine ⟨w.1 ⟨0, hN⟩, Prod.ext (funext fun q ↦ ?_) (by simp [hw₂, projLinear])⟩
        by_cases hq : (q : ℕ) = 0
        · obtain rfl : q = ⟨0, hN⟩ := Fin.ext hq
          simp [projLinear]
        · simp [projLinear, hw₁ q hq, hq]
    rw [hc', map_smul, hrad, smul_zero]
  refine pointLink_induction (hl.pointClasses_eq hk hσ) hM
    (P := fun y ↦ h j (x, ι j x y) (projLinear n N ((Pi.single 0 1, 0) : Ambient n)) = 0)
    (fun y hy hP i hji ↦ ?_) (fun y hy hpos ↦ ?_) he
  · rw [(H.offset j x hd).2.2.1 i hji, H.lift_flip i j hji x hd y hy, hP, map_zero]
  let b : Fin n → ℝ := Pi.single ⟨k, hk⟩ 1
  have hvanish : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → vW.2 d = 0 := fun d ↦
    (((hσ β).frame_mem_liftStrata (show k + 1 ≤ n by omega) hz hc).2 d).2
  have hcomb : boxComb (k + 1) v'.2 b = ((Pi.single 0 1, 0) : Ambient n) := by
    have h1 : boxComb (k + 1) vW.2 b = 0 := by
      simp only [boxComb, b, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Structured.Excision.boxFrame]
      rw [if_neg (show ¬k + 1 ≤ k by omega), dif_pos trivial]
      exact hvanish _ le_rfl
    rw [show v'.2 = coneFrame k vW.2 from hv', boxComb_coneFrame hk hvanish, h1, zero_add]
    simp [b]
  obtain ⟨rep, hrep⟩ := exists_link_of_nonneg (hl.pointClasses_eq hk hσ) hM hy hpos
  obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep
    (hX.exists_mem_span hrep b fun d hd ↦
      Pi.single_eq_of_ne (fun h ↦ by rw [h] at hd; exact lt_irrefl k hd) _)
  have hlift := H.lift j x v' u hl hQ y b _ hw
  rw [hf, hcomb] at hlift
  have hfx : fold 1 x.1.1 = x.1.1 := congrArg (fun z : Point n a.len ↦ z.1.1) hf
  have hV : linkEmb (k + 1) k V = 0 :=
    hω.radial β (((collarMove k x.1.1, x.1.2), x.2), ⟨u, _, ω ((collarMove k x.1.1, x.1.2), x.2) u⟩)
      ⟨(((collarMove k x.1.1, x.1.2), x.2), (_, u)), ⟨_, hz, hc, rfl, rfl⟩, rfl⟩ hQ (j : ℕ) _ _ _ b
      (fun d hd ↦ Pi.single_eq_of_ne (fun h ↦ hd (by rw [h])) _)
      (by simpa only [pointWalls, hfx] using hw)
  rw [hlift]
  show linkRead k r (linkEmb (k + 1) k V) = 0
  rw [hV]
  funext p
  simp [linkRead, linkBack]

/-- **The walls over a point** are those of the offsets and lifts. -/
theorem IsPointReading.mem_pointWalls_iff (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q)
    (hf : foldOne x = x) {j : ℕ} {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))} :
    w ∈ pointWalls ω x u j ↔
      ∃ (hj : j < k + 1) (e U : Fin M → ℝ),
        (∃ rep, (extendZero M e, rep) ∈ X.link (Fin.last k) u ⟨j, hj⟩ ∧
          w.1.2 ∈ Submodule.span ℝ (range rep.vec)) ∧
        w.1.1 = extendZero M e ∧ w.1.2.1 = extendZero M U ∧
        w.2 = offsetValue ι h ⟨j, hj⟩ x v.2 e U w.1.2.2 := by
  have hW := hω.isWalls_pointWalls hl hQ
  have hd := hl.mem_doubleOn hk hσ hQ
  have hu := hl.pointClasses_eq hk hσ
  have hlinks := H.links x hd
  have key : ∀ (hj : j < k + 1) (e U : Fin M → ℝ) (b : Fin n → ℝ) rep,
      (extendZero M e, rep) ∈ X.link (Fin.last k) u ⟨j, hj⟩ →
      ((extendZero M U, b) : Ambient n) ∈ Submodule.span ℝ (range rep.vec) →
      ((extendZero M e, (extendZero M U, b)), offsetValue ι h ⟨j, hj⟩ x v.2 e U b) ∈
        pointWalls ω x u j := by
    intro hj e U b rep hrep hspan
    obtain ⟨U', hU', hUU, hb⟩ := (mem_span_vec_iff hu hlinks hX hrep).1 hspan
    obtain rfl : U = U' := extendZero_injective M hUU
    obtain ⟨pt, V₁, hw₁⟩ := hω.exists_pointWall hl hQ hrep
      ((mem_span_vec_iff hu hlinks hX hrep (U := (extendZero M U, (0 : Fin n → ℝ)))).2
        ⟨U, hU', rfl, fun _ _ ↦ rfl⟩)
    obtain ⟨pt₂, V₂, hw₂⟩ := hω.exists_pointWall hl hQ hrep (hX.exists_mem_span hrep b hb)
    have hpt : linkEmb (k + 1) k pt₂ = linkEmb (k + 1) k pt :=
      hω.pointWall_point_eq hl hQ hw₂ hw₁
    rw [hpt] at hw₂
    have hsum := hW.add_mem j _ _ _ _ _ _ hw₁ hw₂
    rw [show ((extendZero M U, (0 : Fin n → ℝ)) + ((0 : ℕ → ℝ), b) : Ambient n) =
      (extendZero M U, b) from Prod.ext (add_zero _) (zero_add _)] at hsum
    refine (show offsetValue ι h ⟨j, hj⟩ x v.2 e U b =
      (linkEmb (k + 1) k pt, linkEmb (k + 1) k V₁ + linkEmb (k + 1) k V₂) from ?_) ▸ hsum
    obtain ⟨b₁, b₁'⟩ := H.bound ⟨j, hj⟩ x v u hl hQ _ hw₁
    obtain ⟨-, b₂'⟩ := H.bound ⟨j, hj⟩ x v u hl hQ _ hw₂
    obtain ⟨hι₁, hι₂⟩ := (H.offset ⟨j, hj⟩ x hd).2.2.2 v u hl e U _ hw₁
    have hlift := H.lift ⟨j, hj⟩ x v u hl hQ e b _ hw₂
    rw [hf] at hlift
    unfold offsetValue
    rw [hι₂, hlift, map_add, hι₁, b₁, b₁', b₂']
  constructor
  · intro hw
    have hj : j < k + 1 := by
      by_contra hj
      have := hW.empty j (by simp only [Fin.val_last]; omega)
      exact this.subset hw
    obtain ⟨rep, hrep, hspan⟩ := ((hω.isWalls_pointWalls hl hQ).domain ⟨j, hj⟩ w.1.1 w.1.2).1
      ⟨w.2, hw⟩
    obtain ⟨e, he, -⟩ := exists_eq_extendZero_of_link hu hlinks hX hM hrep
    rw [he] at hrep
    obtain ⟨U, -, hU, -⟩ := (mem_span_vec_iff hu hlinks hX hrep).1 hspan
    refine ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he, hU, ?_⟩
    refine hW.unique j w hw _ (key hj e U w.1.2.2 rep hrep (hU ▸ hspan)) ?_
    exact Prod.ext he (Prod.ext hU rfl)
  · rintro ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he, hU, hval⟩
    have := key hj e U w.1.2.2 rep hrep (hU ▸ hspan)
    rwa [show w = ((extendZero M e, (extendZero M U, w.1.2.2)),
      offsetValue ι h ⟨j, hj⟩ x v.2 e U w.1.2.2) from
        Prod.ext (Prod.ext he (Prod.ext hU rfl)) hval]

/-- **The walls are given back.** -/
theorem IsPointReading.offsetWalls_eq :
    ∀ β c, ∀ z ∈ movedLift σ β c, z.1.2 ∈ Q → offsetWalls σ ι h z.1 z.2.2 = ω z.1 z.2.2 := by
  intro β c z hz hzQ
  obtain ⟨x, v, hS, hc, hzx⟩ := (hσ β).exists_lift_of_movedLift hk hz
  have hf : foldOne x = x := ((hσ β).mem_doubleOn hk hS hc).2
  have hQ : x.2 ∈ Q := by
    rw [hzx] at hzQ
    exact hzQ
  have hl : IsLiftOver σ x v z.2.2 := ⟨hc, β, by rw [hf]; exact hS⟩
  have hω' : ω z.1 z.2.2 = pointWalls ω x z.2.2 := by
    rw [hzx, pointWalls, show fold 1 x.1.1 = x.1.1 from
      congrArg (fun z : Point n a.len ↦ z.1.1) hf]
  rw [hω']
  funext j
  ext w
  rw [H.mem_pointWalls_iff hω hk hσ hX hl hQ hf, hzx]
  constructor
  · rintro ⟨hj, β', ⟨x', v', u'⟩, hS', hzS, hu', rep, hrep, hspan, e, U, he, hU, hw⟩
    obtain rfl : u' = z.2.2 := hu'
    obtain rfl : x = x' := hσ.fst_eq_of_move_eq hk hS hS' hzS
    rw [he] at hrep
    refine ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he, hU, hw.trans ?_⟩
    rcases codim_pointShape v' with hk' | hk'
    · rw [hl.eq_of_frame hk hσ hX (v' := v') ⟨hk', β', by rw [hf]; exact hS'⟩]
      rfl
    · obtain ⟨-, v'', hl'', hv''⟩ := exists_isLiftOver_of_top hk hσ (zS := (x, (v', z.2.2))) hS' hk'
      have hvv : v.2 = coneFrame k v'.2 := by
        rw [hl.eq_of_frame hk hσ hX hl'']
        exact hv''
      have hf' : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → v'.2 d = 0 := fun d ↦
        (((hσ β').frame_mem_liftStrata (show k + 1 ≤ n by omega) hS' hk').2 d).2
      have hmem : e ∈ pointLink σ ⟨j, hj⟩ M x := by
        obtain ⟨e', he', hmem, -⟩ := exists_eq_extendZero_of_link (hl.pointClasses_eq hk hσ)
          (H.links x (hl.mem_doubleOn hk hσ hQ)) hX hM hrep
        rwa [extendZero_injective M he']
      have hkill : h ⟨j, hj⟩ (x, ι ⟨j, hj⟩ x e)
          (projLinear n N ((Pi.single 0 1, 0) : Ambient n)) = 0 :=
        H.lift_radial_eq_zero hω hk hσ hX hS' hk' hQ hmem rfl
          fun q hq ↦ Pi.single_eq_of_ne hq _
      have hcomb : h ⟨j, hj⟩ (x, ι ⟨j, hj⟩ x e) (projLinear n N (boxComb (k + 1) v.2 w.1.2.2)) =
          h ⟨j, hj⟩ (x, ι ⟨j, hj⟩ x e) (projLinear n N (boxComb (k + 1) v'.2 w.1.2.2)) := by
        rw [hvv, boxComb_coneFrame hk hf', map_add, map_add, map_smul, map_smul, hkill,
          smul_zero, add_zero]
      simp only [offsetValue, hcomb]
      rfl
  · rintro ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he, hU, hw⟩
    exact ⟨hj, β, _, hS, rfl, rfl, rep, he ▸ hrep, hspan, e, U, he, hU, hw⟩

omit hω hX in
/-- The lifts at a point are those at the folded point of the reflected vector. -/
theorem IsPointReading.lift_apply_fold (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q) {j : Fin (k + 1)}
    {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) (w : (Fin N → ℝ) × (Fin n → ℝ)) :
    h j (x, ι j x e) w = h j (foldOne x, ι j x e)
      (fun q ↦ if (q : ℕ) = 0 ∧ x.1.1 0 < 0 then -w.1 q else w.1 q, w.2) :=
  H.lift_fold j (x, ι j x e) ⟨hl.mem_doubleOn hk hσ hQ, e, he, rfl⟩ w

/-- **The rays near the wall.** -/
theorem IsPointReading.ray :
    ∀ q₀ ∈ σ.family.intervals.box, q₀.2 ∈ Q → ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ doubleOn σ Q, timeParam x ∈ O → |x.1.1 0| < c →
        let x₀ : Point n a.len := ((Function.update x.1.1 0 0, x.1.2), x.2)
        ∀ j, ∀ e ∈ pointLink σ j M x₀, ι j x e = ι j x₀ e ∧
          h j (x, ι j x e) = h j (x₀, ι j x e) ∧
          ∀ v : (Fin N → ℝ) × (Fin n → ℝ), v.2 = 0 → (∀ q : Fin N, (q : ℕ) ≠ 0 → v.1 q = 0) →
            h j (x, ι j x e) v = 0 := by
  intro q₀ hq₀ _
  obtain ⟨O, hO, hqO, c, hc, hray⟩ := exists_ray hk hσ hq₀
  obtain ⟨O', hO', hqO', c', hc', hconst⟩ := hω.const q₀ hq₀
  refine ⟨O ∩ O', hO.inter hO', ⟨hqO, hqO'⟩, min c c', lt_min hc hc',
    fun x hd hxO hxc ↦ ?_⟩
  intro x₀ j e he
  obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hd
  have hxc₁ : |x.1.1 0| < c := hxc.trans_le (min_le_left _ _)
  have hxc₂ : |x.1.1 0| < c' := hxc.trans_le (min_le_right _ _)
  obtain ⟨hl₀, β, vW, hzW, hcW, hvW⟩ := hray x v u hxO.1 hxc₁ hl
  have hQ : x.2 ∈ Q := hd.1
  have hQ₀ : x₀.2 ∈ Q := hd.1
  have hd₀ : x₀ ∈ doubleOn σ Q := hl₀.mem_doubleOn hk hσ hQ₀
  have h00 : x₀.1.1 0 = 0 := by simp [x₀]
  have hf₀ : foldOne x₀ = x₀ := foldOne_of_nonneg h00.ge
  have hlink : ∀ j, pointLink σ j M x = pointLink σ j M x₀ := fun j ↦ by
    simp only [pointLink, hl.pointClasses_eq hk hσ, show pointClasses σ x₀ = {Quotient.mk _ u} from
      hl₀.pointClasses_eq hk hσ]
  -- the walls are constant along the ray
  have hwalls : pointWalls ω x u = pointWalls ω x₀ u := by
    have hfx₀ : fold 1 x₀.1.1 = x₀.1.1 := congrArg (fun z : Point n a.len ↦ z.1.1) hf₀
    have hsum : fold 1 x.1.1 = Pi.single 0 |x.1.1 0| + x₀.1.1 := funext fun q ↦ by
      by_cases hq : q = 0
      · subst hq
        simp [fold, x₀]
      · simp [fold, x₀, hq]
    have := hconst β (((collarMove k x₀.1.1, x₀.1.2), x₀.2), (_, u))
      ⟨_, hzW, hcW, rfl, rfl⟩ hQ₀ hxO.2 |x.1.1 0| (abs_nonneg _) hxc₂
    rw [pointWalls, pointWalls, hsum, hfx₀, collarMove_add, collarMove_single_zero]
    exact this
  have hι : ∀ j, ∀ y ∈ pointLink σ j M x₀, ι j x y = ι j x₀ y := fun j y hy ↦ by
    obtain ⟨y₀, h₀, -, rep, hrep⟩ := exists_fold_eq_extendZero hk hσ hl₀ hy
    obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl₀ hQ₀ hrep (Submodule.zero_mem _)
    rw [(H.offset j x₀ hd₀).2.apply_eq hk hX hσ hω hl₀ hQ₀ hy (h₀ ▸ hw),
      (H.offset j x hd).2.apply_eq hk hX hσ hω hl hQ ((hlink j).symm ▸ hy)
        (hwalls.symm ▸ h₀ ▸ hw)]
  -- at the folded point and at the point on the wall
  have hd' : foldOne x ∈ doubleOn σ Q := (isLiftOver_foldOne.2 hl).mem_doubleOn hk hσ hQ
  have hιf : ∀ j y, ι j (foldOne x) y = ι j x y := fun j y ↦
    (congrFun (H.offset j x hd).1 y).symm
  have hmem : ∀ j, ∀ y ∈ pointLink σ j M x₀, y ∈ pointLink σ j M (foldOne x) := fun j y hy ↦ by
    rw [(isLiftOver_foldOne.2 hl).mem_pointLink_iff hk hσ]
    exact (hl₀.mem_pointLink_iff hk hσ).1 hy
  have hfold : h j (foldOne x, ι j x e) = h j (x₀, ι j x e) := by
    refine pointLink_induction (hl₀.pointClasses_eq hk hσ) hM
      (P := fun y ↦ h j (foldOne x, ι j x y) = h j (x₀, ι j x y)) (fun y hy hP i hji ↦ ?_)
      (fun y hy hpos ↦ ?_) he
    · refine ContinuousLinearMap.ext fun w ↦ ?_
      have hflip : ι j x ((linkStrataCoords hM).flip i y) =
          (linkStrataCoords hr).flip i (ι j x y) := (H.offset j x hd).2.2.1 i hji y
      have h₁ := H.lift_flip i j hji (foldOne x) hd' y (hmem j y hy) w
      rw [hιf] at h₁
      have h₂ := H.lift_flip i j hji x₀ hd₀ y hy w
      rw [← hι j y hy] at h₂
      rw [hflip, h₁, h₂, hP]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    obtain ⟨b, hb, horth⟩ := (isLiftOver_foldOne.2 hl).exists_orth_eq hk hσ hQ (foldOne_foldOne x) w
    have hspan : verticalTangent (doubleOn σ Q) x₀ =
        verticalTangent (doubleOn σ Q) (foldOne x) := by
      rw [← (hl.span_eq hk hσ hQ).2, (hl₀.span_eq hk hσ hQ₀).2, hf₀]
    have h₁ : h j (foldOne x, ι j x y) (w - projLinear n N (boxComb (k + 1) v.2 b)) = 0 :=
      H.lift_zero j (foldOne x, ι j x y) ⟨hd', y, hmem j y hy, (hιf j y).symm⟩ _ horth
    have h₂ : h j (x₀, ι j x y) (w - projLinear n N (boxComb (k + 1) v.2 b)) = 0 :=
      H.lift_zero j (x₀, ι j x y) ⟨hd₀, y, hy, hι j y hy⟩ _ (by rw [hspan]; exact horth)
    rw [map_sub, sub_eq_zero] at h₁ h₂
    obtain ⟨rep, hrep⟩ := exists_link_of_nonneg (hl₀.pointClasses_eq hk hσ) hM hy hpos
    obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl₀ hQ₀ hrep (hX.exists_mem_span hrep b hb)
    have h₃ := H.lift j x₀ v u hl₀ hQ₀ y b _ hw
    rw [hf₀, ← hι j y hy] at h₃
    rw [h₁, h₂, h₃, H.lift j x v u hl hQ y b _ (hwalls.symm ▸ hw)]
  have he' : e ∈ pointLink σ j M x := (hlink j).symm ▸ he
  have hkill : ∀ w : (Fin N → ℝ) × (Fin n → ℝ), w.2 = 0 → (∀ q : Fin N, (q : ℕ) ≠ 0 → w.1 q = 0) →
      h j (x₀, ι j x e) w = 0 := fun w h₂ h₁ ↦ by
    rw [hι j e he]
    exact H.lift_radial_eq_zero hω hk hσ hX hzW hcW hQ₀ he h₂ h₁
  have hh : h j (x, ι j x e) = h j (x₀, ι j x e) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [H.lift_apply_fold hk hσ hl hQ he', hfold, ← sub_eq_zero, ← map_sub]
    refine hkill _ (by simp) fun q hq ↦ ?_
    simp [hq]
  exact ⟨hι j e he, hh, fun w h₂ h₁ ↦ by rw [hh]; exact hkill w h₂ h₁⟩

end CobordismSingularities.Collar
