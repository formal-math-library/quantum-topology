import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.SumFamily
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Values
import Canon.CobordismSingularities.Proofs.Excision.StrataExt

/-!
# Frames of products of configurations with a link

The values of a product of a configuration with a link move continuously with the point.  At a
point in the orthant the vectors of such a value are independent, vanish beyond the dimension of
their stratum, and are sums of a moved tangent vector of the double of the point datum and a
tangent vector of the compact double of the link.

## Main results

* `CobordismSingularities.Collar.continuous_productValue`: the values are continuous.
* `CobordismSingularities.Collar.IsProductValue.frame`: independence and vanishing.
* `CobordismSingularities.Collar.IsProductValue.exists_tangent_wall`,
  `IsProductValue.exists_tangent_sum`: the vectors are tangent to the two factors.
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision
open HigherBord (PBordSimplex extendZero verticalSpace)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X Y : SingularityShape n (k + 1)} {x : X.Label (Fin.last k).succ}
  {j : Fin (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType Y)) m K a} {β : Fin m}
  {p : Point n a.len} {v : ConfigValue X}

/-! ### Linearity and continuity of the moves -/

/-- The combinations of a frame, as a linear map. -/
def combLinear (hn : k < n) (f : Fin n → Ambient n) :
    EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] Ambient n where
  toFun := collarComb hn f
  map_add' u u' := by simp [collarComb, add_smul, Finset.sum_add_distrib]
  map_smul' b u := by simp [collarComb, Finset.smul_sum, smul_smul]

/-- A combination of moved vectors is the moved combination. -/
theorem collarComb_moveFrame (hn : k < n) (f : Fin n → Ambient n)
    (u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))) :
    collarComb hn (moveFrame k f) u = moveVector n k (collarComb hn f u) := by
  rw [collarComb, collarComb, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ ((moveVector n k).map_smul _ _).symm

/-- Moving coordinates is continuous. -/
theorem continuous_moveCoord {ι : ℕ → ℕ} (hι : ι.Injective) (κ : ℕ → ℕ) :
    Continuous (moveCoord ι κ) :=
  (continuous_push hι).comp (continuous_pi fun q ↦ continuous_apply (κ q))

/-- Reading off a frame vector is continuous. -/
theorem continuous_unslots {c m d : ℕ} (hd : c + (m + 1) = d) :
    Continuous (unslots (m := m) hd) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
  refine Fin.lastCases ?_ (fun q ↦ ?_) q
  · simp only [Fin.snoc_last]
    exact continuous_apply _
  · simp only [Fin.snoc_castSucc]
    exact continuous_apply _

/-- Moving a frame is continuous. -/
theorem continuous_moveFrame : Continuous (moveFrame (n := n) k) :=
  continuous_pi fun d ↦ ((continuous_moveCoord (wallCoord_injective k) _).comp
    (continuous_fst.comp (continuous_apply d))).prodMk (continuous_snd.comp (continuous_apply d))

/-- The vector of a product depends continuously on the frame and the vector of the link. -/
theorem continuous_joinVector (hn : k < n) :
    Continuous fun q : (Fin n → Ambient n) × Ambient n ↦ joinVector hn q.1 q.2 := by
  refine Continuous.add (Continuous.prodMk ?_ continuous_const) ?_
  · simp only [linkEmb_eq_push]
    exact (continuous_push (linkCoord_injective k.le_succ)).comp
      (continuous_fst.comp continuous_snd)
  · simp only [collarComb]
    exact continuous_finsetSum _ fun q _ ↦
      (((continuous_apply q).comp (PiLp.continuous_ofLp 2 _)).comp ((continuous_unslots _).comp
        (continuous_snd.comp continuous_snd))).smul
        ((continuous_apply _).comp continuous_fst)

/-- The value of a sum is continuous in the two frames. -/
theorem continuous_linkSumValue (hn : k < n) (j : Fin (k + 1)) :
    Continuous fun q : (Fin n → Ambient n) ×
        (WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Ambient n)) ↦
      linkSumValue hn j q.1 q.2 :=
  ((continuous_of_discreteTopology (f := fun b : WithDiscreteTopology (X.Label j.castSucc) ↦
      (WithTopology.toTopology ⊥ ⟨j.castSucc, b.ofTopology⟩ :
        WithDiscreteTopology (Σ i, X.Label i)))).comp
      (continuous_fst.comp continuous_snd)).prodMk
    (continuous_pi fun d ↦ (continuous_joinVector hn).comp
      ((continuous_moveFrame.comp continuous_fst).prodMk
        ((continuous_apply d).comp (continuous_snd.comp continuous_snd))))

/-- The value on the wall is continuous in the frame. -/
theorem continuous_wallValue (x : X.Label (Fin.last k).succ) :
    Continuous (wallValue (n := n) x) :=
  continuous_const.prodMk continuous_moveFrame

/-- The point of the double below a point of a product moves continuously. -/
theorem continuous_collarPoint (k : ℕ) : Continuous (collarPoint (n := n) (a := a) k) :=
  (((continuous_moveCoord (bulkCoord_injective k) _).comp
    (continuous_pi fun q ↦ (continuous_apply (n + 2 + q)).comp
    (continuous_fst.comp continuous_fst))).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd

/-! ### Continuity of the values -/

/-- The value over the stratum `j` of the link, in terms of the frames of the factors. -/
theorem IsProductValue.exists_sum (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) (hv : IsProductValue x σ β p v) (hc : codim v = (j : ℕ)) :
    ∃ w, IsLinkFrame x j (linkBack k (coordPart n p.1.1)) w ∧
      ∃ hp : collarPoint k p ∈ doublePart σ β k,
        v = linkSumValue hn j
          (doubleValue σ k ⟨_, σ.family.mem_total_of_mem_part hp⟩).2 w := by
  rcases (isProductValue_iff hn hx h).1 hv with ⟨-, -, hp, rfl⟩ | ⟨i, w, -, hw, hp, rfl⟩
  · rw [codim_wallValue] at hc
    omega
  · obtain rfl : i = j := Fin.ext ((codim_linkSumValue hn i _ w).symm.trans hc)
    exact ⟨w, hw, hp, rfl⟩

/-- The value on the moved wall, in terms of the frame of the factor. -/
theorem IsProductValue.exists_wall (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) (hv : IsProductValue x σ β p v) (hc : codim v = k + 1) :
    ∃ hp : collarPoint k p ∈ doublePart σ β (k + 1),
      v = wallValue x (doubleValue σ (k + 1) ⟨_, σ.family.mem_total_of_mem_part hp⟩).2 := by
  rcases (isProductValue_iff hn hx h).1 hv with ⟨-, -, hp⟩ | ⟨i, w, -, -, hp, rfl⟩
  · exact hp
  · have := i.isLt
    rw [codim_linkSumValue] at hc
    omega

/-- **The values of a product are continuous.** -/
theorem continuous_productValue (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) {Q : Type*} [TopologicalSpace Q] {g : Q → Point n a.len}
    (hg : Continuous g) {v : Q → ConfigValue X}
    (hv : ∀ q, IsProductValue x σ β (g q) (v q)) : Continuous v := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  let U : Set Q := {q | |(g q).1.1 0 - (codim (v q₀) : ℝ)| < 1 / 2}
  have hU : IsOpen U := isOpen_lt ((((continuous_apply 0).comp
    (continuous_fst.comp (continuous_fst.comp hg))).sub continuous_const).abs) continuous_const
  have hq₀ : q₀ ∈ U := by
    show |(g q₀).1.1 0 - (codim (v q₀) : ℝ)| < 1 / 2
    rw [(hv q₀).1.tag, sub_self, abs_zero]
    norm_num
  have hcU : ∀ q ∈ U, codim (v q) = codim (v q₀) := fun q hq ↦ by
    have hq' : |(g q).1.1 0 - (codim (v q₀) : ℝ)| < 1 / 2 := hq
    rw [(hv q).1.tag, abs_lt] at hq'
    have h₁ : (codim (v q) : ℝ) < codim (v q₀) + 1 := by linarith
    have h₂ : (codim (v q₀) : ℝ) < codim (v q) + 1 := by linarith
    norm_cast at h₁ h₂
    omega
  have hgU : Continuous fun q : U ↦ g q.1 := hg.comp continuous_subtype_val
  suffices hon : Continuous fun q : U ↦ v q.1 from
    (continuousOn_iff_continuous_domRestrict.2 hon).continuousAt (hU.mem_nhds hq₀)
  rcases Nat.lt_or_ge k (codim (v q₀)) with hk | hk
  · have hc : ∀ q : U, codim (v q.1) = k + 1 := fun q ↦
      le_antisymm (Nat.lt_succ_iff.1 (v q.1).1.ofTopology.1.isLt)
        ((hcU q.1 q.2).symm ▸ hk)
    choose hp hvp using fun q : U ↦ (hv q.1).exists_wall hn hx h (hc q)
    rw [funext hvp]
    exact (continuous_wallValue x).comp (continuous_snd.comp (continuous_doubleValue.comp
      (((continuous_collarPoint k).comp hgU).subtype_mk _)))
  · let j : Fin (k + 1) := ⟨codim (v q₀), Nat.lt_succ_of_le hk⟩
    choose w hw hp hvp using fun q : U ↦ (hv q.1).exists_sum (j := j) hn hx h (hcU q.1 q.2)
    have hwc : Continuous w := continuous_of_isLinkFrame hx
      ((continuous_pi fun r ↦ (continuous_apply (n + 2 + linkCoord (k + 1) k r)).comp
        (continuous_fst.comp (continuous_fst.comp hgU))) :
        Continuous fun q : U ↦ linkBack k (coordPart n (g q.1).1.1)) hw
    rw [funext hvp]
    exact (continuous_linkSumValue hn j).comp
      ((continuous_snd.comp (continuous_doubleValue.comp
        (((continuous_collarPoint k).comp hgU).subtype_mk _))).prodMk hwc)

/-! ### Frames -/

/-- The vectors of a value at a point of the orthant of a double are tangent to it, and vanish
beyond its dimension. -/
theorem doubleValue_frame (h : IsConfigPart σ β) {i : ℕ} (hi : i ≤ n)
    (hp : p ∈ doublePart σ β i) (hpos : ∀ q < k + 1 - i, 0 ≤ p.1.1 q) (d : Fin n) :
    (doubleValue σ i ⟨p, σ.family.mem_total_of_mem_part hp⟩).2 d ∈
        verticalTangent (doublePart σ β i) p ∧
      (n - i ≤ d → (doubleValue σ i ⟨p, σ.family.mem_total_of_mem_part hp⟩).2 d = 0) := by
  have hc := h.codim_place hp
  obtain ⟨-, hd⟩ := h.frame ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp (by
    show ∀ q < k + 1 - codim (doubleValue σ i ⟨p, σ.family.mem_total_of_mem_part hp⟩),
      0 ≤ coordPart n (placeCoord n i p.1.1) q
    rw [hc, coordPart_placeCoord]
    exact hpos)
  refine ⟨?_, fun hdn ↦ (hd d).2 (le_of_eq_of_le (congrArg (n - ·) hc) hdn)⟩
  rw [h.verticalTangent_doublePart hi hp]
  exact (hd d).1

/-- The double of the bulk has no coordinates outside those of its stratum, nor have its tangent
vectors. -/
theorem moveVector_injective_of_mem (h : IsConfigPart σ β) {i : ℕ} (hik : k ≤ i)
    (hi : i ≤ k + 1) (hp : p ∈ doublePart σ β i) {e : Ambient n}
    (he : e ∈ verticalTangent (doublePart σ β i) p) (u : ℕ → ℝ)
    (h₀ : (collarMove k e.1 + linkEmb (k + 1) k u, e.2) = (0 : Ambient n)) : e = 0 ∧ u = 0 := by
  have hsub : ∀ r ∉ stratumCoords (k + 1) k, r ∉ stratumCoords (k + 1) i := fun r hr hr' ↦ hr (by
    rcases hr' with h' | ⟨h', hd⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h', (pow_dvd_pow 2 hik).trans hd⟩)
  have hsupp : ∀ r ∉ stratumCoords (k + 1) k, e.1 r = 0 := fun r hr ↦
    verticalTangent_apply_eq_zero (fun y hy ↦ h.doublePart_support hy (hsub r hr)) hp he
  have h₁ : collarMove k e.1 + linkEmb (k + 1) k u = 0 := congrArg Prod.fst h₀
  refine ⟨Prod.ext ?_ (congrArg Prod.snd h₀ :), ?_⟩
  · rw [← collarBack_collarMove_add hsupp u, h₁]
    exact push_zero (bulkCoord_injective k)
  · rw [← linkBack_collarMove_add (k := k) e.1 u, h₁]
    rfl

/-- At a point in the orthant of a product the radial coordinate of the double below it is not
negative. -/
theorem collarPoint_pos (hc : codim v ≤ k)
    (hpos : ∀ q < k + 1 - codim v, 0 ≤ coordPart n p.1.1 q) :
    ∀ q < k + 1 - k, 0 ≤ (collarPoint k p).1.1 q := by
  intro q hq
  obtain rfl : q = 0 := by omega
  show 0 ≤ push (bulkCoord k) (coordPart n p.1.1 ∘ wallCoord k) (bulkCoord k 0)
  rw [push_apply (bulkCoord_injective k)]
  exact hpos 0 (by omega)

/-- **Frames of products.** At a point in the orthant the first vectors of the value of a product
are independent and the others vanish. -/
theorem IsProductValue.frame (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) (hv : IsProductValue x σ β p v)
    (hpos : ∀ q < k + 1 - codim v, 0 ≤ coordPart n p.1.1 q) :
    LinearIndependent ℝ (fun d : Fin (n - codim v) ↦ v.2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, n - codim v ≤ d → v.2 d = 0 := by
  rcases (isProductValue_iff hn hx h).1 hv with ⟨-, -, hp, rfl⟩ | ⟨j, w, -, hw, hp, rfl⟩
  · have hpos' : ∀ q < k + 1 - (k + 1), 0 ≤ (collarPoint k p).1.1 q := fun q hq ↦ by omega
    obtain ⟨hli, -⟩ := h.span_frame (by omega) hp hpos'
    refine ⟨Fintype.linearIndependent_iff.2 fun g hg ↦ ?_, fun d hd ↦ ?_⟩
    · let f := (doubleValue σ (k + 1) ⟨_, σ.family.mem_total_of_mem_part hp⟩).2
      let e : Ambient n := ∑ d : Fin (n - (k + 1)), g d • f (d.castLE (Nat.sub_le _ _))
      have he : e ∈ verticalTangent (doublePart σ β (k + 1)) (collarPoint k p) :=
        Submodule.sum_mem _ fun d _ ↦
          Submodule.smul_mem _ _ (doubleValue_frame h (by omega) hp hpos' _).1
      refine Fintype.linearIndependent_iff.1 hli g
        (moveVector_injective_of_mem h k.le_succ le_rfl hp he 0 ?_).1
      rw [show linkEmb (k + 1) k 0 = 0 from push_zero (linkCoord_injective k.le_succ), add_zero]
      show moveVector n k e = 0
      rw [map_sum]
      refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans hg
      exact (moveVector n k).map_smul _ _
    · show moveVector n k ((doubleValue σ (k + 1) ⟨_, σ.family.mem_total_of_mem_part hp⟩).2 d) = 0
      rw [(doubleValue_frame h (by omega) hp hpos' d).2 hd, map_zero]
  · have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
    set f := (doubleValue σ k ⟨_, σ.family.mem_total_of_mem_part hp⟩).2
    have hpos' := collarPoint_pos ((codim_linkSumValue hn j f w).trans_le hjk) hpos
    refine ⟨Fintype.linearIndependent_iff.2 fun g hg ↦ ?_, fun d hd ↦ ?_⟩
    · let w' : Fin (n - (j : ℕ)) → Ambient n := fun d ↦ w.2 (d.castLE (Nat.sub_le _ _))
      let u : Fin (n - (j : ℕ)) → EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) := fun d ↦
        unslots (show k + (n - (k + 1) + 1) = n by omega) (w' d).2
      have hu : ∀ d, (w' d).2 = slots k (u d) := fun d ↦
        (slots_unslots _ _ fun i hi ↦ by
          have h2 := hw.2 (d.castLE (Nat.sub_le _ _))
          rw [dif_pos (show ((d.castLE (Nat.sub_le _ _) : Fin n) : ℕ) < n - j from d.2)] at h2
          exact ((hx.2 j _ h2).1 i hi).2).symm
      let A : ℕ → ℝ := ∑ d, g d • (w' d).1
      let U := ∑ d, g d • u d
      let e : Ambient n := combLinear hn f U
      have he : e ∈ verticalTangent (doublePart σ β k) (collarPoint k p) := by
        show ∑ q, U q • f (Fin.castLE _ q) ∈ _
        exact Submodule.sum_mem _ fun q _ ↦
          Submodule.smul_mem _ _ (doubleValue_frame h (by omega) hp hpos' _).1
      let L : (ℕ → ℝ) →ₗ[ℝ] Ambient n :=
        { toFun := fun a ↦ (linkEmb (k + 1) k a, 0)
          map_add' := fun a b ↦ Prod.ext (linkEmb_add k.le_succ a b) (by simp)
          map_smul' := fun b a ↦ Prod.ext (by
            simp only [linkEmb_eq_push]
            exact push_smul (linkCoord_injective k.le_succ) b a) (by simp) }
      obtain ⟨he₀, hA⟩ := moveVector_injective_of_mem h le_rfl k.le_succ hp he A (by
        show _ = (0 : Ambient n)
        rw [show ((collarMove k e.1 + linkEmb (k + 1) k A, e.2) : Ambient n) =
          L A + moveVector n k e from Prod.ext (add_comm _ _) (zero_add _).symm]
        simp only [A, e, U, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
        refine (Finset.sum_congr rfl fun d _ ↦ congrArg (g d • ·) ?_).trans hg
        exact congrArg (L (w' d).1 + ·) (collarComb_moveFrame hn f (u d)).symm)
      have hU : U = 0 := by
        obtain ⟨hli, -⟩ := h.span_frame (by omega) hp hpos'
        refine WithLp.ofLp_injective 2 (funext fun q ↦ ?_)
        exact Fintype.linearIndependent_iff.1
          (hli.comp (Fin.cast (show n - (k + 1) + 1 = n - k by omega)) (Fin.cast_injective _))
          (fun q ↦ U q) he₀ q
      refine Fintype.linearIndependent_iff.1 (hw.linearIndependent hx) g (Prod.ext ?_ ?_)
      · rw [Prod.fst_sum]
        exact hA
      · rw [Prod.snd_sum]
        let S : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] Fin n → ℝ :=
          { toFun := slots k, map_add' := slots_add, map_smul' := slots_smul }
        calc ∑ d, (g d • w' d).2 = ∑ d, g d • S (u d) :=
              Finset.sum_congr rfl fun d _ ↦ congrArg (g d • ·) (hu d)
          _ = S U := by simp [U]
          _ = 0 := by rw [hU, map_zero]
    · show joinVector hn _ (w.2 d) = 0
      rw [hw.eq_zero hd, joinVector_zero]

/-- **Vectors on the moved wall** are moved tangent vectors of the wall. -/
theorem IsProductValue.exists_tangent_wall (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) (hv : IsProductValue x σ β p v) (hc : codim v = k + 1) (d : Fin n) :
    ∃ e ∈ verticalTangent (doublePart σ β (k + 1)) (collarPoint k p),
      v.2 d = (collarMove k e.1, e.2) := by
  obtain ⟨hp, rfl⟩ := hv.exists_wall hn hx h hc
  exact ⟨_, (doubleValue_frame h (by omega) hp (fun q hq ↦ by omega) d).1, rfl⟩

/-- **Vectors over a stratum of the link** are sums of a moved tangent vector of the double and a
tangent vector of the double of the link. -/
theorem IsProductValue.exists_tangent_sum (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) (hv : IsProductValue x σ β p v) (hc : codim v = (j : ℕ))
    (hpos : ∀ q < k + 1 - codim v, 0 ≤ coordPart n p.1.1 q) {r : ℕ}
    {P : PBordSimplex r (k - j) 0 ![] 0}
    (hP : ∀ e w, IsLinkFrame x j e w → ∀ d : Fin n, ∃ b ∈ P.M,
      extendZero r b.1 = fold (k - j) e ∧ ∃ vE ∈ verticalSpace P.M b,
        ∃ u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)),
          w.2 d = (extendZero r vE.1, slots k u)) (d : Fin n) :
    ∃ e ∈ verticalTangent (doublePart σ β k) (collarPoint k p), ∃ b ∈ P.M,
      extendZero r b.1 = linkBack k (coordPart n p.1.1) ∧ ∃ vE ∈ verticalSpace P.M b,
        v.2 d = (collarMove k e.1 + linkEmb (k + 1) k (extendZero r vE.1), e.2) := by
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  obtain ⟨w, hw, hp, rfl⟩ := hv.exists_sum hn hx h hc
  have hfold : fold (k - j) (linkBack k (coordPart n p.1.1)) =
      linkBack k (coordPart n p.1.1) := by
    funext q
    simp only [fold]
    split_ifs with hq
    · refine abs_of_nonneg ?_
      simp only [linkBack, Function.comp_apply, linkCoord_of_lt (show q < k by omega)]
      exact hpos _ (by rw [codim_linkSumValue]; omega)
    · rfl
  obtain ⟨b, hb, hbe, vE, hvE, u, hwd⟩ := hP _ w hw d
  set f := (doubleValue σ k ⟨_, σ.family.mem_total_of_mem_part hp⟩).2
  refine ⟨collarComb hn f u, Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
    (doubleValue_frame h (by omega) hp (collarPoint_pos (hc.trans_le hjk) hpos) _).1,
    b, hb, hbe.trans hfold, vE, hvE, ?_⟩
  show joinVector hn _ (w.2 d) = _
  rw [hwd, joinVector, unslots_slots, collarComb_moveFrame]
  exact Prod.ext (add_comm _ _) (zero_add _)

end CobordismSingularities.Collar
