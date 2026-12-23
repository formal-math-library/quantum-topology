import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.DefectTQFT.AGS.BandCoordinatesRange
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# The loops of the handles in the disc with crossed bands

The loop of a handle runs in the disc, once forwards through the band of the handle and back in
the disc.  So a multiplicative function of paths that is trivial in the disc takes on it the
value that it takes on a line along the band.

## Main definitions

* `DefectTQFT.AGS.modelIndex`: the index in the model of the band of a loop.
* `DefectTQFT.AGS.modelMapCarrier`: the map of the surface, with values in the model.

## Main results

* `DefectTQFT.AGS.value_handleLoop`: the value on the loop of a handle.
-/

open Set Function FactorizationHomology MulOpposite
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

open Surface.BandModel BandCoordinates

variable {g : ℕ}

/-- The index in the model of the band of a loop. -/
def modelIndex (g : ℕ) : Fin (2 * g) ≃ Fin g ⊕ Fin g where
  toFun i := if (i : ℕ) % 2 = 0 then Sum.inr (⟨(i : ℕ) / 2, by omega⟩ : Fin g).rev
    else Sum.inl (⟨(i : ℕ) / 2, by omega⟩ : Fin g).rev
  invFun := Sum.elim (fun j => ⟨2 * (j.rev : ℕ) + 1, by omega⟩) fun j => ⟨2 * (j.rev : ℕ), by omega⟩
  left_inv i := by
    show Sum.elim _ _ (ite _ _ _) = i
    split_ifs with h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.rev_rev] <;>
      exact Fin.ext (by show _ = (i : ℕ); simp only; omega)
  right_inv x := by
    rcases x with j | j
    · exact (if_neg (show ¬(2 * (j.rev : ℕ) + 1) % 2 = 0 by omega)).trans (congrArg Sum.inl
        (Fin.rev_eq_iff.2 (Fin.ext (show (2 * (j.rev : ℕ) + 1) / 2 = j.rev by omega))))
    · exact (if_pos (show 2 * (j.rev : ℕ) % 2 = 0 by omega)).trans (congrArg Sum.inr
        (Fin.rev_eq_iff.2 (Fin.ext (show 2 * (j.rev : ℕ) / 2 = j.rev by omega))))

/-- The band of a loop is the band of the model with its index. -/
theorem band_modelIndex (i : Fin (2 * g)) : band g (modelIndex g i) = bandOf i := by
  show band g (ite _ _ _) = _
  unfold bandOf
  split_ifs <;> simp [band]

/-- The map of the surface of the standard pattern, with values in the model. -/
def modelMapCarrier (hg : 0 < g) :
    C(GluingPattern.Carrier.{0} (standardPattern g), ↥(carrier g)) :=
  ⟨fun m => ⟨modelMap g m, ((range_modelMap hg).subset ⟨m, rfl⟩).1⟩,
    (continuous_modelMap hg).subtype_mk _⟩

/-- The sheet of a handle in the model. -/
def sheetModel (hg : 0 < g) (i : Fin (2 * g)) :
    C(sheetSet (standardPattern g) i, ↥(carrier g)) :=
  (modelMapCarrier hg).comp (sheet _ i)

/-- Paths with ranges in a convex part of the sheet and the same ends are homotopic. -/
theorem homotopic_of_convex {i : Fin (2 * g)} {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S)
    (hsub : S ⊆ sheetSet (standardPattern g) i) {a b : sheetSet (standardPattern g) i}
    (p q : Path a b) (hp : ∀ t, (p t : EuclideanSpace ℝ (Fin 2)) ∈ S)
    (hq : ∀ t, (q t : EuclideanSpace ℝ (Fin 2)) ∈ S) : p.Homotopic q :=
  ⟨{ toFun := fun x => ⟨(1 - (x.1 : ℝ)) • (p x.2 : EuclideanSpace ℝ (Fin 2)) +
      (x.1 : ℝ) • (q x.2 : EuclideanSpace ℝ (Fin 2)),
      hsub (hS (hp _) (hq _) (by linarith [x.1.2.2]) x.1.2.1 (by ring))⟩
     continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
     map_zero_left := fun t => Subtype.ext (by simp)
     map_one_left := fun t => Subtype.ext (by simp)
     prop' := fun s t ht => by
      rcases ht with rfl | rfl <;> refine Subtype.ext ?_ <;>
        simp [← add_smul] }⟩

/-- The segment in the sheet between two points with the segment in it. -/
def sheetSegment {i : Fin (2 * g)} (a b : sheetSet (standardPattern g) i)
    (h : segment ℝ (a : EuclideanSpace ℝ (Fin 2)) b ⊆ sheetSet (standardPattern g) i) :
    Path a b where
  toFun t := ⟨Path.segment (a : EuclideanSpace ℝ (Fin 2)) b t,
      h (Path.range_segment (a : EuclideanSpace ℝ (Fin 2)) b ▸ ⟨t, rfl⟩)⟩
  continuous_toFun := (Path.segment (a : EuclideanSpace ℝ (Fin 2)) b).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment (a : EuclideanSpace ℝ (Fin 2)) b).source
  target' := Subtype.ext (Path.segment (a : EuclideanSpace ℝ (Fin 2)) b).target

/-- **The value on the loop of a handle.** -/
theorem value_handleLoop (hg : 0 < g)
    (Ψ : ∀ a b : ↥(carrier g), Path a b → (FreeGroup (Fin g ⊕ Fin g))ᵐᵒᵖ)
    (hmul : ∀ {a b c : ↥(carrier g)} (p : Path a b) (r : Path b c),
      Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r)
    (hhom : ∀ {a b : ↥(carrier g)} (p r : Path a b), p.Homotopic r → Ψ _ _ p = Ψ _ _ r)
    (hC : ∀ {a b : ↥(carrier g)} (p : Path a b), (∀ t, (p t : ℂ × ℝ) ∈ range disc) → Ψ _ _ p = 1)
    (hq : ∀ (x : Fin g ⊕ Fin g) (s : I) {a b : ↥(carrier g)} (p : Path a b),
      (∀ t, (p t : ℂ × ℝ) = band g x (s, t)) → Ψ _ _ p = op (FreeGroup.of x))
    (i : Fin (2 * g)) :
    Ψ _ _ ((handleLoop (standardPattern g) i).map (modelMapCarrier hg).continuous) =
      op (FreeGroup.of (modelIndex g i)) := by
  obtain ⟨hm, hr⟩ := handleMid_eq i
  have hrR : ((((standardPattern g).toEquiv (.inr i) : ℕ)) : ℝ) =
      (((standardPattern g).toEquiv (.inl i) : ℕ) : ℝ) + 2 := by rw [hr]; push_cast; rfl
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = (((standardPattern g).toEquiv (.inl i) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hj] at hm hrR
  let Col : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun x =>
      {q | q 0 = x ∧ q 1 ∈ Icc (-3 / 2 : ℝ) (1 / 2)}
  let Bar : Set (EuclideanSpace ℝ (Fin 2)) := {q | q 1 = -3 / 2 ∧ q 0 ∈ Icc (j + 1 / 2) (j + 5 / 2)}
  let Top : Set (EuclideanSpace ℝ (Fin 2)) := {q | 0 < q 1 ∧ q 1 < 1}
  have hcoord : ∀ k : Fin 2, IsLinearMap ℝ fun q : EuclideanSpace ℝ (Fin 2) => q k := fun k =>
    IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)
  have hColC : ∀ x, Convex ℝ (Col x) := fun x => (convex_hyperplane (hcoord 0) _).inter
    ((convex_halfSpace_ge (hcoord 1) _).inter (convex_halfSpace_le (hcoord 1) _))
  have hBarC : Convex ℝ Bar := (convex_hyperplane (hcoord 1) _).inter
    ((convex_halfSpace_ge (hcoord 0) _).inter (convex_halfSpace_le (hcoord 0) _))
  have hTopC : Convex ℝ Top := (convex_halfSpace_gt (hcoord 1) 0).inter
    (convex_halfSpace_lt (hcoord 1) 1)
  -- below the strip the middle of the band
  have hbelow : ∀ q : EuclideanSpace ℝ (Fin 2), q 1 ≤ 0 →
      (q ∈ Col (j + 1 / 2) ∨ q ∈ Col (j + 5 / 2) ∨ q ∈ Bar) →
      across i q = 1 / 2 := by
    rintro q hy (⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ | ⟨h1, h0, h0'⟩)
    · rw [across, hm, h0, abs_of_neg (by linarith), max_eq_left (by linarith)]
      ring
    · rw [across, hm, h0, abs_of_pos (by linarith), max_eq_left (by linarith)]
      ring
    · have : |q 0 - handleMid i| ≤ 1 := by
        rw [hm, abs_le]
        constructor <;> linarith
      rw [across, h1, max_eq_right (by linarith)]
      ring
  have hsheet : ∀ q : EuclideanSpace ℝ (Fin 2),
      (q ∈ Top ∨ q ∈ Col (j + 1 / 2) ∨ q ∈ Col (j + 5 / 2) ∨ q ∈ Bar) →
      q ∈ sheetSet (standardPattern g) i := by
    intro q hq
    by_cases hy : 0 < q 1
    · refine Or.inl ⟨hy, ?_⟩
      rcases hq with h | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
      · exact h.2
      all_goals linarith
    · rw [not_lt] at hy
      have h := hbelow q hy (hq.resolve_left fun h => hy.not_gt h.1)
      exact Or.inr ((mem_band_iff i hy).2 (by rw [h]; norm_num))
  -- the value of the function on segments
  let pt : ∀ q : EuclideanSpace ℝ (Fin 2), q ∈ sheetSet (standardPattern g) i →
      sheetSet (standardPattern g) i :=
    fun q h => ⟨q, h⟩
  let V : ∀ {a b : sheetSet (standardPattern g) i}, Path a b → (FreeGroup (Fin g ⊕ Fin g))ᵐᵒᵖ :=
    fun p => Ψ _ _ (p.map (sheetModel hg i).continuous)
  have hVmul : ∀ {a b c : sheetSet (standardPattern g) i} (p : Path a b) (r : Path b c),
      V (p.trans r) = V p * V r := fun p r => by
    show Ψ _ _ _ = _
    rw [Path.map_trans]
    exact hmul _ _
  have hVhom : ∀ {a b : sheetSet (standardPattern g) i} (p r : Path a b), p.Homotopic r →
      V p = V r := fun p r h => hhom _ _ (h.map (sheetModel hg i))
  have hVdisc : ∀ {a b : sheetSet (standardPattern g) i} (p : Path a b),
      (∀ t, 0 ≤ (p t : EuclideanSpace ℝ (Fin 2)) 1) → V p = 1 := fun p hp => by
    refine hC _ fun t => ?_
    show modelMap g (sheet _ i (p t)) ∈ range disc
    have hmem := (p t).2
    have hy1 : (p t : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (0 : ℝ) 1 := ⟨hp t, by
      rcases hmem with h | h
      · exact h.2.le
      · rcases h.2 with h | h
        · exact h.1.le
        · linarith [h.1, hp t]⟩
    refine ⟨⟨discPoint g (p t : EuclideanSpace ℝ (Fin 2)), mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · rw [discPoint, norm_mul, Circle.norm_coe, one_mul]
      exact StripDisc.norm_point_le (halfArc_pos hg) (halfArc_lt_pi hg) _ hy1
    · exact (modelMap_of_nonneg (m := sheet _ i (p t)) (hp t)).symm
  -- the points
  let A₁ : EuclideanSpace ℝ (Fin 2) := footVec ((standardPattern g).toEquiv (.inl i)) (1 / 2)
  let B₁ : EuclideanSpace ℝ (Fin 2) := footVec ((standardPattern g).toEquiv (.inl i)) (-3 / 2)
  let C₁ : EuclideanSpace ℝ (Fin 2) := footVec ((standardPattern g).toEquiv (.inl i)) 0
  let A₂ : EuclideanSpace ℝ (Fin 2) := footVec ((standardPattern g).toEquiv (.inr i)) (1 / 2)
  let B₂ : EuclideanSpace ℝ (Fin 2) := footVec ((standardPattern g).toEquiv (.inr i)) (-3 / 2)
  let C₂ : EuclideanSpace ℝ (Fin 2) := footVec ((standardPattern g).toEquiv (.inr i)) 0
  have e1 : ∀ y, footVec ((standardPattern g).toEquiv (.inl i)) y 0 = j + 1 / 2 ∧
      footVec ((standardPattern g).toEquiv (.inl i)) y 1 = y := fun y => by simp [footVec, hj]
  have e2 : ∀ y, footVec ((standardPattern g).toEquiv (.inr i)) y 0 = j + 5 / 2 ∧
      footVec ((standardPattern g).toEquiv (.inr i)) y 1 = y := fun y => by
    simp [footVec, hrR]; ring
  have hv : baseVec ∈ Top := by norm_num [Top, baseVec]
  have hA₁T : A₁ ∈ Top := ⟨by rw [(e1 _).2]; norm_num, by rw [(e1 _).2]; norm_num⟩
  have hA₂T : A₂ ∈ Top := ⟨by rw [(e2 _).2]; norm_num, by rw [(e2 _).2]; norm_num⟩
  have hA₁ : A₁ ∈ Col (j + 1 / 2) := ⟨(e1 _).1, by rw [(e1 _).2]; norm_num, by rw [(e1 _).2]⟩
  have hB₁ : B₁ ∈ Col (j + 1 / 2) :=
    ⟨(e1 _).1, by rw [(e1 _).2], by rw [(e1 _).2]; norm_num⟩
  have hC₁ : C₁ ∈ Col (j + 1 / 2) :=
    ⟨(e1 _).1, by rw [(e1 _).2]; norm_num, by rw [(e1 _).2]; norm_num⟩
  have hA₂ : A₂ ∈ Col (j + 5 / 2) := ⟨(e2 _).1, by rw [(e2 _).2]; norm_num, by rw [(e2 _).2]⟩
  have hB₂ : B₂ ∈ Col (j + 5 / 2) :=
    ⟨(e2 _).1, by rw [(e2 _).2], by rw [(e2 _).2]; norm_num⟩
  have hC₂ : C₂ ∈ Col (j + 5 / 2) :=
    ⟨(e2 _).1, by rw [(e2 _).2]; norm_num, by rw [(e2 _).2]; norm_num⟩
  have hB₁' : B₁ ∈ Bar := ⟨(e1 _).2, by rw [(e1 _).1], by rw [(e1 _).1]; linarith⟩
  have hB₂' : B₂ ∈ Bar := ⟨(e2 _).2, by rw [(e2 _).1]; linarith, by rw [(e2 _).1]⟩
  have sT : Top ⊆ sheetSet (standardPattern g) i := fun q h => hsheet q (Or.inl h)
  have s1 : Col (j + 1 / 2) ⊆ sheetSet (standardPattern g) i := fun q h =>
    hsheet q (Or.inr (Or.inl h))
  have s2 : Col (j + 5 / 2) ⊆ sheetSet (standardPattern g) i := fun q h =>
    hsheet q (Or.inr (Or.inr (Or.inl h)))
  have sB : Bar ⊆ sheetSet (standardPattern g) i := fun q h =>
    hsheet q (Or.inr (Or.inr (Or.inr h)))
  let v := pt baseVec (sT hv)
  let a₁ := pt A₁ (s1 hA₁)
  let b₁ := pt B₁ (s1 hB₁)
  let c₁ := pt C₁ (s1 hC₁)
  let a₂ := pt A₂ (s2 hA₂)
  let b₂ := pt B₂ (s2 hB₂)
  let c₂ := pt C₂ (s2 hC₂)
  let p₁ := sheetSegment v a₁ ((hTopC.segment_subset hv hA₁T).trans sT)
  let p₂ := sheetSegment a₁ b₁ (((hColC _).segment_subset hA₁ hB₁).trans s1)
  let p₃ := sheetSegment b₁ b₂ ((hBarC.segment_subset hB₁' hB₂').trans sB)
  let p₄ := sheetSegment b₂ a₂ (((hColC _).segment_subset hB₂ hA₂).trans s2)
  let p₅ := sheetSegment a₂ v ((hTopC.segment_subset hA₂T hv).trans sT)
  have hloop : Ψ _ _ ((handleLoop (standardPattern g) i).map (modelMapCarrier hg).continuous) =
      V ((((p₁.trans p₂).trans p₃).trans p₄).trans p₅) := by
    refine VanKampen.congr_of_forall_eq Ψ _ _ fun t => ?_
    show modelMapCarrier hg (sheet _ i ⟨planeLoop (standardPattern g) i t, _⟩) =
      modelMapCarrier hg (sheet _ i _)
    refine congrArg (fun u => modelMapCarrier hg (sheet _ i u)) (Subtype.ext ?_)
    have hval : ∀ {a b : sheetSet (standardPattern g) i} (p : Path a b) (t : I),
        ((p t : sheetSet (standardPattern g) i) : EuclideanSpace ℝ (Fin 2)) =
            (p.map continuous_subtype_val) t :=
      fun p t => rfl
    show planeLoop (standardPattern g) i t = _
    rw [hval, Path.map_trans, Path.map_trans, Path.map_trans, Path.map_trans]
    rfl
  -- split the legs at the lower edge
  let p₂a := sheetSegment a₁ c₁ (((hColC _).segment_subset hA₁ hC₁).trans s1)
  let p₂b := sheetSegment c₁ b₁ (((hColC _).segment_subset hC₁ hB₁).trans s1)
  let p₄a := sheetSegment b₂ c₂ (((hColC _).segment_subset hB₂ hC₂).trans s2)
  let p₄b := sheetSegment c₂ a₂ (((hColC _).segment_subset hC₂ hA₂).trans s2)
  have hin : ∀ {a b : sheetSet (standardPattern g) i} (S : Set (EuclideanSpace ℝ (Fin 2)))
      (_ : Convex ℝ S)
      (h : segment ℝ (a : EuclideanSpace ℝ (Fin 2)) b ⊆ sheetSet (standardPattern g) i),
      (a : EuclideanSpace ℝ (Fin 2)) ∈ S → (b : EuclideanSpace ℝ (Fin 2)) ∈ S → ∀ t,
          ((sheetSegment a b h) t : EuclideanSpace ℝ (Fin 2)) ∈ S :=
    fun {a b} S hS h ha hb t => hS.segment_subset ha hb
        (Path.range_segment (a : EuclideanSpace ℝ (Fin 2)) b ▸ ⟨t, rfl⟩)
  have hsplit : ∀ {a b c : sheetSet (standardPattern g) i} (S : Set (EuclideanSpace ℝ (Fin 2)))
      (_ : Convex ℝ S)
      (_ : S ⊆ sheetSet (standardPattern g) i) (h : segment ℝ (a : EuclideanSpace ℝ (Fin 2)) c ⊆ _)
      (h' : segment ℝ (a : EuclideanSpace ℝ (Fin 2)) b ⊆ _)
      (h'' : segment ℝ (b : EuclideanSpace ℝ (Fin 2)) c ⊆ _),
      (a : EuclideanSpace ℝ (Fin 2)) ∈ S → (b : EuclideanSpace ℝ (Fin 2)) ∈ S →
          (c : EuclideanSpace ℝ (Fin 2)) ∈ S →
      V (sheetSegment a c h) = V (sheetSegment a b h') * V (sheetSegment b c h'') :=
    fun {a b c} S hS hsub h h' h'' ha hb hc => by
      rw [← hVmul]
      refine hVhom _ _ (homotopic_of_convex hS hsub _ _ (hin S hS h ha hc) fun t => ?_)
      rw [Path.trans_apply]
      split_ifs
      · exact hin S hS h' ha hb _
      · exact hin S hS h'' hb hc _
  have h2 : V p₂ = V p₂a * V p₂b := hsplit _ (hColC _) s1 _ _ _ hA₁ hC₁ hB₁
  have h4 : V p₄ = V p₄a * V p₄b := hsplit _ (hColC _) s2 _ _ _ hB₂ hC₂ hA₂
  have hnn : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 1} := convex_halfSpace_ge (hcoord 1) 0
  have z1 : V p₁ = 1 := hVdisc _ (hin _ hnn _ hv.1.le hA₁T.1.le)
  have z2 : V p₂a = 1 := hVdisc _ (hin _ hnn _ hA₁T.1.le (e1 0).2.ge)
  have z4 : V p₄b = 1 := hVdisc _ (hin _ hnn _ (e2 0).2.ge hA₂T.1.le)
  have z5 : V p₅ = 1 := hVdisc _ (hin _ hnn _ hA₂T.1.le hv.1.le)
  rw [hloop, hVmul, hVmul, hVmul, hVmul, h2, h4, z1, z2, z4, z5]
  simp only [one_mul, mul_one]
  rw [← hVmul, ← hVmul]
  -- the part in the band
  let P := (p₂b.trans p₃).trans p₄a
  have hP : ∀ t, (P t : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 ∧
      across i (P t : EuclideanSpace ℝ (Fin 2)) = 1 / 2 := by
    have hnp : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ 0} := convex_halfSpace_le (hcoord 1) 0
    have k1 : ∀ t, (p₂b t : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 ∧
        across i (p₂b t : EuclideanSpace ℝ (Fin 2)) = 1 / 2 := fun t => by
      have hy : (p₂b t : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 := hin (a := c₁) (b := b₁) _ hnp _
          (e1 0).2.le
        (show B₁ 1 ≤ 0 by rw [(e1 _).2]; norm_num) t
      exact ⟨hy, hbelow _ hy (Or.inl (hin _ (hColC _) _ hC₁ hB₁ t))⟩
    have k3 : ∀ t, (p₃ t : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 ∧
        across i (p₃ t : EuclideanSpace ℝ (Fin 2)) = 1 / 2 := fun t => by
      have hb : (p₃ t : EuclideanSpace ℝ (Fin 2)) ∈ Bar := hin _ hBarC _ hB₁' hB₂' t
      have hy : (p₃ t : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 := by rw [hb.1]; norm_num
      exact ⟨hy, hbelow _ hy (Or.inr (Or.inr hb))⟩
    have k4 : ∀ t, (p₄a t : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 ∧
        across i (p₄a t : EuclideanSpace ℝ (Fin 2)) = 1 / 2 := fun t => by
      have hy : (p₄a t : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 := hin (a := b₂) (b := c₂) _ hnp _
        (show B₂ 1 ≤ 0 by rw [(e2 _).2]; norm_num) (e2 0).2.le t
      exact ⟨hy, hbelow _ hy (Or.inr (Or.inl (hin _ (hColC _) _ hB₂ hC₂ t)))⟩
    intro t
    simp only [P, Path.trans_apply]
    split_ifs
    exacts [k1 _, k3 _, k4 _]
  have hpos : ∀ t, 0 < across i (P t : EuclideanSpace ℝ (Fin 2)) := fun t => by
    rw [(hP t).2]
    norm_num
  let τ : I → I := fun t => ⟨along i (P t : EuclideanSpace ℝ (Fin 2)), along_mem (hP t).1 (hpos t)⟩
  have hτc : Continuous τ := by
    have hPc : Continuous fun t => (P t : EuclideanSpace ℝ (Fin 2)) :=
      continuous_subtype_val.comp P.continuous
    have h0 : Continuous fun t => (P t : EuclideanSpace ℝ (Fin 2)) 0 - handleMid i :=
      ((PiLp.continuous_apply 2 _ 0).comp hPc).sub continuous_const
    refine Continuous.subtype_mk ((continuous_const.add (h0.div
      (h0.abs.sub ((PiLp.continuous_apply 2 _ 1).comp hPc)) fun t => ?_)).div_const 2) _
    exact (sub_pos_of_across_pos (hP t).1 (hpos t)).ne'
  let half : I := ⟨1 / 2, by norm_num⟩
  have hbmem : ∀ u : I, band g (modelIndex g i) (half, u) ∈ carrier g := fun u =>
    band_modelIndex i ▸ range_bandOf_subset i ⟨_, rfl⟩
  let Q : C(I, ↥(carrier g)) := ⟨fun u => ⟨band g (modelIndex g i) (half, u), hbmem u⟩,
    ((band g (modelIndex g i)).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hPQ : ∀ t, sheetModel hg i (P t) = Q (τ t) := by
    intro t
    refine Subtype.ext ?_
    show modelMap g (sheet _ i (P t)) = band g (modelIndex g i) (half, τ t)
    have hb : (P t : EuclideanSpace ℝ (Fin 2)) ∈ GluingPattern.markedInterval.band
        (standardPattern g) i :=
      (mem_band_iff i (hP t).1).2 (by rw [(hP t).2]; norm_num)
    refine ((modelMap_of_band hg (m := sheet _ i (P t)) (hP t).1 hb
      (congrArg _ (min_eq_left (hP t).1))).trans
        (bandPoint_eq (hP t).1 (hpos t) (by rw [(hP t).2]; norm_num))).trans ?_
    rw [band_modelIndex]
    congr 1
    exact Prod.ext (Subtype.ext (hP t).2) rfl
  have hends : τ 0 = 0 ∧ τ 1 = 1 := by
    constructor <;> refine Subtype.ext ?_
    · show along i (P 0 : EuclideanSpace ℝ (Fin 2)) = 0
      rw [P.source]
      show along i C₁ = 0
      rw [along, (e1 0).1, (e1 0).2, hm, abs_of_neg (by linarith)]
      field_simp
      ring
    · show along i (P 1 : EuclideanSpace ℝ (Fin 2)) = 1
      rw [P.target]
      show along i C₂ = 1
      rw [along, (e2 0).1, (e2 0).2, hm, abs_of_pos (by linarith)]
      field_simp
      ring
  -- straighten along the band
  let q₀ : Path (sheetModel hg i c₁) (sheetModel hg i c₂) :=
    { toFun := Q
      continuous_toFun := Q.continuous
      source' := by rw [← hends.1, ← hPQ, P.source]
      target' := by rw [← hends.2, ← hPQ, P.target] }
  rw [← hq (modelIndex g i) half q₀ fun t => rfl]
  refine hhom _ _ ⟨{
    toFun := fun x => Q ⟨(1 - (x.1 : ℝ)) * τ x.2 + (x.1 : ℝ) * x.2, by
      nlinarith [x.1.2.1, x.1.2.2, (τ x.2).2.1, x.2.2.1], by
      nlinarith [x.1.2.1, x.1.2.2, (τ x.2).2.2, x.2.2.2]⟩
    continuous_toFun := Q.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    map_zero_left := fun t => ((hPQ t).trans (congrArg Q (Subtype.ext (by simp)))).symm
    map_one_left := fun t => congrArg Q (Subtype.ext (by simp))
    prop' := fun s t ht => ?_ }⟩
  rcases ht with rfl | rfl
  · refine ((hPQ 0).trans (congrArg Q (Subtype.ext ?_))).symm
    simp [hends.1]
  · refine ((hPQ 1).trans (congrArg Q (Subtype.ext ?_))).symm
    simp [hends.2]

end DefectTQFT.AGS
