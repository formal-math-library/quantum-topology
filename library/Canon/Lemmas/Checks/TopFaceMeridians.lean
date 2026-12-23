/-
The meridians of a string link come from the punctured top face.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.RayFree
import Canon.Lemmas.Tangle.LongitudeLoop
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The meridians of a string link and the punctured top face

cdm-vassiliev-book p. 379 takes the homomorphism of the free group to the group of a string link
that the inclusion of its top plane induces, the end points of the strings being removed.

* `Checks.TopFace.mem_face_iff`: the top face without the end points.
* `Checks.TopFace.exists_mulEquiv`: the meridian loops identify the free group with the fundamental
  group of this face, and `meridianHom` is the homomorphism that its inclusion induces.
-/

open Set unitInterval GoldmanTuraev TangleB

noncomputable section

namespace Checks.TopFace

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The part of the top face of the box of a string link that misses the strings. -/
def face (L : TangleB n 0) : Set (ℝ × ℝ × ℝ) := {q | q ∈ L.complement ∧ q.2.2 = L.height}

/-- It is the top face without the end points of the strings. -/
theorem mem_face_iff (hL : L.IsStringLink p) {q : ℝ × ℝ × ℝ} :
    q ∈ face L ↔ (q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Icc (-1 : ℝ) 1 ∧ q.2.2 = L.height) ∧
      ∀ i, q ≠ (p i, 0, L.height) := by
  have hw : L.width = 1 := hL.1
  constructor
  · rintro ⟨⟨⟨h1, h2, -⟩, hc⟩, h3⟩
    refine ⟨⟨hw ▸ h1, h2, h3⟩, fun i hi => hc (Or.inl (mem_iUnion.2 ⟨i, 0, ?_, ?_⟩))⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · rw [(hL.2 i).1, hi]
  · rintro ⟨⟨h1, h2, h3⟩, hne⟩
    refine ⟨hL.mem_complement_top ⟨hw.symm ▸ h1, h2, h3.symm ▸ L.height_pos.le, h3.le⟩ h3 ?_, h3⟩
    by_contra! h
    obtain ⟨h4, i, h5⟩ := h
    exact hne i (Prod.ext h5 (Prod.ext h4 h3))

/-- The base point of the complement, in the top face. -/
def base (L : TangleB n 0) : face L := ⟨L.basePoint, L.basePoint.2, rfl⟩

/-- The inclusion of the top face without the end points in the complement. -/
def incl (L : TangleB n 0) : C(face L, L.complement) := ⟨fun q => ⟨q, q.2.1⟩, by fun_prop⟩

/-- The inclusion sends the base point of the top face to that of the complement. -/
theorem incl_base (L : TangleB n 0) : incl L (base L) = L.basePoint := rfl

/-- The homomorphism of fundamental groups that the inclusion of the top face induces. -/
def inclHom (L : TangleB n 0) :
    (FundamentalGroup (face L) (base L))ᵐᵒᵖ →* (FundamentalGroup L.complement L.basePoint)ᵐᵒᵖ :=
  MonoidHom.op (FundamentalGroup.mapOfEq (incl L) (incl_base L))

/-- The end points of the strings from left to right, with upward rays. -/
def rays (hL : L.IsStringLink p) : Rays n where
  foot k := !₂[p (Tuple.sort p k), 0]
  base := !₂[L.width / 2, -1]
  strictMono := by
    simpa [Function.comp_def] using (Tuple.monotone_sort p).strictMono_of_injective
      (hL.point_injective.comp (Tuple.sort p).injective)
  below := by simp

/-- The end points of the strings are the feet of the rays. -/
theorem mem_range_foot_iff (hL : L.IsStringLink p) {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ range (rays hL).foot ↔ ∃ i, v 0 = p i ∧ v 1 = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨Tuple.sort p k, by simp [rays], by simp [rays]⟩
  · rintro ⟨i, h0, h1⟩
    refine ⟨(Tuple.sort p).symm i, ?_⟩
    ext j
    fin_cases j <;> simp [rays, h0, h1]

/-- The top face in the plane without the end points. -/
def toPlane (hL : L.IsStringLink p) : C(face L, (rays hL).space) where
  toFun q := ⟨!₂[q.1.1, q.1.2.1], fun h => by
    obtain ⟨i, h0, h1⟩ := (mem_range_foot_iff hL).1 h
    exact ((mem_face_iff hL).1 q.2).2 i (Prod.ext h0 (Prod.ext h1 q.2.2))⟩
  continuous_toFun := by fun_prop

/-- A point between a number and its nearest point in an interval lies inside the interval only if
the number does. -/
theorem eq_of_combo {a b x y t : ℝ} (h1 : t ≤ 1) (hy : y ∈ Ioo a b)
    (h : (1 - t) * x + t * max a (min b x) = y) : x = y := by
  obtain ⟨hay, hyb⟩ := hy
  rcases le_total x a with hx | hx
  · rw [min_eq_right (by linarith), max_eq_left hx] at h
    nlinarith
  rcases le_total b x with hb | hb
  · rw [min_eq_left hb, max_eq_right (by linarith)] at h
    nlinarith
  · rw [min_eq_right hb, max_eq_right hx] at h
    linarith

/-- The nearest point of the rectangle. -/
def clamp (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[max 0 (min 1 (v 0)), max (-1) (min 1 (v 1))]

/-- The segment from a point to the nearest point of the rectangle meets no further end point. -/
theorem combo_mem_space (hL : L.IsStringLink p) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ (rays hL).space) (t : I) :
    (1 - (t : ℝ)) • v + (t : ℝ) • clamp v ∈ (rays hL).space := by
  intro h
  obtain ⟨i, h0, h1⟩ := (mem_range_foot_iff hL).1 h
  refine hv ((mem_range_foot_iff hL).2 ⟨i, ?_, ?_⟩)
  · exact eq_of_combo t.2.2 (hL.point_mem i) (by simpa [clamp] using h0)
  · exact eq_of_combo (a := -1) (b := 1) t.2.2 (by norm_num) (by simpa [clamp] using h1)

/-- The plane without the end points retracts to the top face. -/
def ofPlane (hL : L.IsStringLink p) : C((rays hL).space, face L) where
  toFun v := ⟨(clamp v 0, clamp v 1, L.height), (mem_face_iff hL).2
    ⟨⟨by simp [clamp], by simp [clamp], rfl⟩, fun i hi => by
      have h := combo_mem_space hL v.2 1
      refine h ((mem_range_foot_iff hL).2 ⟨i, ?_, ?_⟩)
      · simpa using congrArg Prod.fst hi
      · simpa using congrArg (fun q => q.2.1) hi⟩⟩
  continuous_toFun := by
    unfold clamp
    fun_prop

/-- The retraction fixes the top face. -/
theorem ofPlane_toPlane (hL : L.IsStringLink p) (q : face L) : ofPlane hL (toPlane hL q) = q := by
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, -⟩ := (mem_face_iff hL).1 q.2
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ h5.symm))
  · simp [ofPlane, toPlane, clamp, h1, h2]
  · simp [ofPlane, toPlane, clamp, h3, h4]

/-- In the plane the base point of the top face is the base point of the rays. -/
theorem toPlane_base (hL : L.IsStringLink p) : toPlane hL (base L) = (rays hL).basePoint := rfl

/-- The retraction sends the base point of the rays to that of the top face. -/
theorem ofPlane_basePoint (hL : L.IsStringLink p) : ofPlane hL (rays hL).basePoint = base L :=
  ofPlane_toPlane hL (base L)

/-- The retraction identifies the fundamental groups. -/
theorem push_bijective (hL : L.IsStringLink p) :
    Function.Bijective ((rays hL).push (ofPlane hL) (ofPlane_basePoint hL)
      (Path.Homotopic.Quotient.refl (base L))) := by
  constructor
  · refine (rays hL).push_injective _ _ _ (toPlane hL) (toPlane_base hL) fun l => ⟨?_⟩
    have hb : clamp (rays hL).base = (rays hL).base :=
      congrArg (fun q : (rays hL).space => q.1) (congrArg (toPlane hL) (ofPlane_basePoint hL))
    exact
      { toFun := fun q => ⟨_, combo_mem_space hL (l q.2).2 q.1⟩
        continuous_toFun := by unfold clamp; fun_prop
        map_zero_left := fun t => Subtype.ext (by simp)
        map_one_left := fun t => Subtype.ext (by simp; rfl)
        prop' := fun u t ht => Subtype.ext (by
          have hl : (l t).1 = (rays hL).base := by
            rcases ht with rfl | rfl
            exacts [congrArg Subtype.val l.source, congrArg Subtype.val l.target]
          change (1 - (u : ℝ)) • (l t).1 + (u : ℝ) • clamp (l t).1 = (l t).1
          rw [hl, hb, ← add_smul, sub_add_cancel, one_smul]) }
  · intro y
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
    let l' : Path (rays hL).basePoint (rays hL).basePoint := l.map (toPlane hL).continuous
    have hl' : (l'.map (ofPlane hL).continuous).cast (ofPlane_basePoint hL).symm
        (ofPlane_basePoint hL).symm = l := Path.ext (funext fun t => ofPlane_toPlane hL (l t))
    refine ⟨(rays hL).holOf (.mk l'), ((rays hL).push_holOf_basePoint _ _ _ l').trans ?_⟩
    rw [hl', hl, Path.Homotopic.Quotient.refl_trans]
    refine MulOpposite.unop_injective ?_
    exact Path.Homotopic.Quotient.trans_refl _

/-- The class of a loop in the top face goes to its class in the complement. -/
theorem inclHom_op_mk (l : Path (base L) (base L)) :
    inclHom L (.op (FundamentalGroup.fromPath (.mk l))) = .op (FundamentalGroup.fromPath (.mk
      ((l.map (incl L).continuous).cast (incl_base L).symm (incl_base L).symm))) := by
  exact congrArg MulOpposite.op (FundamentalGroup.mapOfEq_apply _ (incl_base L) _)

/-- Another bracketing of a product of five paths. -/
theorem mk_trans_five {X : Type*} [TopologicalSpace X] {a b c d e f : X} (p₁ : Path a b)
    (p₂ : Path b c) (p₃ : Path c d) (p₄ : Path d e) (p₅ : Path e f) :
    Path.Homotopic.Quotient.mk (p₁.trans (p₂.trans (p₃.trans (p₄.trans p₅)))) =
      .mk ((((p₁.trans p₂).trans p₃).trans p₄).trans p₅) := by
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- A relation between the points of two pairs of paths holds between those of their products. -/
theorem trans_rel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b c : X}
    {a' b' c' : Y} (r : X → Y → Prop) {p₁ : Path a b} {p₂ : Path b c} {q₁ : Path a' b'}
    {q₂ : Path b' c'} (h₁ : ∀ t, r (p₁ t) (q₁ t)) (h₂ : ∀ t, r (p₂ t) (q₂ t)) (t : I) :
    r (p₁.trans p₂ t) (q₁.trans q₂ t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [h₁ _, h₂ _]

/-- A segment at constant height is the one of the plane. -/
theorem segPath_val {s : Set (ℝ × ℝ × ℝ)} {x y : ℝ × ℝ × ℝ} (h : ∀ t : I, segPoint x y t ∈ s)
    {v w : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hx : x = (v 0, v 1, z)) (hy : y = (w 0, w 1, z))
    (t : I) : (segPath x y h t).1 = (Path.segment v w t 0, Path.segment v w t 1, z) := by
  subst hx hy
  change segPoint _ _ t = _
  simp [segPoint, AffineMap.lineMap_apply_module]
  ring

/-- The meridian loop runs along the broken line around an end point. -/
theorem exists_mk_meridianLoop_eq (hL : L.IsStringLink p) (i : Fin n) :
    ∃ γ : Path L.basePoint L.basePoint,
      Path.Homotopic.Quotient.mk (hL.meridianLoop i) = .mk γ ∧ ∀ t : I,
        (γ t).1 = (rayLoop !₂[L.width / 2, -1] (p i - gap p i) (p i + gap p i) (1 / 2) t 0,
          rayLoop !₂[L.width / 2, -1] (p i - gap p i) (p i + gap p i) (1 / 2) t 1, L.height) := by
  refine ⟨_, mk_trans_five _ _ _ _ _, fun t => ?_⟩
  let r (q : L.complement) (v : EuclideanSpace ℝ (Fin 2)) : Prop := q.1 = (v 0, v 1, L.height)
  refine trans_rel r (trans_rel r (trans_rel r (trans_rel r ?_ ?_) ?_) ?_) ?_ t
  all_goals exact segPath_val _ (by simp) (by simp)

/-- The loop around the end point of a ray goes to the meridian of its string. -/
theorem inclHom_push_gen (hL : L.IsStringLink p) (k : Fin n) :
    inclHom L ((rays hL).push (ofPlane hL) (ofPlane_basePoint hL) (.refl (base L))
        ((rays hL).gen k)) = hL.meridianHom (FreeGroup.of (Tuple.sort p k)) := by
  set i := Tuple.sort p k
  have hg := gap_pos hL.point_injective hL.point_mem i
  have hf : ∀ j, (rays hL).foot j 0 = p (Tuple.sort p j) := fun j => by simp [rays]
  have ha : p i - gap p i < (rays hL).foot k 0 := by rw [hf]; linarith
  have hb : (rays hL).foot k 0 < p i + gap p i := by rw [hf]; linarith
  have hH : ∀ j, (rays hL).foot j 1 < 1 / 2 := fun j => by simp [rays]
  have hother : ∀ j, j ≠ k → (rays hL).foot j 0 ∉ Icc (p i - gap p i) (p i + gap p i) := by
    intro j hj h
    rw [hf] at h
    have h1 := gap_le p i (x := p (Tuple.sort p j))
      (Or.inr (Or.inr ⟨_, (Tuple.sort p).injective.ne hj, rfl⟩))
    have h2 : |p (Tuple.sort p j) - p i| ≤ gap p i :=
      abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    linarith
  have hm := (rays hL).rayLoop_mem_space k ha hb hH hother
  obtain ⟨γ, hγ, hv⟩ := exists_mk_meridianLoop_eq hL i
  rw [← (rays hL).holOf_rayLoop k ha hb hH hother hm, hL.meridianHom_of, hγ]
  refine (congrArg (inclHom L) ((rays hL).push_holOf_basePoint (ofPlane hL) (ofPlane_basePoint hL)
    (.refl (base L)) ((rays hL).liftPath _ hm))).trans ?_
  have h1 : ∀ c : Path.Homotopic.Quotient (base L) (base L),
      ((Path.Homotopic.Quotient.refl (base L)).trans c).trans
        (Path.Homotopic.Quotient.refl (base L)).symm = c := fun c =>
    (congrArg (fun c => Path.Homotopic.Quotient.trans c _)
      (Path.Homotopic.Quotient.refl_trans c)).trans (Path.Homotopic.Quotient.trans_refl c)
  rw [h1, inclHom_op_mk]
  refine congrArg (fun c => MulOpposite.op (FundamentalGroup.fromPath (.mk c)))
    (Path.ext (funext fun t => ?_))
  let q : face L := ⟨(γ t).1, (γ t).2, by rw [hv]⟩
  have hq : toPlane hL q = ⟨_, hm t⟩ := Subtype.ext (by
    ext j
    fin_cases j
    exacts [congrArg Prod.fst (hv t), congrArg (fun q => q.2.1) (hv t)])
  exact congrArg (incl L) ((congrArg (ofPlane hL) hq).symm.trans (ofPlane_toPlane hL q))

/-- **The meridians of a string link come from the top face.**  The free group on the strings is
identified with the fundamental group of the top face without the end points, so that the meridians
are the homomorphism induced by the inclusion of this face in the complement. -/
theorem exists_mulEquiv (hL : L.IsStringLink p) :
    ∃ e : FreeGroup (Fin n) ≃* (FundamentalGroup (face L) (base L))ᵐᵒᵖ,
      hL.meridianHom = (inclHom L).comp e.toMonoidHom := by
  have hbij := (push_bijective hL).comp ⟨(rays hL).toPi_injective, (rays hL).toPi_surjective⟩
  let e := MulEquiv.ofBijective (((rays hL).push (ofPlane hL) (ofPlane_basePoint hL)
    (.refl (base L))).comp (rays hL).toPi) hbij
  refine ⟨(FreeGroup.freeGroupCongr (Tuple.sort p)).symm.trans e, FreeGroup.ext_hom _ _ fun i => ?_⟩
  obtain ⟨k, rfl⟩ := (Tuple.sort p).surjective i
  rw [← inclHom_push_gen]
  simp [e, Rays.toPi]

end Checks.TopFace
