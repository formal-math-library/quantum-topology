/-
The meetings of a plane diagram with a ray from the puncture are the record of a path of faces.
-/
import Canon.Diagram.AnnularPresents
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.Raw.Drawing.RightValue
import Canon.Lemmas.Diagram.Raw.Drawing.RegionTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The meetings with a ray

Let a code be marked on a plane diagram that a ray from the origin meets transversally.  The list
of the sides from which the ray reaches the curves, in their order along the ray, satisfies the
condition `Diagram.PD.IsPuncturePath`.  The proof uses the winding numbers of the parts of the
drawing: they are constant along the ray and along the other parts between two meetings with
one part, and on a part they tell its faces apart.

## Main result

* `Diagram.PD.IsMarking.isPuncturePath`.
-/

open Set Filter ComplexCurve

open scoped Topology

noncomputable section

namespace Diagram

/-- The point of the ray of angle `α` at distance `r`, as a complex number. -/
theorem planeToComplex_rayPoint (α r : ℝ) :
    planeToComplex (AnnularPD.rayPoint α r) =
      (r : ℂ) * (Real.cos α + Real.sin α * Complex.I) := by
  refine Complex.ext ?_ ?_ <;>
    simp [planeToComplex_re, planeToComplex_im, AnnularPD.rayPoint, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

/-- The distance from the origin of the point of a ray. -/
theorem norm_rayPoint (α : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖AnnularPD.rayPoint α r‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [AnnularPD.rayPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  rw [show (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2 =
    r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one,
    Real.sqrt_sq hr]

namespace RawPD.ComplexDrawing.PartData

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k} {ι : Type} {L : ℕ}
  (M : A.PartData ι L)

/-- The part of a side: the piece of its dart, or its free curve. -/
def sidePart : P.Dart ⊕ (Fin L × Bool) → ι ⊕ Fin L :=
  Sum.map (fun d => M.piece d.1) Prod.fst

/-- The winding numbers of the part of a side, seen from that side. -/
def sideWinding : P.Dart ⊕ (Fin L × Bool) → (P.Dart → ℤ) → ℤ :=
  Sum.elim (A.rightWinding M.piece) fun p =>
    M.rightValue (M.free p.1) 0 (bif p.2 then -1 else 1) (.inr p.1)

/-- Just off the point `p` in the direction `w` one is on the side `σ` of its part. -/
def Faces (σ : P.Dart ⊕ (Fin L × Bool)) (p w : ℂ) : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] 0, M.partWinding (M.sidePart σ) (p + ε * w) = M.sideWinding σ

variable [DecidableEq ι] [Finite ι]

/-- The two sides of a free curve are told apart. -/
theorem sideWinding_free_ne (l : Fin L) :
    M.sideWinding (.inr (l, true)) ≠ M.sideWinding (.inr (l, false)) := by
  intro h
  change M.rightValue (M.free l) 0 (-1) (.inr l) = M.rightValue (M.free l) 0 1 (.inr l) at h
  have hone : ∀ a : (P.Dart → ℤ) → ℤ, ∀ v, v = PlaneMap.nestedValue
      (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) M.partWinding M.partPoint (.inr l) a →
      v (.inr l) = a := fun a v hv => by
    rw [hv]
    exact Function.update_self (β := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) (Sum.inr l) a _
  have h01 : (1 : (P.Dart → ℤ) → ℤ) ≠ 0 := fun h0 => by
    have := congrFun h0 0
    simp at this
  rcases Sym2.eq_iff.1 (M.rightValue_free_pair l 0 (s := 1) one_ne_zero) with ⟨a, b⟩ | ⟨a, b⟩
  · rw [hone 1 _ a, hone 0 _ b] at h
    exact h01 h.symm
  · rw [hone 0 _ a, hone 1 _ b] at h
    exact h01 h

/-- A dart at which the curve leaves has the points to its right on its side. -/
theorem faces_inl {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) {p w : ℂ}
    (hp : A.curve (A.comp d) (A.par d + o.sgn d * θ) = p)
    (hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0) :
    M.Faces (.inl d) p w := by
  filter_upwards [M.eventually_partWinding_eq_sideValue hθ hw] with ε hε
  rw [hp] at hε
  have h := hε.2 (.inl (M.piece d.1))
  refine h.trans ?_
  unfold sideValue PlaneMap.nestedValue
  exact Function.update_self (β := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) (Sum.inl (M.piece d.1))
    (A.rightWinding M.piece d) _

omit [DecidableEq ι] [Finite ι] in
/-- The two sides of a free curve. -/
theorem faces_inr (l : Fin L) (b : Bool) (t : ℝ) {w : ℂ}
    (hw : cross (((bif b then -1 else 1 : ℝ) : ℂ) * A.velocity (M.free l) t) w < 0) :
    M.Faces (.inr (l, b)) (A.curve (M.free l) t) w := by
  have hs : (bif b then -1 else 1 : ℝ) ≠ 0 := by cases b <;> simp
  filter_upwards [M.eventually_eq_rightValue (a := min t 0 - 1) (b := max t 0 + 1)
    (fun u _ => M.isSimple_free l u)
    (t := 0) (t' := t) ⟨by linarith [min_le_right t 0], by linarith [le_max_right t 0]⟩
    ⟨by linarith [min_le_left t 0], by linarith [le_max_left t 0]⟩ hs hw] with ε hε
  exact congrFun hε.2 (Sum.inr l)

omit [DecidableEq ι] [Finite ι] in
/-- A curve passes through the side's part. -/
theorem mem_partSet_inl {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) :
    A.curve (A.comp d) (A.par d + o.sgn d * θ) ∈ M.partSet (M.sidePart (.inl d)) :=
  curve_mem_pieceSet M.isPieceMap d (Ioo_subset_Icc_self hθ)

end RawPD.ComplexDrawing.PartData

namespace PD

open RawPD RawPD.ComplexDrawing RawPD.ComplexDrawing.PartData

variable {k : ℕ} {D : PD} {o : D.Orientation} {P : PlaneDiagram k} {comp : D.Dart → Fin k}
  {par : D.Dart → ℝ}

/-- **The meetings with a ray are the record of a path of faces.**  Let the code `D` be marked on
the plane diagram `P`, with `loop` naming the curves without crossings, and let the ray of angle
`α` meet `P` exactly at the parameters `hitPar m`, transversally and in this order of the
distances from the origin, reaching the curves there from the sides of the list `γ`.  Then `γ`
satisfies the condition of `Diagram.PD.IsPuncturePath`. -/
theorem IsMarking.isPuncturePath (hm : D.IsMarking o P comp par) {loop : Fin D.loops → Fin k}
    (hloop : Function.Injective loop) (hfree : ∀ l t, P (loop l) t ∉ P.crossings)
    (γ : List D.Side) (α : ℝ) (hitComp : Fin γ.length → Fin k) (hitPar : Fin γ.length → ℝ)
    (hmono : StrictMono fun m => ‖P (hitComp m) (hitPar m)‖)
    (hray : ∀ m, ∃ r > 0, P (hitComp m) (hitPar m) = AnnularPD.rayPoint α r)
    (hall : ∀ i t, (∃ r > 0, P i t = AnnularPD.rayPoint α r) →
      ∃ m, SameParam i (hitComp m) t (hitPar m))
    (htrans : ∀ m, planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m)) ≠ 0)
    (hmeet : ∀ m, AnnularPD.IsMeeting
      ⟨D, [], fun i => i.elim0⟩ o P comp par loop (hitComp m) (hitPar m) (γ.get m)) :
    D.IsPuncturePath γ := by
  classical
  obtain ⟨A, hcurve, hvel, hAc, hAp⟩ :=
    (PD.IsMarking.toRaw hm : D.toRaw.IsMarking o.toRaw P comp par).exists_complexDrawing
  subst hAc hAp
  -- the parts of the drawing
  let M : A.PartData (Quotient D.pieceSetoid) D.loops :=
    ⟨(fun c => Quotient.mk D.pieceSetoid c, loop), by
      refine ⟨⟨fun d => Quotient.sound ?_, fun c c' h => ?_⟩, Quotient.mk_surjective, hloop,
        fun d l h => ?_, fun l t i s hs => ?_⟩
      · exact D.reflTransGen_adj_symm (Relation.ReflTransGen.single ⟨d.2, rfl⟩)
      · exact Quotient.exact h
      · exact hfree l (A.par d) ((show A.comp d = loop l from h) ▸ hm.mem_crossings d)
      · rw [hcurve, hcurve] at hs
        by_contra hne
        exact hfree l t ⟨i, loop l, s, t, planeToComplex_injective hs, rfl, hne⟩⟩
  set u : ℂ := Real.cos α + Real.sin α * Complex.I with hu
  set r : Fin γ.length → ℝ := fun m => ‖P (hitComp m) (hitPar m)‖ with hr
  have hrpos : ∀ m, 0 < r m ∧ P (hitComp m) (hitPar m) = AnnularPD.rayPoint α (r m) := fun m => by
    obtain ⟨ρ, hρ, h⟩ := hray m
    have e : r m = ρ := by rw [hr]; simp only; rw [h, norm_rayPoint α hρ.le]
    exact ⟨e ▸ hρ, e ▸ h⟩
  have hpt : ∀ m, A.curve (hitComp m) (hitPar m) = (r m : ℂ) * u := fun m => by
    rw [hcurve, (hrpos m).2, planeToComplex_rayPoint]
  -- a point of a part on the ray is a meeting
  have hsame : ∀ i j : D.Side, M.sidePart i = M.sidePart j ↔ D.SamePiece i j := by
    rintro (d | p) (d' | q)
    · change Sum.inl _ = Sum.inl _ ↔ d'.1 ∈ _
      rw [Sum.inl.injEq, D.mem_ball_iff]
      exact ⟨Quotient.exact, fun h => Quotient.sound h⟩
    · exact iff_of_false Sum.inl_ne_inr fun h => h
    · exact iff_of_false Sum.inr_ne_inl fun h => h
    · exact (Sum.inr.injEq p.1 q.1).to_iff
  have hcross : ∀ (m : Fin γ.length) (e : ℝ),
      cross ((e : ℂ) * A.velocity (hitComp m) (hitPar m)) u =
        e / r m * planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m)) := by
    intro m e
    rw [← cross_planeToComplex, ← hvel, ← hcurve, hpt]
    have hne : (r m : ℝ) ≠ 0 := (hrpos m).1.ne'
    simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  have hneg : ∀ a b : ℂ, cross a (-b) = -cross a b := fun a b => cross_neg_right a b
  -- just before and just after a meeting
  have hfaces : ∀ m, A.curve (hitComp m) (hitPar m) ∈ M.partSet (M.sidePart (γ.get m)) ∧
      M.Faces (γ.get m) ((r m : ℂ) * u) (-u) ∧
      M.Faces (D.otherSide (γ.get m)) ((r m : ℂ) * u) u := by
    intro m
    have hr0 := (hrpos m).1
    have hdet := htrans m
    have hmm := hmeet m
    rcases hσ : γ.get m with d | ⟨l, b⟩
    · rw [hσ] at hmm
      simp only [AnnularPD.IsMeeting] at hmm
      set d' := if 0 < planeDet (deriv (P (hitComp m)) (hitPar m))
        (P (hitComp m) (hitPar m)) then d else D.edge d with hd'
      obtain ⟨hout, -, θ, hθ0, hθs, hθfree⟩ := hmm
      have hout' : o.toRaw.out d' = true := hout
      have hlen : A.len d' = A.step d' := if_pos hout'
      have hθ : θ ∈ Ioo 0 (A.len d') := by
        refine ⟨hθ0, ?_⟩
        by_contra hle
        rw [hlen, not_lt] at hle
        refine hθfree (A.step d') ⟨A.step_pos d' hout', hle⟩ ?_
        have he := A.curve_add_step hout'
        rw [RawPD.ComplexDrawing.point, hcurve, hcurve] at he
        rw [planeToComplex_injective he]
        exact hm.mem_crossings _
      have hsgn : o.toRaw.sgn d' = 1 := o.toRaw.sgn_of_out hout'
      have hp1 : A.curve (A.comp d') (A.par d' + o.toRaw.sgn d' * θ) = (r m : ℂ) * u := by
        rw [hsgn, one_mul, ← A.curve_eq_of_sameParam hθs, hpt]
      have hv1 : A.velocity (A.comp d') (A.par d' + o.toRaw.sgn d' * θ) =
          A.velocity (hitComp m) (hitPar m) := by
        rw [hsgn, one_mul, ← A.velocity_eq_of_sameParam hθs]
      -- the other end of the arc
      have hs2 := A.sameParam_arc d' θ
      have hθ2 : A.len d' - θ ∈ Ioo 0 (A.len (D.toRaw.edge d')) := by
        exact ⟨by linarith [hθ.2],
          (by linarith [hθ.1] : A.len d' - θ < A.len d').trans_eq (A.len_edge d').symm⟩
      have hp2 := (A.curve_eq_of_sameParam hs2).symm.trans hp1
      have hv2 := (A.velocity_eq_of_sameParam hs2).symm.trans hv1
      have hsgn2 : o.toRaw.sgn (D.toRaw.edge d') = -1 :=
        (o.toRaw.sgn_edge d').trans (congrArg Neg.neg hsgn)
      have hmem : A.curve (hitComp m) (hitPar m) ∈ M.partSet (M.sidePart (.inl d)) := by
        have h1 := M.mem_partSet_inl hθ
        rw [hp1, ← hpt m] at h1
        have hpc : M.sidePart (.inl d') = M.sidePart (.inl d) := by
          rw [hd']
          split_ifs
          · rfl
          · exact congrArg Sum.inl (M.isPieceMap.edge d)
        rwa [hpc] at h1
      refine ⟨hmem, ?_⟩
      rcases lt_or_gt_of_ne hdet with hneg' | hpos
      · have hde : D.edge d = d' := by rw [hd', if_neg hneg'.not_gt]
        have hed : D.toRaw.edge d' = d := by rw [← hde]; exact D.edge_edge d
        refine ⟨?_, ?_⟩
        · have h := M.faces_inl hθ2 (w := -u) hp2 (by
            rw [hv2, hsgn2, hneg, hcross, neg_lt_zero, neg_div, neg_mul]
            exact neg_pos.2 (mul_neg_of_pos_of_neg (by positivity) hneg'))
          rwa [hed] at h
        · have h := M.faces_inl hθ (w := u) hp1 (by
            rw [hv1, hsgn, hcross]
            exact mul_neg_of_pos_of_neg (by positivity) hneg')
          change M.Faces (.inl (D.edge d)) _ _
          rwa [hde]
      · have hde : d' = d := by rw [hd', if_pos hpos]
        rw [hde] at hθ hp1 hv1 hsgn hθ2 hp2 hv2 hsgn2
        refine ⟨M.faces_inl hθ hp1 ?_, M.faces_inl hθ2 hp2 ?_⟩
        · rw [hv1, hsgn, hneg, hcross, neg_lt_zero]
          exact mul_pos (by positivity) hpos
        · rw [hv2, hsgn2, hcross, neg_div, neg_mul, neg_lt_zero]
          exact mul_pos (by positivity) hpos
    · rw [hσ] at hmm
      obtain ⟨hl, hb⟩ : loop l = hitComp m ∧ (b = false ↔
          0 < planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m))) := hmm
      have hp : A.curve (M.free l) (hitPar m) = (r m : ℂ) * u := by
        rw [show M.free l = hitComp m from hl, hpt]
      refine ⟨⟨hitPar m, by rw [show M.free l = hitComp m from hl]⟩, ?_, ?_⟩
      · rw [← hp]
        refine M.faces_inr l b _ ?_
        rw [show M.free l = hitComp m from hl, hneg, hcross, neg_lt_zero]
        cases b
        · exact mul_pos (by simpa using hr0) (hb.1 rfl)
        · refine mul_pos_of_neg_of_neg (by simpa [neg_div] using hr0) ?_
          exact lt_of_le_of_ne (not_lt.1 fun h => by simpa using hb.2 h) hdet
      · change M.Faces (.inr (l, !b)) _ _
        rw [← hp]
        refine M.faces_inr l (!b) _ ?_
        rw [show M.free l = hitComp m from hl, hcross]
        cases b
        · exact mul_neg_of_neg_of_pos (by simpa [neg_div] using hr0) (hb.1 rfl)
        · refine mul_neg_of_pos_of_neg (by simpa using hr0) ?_
          exact lt_of_le_of_ne (not_lt.1 fun h => by simpa using hb.2 h) hdet
  have hnot : ∀ (ρ : ℝ), 0 < ρ → ∀ q, (ρ : ℂ) * u ∈ M.partSet q →
      ∃ m, r m = ρ ∧ M.sidePart (γ.get m) = q := by
    intro ρ hρ q hq
    obtain ⟨i, t, hit⟩ := M.partSet_subset_support q hq
    rw [hcurve, hu, ← planeToComplex_rayPoint] at hit
    obtain ⟨m, hm'⟩ := hall i t ⟨ρ, hρ, planeToComplex_injective hit⟩
    have heq : P (hitComp m) (hitPar m) = AnnularPD.rayPoint α ρ := by
      rw [← P.apply_eq_of_sameParam hm']
      exact planeToComplex_injective hit
    have hrm : r m = ρ := by rw [hr]; simp only; rw [heq, norm_rayPoint α hρ.le]
    refine ⟨m, hrm, ?_⟩
    by_contra hne
    refine (M.isPieceFamily.disjoint _ _ hne).le_bot ⟨?_, hq⟩
    rw [← hrm, ← hpt]
    exact (hfaces m).1
  -- segments of the ray
  set seg : Set ℝ → Set ℂ := fun I => (fun s : ℝ => (s : ℂ) * u) '' I with hseg
  have hsegpre : ∀ I : Set ℝ, IsPreconnected I → IsPreconnected (seg I) := fun I hI =>
    hI.image _ (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * u).continuousOn
  have hafter : ∀ m σ, M.Faces σ ((r m : ℂ) * u) u → ∀ a, r m < a →
      ∃ s ∈ Ioo (r m) a, M.partWinding (M.sidePart σ) ((s : ℂ) * u) = M.sideWinding σ := by
    intro m σ hσ a ha
    obtain ⟨ε, hε, hεI⟩ := (hσ.and (Ioo_mem_nhdsGT (sub_pos.2 ha))).exists
    refine ⟨r m + ε, ⟨by linarith [hεI.1], by linarith [hεI.2]⟩, ?_⟩
    rw [← hε]
    push_cast
    congr 1
    ring
  have hbefore : ∀ m σ, M.Faces σ ((r m : ℂ) * u) (-u) → ∀ a, a < r m →
      ∃ s ∈ Ioo a (r m), M.partWinding (M.sidePart σ) ((s : ℂ) * u) = M.sideWinding σ := by
    intro m σ hσ a ha
    obtain ⟨ε, hε, hεI⟩ := (hσ.and (Ioo_mem_nhdsGT (sub_pos.2 ha))).exists
    refine ⟨r m - ε, ⟨by linarith [hεI.2], by linarith [hεI.1]⟩, ?_⟩
    rw [← hε]
    push_cast
    congr 1
    ring
  have hpart : ∀ m, M.sidePart (D.otherSide (γ.get m)) = M.sidePart (γ.get m) := by
    intro m
    rcases γ.get m with d | ⟨l, b⟩
    · exact congrArg Sum.inl (M.isPieceMap.edge d)
    · rfl
  -- equal winding numbers on one part mean one face
  have hface : ∀ σ σ' : D.Side, M.sidePart σ = M.sidePart σ' →
      M.sideWinding σ = M.sideWinding σ' → D.SameFace σ σ' := by
    rintro (d | ⟨l, b⟩) (d' | ⟨l', b'⟩) hp hw
    · exact sameCycle_of_rightWinding_eq M.isPieceMap (Sum.inl.inj hp) hw
    · exact absurd hp Sum.inl_ne_inr
    · exact absurd hp Sum.inr_ne_inl
    · obtain rfl : l = l' := Sum.inr.inj hp
      change (l, b) = (l, b')
      cases b <;> cases b' <;> first
        | rfl
        | exact absurd hw (M.sideWinding_free_ne l)
        | exact absurd hw.symm (M.sideWinding_free_ne l)
  intro i j hij hp hs
  have hrij : r i < r j := hmono hij
  have hq : M.sidePart (γ.get j) = M.sidePart (γ.get i) := ((hsame _ _).2 hp).symm
  have hclear : ∀ s ∈ Ioo (r i) (r j), (s : ℂ) * u ∉ M.partSet (M.sidePart (γ.get i)) := by
    intro s hs' hmem
    obtain ⟨m, hm1, hm2⟩ := hnot s ((hrpos i).1.trans hs'.1) _ hmem
    refine hs m (hmono.lt_iff_lt.1 ?_) (hmono.lt_iff_lt.1 ?_) ((hsame _ _).1 hm2.symm)
    · exact hm1 ▸ hs'.1
    · exact hm1 ▸ hs'.2
  refine ⟨hface _ _ ((hpart i).trans hq.symm) ?_, fun a b hia hab hbj hpab hfl => ?_⟩
  · obtain ⟨s, hs1, e1⟩ := hafter i _ (hfaces i).2.2 (r j) hrij
    obtain ⟨s', hs2, e2⟩ := hbefore j _ (hfaces j).2.1 (r i) hrij
    rw [hpart i] at e1
    rw [hq] at e2
    rw [← e1, ← e2]
    refine M.isPieceFamily.eq_of_isPreconnected _ (seg (Ioo (r i) (r j)))
      (hsegpre _ isPreconnected_Ioo) (disjoint_left.2 ?_) _ ⟨s, hs1, rfl⟩ _ ⟨s', hs2, rfl⟩
    rintro y ⟨x, hx, rfl⟩
    exact hclear x hx
  · -- the piece of `i` and `j` and the ray up to it avoid the piece of `a`
    have hqab : M.sidePart (γ.get b) = M.sidePart (γ.get a) := ((hsame _ _).2 hpab).symm
    have hia' : r i < r a := hmono hia
    have hbj' : r b < r j := hmono hbj
    have hab' : r a ≤ r b := hmono.monotone hab
    have hne : M.sidePart (γ.get i) ≠ M.sidePart (γ.get a) := fun h =>
      hs a hia (lt_of_le_of_lt hab hbj) ((hsame _ _).1 h)
    set T : Set ℂ := seg (Ico (r i) (r a)) ∪ M.partSet (M.sidePart (γ.get i)) ∪
      seg (Ioc (r b) (r j)) with hT
    have hmem : ∀ m, (r m : ℂ) * u ∈ M.partSet (M.sidePart (γ.get m)) := fun m =>
      hpt m ▸ (hfaces m).1
    have hTpre : IsPreconnected T := by
      refine IsPreconnected.union ((r j : ℂ) * u) (Or.inr (hq ▸ hmem j))
        ⟨r j, ⟨hbj', le_rfl⟩, rfl⟩ ?_ (hsegpre _ isPreconnected_Ioc)
      exact IsPreconnected.union ((r i : ℂ) * u) ⟨r i, ⟨le_rfl, hia'⟩, rfl⟩ (hmem i)
        (hsegpre _ isPreconnected_Ico) (M.isPieceFamily.isConnected _).isPreconnected
    have hbetween : ∀ x, r i ≤ x → x ≤ r j → (x : ℂ) * u ∈ M.partSet (M.sidePart (γ.get a)) →
        r a ≤ x ∧ x ≤ r b := by
      intro x hx1 hx2 hx
      obtain ⟨m, hm1, hm2⟩ := hnot x ((hrpos i).1.trans_le hx1) _ hx
      have hmi : i < m := (hmono.le_iff_le.1 (hm1 ▸ hx1 : r i ≤ r m)).lt_of_ne fun h =>
        hne (h ▸ hm2)
      have hmj : m < j := (hmono.le_iff_le.1 (hm1 ▸ hx2 : r m ≤ r j)).lt_of_ne fun h =>
        hne (hq ▸ h ▸ hm2)
      obtain ⟨h1, h2⟩ := hfl m hmi hmj ((hsame _ _).1 hm2.symm)
      exact hm1 ▸ ⟨hmono.monotone h1, hmono.monotone h2⟩
    refine hface _ _ (((hsame _ _).2 hpab).trans (hpart b).symm) ?_
    obtain ⟨s, hs1, e1⟩ := hbefore a _ (hfaces a).2.1 (r i) hia'
    obtain ⟨s', hs2, e2⟩ := hafter b _ (hfaces b).2.2 (r j) hbj'
    rw [hpart b, hqab] at e2
    rw [← e1, ← e2]
    refine M.isPieceFamily.eq_of_isPreconnected _ T hTpre (disjoint_left.2 ?_) _
      (Or.inl (Or.inl ⟨s, ⟨hs1.1.le, hs1.2⟩, rfl⟩)) _ (Or.inr ⟨s', ⟨hs2.1, hs2.2.le⟩, rfl⟩)
    rintro y ((⟨x, hx, rfl⟩ | hy) | ⟨x, hx, rfl⟩) hy'
    · have := hbetween x hx.1 (le_trans hx.2.le (le_trans hab' hbj'.le)) hy'
      linarith [hx.2, this.1]
    · exact (M.isPieceFamily.disjoint _ _ hne).le_bot ⟨hy, hy'⟩
    · have := hbetween x (le_trans hia'.le (le_trans hab' hx.1.le)) hx.2 hy'
      linarith [hx.1, this.2]

end PD

end Diagram
