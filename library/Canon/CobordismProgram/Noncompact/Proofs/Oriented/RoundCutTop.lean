import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutMiddle
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCells

/-!
# Cuts of round discs in the orbits

A cut of the circle of a round disc consists of the points of the disc in its box.  Read
backwards, it is the pairing of the frames with any surface with minima only that has the
reflected intervals, the tilted cap in that box as points and the reflected coordinate vectors
with label zero as values.

## Main results

* `CobordismProgram.Oriented.strNcToUpper_app_eq_of_cut`
* `CobordismProgram.Oriented.strNcToUpper_app_eq_of_roundCut`: at a cut of a round disc.
-/

open CategoryTheory Simplicial Opposite Set Bundle Canon Canon.Bordism HigherCat HigherBord
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Opens (value fieldBord)
open CobordismLow.Local (Index)
open CobordismGeneral.Values (reflectTimes reverseStructured reflectTimes_reflectTimes)

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  minimumModObj minimumIsModHom rotMinimumModObj rotMinimumIsModHom

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]
  (φ : C(Q, OrthonormalFrameB 2 E))
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)
  {L : SimplexCategoryᵒᵖ}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- Over a point of the disc in its box a cut has the class of the disc. -/
theorem isRepAt_of_cut {k : Fin 2 → ℕ} {k' : Fin 2 → ℕ} {l : ℕ}
    {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}
    {t : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k' l}
    (hG : ∀ z, z ∈ t.1.2 0 ↔ z ∈ p.1.2 0 ∧ z.1.1.2 ∈ boxFamily t.1.1)
    {s : ExtSimplex l} {β : OrthonormalFrameB 2 E} {v : StableTuple 2} {c w : Fin 2 → ℝ}
    (h : IsDiscData p s β v c) (hw : w 0 ^ 2 + w 1 ^ 2 < 4)
    (hb : ((discPoint v c w).2, s) ∈ boxFamily t.1.1) :
    IsRepAt t (discPoint v c w, s) (β, discFrame v c w) :=
  ⟨0, fun a ↦ (hG _).2 ⟨h.mem hw a, hb⟩⟩

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The points of a cut are those of the disc in its box. -/
theorem exists_of_mem_total_cut {k : Fin 2 → ℕ} {k' : Fin 2 → ℕ} {l : ℕ}
    {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}
    {t : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k' l}
    (hG : ∀ z, z ∈ t.1.2 0 ↔ z ∈ p.1.2 0 ∧ z.1.1.2 ∈ boxFamily t.1.1)
    {s : ExtSimplex l} {β : OrthonormalFrameB 2 E} {v : StableTuple 2} {c : Fin 2 → ℝ}
    (h : IsDiscData p s β v c) {e : Bordism.Ambient 2}
    (he : (e, s) ∈ t.forget.toFamily.total) :
    (∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧ discPoint v c w = e) ∧
      (e.2, s) ∈ boxFamily t.1.1 := by
  obtain ⟨i, z, hz, hze⟩ := mem_iUnion.1 he
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨hp, hb⟩ := (hG z).1 hz
  refine ⟨h.exists_of_mem_total (mem_iUnion.2 ⟨0, z, hp, hze⟩), ?_⟩
  rw [show z.1.1.2 = (e.2, s) from congrArg Prod.snd hze] at hb
  exact hb

/-- **A cut of a round disc read backwards is a surface with minima only paired with its
frames**, for any such surface with its intervals, points and values. -/
theorem strNcToUpper_app_eq_of_cut (k : (roundDiscs E : SSet.{0}).obj L)
    (T : ((Functor.uncurry.obj (ncPart E)).obj (lowIndex.obj cutIndex)).obj L)
    (hG : ∀ z, z ∈ T.1.1.2 (0 : Fin 1) ↔
      z ∈ k.1.1.1.2 (0 : Fin 1) ∧ z.1.1.2 ∈ boxFamily T.1.1.1)
    (q : (extComplex Q).obj L) {u : Canon.TopologicalSimplex L.unop.len → StableTuple 2}
    {c : Canon.TopologicalSimplex L.unop.len → Fin 2 → ℝ}
    (hd : ∀ s, IsDiscData k.1.1 (stdToExt s)
      (φ ((show C(ExtSimplex L.unop.len, Q) from q) (stdToExt s))) (u s) (c s))
    (σ : (minimumSub.toDiagram.obj (lowIndex.obj cutIndex)).obj L)
    (hI : (reverseStructured (1 : Fin 2) (strToFields (a := L.unop) T.1)).family.intervals =
      σ.1.family.intervals)
    (hσ : ∀ z : Point 2 L.unop.len, z ∈ σ.1.family.total ↔
      (∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧
          reflectTimes 1 (discPoint (u z.2) (c z.2) w) = z.1) ∧
        ((reflectTimes (1 : Fin 2) z.1).2, stdToExt z.2) ∈ boxFamily T.1.1.1)
    (hv : ∀ (z : σ.1.family.total) (w : Fin 2 → ℝ), w 0 ^ 2 + w 1 ^ 2 < 4 →
      reflectTimes 1 (discPoint (u z.1.2) (c z.1.2) w) = z.1.1 →
        value σ.1 z = (fun j ↦ reflectTimes 1 (discFrame (u z.1.2) (c z.1.2) w j), 0)) :
    ((strNcToUpper (Homeomorph.refl (OrthonormalFrameB 2 E)) fun _ _ ↦ rfl).app
        (lowIndex.obj cutIndex)).app L T =
      ((rotMinimumToClasses φ hφ).app (lowIndex.obj cutIndex)).app L
        ((PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q)
          (lowIndex.obj cutIndex)).app L (σ, q)) := by
  have hleft : ∀ z : Point 2 L.unop.len,
      (reflectTimes (1 : Fin 2) z.1, stdToExt z.2) ∈ T.1.forget.toFamily.total ↔
        z ∈ σ.1.family.total := fun z ↦ by
    refine Iff.trans ⟨fun h ↦ ?_, fun ⟨⟨w, hw, he⟩, hb⟩ ↦ ?_⟩ (hσ z).symm
    · obtain ⟨⟨w, hw, he⟩, hb⟩ := exists_of_mem_total_cut hG (hd z.2) h
      exact ⟨⟨w, hw, by rw [he, reflectTimes_reflectTimes]⟩, hb⟩
    · rw [← he, reflectTimes_reflectTimes] at hb ⊢
      exact mem_iUnion.2 ⟨(0 : Fin 1), _, (hG _).2 ⟨(hd z.2).mem hw 0, hb⟩, rfl⟩
  have htot : ∀ z : Point 2 L.unop.len,
      z ∈ (reverseStructured (1 : Fin 2) (strToFields (a := L.unop) T.1)).family.total ↔
        z ∈ σ.1.family.total := fun z ↦
    ((CobordismGeneral.Values.mem_total_reverseFamily (1 : Fin 2)).trans
      ⟨fun h ↦ FramedParamFamily.mem_total_of_mem_pull (g := stdIncl L.unop.len) h,
        fun h ↦ by
          show _ ∈ (T.1.forget.toFamily.pull (stdIncl L.unop.len)).total
          rw [ParamFamily.total_pull]
          exact h⟩).trans (hleft z)
  refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun z hz hz' ↦ ?_)
  · exact BordismFamily.ext hI (funext fun β ↦ Set.ext fun z ↦
      (mem_part_iff_mem_total _ β z).trans ((htot z).trans (mem_part_iff_mem_total _ β z).symm))
  · obtain ⟨⟨w, hw, he⟩, hb⟩ := (hσ z).1 hz'
    have hq : reflectTimes (1 : Fin 2) z.1 = discPoint (u z.2) (c z.2) w := by
      rw [← he, reflectTimes_reflectTimes]
    rw [hq] at hb
    let β := φ ((show C(ExtSimplex L.unop.len, Q) from q) (stdToExt z.2))
    refine Eq.trans (b := Quotient.mk (structureClassSetoid (n := 2) (OrthonormalFrameB 2 E))
      (β, fun j ↦ reflectTimes 1 (discFrame (u z.2) (c z.2) w j))) ?_ ?_
    · refine congrArg (fun x ↦ BaseChange.classMap
        (ContinuousMap.id (OrthonormalFrameB 2 E)) (fun _ _ ↦ rfl)
        ((structureClassType 2 (OrthonormalFrameB 2 E)).map
          (reflectTimes (1 : Fin 2)).toLinearMap x))
        (classAt_eq_of_isRepAt (⟨(reflectTimes 1 z.1, stdToExt z.2), (hleft z).2 hz'⟩ :
          T.1.forget.toFamily.total) (x := (β, discFrame (u z.2) (c z.2) w))
          (Eq.subst (motive := fun a ↦ IsRepAt T.1 (a, stdToExt z.2)
            (β, discFrame (u z.2) (c z.2) w)) hq.symm (isRepAt_of_cut hG (hd z.2) hw hb)))
    · exact (congrArg (fun x : (Fin 2 → Bordism.Ambient 2) × (ℝ × ℝ) ↦
        Quotient.mk (structureClassSetoid (n := 2) (OrthonormalFrameB 2 E)) (β, x.1))
        (hv ⟨z, hz'⟩ w hw he)).symm

/-- **A cut of a round disc read backwards**, at a vertex: it is paired with any surface with
minima only that has the intervals `[-4, -2]`, `[lo, hi]`, `[2, 4]` and `[2, 4]`, the tilted cap
over `2 < w₀ ^ 2 + w₁ ^ 2 < 4` as points, and the reflected coordinate vectors as values. -/
theorem strNcToUpper_app_eq_of_roundCut {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ ↦ ⦋2⦌)) _⦋0⦌} (h : IsCircleCut E k T)
    (q : (extComplex Q) _⦋0⦌) {v : StableTuple 2} {c : Fin 2 → ℝ}
    (hd : ∀ s, IsDiscData k.1.1 s (φ ((show C(ExtSimplex 0, Q) from q) s)) v c) {lo hi : ℝ}
    (hmid : ∀ s, (T.1.1.1 (0 : Fin 2)).a (1 : Fin 3) s = lo ∧
      (T.1.1.1 (0 : Fin 2)).b (1 : Fin 3) s = hi)
    (σ : (minimumSub.toDiagram.obj (lowIndex.obj cutIndex)) _⦋0⦌)
    (hI₀ : ∀ (j : Fin 3) s, (σ.1.family.intervals (0 : Fin 2)).lo j s = ![-4, lo, 2] j ∧
      (σ.1.family.intervals (0 : Fin 2)).hi j s = ![-2, hi, 4] j)
    (hI₁ : ∀ (j : Fin 1) s, (σ.1.family.intervals (1 : Fin 2)).lo j s = 2 ∧
      (σ.1.family.intervals (1 : Fin 2)).hi j s = 4)
    (hσ : ∀ z : Point 2 0, z ∈ σ.1.family.total ↔
      ∃ w : Fin 2 → ℝ, (2 < w 0 ^ 2 + w 1 ^ 2 ∧ w 0 ^ 2 + w 1 ^ 2 < 4) ∧
        reflectTimes 1 (discPoint v c w) = z.1)
    (hv : ∀ (z : σ.1.family.total) (w : Fin 2 → ℝ), w 0 ^ 2 + w 1 ^ 2 < 4 →
      reflectTimes 1 (discPoint v c w) = z.1.1 →
        value σ.1 z = (fun j ↦ reflectTimes 1 (discFrame v c w j), 0)) :
    ((strNcToUpper (Homeomorph.refl (OrthonormalFrameB 2 E)) fun _ _ ↦ rfl).app
        (lowIndex.obj cutIndex)).app (op ⦋0⦌) T =
      ((rotMinimumToClasses φ hφ).app (lowIndex.obj cutIndex)).app (op ⦋0⦌)
        ((PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q)
          (lowIndex.obj cutIndex)).app (op ⦋0⦌) (σ, q)) := by
  have hd' := fun s ↦ hd (stdToExt (l := 0) s)
  have hbox : ∀ (w : Fin 2 → ℝ) (s : ExtSimplex 0), w 0 ^ 2 + w 1 ^ 2 < 4 →
      (((discPoint v c w).2, s) ∈ boxFamily T.1.1.1 ↔ 2 < w 0 ^ 2 + w 1 ^ 2) := fun w s hw ↦ by
    have hc := (hd s).2.1
    obtain ⟨hl, hr⟩ := abs_lt.1 (show |c 0 * w 0 + c 1 * w 1| < 2 from abs_lt_of_sq_lt_sq
      (by nlinarith [sq_nonneg (c 0 * w 1 - c 1 * w 0), sq_nonneg (c 0), sq_nonneg (c 1)])
      zero_le_two)
    rw [mem_boxFamily_roundCut h]
    simp only [discPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun hb ↦ by linarith [hb.2.2],
      fun hb ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  have hdβ : ∀ s₀ s, IsDiscData k.1.1 s (φ ((show C(ExtSimplex 0, Q) from q) s₀)) v c :=
    fun s₀ s ↦ (show s₀ = s from (ExtSimplex.eq_vertex_zero s₀).trans
      (ExtSimplex.eq_vertex_zero s).symm) ▸ hd s
  refine strNcToUpper_app_eq_of_cut φ hφ k T (fun z ↦ ?_) q hd' σ ?_ (fun z ↦ ?_) hv
  · constructor
    · intro hz
      obtain ⟨w, a, ⟨hw2, hw4⟩, hzw⟩ := (mem_roundCut_iff h (hdβ z.1.1.2.2) z).1 hz
      refine ⟨((hd z.1.1.2.2).2.2 z rfl).2 ⟨w, a, hw4, hzw⟩, ?_⟩
      rw [hzw]
      exact (hbox w _ hw4).2 hw2
    · rintro ⟨hk, hb⟩
      obtain ⟨w, a, hw4, hzw⟩ := ((hd z.1.1.2.2).2.2 z rfl).1 hk
      refine (mem_roundCut_iff h (hdβ z.1.1.2.2) z).2 ⟨w, a, ⟨?_, hw4⟩, hzw⟩
      rw [hzw] at hb
      exact (hbox w _ hw4).1 hb
  · refine funext fun i ↦ IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_)
      (funext fun j ↦ funext fun s ↦ ?_)
    all_goals
      obtain ⟨⟨h0, h0'⟩, ⟨h2, h2'⟩, h1, h1'⟩ := intervals_roundCut h (stdToExt (l := 0) s)
      obtain ⟨hm, hm'⟩ := hmid (stdToExt (l := 0) s)
      revert j
      revert i
      refine Fin.forall_fin_two.2 ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · refine Eq.trans ?_ (hI₀ j s).1.symm
      revert j
      exact Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨hm, h2⟩⟩
    · refine Eq.trans ?_ (hI₁ j s).1.symm
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine Eq.trans (congrArg Neg.neg h1') ?_
      norm_num
    · refine Eq.trans ?_ (hI₀ j s).2.symm
      revert j
      exact Fin.forall_fin_succ.2 ⟨h0', Fin.forall_fin_two.2 ⟨hm', h2'⟩⟩
    · refine Eq.trans ?_ (hI₁ j s).2.symm
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine Eq.trans (congrArg Neg.neg h1) ?_
      norm_num
  · refine (hσ z).trans ⟨fun ⟨w, ⟨hw2, hw4⟩, he⟩ ↦ ⟨⟨w, hw4, he⟩, ?_⟩, fun ⟨⟨w, hw, he⟩, hb⟩ ↦ ?_⟩
    · rw [← he, reflectTimes_reflectTimes]
      exact (hbox w _ hw4).2 hw2
    · refine ⟨w, ⟨?_, hw⟩, he⟩
      rw [← he, reflectTimes_reflectTimes] at hb
      exact (hbox w _ hw).1 hb

end CobordismProgram.Oriented

end
