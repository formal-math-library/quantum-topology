import Canon.CobordismLow.Structured.Proofs.Generic.Thinning
import Canon.CobordismLow.Structured.Proofs.Stage.Deformations
import Canon.CobordismLow.Structured.Proofs.Tower.Existence
import Canon.CobordismLow.Structured.Proofs.Tower.Margin
import Canon.CobordismLow.Structured.Proofs.Tower.Top
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction

/-!
# The robust families model all bordisms

A family is moved, keeping it where it is over the boundary, until at each parameter its member
is thin over the box trimmed by one half.  When such members trimmed enough lie in a subdiagram
with margins, every family with robust boundary so deforms to a robust one, relative to the
boundary.  The last stage over the locally small bordisms of two open properties which cover all
values is such a subdiagram, so it is local in all bordisms with fields.

## Main results

* `CobordismLow.Tower.deforms_robustUnion`, `exists_deformation_robustUnion` (the same inside the
  robust families of a larger subdiagram).
* `CobordismLow.Tower.isLocal_stageTowerι_of_isOpen`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord value)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Tower

variable {n : ℕ} {D : FieldType n} {Y : Local.Sub (fieldBord D)}

/-- Some trimming of a member at a single parameter lies in the subdiagram. -/
def IsTrimmable (Y : Local.Sub (fieldBord D)) {d : Local.Index n}
    (y : ((fieldBord D).obj d) _⦋0⦌) : Prop :=
  ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), Y.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc) y)

/-- With margins, some trimming above a number lying in the subdiagram is an open condition in
the parameter. -/
theorem isOpen_exists_trim_mem (hmargin : HasMargin Y) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌) :
    IsOpen {t | ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), c₀ < c ∧
      Y.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc) ((Stage.fieldPullbacks D).pull
        (ContinuousMap.const (Canon.TopologicalSimplex 0) (t : Canon.TopologicalSimplex l))
          x))} := by
  refine isOpen_iff_forall_mem_open.2 fun s ⟨c, hc, hlt, h⟩ ↦ ?_
  have hc2 : (c₀ + c) / 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨O, hO, hs, hu⟩ :=
    hmargin x (Scale.const l ((c₀ + c) / 2) hc2) s c hc h (show (c₀ + c) / 2 < c by linarith)
  refine ⟨O, fun t ht ↦ ⟨(c₀ + c) / 2, hc2, by linarith, (congrArg Y.Mem ?_).mp
    (hu (ContinuousMap.const (Canon.TopologicalSimplex 0) t) ?_)⟩, hO, hs⟩
  · exact pullField_trim (a := ⦋0⦌) (b := ⦋l⦌) _ _ x
  · rintro _ ⟨_, rfl⟩
    exact ht

/-- With margins, some trimming lying in the subdiagram is an open condition in the parameter. -/
theorem isOpen_isTrimmable (hmargin : HasMargin Y) {d : Local.Index n} {l : ℕ}
    (x : ((fieldBord D).obj d) _⦋l⦌) :
    IsOpen {t | IsTrimmable Y ((Stage.fieldPullbacks D).pull
      (ContinuousMap.const (Canon.TopologicalSimplex 0) (t : Canon.TopologicalSimplex l)) x)} := by
  convert isOpen_exists_trim_mem hmargin le_rfl x using 3 with t
  exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, hc.1, h⟩, fun ⟨c, hc, _, h⟩ ↦ ⟨c, hc, h⟩⟩

/-- A member which is thin over a box stays so, over that box, when it is trimmed. -/
theorem isThinOver_trim {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    {y : StructuredFamily (fieldStructure D) m k a} (r : Scale a.len)
    {s : Canon.TopologicalSimplex a.len} {lo hi : Fin n → ℝ}
    (h : Generic.IsThinOver y.family s lo hi) :
    Generic.IsThinOver (trim r y).family s lo hi := by
  have hsub : Generic.memberOver (trim r y).family s lo hi ⊆ Generic.memberOver y.family s lo hi :=
    fun e he ↦ ⟨(isPiece_trim r y).mem_total _ he.1, he.2⟩
  refine ⟨fun v S hS ↦ h.isTotallyDisconnected v S fun e he ↦ ⟨hsub (hS he).1, (hS he).2⟩,
    fun i v ↦ subset_empty_iff.1 ?_⟩
  rw [← h.interior_critical i v]
  refine interior_mono (image_mono ?_)
  rintro e ⟨he, hev, hns⟩
  refine ⟨hsub he, hev, fun hsur ↦ hns ?_⟩
  rw [(isPiece_trim r y).verticalTangent_eq he.1]
  exact hsur

/-- Over the boundary of the simplex, some trimmings of a family with robust boundary lie in the
subdiagram. -/
theorem isTrimmable_atParam_of_boundary (hloc : IsLocalInParameter Y) (hmargin : HasMargin Y)
    {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌)
    (hx : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      (robustUnion Y).Mem (((fieldBord D).obj d).map α.op x))
    {s : Canon.TopologicalSimplex l} (hs : ∃ i, s i = 0) :
    IsTrimmable Y (atParam (x : StructuredFamily (fieldStructure D) _ _ ⦋l⦌) s) := by
  obtain ⟨i, hi⟩ := hs
  cases l with
  | zero =>
    have h := s.2.2
    rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h
    exact absurd (hi.symm.trans h) zero_ne_one
  | succ l =>
    obtain ⟨u, rfl⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i s hi
    have h := hx (SimplexCategory.δ i) fun hs ↦ by
      obtain ⟨j, hj⟩ := hs i
      exact Fin.succAbove_ne i j hj
    rw [← (Stage.fieldPullbacks D).pull_map (a := l) (b := l + 1) (SimplexCategory.δ i) x] at h
    exact (mem_robustUnion_iff hloc hmargin).1 h u

/-- A box trimmed and then trimmed by one half lies strictly inside. -/
theorem lo_lt_trimGrid_halfScale {k : Fin n → ℕ} {l : ℕ} {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1)
    (B : IntervalGrid k l) (j : Fin n) (s : Canon.TopologicalSimplex l) :
    (B j).lo 0 s < (trimGrid (halfScale l) (trimGrid (Scale.const l c hc) B) j).lo 0 s ∧
      (trimGrid (halfScale l) (trimGrid (Scale.const l c hc) B) j).hi (Fin.last _) s <
        (B j).hi (Fin.last _) s := by
  have h₀ : (B j).lo 0 s ≤ (trimGrid (Scale.const l c hc) B j).lo 0 s := by
    change _ ≤ (1 + c) / 2 * (B j).lo 0 s + (1 - c) / 2 * (B j).hi 0 s
    nlinarith [hc.2, (B j).lo_lt_hi 0 s]
  have h₁ : (trimGrid (Scale.const l c hc) B j).hi (Fin.last _) s ≤ (B j).hi (Fin.last _) s := by
    change (1 - c) / 2 * (B j).lo (Fin.last _) s + (1 + c) / 2 * (B j).hi (Fin.last _) s ≤ _
    nlinarith [hc.2, (B j).lo_lt_hi (Fin.last _) s]
  constructor
  · change _ < (1 + 1 / 2) / 2 * (trimGrid (Scale.const l c hc) B j).lo 0 s +
      (1 - 1 / 2) / 2 * (trimGrid (Scale.const l c hc) B j).hi 0 s
    linarith [(trimGrid (Scale.const l c hc) B j).lo_lt_hi 0 s]
  · change (1 - 1 / 2) / 2 * (trimGrid (Scale.const l c hc) B j).lo (Fin.last _) s +
      (1 + 1 / 2) / 2 * (trimGrid (Scale.const l c hc) B j).hi (Fin.last _) s < _
    linarith [(trimGrid (Scale.const l c hc) B j).lo_lt_hi (Fin.last _) s]

/-- **Deformation to robust families inside a larger subdiagram.** Let `Y` and `Z` have margins
and let `Y` contain a trimming of each member of `Z` which is thin over its box trimmed by one
half.  Then every robust family of `Z` with boundary robust for `Y` deforms to one robust for `Y`
relative to the boundary, inside the robust families of `Z`. -/
theorem exists_deformation_robustUnion (hloc : IsLocalInParameter Y) (hmargin : HasMargin Y)
    {Z : Local.Sub (fieldBord D)} (hlocZ : IsLocalInParameter Z) (hmarginZ : HasMargin Z)
    (htrimZ : IsTrimClosed Z)
    (hthin : ∀ {d : Local.Index n} (y : ((fieldBord D).obj d) _⦋0⦌), Z.Mem y →
      Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0)
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
            (stdSimplex.vertex 0)) → IsTrimmable Y y)
    {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌) (hxZ : (robustUnion Z).Mem x)
    (hx : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      (robustUnion Y).Mem (((fieldBord D).obj d).map α.op x)) :
    ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l) →
        ((fieldBord D).obj d) _⦋a⦌,
      (∀ {a a' : ℕ} (α : ⦋a⦌ ⟶ ⦋a'⦌) (w : C(Canon.TopologicalSimplex a',
          I × Canon.TopologicalSimplex l)),
        ((fieldBord D).obj d).map α.op (Φ w) =
          Φ (w.comp (Canon.TopologicalSimplex.map α))) ∧
      (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
        Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = (Stage.fieldPullbacks D).pull u x) ∧
      (∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l)),
        (robustUnion Z).Mem (Φ w)) ∧
      ∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l)),
        (∀ s, (w s).1 = 1 ∨ ∃ j, (w s).2.1 j = 0) → (robustUnion Y).Mem (Φ w) := by
  let x' : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := x
  -- a scale at which the family stays in the larger subdiagram
  obtain ⟨e, he⟩ : ∃ e, (robust Z e).Mem x := hxZ
  have hce : ((1 : ℝ) / 2) ^ e ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  let c₁ : ℝ := (1 / 2) ^ e / 2
  have hc₁ : c₁ ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hce.1, by
    change (1 / 2 : ℝ) ^ e / 2 ≤ 1
    linarith [hce.1, hce.2]⟩
  let P : ((fieldBord D).obj d) _⦋0⦌ → Prop := fun y ↦ ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
    c₁ < c ∧ Z.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc) y)
  let J := trimGrid (Scale.const l c₁ hc₁) x'.family.intervals
  let lo : C(Canon.TopologicalSimplex l, Fin n → ℝ) :=
    ⟨fun s j ↦ (trimGrid (halfScale l) J j).lo 0 s,
      continuous_pi fun j ↦ (trimGrid (halfScale l) J j).continuous_lo 0⟩
  let hi : C(Canon.TopologicalSimplex l, Fin n → ℝ) :=
    ⟨fun s j ↦ (trimGrid (halfScale l) J j).hi (Fin.last _) s,
      continuous_pi fun j ↦ (trimGrid (halfScale l) J j).continuous_hi (Fin.last _)⟩
  obtain ⟨G, hnat, hfix, hkept, hgood⟩ := Generic.exists_thinning_of_keep x' lo hi
    (fun s j ↦ (lo_lt_trimGrid_halfScale hc₁ x'.family.intervals j s).1)
    (fun s j ↦ (lo_lt_trimGrid_halfScale hc₁ x'.family.intervals j s).2)
    (fun y ↦ P y) (fun y ↦ IsTrimmable Y (d := d) y)
    (fun {a} y ↦ isOpen_exists_trim_mem hmarginZ hc₁.1.le (l := a.len) y)
    (fun s ↦ ⟨_, hce, half_lt_self hce.1,
      he (ContinuousMap.const _ s) (Scale.const 0 _ hce) fun _ ↦ le_rfl⟩)
    (fun {a} y ↦ isOpen_isTrimmable hmargin (l := a.len) y)
    (fun s y hy ⟨c, hc, hlt, hcy⟩ h ↦ by
      -- trimmed to the fixed scale the member is in the larger subdiagram and thin
      let r : Scale 0 := Scale.const 0 (c₁ / c)
        ⟨div_pos hc₁.1 hc.1, (div_le_one hc.1).2 hlt.le⟩
      have hy₁ : Z.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c₁ hc₁) y) := by
        refine (congrArg Z.Mem ((trim_trim (a := ⦋0⦌) _ r _).trans (congrArg
          (fun r' ↦ Tower.trim (a := ⦋0⦌) r' y) (Subtype.ext ?_)))).mp
            (htrimZ (d := d) (L := op ⦋0⦌) r hcy)
        ext t
        exact mul_div_cancel₀ _ hc.1.ne'
      obtain ⟨c', hc', h'⟩ := hthin (d := d) _ hy₁ <| (isThinOver_trim _ (h _)).mono
        (fun j ↦ by
          change _ ≤ (trimGrid (halfScale 0) (trimGrid _ y.1.intervals) j).lo 0 _
          rw [hy]
          exact le_rfl)
        (fun j ↦ by
          change (trimGrid (halfScale 0) (trimGrid _ y.1.intervals) j).hi (Fin.last _) _ ≤ _
          rw [hy]
          exact le_rfl)
      exact ⟨c₁ * c', ⟨mul_pos hc₁.1 hc'.1, mul_le_one₀ hc₁.2 hc'.1.le hc'.2⟩,
        (congrArg Y.Mem (trim_trim (a := ⦋0⦌) _ _ _)).mp h'⟩)
    (fun s hs ↦ isTrimmable_atParam_of_boundary hloc hmargin x hx hs)
  refine ⟨fun {a} w ↦ G ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w),
    fun {a a'} α w ↦ (DimensionOne.pullField_map α _).symm.trans
      (hnat _ _ (Canon.TopologicalSimplex.map α)),
    fun u ↦ hfix _ _ fun _ ↦ Or.inl rfl,
    fun {a} w ↦ (mem_robustUnion_iff hlocZ hmarginZ).2 fun t ↦
      let ⟨c, hc, _, h⟩ := hkept _ _ t; ⟨c, hc, h⟩, fun {a} w hw ↦
      (mem_robustUnion_iff hloc hmargin).2 fun t ↦ ?_⟩
  -- at one parameter the deformation is either finished or constant
  change IsTrimmable Y (atParam (G ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w)) t)
  unfold atParam
  rw [hnat]
  rcases hw t with h | h
  · have h' := hgood (a := ⦋0⦌) ((ContinuousMap.snd.comp w).comp (ContinuousMap.const _ t))
      ((ContinuousMap.fst.comp w).comp (ContinuousMap.const _ t)) (fun _ ↦ h) (stdSimplex.vertex 0)
    unfold atParam at h'
    rw [hnat] at h'
    exact h'
  · rw [hfix _ _ fun _ ↦ Or.inr h]
    exact isTrimmable_atParam_of_boundary hloc hmargin x hx h

/-- **Deformation to robust families.** Let `Y` have margins and contain a trimming of each
member which is thin over its box trimmed by one half.  Then every family with robust boundary
deforms to a robust one relative to the boundary. -/
theorem deforms_robustUnion (hloc : IsLocalInParameter Y) (hmargin : HasMargin Y)
    (hthin : ∀ {d : Local.Index n} (y : ((fieldBord D).obj d) _⦋0⦌),
      Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0)
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
            (stdSimplex.vertex 0)) → IsTrimmable Y y)
    {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌)
    (hx : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      (robustUnion Y).Mem (((fieldBord D).obj d).map α.op x)) :
    (Stage.fieldPullbacks D).Deforms (robustUnion Y) x :=
  let ⟨Φ, hmap, hzero, _, hend⟩ := exists_deformation_robustUnion hloc hmargin
    (Z := Local.Sub.full (fieldBord D)) (fun _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ ↦ ⟨univ, isOpen_univ, trivial, fun _ _ ↦ trivial⟩)
    (fun _ _ _ ↦ trivial) (fun y _ h ↦ hthin y h) x ⟨0, fun _ _ _ ↦ trivial⟩ hx
  ⟨Φ, hmap, hzero, hend⟩

variable {U : Fin (1 + 1) → D.Value → Prop}

/-- **The top of the tower.** When two open properties cover all values, the last stage over the
locally small bordisms is local in all bordisms with fields. -/
theorem isLocal_stageTowerι_of_isOpen (hU : ∀ i, IsOpen {v | U i v})
    (hcov : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (θ : StructuredFamily (fieldStructure D) m k a) (p), ∃ i, U i (value θ p)) :
    Local.IsLocal (Stage.stageTower (Opens.locallySmallSub D U) n).ι :=
  isLocal_stageTowerι D U (hasMargin_stageTower hU)
    (isLocal_robustUnion_ι (Stage.isLocalInParameter_stageTower D U n) (hasMargin_stageTower hU)
      (deforms_robustUnion (Stage.isLocalInParameter_stageTower D U n) (hasMargin_stageTower hU)
        fun _ h ↦ exists_trim_mem_stageTower_point hU _ (hcov _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
          h))

end CobordismLow.Tower
