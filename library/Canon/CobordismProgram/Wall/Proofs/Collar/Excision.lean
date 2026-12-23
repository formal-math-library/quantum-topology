import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointNarrow
import Canon.CobordismProgram.Strata.Proofs.Excision.Gamma
import Canon.CobordismProgram.Wall.Proofs.Collar.Locality
import Canon.CobordismProgram.Wall.Proofs.Collar.Thinning

/-!
# Excision among collared bordisms

Deformations to generic position which keep collars turn robust collared families into robust
collared families of the tower of stages over small pieces.  So, among the collared bordisms, the
bordisms inside one allowed open set include locally in those all of whose points satisfy a
condition, as soon as each point of one of these at one parameter has an allowed neighbourhood.

## Main results

* `CobordismProgram.Collar.exists_deformation_robustUnion_collar`: the deformation.
* `CobordismProgram.Collar.isLocal_inter_collarSub_of_small`: locality over small boxes.
* `CobordismProgram.Collar.isLocal_singleSub_le_pointSub_collarSub`: the excision.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismGeneral (labelType)
open CobordismLow (Opens.fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow
open CobordismLow.Generic (atParam)
open CobordismLow.Tower (trimGrid halfScale IsTrimmable robustUnion Scale)

variable {n : ℕ} {L : Type} [TopologicalSpace L]

/-- **Deformation to robust collared families.** Let `Y` and `Z` have margins and let `Y` contain
a trimming of each member of `Z` which is thin over its box trimmed by one half.  Then every
robust collared family of `Z` with boundary robust and collared for `Y` deforms to one robust and
collared for `Y`, relative to the boundary, inside those of `Z`. -/
theorem exists_deformation_robustUnion_collar
    {Y Z : Local.Sub (Opens.fieldBord (labelType (n + 1) L))}
    (hloc : Tower.IsLocalInParameter Y) (hmargin : Tower.HasMargin Y)
    (hlocZ : Tower.IsLocalInParameter Z) (hmarginZ : Tower.HasMargin Z)
    (htrimZ : Tower.IsTrimClosed Z)
    (hthin : ∀ {d : Local.Index (n + 1)}
      (y : ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋0⦌), Z.Mem y →
      Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)) (stdSimplex.vertex 0)
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)).intervals j).lo 0
            (stdSimplex.vertex 0))
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)).intervals j).hi
            (Fin.last _) (stdSimplex.vertex 0)) → IsTrimmable Y y)
    {d : Local.Index (n + 1)} {l : ℕ}
    (x : ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌)
    (hxZ : (robustUnion (Local.Sub.inter Z (collarSub n L))).Mem x)
    (hx : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      (robustUnion (Local.Sub.inter Y (collarSub n L))).Mem
        (((Opens.fieldBord (labelType (n + 1) L)).obj d).map α.op x)) :
    ∃ Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) →
        ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋a⦌,
      (∀ {a a' : ℕ} (α : ⦋a⦌ ⟶ ⦋a'⦌) (w : C(TopologicalSimplex a',
          I × TopologicalSimplex l)),
        ((Opens.fieldBord (labelType (n + 1) L)).obj d).map α.op (Φ w) =
          Φ (w.comp (TopologicalSimplex.map α))) ∧
      (∀ {a : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex l)),
        Φ ((ContinuousMap.const _ (0 : I)).prodMk u) =
          (Stage.fieldPullbacks (labelType (n + 1) L)).pull u x) ∧
      (∀ {a : ℕ} (w : C(TopologicalSimplex a, I × TopologicalSimplex l)),
        (robustUnion (Local.Sub.inter Z (collarSub n L))).Mem (Φ w)) ∧
      ∀ {a : ℕ} (w : C(TopologicalSimplex a, I × TopologicalSimplex l)),
        (∀ s, (w s).1 = 1 ∨ ∃ j, (w s).2.1 j = 0) →
          (robustUnion (Local.Sub.inter Y (collarSub n L))).Mem (Φ w) := by
  let x' : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ ⦋l⦌ := x
  -- a scale at which the family stays in the larger subdiagram, with a collar
  obtain ⟨e, he⟩ :
      ∃ e, (Tower.robust (Local.Sub.inter Z (collarSub n L)) e).Mem x := hxZ
  have hce : ((1 : ℝ) / 2) ^ e ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  let c₁ : ℝ := (1 / 2) ^ e / 2
  have hc₁ : c₁ ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hce.1, by
    change (1 / 2 : ℝ) ^ e / 2 ≤ 1
    linarith [hce.1, hce.2]⟩
  have hcol : HasCollar (Tower.trim (Scale.const l _ hce) x') :=
    (he (ContinuousMap.id _) (Scale.const l _ hce) fun _ ↦ le_rfl).2
  let P : ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋0⦌ → Prop := fun y ↦
    ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
      c₁ < c ∧ Z.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc) y)
  let J := trimGrid (Scale.const l c₁ hc₁) x'.family.intervals
  let lo : C(TopologicalSimplex l, Fin (n + 1) → ℝ) :=
    ⟨fun s j ↦ (trimGrid (halfScale l) J j).lo 0 s,
      continuous_pi fun j ↦ (trimGrid (halfScale l) J j).continuous_lo 0⟩
  let hi : C(TopologicalSimplex l, Fin (n + 1) → ℝ) :=
    ⟨fun s j ↦ (trimGrid (halfScale l) J j).hi (Fin.last _) s,
      continuous_pi fun j ↦ (trimGrid (halfScale l) J j).continuous_hi (Fin.last _)⟩
  obtain ⟨G, hnat, hfix, hkept, hgood, hintervals, hcollar⟩ := exists_collarThinning x' hcol lo hi
    (fun s j ↦ by
      refine lt_of_lt_of_le (b := (J j).lo 0 s) ?_ ?_
      · change (1 + (1 / 2) ^ e) / 2 * (x'.family.intervals j).lo 0 s +
            (1 - (1 / 2) ^ e) / 2 * (x'.family.intervals j).hi 0 s <
          (1 + c₁) / 2 * (x'.family.intervals j).lo 0 s +
            (1 - c₁) / 2 * (x'.family.intervals j).hi 0 s
        nlinarith [(x'.family.intervals j).lo_lt_hi 0 s,
          show c₁ < (1 / 2 : ℝ) ^ e from half_lt_self hce.1]
      · change (J j).lo 0 s ≤ (1 + 1 / 2) / 2 * (J j).lo 0 s + (1 - 1 / 2) / 2 * (J j).hi 0 s
        linarith [(J j).lo_lt_hi 0 s])
    (fun s j ↦ by
      refine lt_of_le_of_lt (b := (J j).hi (Fin.last _) s) ?_ ?_
      · change (1 - 1 / 2) / 2 * (J j).lo (Fin.last _) s +
          (1 + 1 / 2) / 2 * (J j).hi (Fin.last _) s ≤ (J j).hi (Fin.last _) s
        linarith [(J j).lo_lt_hi (Fin.last _) s]
      · change (1 - c₁) / 2 * (x'.family.intervals j).lo (Fin.last _) s +
            (1 + c₁) / 2 * (x'.family.intervals j).hi (Fin.last _) s <
          (1 - (1 / 2) ^ e) / 2 * (x'.family.intervals j).lo (Fin.last _) s +
            (1 + (1 / 2) ^ e) / 2 * (x'.family.intervals j).hi (Fin.last _) s
        nlinarith [(x'.family.intervals j).lo_lt_hi (Fin.last _) s,
          show c₁ < (1 / 2 : ℝ) ^ e from half_lt_self hce.1])
    (fun y ↦ P y) (fun y ↦ IsTrimmable Y (d := d) y)
    (fun {a} y ↦ Tower.isOpen_exists_trim_mem hmarginZ hc₁.1.le (l := a.len) y)
    (fun s ↦ ⟨_, hce, half_lt_self hce.1,
      (he (ContinuousMap.const _ s) (Scale.const 0 _ hce) fun _ ↦ le_rfl).1⟩)
    (fun {a} y ↦ Tower.isOpen_isTrimmable hmargin (l := a.len) y)
    (fun s y hy ⟨c, hc, hlt, hcy⟩ h ↦ by
      -- trimmed to the fixed scale the member is in the larger subdiagram and thin
      let r : Scale 0 := Scale.const 0 (c₁ / c)
        ⟨div_pos hc₁.1 hc.1, (div_le_one hc.1).2 hlt.le⟩
      have hy₁ : Z.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c₁ hc₁) y) := by
        refine (congrArg Z.Mem ((Tower.trim_trim (a := ⦋0⦌) _ r _).trans (congrArg
          (fun r' ↦ Tower.trim (a := ⦋0⦌) r' y) (Subtype.ext ?_)))).mp
            (htrimZ (d := d) (L := op ⦋0⦌) r hcy)
        ext t
        exact mul_div_cancel₀ _ hc.1.ne'
      obtain ⟨c', hc', h'⟩ := hthin (d := d) _ hy₁ <| (Tower.isThinOver_trim _ (h _)).mono
        (fun j ↦ by
          change _ ≤ (trimGrid (halfScale 0) (trimGrid _ y.1.intervals) j).lo 0 _
          rw [hy]
          exact le_rfl)
        (fun j ↦ by
          change (trimGrid (halfScale 0) (trimGrid _ y.1.intervals) j).hi (Fin.last _) _ ≤ _
          rw [hy]
          exact le_rfl)
      exact ⟨c₁ * c', ⟨mul_pos hc₁.1 hc'.1, mul_le_one₀ hc₁.2 hc'.1.le hc'.2⟩,
        (congrArg Y.Mem (Tower.trim_trim (a := ⦋0⦌) _ _ _)).mp h'⟩)
    (fun s hs ↦ Tower.isTrimmable_atParam_of_boundary hloc hmargin x
      (fun α hα ↦ (mem_robustUnion_inter.1 (hx α hα)).1) hs)
  let Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) →
      ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋a⦌ := fun {a} w ↦
    G ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w)
  have hrobust : ∀ {a : ℕ} (w : C(TopologicalSimplex a, I × TopologicalSimplex l)),
      (robustUnion (collarSub n L)).Mem (Φ w) := fun {a} w ↦ ⟨e + 2, fun {l'} u r hr ↦ by
    let u₀ : C(TopologicalSimplex a, TopologicalSimplex l) := ContinuousMap.snd.comp w
    refine hcollar (a := ⦋l'⦌) ((ContinuousMap.snd.comp w).comp u)
      ((ContinuousMap.fst.comp w).comp u) (c := ContinuousMap.id _) ?_ fun t i ↦ ?_
    · rw [← hnat]
      exact Tower.isPiece_trim r _
    · change lo (u₀ (u t)) i ≤
          (trimGrid r (DimensionOne.pullField (a := ⦋l'⦌) (b := ⦋a⦌) u
            (G ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w))).family.intervals i).lo
              0 t ∧
        (trimGrid r (DimensionOne.pullField (a := ⦋l'⦌) (b := ⦋a⦌) u
            (G ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w))).family.intervals i).hi
              (Fin.last _) t ≤ hi (u₀ (u t)) i
      rw [hnat, hintervals]
      let K := x'.family.intervals i
      have hr' : r.1 t ≤ c₁ / 2 := (hr t).trans_eq (by simp only [c₁, pow_add]; ring)
      change (1 + 1 / 2) / 2 * ((1 + c₁) / 2 * K.lo 0 (u₀ (u t)) +
            (1 - c₁) / 2 * K.hi 0 (u₀ (u t))) +
          (1 - 1 / 2) / 2 * ((1 - c₁) / 2 * K.lo 0 (u₀ (u t)) +
            (1 + c₁) / 2 * K.hi 0 (u₀ (u t))) ≤ _ ∧ _ ≤
        (1 - 1 / 2) / 2 * ((1 + c₁) / 2 * K.lo (Fin.last _) (u₀ (u t)) +
            (1 - c₁) / 2 * K.hi (Fin.last _) (u₀ (u t))) +
          (1 + 1 / 2) / 2 * ((1 - c₁) / 2 * K.lo (Fin.last _) (u₀ (u t)) +
            (1 + c₁) / 2 * K.hi (Fin.last _) (u₀ (u t)))
      constructor
      · change _ ≤ (1 + r.1 t) / 2 * K.lo 0 (u₀ (u t)) + (1 - r.1 t) / 2 * K.hi 0 (u₀ (u t))
        nlinarith [K.lo_lt_hi 0 (u₀ (u t))]
      · change (1 - r.1 t) / 2 * K.lo (Fin.last _) (u₀ (u t)) +
          (1 + r.1 t) / 2 * K.hi (Fin.last _) (u₀ (u t)) ≤ _
        nlinarith [K.lo_lt_hi (Fin.last _) (u₀ (u t))]⟩
  refine ⟨Φ, fun {a a'} α w ↦ (DimensionOne.pullField_map α _).symm.trans
      (hnat _ _ (TopologicalSimplex.map α)),
    fun u ↦ hfix _ _ fun _ ↦ Or.inl rfl,
    fun {a} w ↦ mem_robustUnion_inter.2 ⟨(Tower.mem_robustUnion_iff hlocZ hmarginZ).2 fun t ↦
      let ⟨c, hc, _, h⟩ := hkept _ _ t; ⟨c, hc, h⟩, hrobust w⟩, fun {a} w hw ↦
      mem_robustUnion_inter.2 ⟨(Tower.mem_robustUnion_iff hloc hmargin).2 fun t ↦ ?_, hrobust w⟩⟩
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
    exact Tower.isTrimmable_atParam_of_boundary hloc hmargin x
      (fun α hα ↦ (mem_robustUnion_inter.1 (hx α hα)).1) h

variable {Y Z : Local.Sub (Opens.fieldBord (labelType (n + 1) L))}

/-- **Collared locality over small boxes.** A hereditary class with window margins is local in a
larger one which contains the stages over it, among the collared bordisms, when the pieces of the
thin members of the larger one over small boxes lie in it. -/
theorem isLocal_inter_collarSub_of_small (hY : Stage.IsHereditary Y 0)
    (hYloc : Tower.IsLocalInParameter Y) (hYmargin : Tower.HasWindowMargin Y)
    (hZ : Stage.IsHereditary Z 0) (hZloc : Tower.IsLocalInParameter Z)
    (hZmargin : Tower.HasMargin Z) (hstages : Stage.stageTower Y (n + 1) ≤ Z)
    (hle : Local.Sub.inter Y (collarSub n L) ≤ Local.Sub.inter Z (collarSub n L))
    (hsmall : ∀ {d : Local.Index (n + 1)}
      (y : ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋0⦌), Z.Mem y →
      ∀ (lo hi : Fin (n + 1) → ℝ),
        (lo = fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)).intervals j).lo 0
            (stdSimplex.vertex 0)) →
        (hi = fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)).intervals j).hi
            (Fin.last _) (stdSimplex.vertex 0)) →
        Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _))
            (stdSimplex.vertex 0) lo hi →
        ∃ δ > 0, ∀ L' H : Fin (n + 1) → ℝ, (∀ i, H i - L' i ≤ δ) → lo ≤ L' → H ≤ hi →
          Tower.ContainsPieces Y 0
            (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _) L' H) :
    Local.IsLocal (Local.Sub.homOfLE hle) :=
  isLocal_inter_collarSub_of_deformation hY hYloc hYmargin hZ hZloc hZmargin hstages hle
    fun x hxZ hx ↦ exists_deformation_robustUnion_collar
      (Stage.isLocalInParameter_stageTower_of _ hYloc (n + 1))
      (Tower.hasMargin_stageTower_of_windowMargin hYmargin) hZloc hZmargin
      (Tower.isTrimClosed_of_isHereditary hZ)
      (fun y hy hthin ↦ Tower.exists_trim_mem_stageTower_of_small y (fun _ ↦ le_rfl)
        (fun _ ↦ le_rfl) hthin (hsmall y hy _ _ rfl rfl hthin))
      x hxZ hx

variable {G : Tower.PartProperty (labelType (n + 1) L)}
  {P : Tower.PointProperty (labelType (n + 1) L)}

/-- **Excision among collared bordisms.** When the allowed parts only contain points with a
condition and each point of a bordism at one parameter all of whose points satisfy it has an
allowed neighbourhood, the collared bordisms inside one allowed open set include locally in the
collared bordisms all of whose points satisfy the condition. -/
theorem isLocal_singleSub_le_pointSub_collarSub (hG : Tower.IsPartProperty G)
    (hP : Tower.IsPointProperty P)
    (hGP : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
      (W : Set (Point (n + 1) a.len)), IsOpen W → G y W → ∀ p : y.family.total, p.1 ∈ W → P y p)
    (hallowed : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ}
      (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋0⦌), (∀ p, P y p) →
      ∀ e : Bordism.Ambient (n + 1), (e, stdSimplex.vertex 0) ∈ y.family.total →
        ∃ W : Set (Point (n + 1) 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧ G y W)
    (hle : Local.Sub.inter (Tower.singleSub hG) (collarSub n L) ≤
      Local.Sub.inter (Tower.pointSub hP) (collarSub n L)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have hNP := Tower.narrowSub_le_pointSub hG hP hGP
  have hNC : Local.Sub.inter (Tower.narrowSub hG) (collarSub n L) ≤
      Local.Sub.inter (Tower.pointSub hP) (collarSub n L) := fun _ _ _ h ↦ ⟨hNP _ h.1, h.2⟩
  have hnarrow : Local.IsLocal (Local.Sub.homOfLE hNC) :=
    isLocal_inter_collarSub_of_small (Tower.isHereditary_narrowSub hG)
      (Tower.isLocalInParameter_narrowSub hG) (Tower.hasWindowMargin_narrowSub hG)
      (Tower.isHereditary_pointSub hP 0) (Tower.isLocalInParameter_pointSub hP)
      (Tower.hasMargin_pointSub hP) (Tower.stageTower_le_pointSub hP hNP (n + 1)) hNC
      fun y hy _ _ hlo hhi hthin ↦
        Tower.exists_size_containsPieces_of_allowed hG y hlo hhi hthin fun e he ↦
          hallowed y hy e he.1
  have h := (Excision.isLocal_singleSub_le_narrowSub_of_isHereditary hG (collarSub n L)
    (isHereditary_collarSub 0) isLocalInParameter_collarSub).comp hnarrow
  rwa [Local.Sub.homOfLE_comp] at h

end CobordismProgram.Collar
