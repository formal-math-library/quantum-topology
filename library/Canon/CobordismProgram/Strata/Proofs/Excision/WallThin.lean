import Canon.CobordismProgram.Strata.Proofs.Excision.Cover
import Canon.CobordismProgram.Strata.Proofs.Generic.WallThinning

/-!
# Excision for side conditions which fail over cuts only on the wall

A condition over cuts may fail only at the points of the wall where the first coordinate and the
times from the direction of the cut on are critical together.  Then members that are thin and thin
along the wall are thin for the side condition, so deformations to generic position along the
wall give the excision inside the families with such a condition.

## Main results

* `CobordismProgram.Excision.isThinFor_of_wallThin`.
* `CobordismProgram.Excision.exists_deformation_robustUnion_wallThin`.
* `CobordismProgram.Excision.isLocal_le_sideSub_of_wallThin`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismProgram.Strata (SurjectsOntoWallTimesFrom IsWallThinOver exists_wallThinning_of_keep)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow
open CobordismLow.Tower (trimGrid halfScale IsTrimmable robustUnion Scale)
open CobordismLow.Generic (atParam memberOver)

variable {n : ℕ} {D : FieldType n} {S : Side D}

/-- A member thin and thin along the wall is thin for a side condition which, at regular points,
fails over cuts only at critical points of the wall. -/
theorem isThinFor_of_wallThin {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    {θ : StructuredFamily (fieldStructure D) m k a} {s : TopologicalSimplex a.len}
    {lo hi : Fin n → ℝ}
    (hcut : ∀ (i : Fin n) (p : θ.family.total),
      SurjectsOntoTimesFrom (verticalTangent θ.family.total p.1) i →
      (p.1.1.1 0 = 0 → SurjectsOntoWallTimesFrom (verticalTangent θ.family.total p.1) i) →
        S.overCut i θ p)
    (hcpt : IsCompact (memberOver θ.family s lo hi))
    (hthin : Generic.IsThinOver θ.family s lo hi) (hwall : IsWallThinOver θ.family s lo hi) :
    IsThinFor S θ s lo hi := by
  intro i v
  let A : Set (Ambient n) := {e | e ∈ memberOver θ.family s lo hi ∧ (∀ j, i < j → e.2 j = v j) ∧
    ¬SurjectsOntoTimesFrom (verticalTangent θ.family.total (e, s)) i}
  have hA : IsClosed ((fun e : Ambient n ↦ e.2 i) '' A) := by
    have hU : IsOpen (Set.ofPred fun x : memberOver θ.family s lo hi ↦
        SurjectsOntoTimesFrom (verticalTangent θ.family.total (x.1, s)) i) :=
      isOpen_iff_mem_nhds.2 fun x hx ↦ by
        filter_upwards [(continuous_subtype_val.prodMk continuous_const).continuousAt.eventually
          (Tower.eventually_surjectsOntoTimesFrom θ.family.isBordismFamily_total x.2.1 hx)]
          with y hy
        exact hy y.2.1
    have hline : IsClosed (Set.ofPred fun x : memberOver θ.family s lo hi ↦
        ∀ j, i < j → x.1.2 j = v j) := by
      convert isClosed_iInter fun j ↦ isClosed_iInter fun _ : i < j ↦ isClosed_eq
        ((continuous_apply (A := fun _ ↦ ℝ) j).comp
          (continuous_subtype_val (p := (· ∈ memberOver θ.family s lo hi))).snd)
        (continuous_const (y := v j)) using 1
      exact ext fun x ↦ by simp
    have : CompactSpace ↥(memberOver θ.family s lo hi) := isCompact_iff_compactSpace.1 hcpt
    have h := ((hline.inter hU.isClosed_compl).isCompact.image continuous_subtype_val).image
      ((continuous_apply i).comp continuous_snd)
    convert h.isClosed using 1
    rw [image_image]
    ext t
    exact ⟨fun ⟨e, he, h⟩ ↦ ⟨⟨e, he.1⟩, ⟨he.2.1, he.2.2⟩, h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x.1, ⟨x.2, hx.1, hx.2⟩, h⟩⟩
  refine subset_empty_iff.1 ((interior_mono (t := (fun e : Ambient n ↦ e.2 i) '' A ∪
    (fun e : Ambient n ↦ e.2 i) '' {e | e ∈ memberOver θ.family s lo hi ∧ e.1 0 = 0 ∧
      (∀ j, i < j → e.2 j = v j) ∧
        ¬SurjectsOntoWallTimesFrom (verticalTangent θ.family.total (e, s)) i}) ?_).trans ?_)
  · rintro _ ⟨e, ⟨hm, hv, he, hne⟩, rfl⟩
    by_cases hs : SurjectsOntoTimesFrom (verticalTangent θ.family.total (e, s)) i
    · by_contra h
      simp only [mem_union, not_or] at h
      exact hne ⟨hs, hcut i ⟨(e, s), he⟩ hs fun h0 ↦ not_not.1 fun hns ↦
        h.2 ⟨e, ⟨hm, h0, hv, hns⟩, rfl⟩⟩
    · exact Or.inl ⟨e, ⟨hm, hv, hs⟩, rfl⟩
  · rw [interior_union_isClosed_of_interior_empty hA (hwall i v)]
    exact (hthin.interior_critical i v).subset

/-- **Deformation to robust families by generic position along the wall.** Let `Y` and `Z` have
margins and let `Y` contain a trimming of each member of `Z` which is thin and thin along the wall
over its box trimmed by one half.  Then every robust family of `Z` with boundary robust for `Y`
deforms to one robust for `Y` relative to the boundary, inside the robust families of `Z`. -/
theorem exists_deformation_robustUnion_wallThin {Y Z : Local.Sub (Opens.fieldBord D)}
    (hloc : Tower.IsLocalInParameter Y) (hmargin : Tower.HasMargin Y)
    (hlocZ : Tower.IsLocalInParameter Z) (hmarginZ : Tower.HasMargin Z)
    (htrimZ : Tower.IsTrimClosed Z)
    (hthin : ∀ {d : Local.Index n} (y : ((Opens.fieldBord D).obj d) _⦋0⦌), Z.Mem y →
      Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0)
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
            (stdSimplex.vertex 0)) →
      IsWallThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0)
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
        (fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
            (stdSimplex.vertex 0)) → IsTrimmable Y y)
    {d : Local.Index n} {l : ℕ} (x : ((Opens.fieldBord D).obj d) _⦋l⦌) (hxZ : (robustUnion Z).Mem x)
    (hx : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      (robustUnion Y).Mem (((Opens.fieldBord D).obj d).map α.op x)) :
    ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l) →
        ((Opens.fieldBord D).obj d) _⦋a⦌,
      (∀ {a a' : ℕ} (α : ⦋a⦌ ⟶ ⦋a'⦌) (w : C(Canon.TopologicalSimplex a',
          I × Canon.TopologicalSimplex l)),
        ((Opens.fieldBord D).obj d).map α.op (Φ w) =
          Φ (w.comp (Canon.TopologicalSimplex.map α))) ∧
      (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
        Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = (Stage.fieldPullbacks D).pull u x) ∧
      (∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l)),
        (robustUnion Z).Mem (Φ w)) ∧
      ∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l)),
        (∀ s, (w s).1 = 1 ∨ ∃ j, (w s).2.1 j = 0) → (robustUnion Y).Mem (Φ w) := by
  let x' : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := x
  -- a scale at which the family stays in the larger subdiagram
  obtain ⟨e, he⟩ : ∃ e, (Tower.robust Z e).Mem x := hxZ
  have hce : ((1 : ℝ) / 2) ^ e ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  let c₁ : ℝ := (1 / 2) ^ e / 2
  have hc₁ : c₁ ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hce.1, by
    change (1 / 2 : ℝ) ^ e / 2 ≤ 1
    linarith [hce.1, hce.2]⟩
  let P : ((Opens.fieldBord D).obj d) _⦋0⦌ → Prop := fun y ↦ ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
    c₁ < c ∧ Z.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc) y)
  let J := trimGrid (Scale.const l c₁ hc₁) x'.family.intervals
  let lo : C(Canon.TopologicalSimplex l, Fin n → ℝ) :=
    ⟨fun s j ↦ (trimGrid (halfScale l) J j).lo 0 s,
      continuous_pi fun j ↦ (trimGrid (halfScale l) J j).continuous_lo 0⟩
  let hi : C(Canon.TopologicalSimplex l, Fin n → ℝ) :=
    ⟨fun s j ↦ (trimGrid (halfScale l) J j).hi (Fin.last _) s,
      continuous_pi fun j ↦ (trimGrid (halfScale l) J j).continuous_hi (Fin.last _)⟩
  obtain ⟨G, hnat, hfix, hkept, hgood⟩ := exists_wallThinning_of_keep x' lo hi
    (fun s j ↦ (Tower.lo_lt_trimGrid_halfScale hc₁ x'.family.intervals j s).1)
    (fun s j ↦ (Tower.lo_lt_trimGrid_halfScale hc₁ x'.family.intervals j s).2)
    (fun y ↦ P y) (fun y ↦ IsTrimmable Y (d := d) y)
    (fun {a} y ↦ Tower.isOpen_exists_trim_mem hmarginZ hc₁.1.le (l := a.len) y)
    (fun s ↦ ⟨_, hce, half_lt_self hce.1,
      he (ContinuousMap.const _ s) (Scale.const 0 _ hce) fun _ ↦ le_rfl⟩)
    (fun {a} y ↦ Tower.isOpen_isTrimmable hmargin (l := a.len) y)
    (fun s y hy ⟨c, hc, hlt, hcy⟩ h hw ↦ by
      -- trimmed to the fixed scale the member is in the larger subdiagram and thin
      let r : Scale 0 := Scale.const 0 (c₁ / c)
        ⟨div_pos hc₁.1 hc.1, (div_le_one hc.1).2 hlt.le⟩
      have hy₁ : Z.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c₁ hc₁) y) := by
        refine (congrArg Z.Mem ((Tower.trim_trim (a := ⦋0⦌) _ r _).trans (congrArg
          (fun r' ↦ Tower.trim (a := ⦋0⦌) r' y) (Subtype.ext ?_)))).mp
            (htrimZ (d := d) (L := op ⦋0⦌) r hcy)
        ext t
        exact mul_div_cancel₀ _ hc.1.ne'
      have hlo : ∀ j, lo s j ≤ (trimGrid (halfScale 0) (trimGrid (Scale.const 0 c₁ hc₁)
          y.1.intervals) j).lo 0 (stdSimplex.vertex 0) := fun j ↦ by
        rw [hy]
        exact le_rfl
      have hhi : ∀ j, (trimGrid (halfScale 0) (trimGrid (Scale.const 0 c₁ hc₁)
          y.1.intervals) j).hi (Fin.last _) (stdSimplex.vertex 0) ≤ hi s j := fun j ↦ by
        rw [hy]
        exact le_rfl
      obtain ⟨c', hc', h'⟩ := hthin (d := d) _ hy₁ ((Tower.isThinOver_trim _ (h _)).mono hlo hhi)
        (((hw _).trim _).mono hlo hhi)
      exact ⟨c₁ * c', ⟨mul_pos hc₁.1 hc'.1, mul_le_one₀ hc₁.2 hc'.1.le hc'.2⟩,
        (congrArg Y.Mem (Tower.trim_trim (a := ⦋0⦌) _ _ _)).mp h'⟩)
    (fun s hs ↦ Tower.isTrimmable_atParam_of_boundary hloc hmargin x hx hs)
  refine ⟨fun {a} w ↦ G ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w),
    fun {a a'} α w ↦ (DimensionOne.pullField_map α _).symm.trans
      (hnat _ _ (Canon.TopologicalSimplex.map α)),
    fun u ↦ hfix _ _ fun _ ↦ Or.inl rfl,
    fun {a} w ↦ (Tower.mem_robustUnion_iff hlocZ hmarginZ).2 fun t ↦
      let ⟨c, hc, _, h⟩ := hkept _ _ t; ⟨c, hc, h⟩, fun {a} w hw ↦
      (Tower.mem_robustUnion_iff hloc hmargin).2 fun t ↦ ?_⟩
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
    exact Tower.isTrimmable_atParam_of_boundary hloc hmargin x hx h

variable {Y : Local.Sub (Opens.fieldBord D)} (hY : Stage.IsHereditary Y 0)
  (hYloc : Tower.IsLocalInParameter Y) (hYmargin : Tower.HasWindowMargin Y)

include hY hYloc hYmargin in
/-- **Excision along a wall.** A hereditary subdiagram with margins is local in the families with
a side condition which fails over cuts only at critical points of the wall, when the small boxes
of the members that are thin and thin along the wall lie in it. -/
theorem isLocal_le_sideSub_of_wallThin
    (hcut : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (θ : StructuredFamily (fieldStructure D) m k a) (i : Fin n) (p : θ.family.total),
        SurjectsOntoTimesFrom (verticalTangent θ.family.total p.1) i →
        (p.1.1.1 0 = 0 → SurjectsOntoWallTimesFrom (verticalTangent θ.family.total p.1) i) →
          S.overCut i θ p)
    (hsmall : ∀ {d : Local.Index n} (y : ((Opens.fieldBord D).obj d) _⦋0⦌), (sideSub S).Mem y →
      ∀ (lo hi : Fin n → ℝ),
        (lo = fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0
            (stdSimplex.vertex 0)) →
        (hi = fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
            (stdSimplex.vertex 0)) →
        Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi →
        IsWallThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi →
          ∃ δ > 0, ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) → lo ≤ L → H ≤ hi →
            Tower.ContainsPieces Y 0 (y : StructuredFamily (fieldStructure D) _ _ _) L H) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right Y (sideSub S))) :=
  isLocal_le_sideSub_of_deformation hY hYloc hYmargin fun x hxZ hx ↦
    exists_deformation_robustUnion_wallThin (isLocalInParameter_topSub hYloc)
      (hasMargin_sideTower hYmargin) (isLocalInParameter_sideSub S) (hasMargin_sideSub S)
      (isTrimClosed_sideSub S)
      (fun y hy hthin hwall ↦ by
        have : Subsingleton (TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
          inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
        exact isTrimmable_sideTower y hy rfl rfl
          (isThinFor_of_wallThin (hcut _) (Tower.isCompact_memberOver (a := ⦋0⦌) _ _
            (halfScale 0) fun _ ↦ show (1 / 2 : ℝ) < 1 by norm_num) hthin hwall)
          (hsmall y hy _ _ rfl rfl hthin hwall))
      x hxZ hx

end CobordismProgram.Excision
