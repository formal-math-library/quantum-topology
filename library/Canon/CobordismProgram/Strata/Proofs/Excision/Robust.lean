import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Canon.CobordismProgram.Strata.Proofs.Excision.Margin

/-!
# Side conditions compared by deformations up to trimming

A smaller side condition is local in a larger one when every family with the larger one whose
members over the boundary have the smaller one deforms, up to trimming, to a family with the
smaller one.  Trimming need only be possible at each parameter and time, since the robust families
of both side conditions contain them locally.

## Main results

* `CobordismProgram.Excision.exists_trimDeformation`.
* `CobordismProgram.Excision.isLocal_sideSub_of_trimmedDeformation`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow
open CobordismLow.Generic (atParam)
open CobordismLow.Tower (Scale Deformation)
open CobordismLow.DimensionOne (pullField)

variable {n m : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}

/-- Some trimming of a member has a side condition. -/
def IsTrimAdmissible (S : Side D) (z : StructuredFamily (fieldStructure D) m k ⦋0⦌) : Prop :=
  ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), IsAdmissible S (Tower.trim (Scale.const 0 c hc) z)

/-- **Trimming as a deformation.** A family deforms to its trimming by a constant through
trimmings by larger constants. -/
theorem exists_trimDeformation (x : StructuredFamily (fieldStructure D) m k b) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1) :
    ∃ G : Deformation x (Tower.trim (Scale.const b.len c hc) x), ∀ s r, ∃ (t : ℝ)
      (ht : t ∈ Ioc (0 : ℝ) 1), c ≤ t ∧
        G.member s r = Tower.trim (Scale.const 0 t ht) (atParam x s) := by
  have hθ : ∀ θ : I, c ≤ 1 - θ * (1 - c) ∧ 1 - θ * (1 - c) ∈ Ioc (0 : ℝ) 1 := fun θ ↦ by
    have h₁ := mul_le_of_le_one_left (sub_nonneg.2 hc.2) θ.2.2
    have h₂ := mul_nonneg θ.2.1 (sub_nonneg.2 hc.2)
    exact ⟨by linarith, by linarith [hc.1], by linarith⟩
  let scale : ∀ a : SimplexCategory, C(TopologicalSimplex a.len, I) → Scale a.len := fun a r ↦
    ⟨⟨fun t ↦ 1 - r t * (1 - c), by fun_prop⟩, fun t ↦ (hθ (r t)).2⟩
  refine ⟨⟨fun a u r ↦ Tower.trim (scale a r) (pullField u x), fun {a e} u r v ↦ ?_,
    fun {a} u r hr ↦ ?_, fun {a} u r hr ↦ ?_⟩,
    fun s r ↦ ⟨_, (hθ r).2, (hθ r).1, rfl⟩⟩
  · rw [Tower.pullField_trim, DimensionOne.pullField_pullField]
    rfl
  · rw [show scale a r = Scale.one a.len from Subtype.ext (ContinuousMap.ext fun t ↦ by
      show 1 - (r t : ℝ) * (1 - c) = 1
      rw [hr t]
      simp), Tower.trim_one]
  · rw [Tower.pullField_trim]
    refine congrArg (fun r' ↦ Tower.trim r' (pullField u x))
      (Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
    show 1 - (r t : ℝ) * (1 - c) = c
    rw [hr t]
    simp

/-- **Comparison up to trimming.** A side condition inside another is local in it when the
families with the larger one deform to families with the smaller one up to trimming at each
parameter and time, keeping the larger one and, over the boundary, the smaller one so. -/
theorem isLocal_sideSub_of_trimmedDeformation (S T : Side D) (hle : sideSub S ≤ sideSub T)
    (hdeform : ∀ {d : Local.Index n} {l : ℕ} (x : ((Opens.fieldBord D).obj d) _⦋l⦌),
      (sideSub T).Mem x → (∀ s : TopologicalSimplex l, (∃ i, s i = 0) →
        IsAdmissible S (atParam (x : StructuredFamily (fieldStructure D) _ _ ⦋l⦌) s)) →
      ∃ (y : StructuredFamily (fieldStructure D) _ _ ⦋l⦌)
        (G : Deformation (x : StructuredFamily (fieldStructure D) _ _ ⦋l⦌) y),
        G.KeepsOver (IsTrimAdmissible T) univ ∧
        G.KeepsOver (IsTrimAdmissible S) {s | ∃ i, s i = 0} ∧
        ∀ s, IsTrimAdmissible S (atParam y s)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have hid : ∀ U : Side D, Local.IsLocal (Local.Sub.homOfLE
      (Tower.le_robustUnion (le_refl (sideSub U)) (isTrimClosed_sideSub U)
        (mem_pull_sideSub U))) := fun U ↦ by
    refine Tower.isLocal_le_robustUnion le_rfl (isTrimClosed_sideSub U) (mem_pull_sideSub U)
      (mem_pull_sideSub U) (fun r _ _ h ↦ isTrimClosed_sideSub U r h) ?_
    have : IsIso (Local.Sub.homOfLE (le_refl (sideSub U))) :=
      inferInstanceAs (IsIso (CategoryStruct.id (sideSub U).toDiagram))
    exact Local.isLocal_of_isIso _
  have hRR : Tower.robustUnion (sideSub S) ≤ Tower.robustUnion (sideSub T) :=
    fun _ _ _ ⟨j, h⟩ ↦ ⟨j, fun u r hr ↦ hle _ (h u r hr)⟩
  have hrobust : Local.IsLocal (Local.Sub.homOfLE hRR) := Local.isLocal_of_levelwise fun d ↦ by
    have : SSet.KanComplex ((Opens.fieldBord D).obj d) :=
      Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
    have := Tower.kanComplex_robustUnion (isLocalInParameter_sideSub S) (hasMargin_sideSub S) d
    have := Tower.kanComplex_robustUnion (isLocalInParameter_sideSub T) (hasMargin_sideSub T) d
    have hiff : ∀ U : Side D, ∀ {l : ℕ} {z : ((Opens.fieldBord D).obj d) _⦋l⦌},
        (Tower.robustUnion (sideSub U)).Mem z ↔ ∀ s, IsTrimAdmissible U
          (atParam (z : StructuredFamily (fieldStructure D) _ _ ⦋l⦌) s) := fun U {_ _} ↦
      Tower.mem_robustUnion_iff (isLocalInParameter_sideSub U) (hasMargin_sideSub U)
    refine (Stage.fieldPullbacks D).isWeakEquivalence_homOfLE_of_deformations hRR
      (fun {_ _ _} u {_} h ↦ (Tower.mem_robustUnion_iff (isLocalInParameter_sideSub T)
        (hasMargin_sideSub T)).2 fun s ↦ ?_) fun {l} x hxT hx ↦ ?_
    · rw [(Stage.fieldPullbacks D).pull_pull]
      exact (Tower.mem_robustUnion_iff (isLocalInParameter_sideSub T) (hasMargin_sideSub T)).1 h
        (u s)
    let x' : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := x
    obtain ⟨e, he⟩ : ∃ e, (Tower.robust (sideSub T) e).Mem x := hxT
    -- one scale for the family and for all of its boundary
    let U : ℕ → Set (TopologicalSimplex l) := fun j ↦ {t | ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
      (1 / 2 : ℝ) ^ j < c ∧ IsAdmissible S (Tower.trim (Scale.const 0 c hc) (atParam x' t))}
    have hU : ∀ {i j : ℕ}, i ≤ j → U i ⊆ U j := fun hij t ⟨c, hc, hlt, h⟩ ↦
      ⟨c, hc, (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij).trans_lt hlt, h⟩
    have : CompactSpace (TopologicalSimplex l) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
    have hbd : IsCompact ({s | ∃ i, s i = 0} : Set (TopologicalSimplex l)) := by
      refine IsClosed.isCompact ?_
      simp only [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i ↦ isClosed_eq ((continuous_apply i).comp
          continuous_subtype_val) continuous_const
    obtain ⟨j, hj⟩ := hbd.elim_directed_cover U
      (fun j ↦ Tower.isOpen_exists_trim_mem (hasMargin_sideSub S) (by positivity) x)
      (fun s hs ↦ by
        obtain ⟨c, hc, h⟩ := Tower.isTrimmable_atParam_of_boundary (isLocalInParameter_sideSub S)
          (hasMargin_sideSub S) x hx hs
        obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hc.1 (by norm_num : (1 / 2 : ℝ) < 1)
        exact mem_iUnion.2 ⟨i, c, hc, hi, h⟩)
      fun i j ↦ ⟨max i j, hU (le_max_left _ _), hU (le_max_right _ _)⟩
    let c : ℝ := (1 / 2) ^ max e j
    have hc : c ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hce : c ≤ (1 / 2) ^ e :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    let x₁ : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := Tower.trim (Scale.const l c hc) x'
    have hat : ∀ s, atParam x₁ s = Tower.trim (Scale.const 0 c hc) (atParam x' s) := fun s ↦
      Tower.pullField_trim (a := ⦋0⦌) (b := ⦋l⦌) _ _ x'
    have hTx₁ : IsAdmissible T x₁ := he (ContinuousMap.id _) (Scale.const l c hc) fun _ ↦ hce
    have hSx₁ : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) → IsAdmissible S (atParam x₁ s) :=
      fun s hs ↦ by
        obtain ⟨c', hc', hlt, h⟩ := hU (le_max_right e j) (hj hs)
        rw [hat]
        refine (congrArg (IsAdmissible S) ((Tower.trim_trim (a := ⦋0⦌) _ _ _).trans ?_)).mp
          (isTrimClosed_sideSub S (d := d) (L := op ⦋0⦌)
            (Scale.const 0 (c / c') ⟨div_pos hc.1 hc'.1, (div_le_one hc'.1).2 hlt.le⟩) h)
        exact congrArg (fun r ↦ Tower.trim r _)
          (Subtype.ext (ContinuousMap.ext fun _ ↦ mul_div_cancel₀ _ hc'.1.ne'))
    obtain ⟨y, G, hGT, hGS, hy⟩ := hdeform (d := d) x₁ hTx₁ hSx₁
    obtain ⟨G₀, hG₀⟩ := exists_trimDeformation x' hc
    have hkeep : ∀ (V : Side D) (B : Set (TopologicalSimplex l)),
        (∀ s ∈ B, IsAdmissible V (atParam x₁ s)) → G₀.KeepsOver (IsTrimAdmissible V) B := by
      intro V B hV s hs r
      obtain ⟨t, ht, hct, he'⟩ := hG₀ s r
      refine ⟨c / t, ⟨div_pos hc.1 ht.1, (div_le_one ht.1).2 hct⟩, ?_⟩
      rw [he']
      refine (congrArg (IsAdmissible V) ((hat s).trans ?_)).mp (hV s hs)
      refine ((Tower.trim_trim (a := ⦋0⦌) _ _ _).trans (congrArg (fun r ↦ Tower.trim r _) ?_)).symm
      exact Subtype.ext (ContinuousMap.ext fun _ ↦ mul_div_cancel₀ _ ht.1.ne')
    obtain ⟨K, hK⟩ := Tower.exists_concatenation G₀ G
    have hKT := hK _ univ (hkeep T univ fun s _ ↦ mem_pull_sideSub T (d := d) _ hTx₁) hGT
    have hKS := hK _ _ (hkeep S {s | ∃ i, s i = 0} hSx₁) hGS
    refine ⟨fun {a} w ↦ K.family ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w),
      fun {a a'} α w ↦ (DimensionOne.pullField_map α _).symm.trans
        (K.natural _ _ (TopologicalSimplex.map α)),
      fun u ↦ K.start _ _ fun _ ↦ rfl, fun w ↦ (hiff T).2 fun t ↦ ?_,
      fun w hw ↦ (hiff S).2 fun t ↦ ?_⟩
    · rw [K.atParam_family]
      exact hKT _ (mem_univ _) _
    · rw [K.atParam_family]
      rcases hw t with h | h
      · rw [show ContinuousMap.fst.comp w t = 1 from h, K.member_one]
        exact hy _
      · exact hKS _ h _
  refine (hid T).of_comp_right ?_
  have h := (hid S).comp hrobust
  rw [Local.Sub.homOfLE_comp] at h ⊢
  exact h

end CobordismProgram.Excision
