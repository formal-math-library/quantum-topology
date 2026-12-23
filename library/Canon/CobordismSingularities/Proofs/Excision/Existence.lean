import Canon.CobordismSingularities.Proofs.Excision.Class
import Canon.CobordismSingularities.Proofs.Excision.Linked

/-!
# Members with thin critical values are trimmable

At one parameter let the critical values of a member on the lines in its box trimmed by one half
have empty interior, and let the fibre over each time have a colouring by allowed open sets which
respects a linkage.  Then some trimming of it lies in the last stage over the linked narrow
families, whatever the dimension of the fibres.  So inside a class of families the linked narrow
ones include locally as soon as each member deforms in the class, relative to the boundary, to
one with such members.

## Main definitions

* `CobordismSingularities.Excision.IsLinkedThin G R y`: the condition on a member.

## Main results

* `CobordismSingularities.Excision.exists_trim_mem_stageTower_of_critical`.
* `CobordismSingularities.Excision.isLocal_linkedNarrowSub_inter_le`: locality in the class.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow CobordismLow.Tower
open CobordismLow.Stage (IsPiece stageTower)

variable {n : ℕ} {D : FieldType n}

/-- A member at a single parameter with critical values of empty interior on the lines in its box
trimmed by one half, and with pieces over small boxes there in a subdiagram, is in the last stage
over that subdiagram when trimmed enough. -/
theorem exists_trim_mem_stageTower_of_critical {Y : Local.Sub (fieldBord D)} {d : Local.Index n}
    (y : ((fieldBord D).obj d) _⦋0⦌) {lo hi : Fin n → ℝ}
    (hlo : ∀ j, lo j ≤ (trimGrid (halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
    (hhi : ∀ j, (trimGrid (halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
        (stdSimplex.vertex 0) ≤ hi j)
    (hcrit : ∀ (i : Fin n) (v : Fin n → ℝ), interior ((fun e : Ambient n ↦ e.2 i) ''
      {e | e ∈ Generic.memberOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi ∧
        (∀ j, i < j → e.2 j = v j) ∧ ¬SurjectsOntoTimesFrom (verticalTangent
          (StructuredFamily.family (y : StructuredFamily (fieldStructure D) _ _ _)).total
          (e, stdSimplex.vertex 0)) i}) = ∅)
    (hsmall : ∃ δ > 0, ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) → lo ≤ L → H ≤ hi →
      ContainsPieces Y 0 (y : StructuredFamily (fieldStructure D) _ _ _) L H) :
    IsTrimmable (stageTower Y n) y := by
  have hsub : Subsingleton (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  let y' : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := y
  let s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  let Lo : Fin n → ℝ := fun j ↦ (trimGrid (halfScale 0) y'.family.intervals j).lo 0 s₀
  let Hi : Fin n → ℝ := fun j ↦ (trimGrid (halfScale 0) y'.family.intervals j).hi (Fin.last _) s₀
  let T := Generic.memberOver y'.family s₀ Lo Hi
  have hlo' : lo ≤ Lo := hlo
  have hhi' : Hi ≤ hi := hhi
  have : CompactSpace ↥T := isCompact_iff_compactSpace.1 <|
    isCompact_memberOver y'.family s₀ (halfScale 0) fun _ ↦ show (1 / 2 : ℝ) < 1 by norm_num
  let t : ↥T → Fin n → ℝ := fun e ↦ e.1.2
  let C : Fin n → Set ↥T := fun j ↦
    {e | ¬SurjectsOntoTimesFrom (verticalTangent y'.family.total (e.1, s₀)) j}
  have hC : ∀ j, IsClosed (C j) := fun j ↦ isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun e he ↦ by
    have hev := (continuous_subtype_val.prodMk continuous_const).continuousAt.eventually
      (eventually_surjectsOntoTimesFrom y'.family.isBordismFamily_total e.2.1 (not_not.1 he))
    filter_upwards [hev] with e' he'
    exact not_not.2 (he' e'.2.1)
  have hCi : ∀ (j : Fin n) (v : Fin n → ℝ),
      interior ((fun e ↦ t e j) '' (C j ∩ {e | ∀ i, j < i → t e i = v i})) = ∅ := fun j v ↦ by
    refine subset_empty_iff.1 ?_
    rw [← hcrit j v]
    refine interior_mono ?_
    rintro _ ⟨e, ⟨hec, he⟩, rfl⟩
    exact ⟨e.1, ⟨⟨e.2.1, hlo'.trans e.2.2.1, e.2.2.2.trans hhi'⟩, he, hec⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hY⟩ := hsmall
  obtain ⟨δ, hδ, hanti, hzero, hgaps⟩ := exists_mesh (t := t) continuous_subtype_val.snd hC hCi
    (K := fun j ↦ 4 * (((d.2.unop j).len : ℝ) + 2)) (fun j ↦ by positivity) hδ₀
  obtain ⟨c, hc, hhalf, hwidth⟩ := exists_scale_le (a := ⦋0⦌) y'.family.intervals
    (d := fun j ↦ δ j.castSucc / (4 * (((d.2.unop j).len : ℝ) + 2)))
    fun j ↦ div_pos (hδ _) (by positivity)
  refine ⟨c, hc, ?_⟩
  let σ : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := trim (Scale.const 0 c hc) y'
  have hpiece : IsPiece 0 y' σ (ContinuousMap.id _) := isPiece_trim _ _
  -- the trimmed box lies in the box trimmed by one half
  have hbox : ∀ j s, Lo j ≤ (σ.family.intervals j).lo 0 s ∧
      (σ.family.intervals j).hi (Fin.last _) s ≤ Hi j := fun j s ↦ by
    obtain rfl := Subsingleton.elim s s₀
    constructor
    · change (1 + (1 / 2 : ℝ)) / 2 * (y'.family.intervals j).lo 0 s₀ +
          (1 - (1 / 2 : ℝ)) / 2 * (y'.family.intervals j).hi 0 s₀ ≤
        (1 + c) / 2 * (y'.family.intervals j).lo 0 s₀ +
          (1 - c) / 2 * (y'.family.intervals j).hi 0 s₀
      nlinarith [(y'.family.intervals j).lo_lt_hi 0 s₀]
    · change (1 - c) / 2 * (y'.family.intervals j).lo (Fin.last _) s₀ +
          (1 + c) / 2 * (y'.family.intervals j).hi (Fin.last _) s₀ ≤
        (1 - (1 / 2 : ℝ)) / 2 * (y'.family.intervals j).lo (Fin.last _) s₀ +
          (1 + (1 / 2 : ℝ)) / 2 * (y'.family.intervals j).hi (Fin.last _) s₀
      nlinarith [(y'.family.intervals j).lo_lt_hi (Fin.last _) s₀]
  -- the points of the trimmed member are points of the compact member
  have hmemT : ∀ p ∈ σ.family.total, p.1 ∈ T := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    have hb := (mem_trim_part_iff.1 hβ).1
    obtain ⟨e, s⟩ := p
    obtain rfl := Subsingleton.elim s s₀
    exact ⟨hpiece.mem_total _ hp, fun j ↦ (hbox j s₀).1.trans (hb j).1.le,
      fun j ↦ (hb j).2.le.trans (hbox j s₀).2⟩
  refine containsPieces_stageTower (a := ⦋0⦌) (σ := σ) (t := t) (C := C) hδ hanti
    (fun i p hp hns ↦ ⟨⟨p.1, hmemT p hp⟩, fun hsur ↦ hns ?_, rfl⟩) hgaps hwidth
    (fun L H hLH {d'} {L'} τ c' hτ hτbox ↦ hY (L ⊔ Lo) (H ⊓ Hi) (fun i ↦ ?_)
      (fun i ↦ (hlo i).trans le_sup_right) (fun i ↦ inf_le_right.trans (hhi i)) τ _
      (hpiece.trans hτ) fun j hj s ↦ ?_)
    n le_rfl (fun _ ↦ 0) (fun _ ↦ 0) (fun i hi ↦ absurd i.2 (not_lt.2 hi)) (d' := d)
    (L' := op ⦋0⦌) σ (ContinuousMap.id _) (IsPiece.refl _ _)
    fun i hi ↦ absurd i.2 (not_lt.2 hi)
  · rw [hpiece.verticalTangent_eq hp]
    simpa [Subsingleton.elim p.2 s₀] using hsur
  · have h₁ := hLH i
    rw [hzero] at h₁
    have h₂ : L i ≤ (L ⊔ Lo) i := le_sup_left
    have h₃ : (H ⊓ Hi) i ≤ H i := inf_le_left
    linarith
  · exact ⟨sup_le (hτbox j hj s).1 ((hbox j (c' s)).1.trans (hτ.span j s).1),
      le_inf (hτbox j hj s).2 ((hτ.span j s).2.trans (hbox j (c' s)).2)⟩

/-- A member with thin critical values on lines and linked colourings of the fibres over its box
trimmed by one half. -/
def IsLinkedThin (G : PartProperty D) (R : Linkage D) {d : Local.Index n}
    (y : ((fieldBord D).obj d) _⦋0⦌) : Prop :=
  let ys : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := y
  let s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  let T := Generic.memberOver ys.family s₀
    (fun j ↦ (trimGrid (halfScale 0) ys.family.intervals j).lo 0 s₀)
    (fun j ↦ (trimGrid (halfScale 0) ys.family.intervals j).hi (Fin.last _) s₀)
  (∀ (i : Fin n) (v : Fin n → ℝ), interior ((fun e : Ambient n ↦ e.2 i) ''
      {e | e ∈ T ∧ (∀ j, i < j → e.2 j = v j) ∧
        ¬SurjectsOntoTimesFrom (verticalTangent ys.family.total (e, s₀)) i}) = ∅) ∧
    ∀ v : Fin n → ℝ, ∃ (N : ℕ) (c : ↥{e | e ∈ T ∧ e.2 = v} → Fin N)
      (W : Fin N → Set (Point n 0)), IsLocallyConstant c ∧ (∀ j, IsOpen (W j)) ∧
      (∀ e, ((e.1, s₀) : Point n 0) ∈ W (c e) ∧ G ys (W (c e))) ∧
      ∀ e e', ((e.1, value ys ⟨(e.1, s₀), e.2.1.1⟩), (e'.1, value ys ⟨(e'.1, s₀), e'.2.1.1⟩)) ∈ R →
        c e = c e'

variable {G : PartProperty D} (hG : IsPartProperty G) {R : Linkage D}

/-- Thin members are trimmable to the last stage over the linked narrow families. -/
theorem IsLinkedThin.isTrimmable (hR : IsClosed R) {d : Local.Index n}
    {y : ((fieldBord D).obj d) _⦋0⦌} (h : IsLinkedThin G R y) :
    IsTrimmable (stageTower (linkedNarrowSub R hG) n) y :=
  exists_trim_mem_stageTower_of_critical y (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) h.1
    (exists_size_containsPieces_linkedNarrowSub hG hR y rfl rfl h.2)

/-- **Excision down to linked narrow families.** Inside a class the linked narrow families
include locally in all members, when each member deforms in the class, relative to the boundary,
to one all whose members at single parameters are thin or already trimmable. -/
theorem isLocal_linkedNarrowSub_inter_le (hR : IsClosed R) {Z : Local.Sub (fieldBord D)}
    (hZ : IsExcisionClass Z)
    (hdeform : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), Z.Mem x →
      (∀ s : Canon.TopologicalSimplex l, (∃ i, s i = 0) →
        IsTrimmable (stageTower (linkedNarrowSub R hG) n) ((Stage.fieldPullbacks D).pull
          (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x)) →
      ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, unitInterval × Canon.TopologicalSimplex l) →
          ((fieldBord D).obj d) _⦋a⦌,
        (∀ {a a' : ℕ} (α : ⦋a⦌ ⟶ ⦋a'⦌) (w : C(Canon.TopologicalSimplex a',
            unitInterval × Canon.TopologicalSimplex l)),
          ((fieldBord D).obj d).map α.op (Φ w) =
            Φ (w.comp (Canon.TopologicalSimplex.map α))) ∧
        (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
          Φ ((ContinuousMap.const _ (0 : unitInterval)).prodMk u) =
            (Stage.fieldPullbacks D).pull u x) ∧
        (∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, unitInterval × Canon.TopologicalSimplex l)),
          Z.Mem (Φ w)) ∧
        ∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, unitInterval × Canon.TopologicalSimplex l)),
          (∀ s, (w s).1 = 1 ∨ ∃ j, (w s).2.1 j = 0) → ∀ t,
            IsLinkedThin G R ((Stage.fieldPullbacks D).pull
                (ContinuousMap.const (Canon.TopologicalSimplex 0) t) (Φ w)) ∨
              IsTrimmable (stageTower (linkedNarrowSub R hG) n) ((Stage.fieldPullbacks D).pull
                (ContinuousMap.const (Canon.TopologicalSimplex 0) t) (Φ w))) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right (linkedNarrowSub R hG) Z)) :=
  isLocal_inter_le_of_deformations hZ (isHereditary_linkedNarrowSub R hG)
    (isLocalInParameter_linkedNarrowSub R hG) (hasWindowMargin_linkedNarrowSub hG hR)
    fun x hx hbdry ↦
      let ⟨Φ, hmap, hzero, hmem, hend⟩ := hdeform x hx hbdry
      ⟨Φ, hmap, hzero, hmem, fun w hw t ↦
        (hend w hw t).elim (fun h ↦ h.isTrimmable hG hR) id⟩

end CobordismSingularities.Excision
