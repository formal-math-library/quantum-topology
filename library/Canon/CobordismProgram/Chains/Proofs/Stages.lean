import Canon.CobordismLow.DimensionOne.Proofs.Cells.Stages
import Canon.CobordismProgram.Chains.Proofs.Basic
import Canon.CobordismProgram.Chains.Proofs.Unions

/-!
# The induction over the stages of chains

The stages are well ordered and each stage without a predecessor is the limit of an increasing
sequence.  So when maps in chosen components of the chains of straight walks and caps extend over
every higher stage, they extend to all chains.

## Main definitions

* `CobordismProgram.Chains.StagesExtend T D E`: extension from one set of stages to another.

## Main results

* `CobordismProgram.Chains.extendsOver_stages`: extension from straight walks and caps to all
  chains.
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (mapSpace)
open CobordismLow
open CobordismLow.DimensionOne.Lists
open CobordismLow.DimensionOne.Cells (exists_eq_mkStage Iic_cap_eq)

namespace CobordismProgram.Chains

/-- The stages of straight walks and caps. -/
abbrev capStages : LowerSet Stage := LowerSet.Iic (mkStage 1 1 1)

/-- A relation between sets of stages which composes, passes to unions of increasing sequences
and holds at each stage above the cap holds from the caps to all stages. -/
theorem stages_induction {R : LowerSet Stage → LowerSet Stage → Prop}
    (htrans : ∀ {D D' E : LowerSet Stage}, D ≤ D' → D' ≤ E → R D D' → R D' E → R D E)
    (hunion : ∀ {D : ℕ → LowerSet Stage} {E : LowerSet Stage}, Monotone D →
      (∀ σ, σ ∈ E ↔ ∃ n, σ ∈ D n) → (∀ n, R (D n) (D (n + 1))) → R (D 0) E)
    (step : ∀ σ, mkStage 1 1 1 < σ → R (LowerSet.Iio σ) (LowerSet.Iic σ)) :
    R capStages ⊤ := by
  have mem : ∀ {p q r a b c : ℕ}, mkStage p q r ∈ LowerSet.Iio (mkStage a b c) ↔
      (p < a ∨ p = a ∧ (q < b ∨ q = b ∧ r < c)) := by
    intro p q r a b c
    rw [LowerSet.mem_Iio_iff, mkStage_lt_iff]
  have hrow : ∀ {n k a₀ : ℕ}, mkStage 1 1 1 < mkStage n k a₀ →
      R (LowerSet.Iio (mkStage n k a₀)) (LowerSet.Iio (mkStage n (k + 1) 0)) := fun {n k a₀} h ↦ by
    refine hunion (D := fun a ↦ LowerSet.Iio (mkStage n k (a₀ + a))) (fun a a' ha x hx ↦ ?_)
      (fun x ↦ ?_) fun a ↦ ?_
    · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
      rw [SetLike.mem_coe, mem] at hx ⊢
      omega
    · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
      simp only [mem]
      exact ⟨fun hx ↦ ⟨r + 1, by omega⟩, fun ⟨_, hx⟩ ↦ by omega⟩
    · have e : LowerSet.Iio (mkStage n k (a₀ + (a + 1))) =
          LowerSet.Iic (mkStage n k (a₀ + a)) := LowerSet.ext (Set.ext fun x ↦ by
        obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
        simp only [LowerSet.coe_Iio, LowerSet.coe_Iic, Set.mem_Iio, Set.mem_Iic, ← not_lt,
          mkStage_lt_iff]
        omega)
      rw [e]
      exact step _ (by rw [mkStage_lt_iff] at h ⊢; omega)
  have hweight : ∀ {n k₀ : ℕ}, mkStage 1 1 1 < mkStage n k₀ 0 →
      R (LowerSet.Iio (mkStage n k₀ 0)) (LowerSet.Iio (mkStage (n + 1) 0 0)) := fun {n k₀} h ↦ by
    refine hunion (D := fun k ↦ LowerSet.Iio (mkStage n (k₀ + k) 0)) (fun k k' hk x hx ↦ ?_)
      (fun x ↦ ?_) fun k ↦ hrow ?_
    · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
      rw [SetLike.mem_coe, mem] at hx ⊢
      omega
    · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
      simp only [mem]
      exact ⟨fun hx ↦ ⟨q + 1, by omega⟩, fun ⟨_, hx⟩ ↦ by omega⟩
    · rw [mkStage_lt_iff] at h ⊢
      omega
  have hle : ∀ {a b c a' b' c' : ℕ}, (a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c ≤ c')) →
      LowerSet.Iio (mkStage a b c) ≤ LowerSet.Iio (mkStage a' b' c') := fun h x hx ↦ by
    obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
    rw [SetLike.mem_coe, mem] at hx ⊢
    omega
  have hfirst : R (LowerSet.Iio (mkStage 1 1 2)) (LowerSet.Iio (mkStage 2 0 0)) :=
    htrans (hle (by omega)) (hle (by omega)) (hrow (by rw [mkStage_lt_iff]; omega))
      (hweight (by rw [mkStage_lt_iff]; omega))
  have hrest : R (LowerSet.Iio (mkStage 2 0 0)) ⊤ := by
    refine hunion (D := fun n ↦ LowerSet.Iio (mkStage (n + 2) 0 0))
      (fun n n' hn ↦ hle (by omega)) (fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩) fun n ↦
      hweight (by rw [mkStage_lt_iff]; omega)
    obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
    exact ⟨p, by rw [mem]; omega⟩
  rw [capStages, Iic_cap_eq]
  exact htrans (hle (by omega)) le_top hfirst hrest

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The chosen components of straight walks and caps extend from one set of stages to
another. -/
def StagesExtend (T : Set (SSet.π₀ (mapSpace (stageClass capStages).sub.toDiagram (Local.model C))))
    (D E : LowerSet Stage) : Prop :=
  ∀ (h₀ : capStages ≤ D) (h : D ≤ E), Local.ExtendsOver C
    (Local.classesOver (Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono h₀))) T)
    (Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono h)))

variable {T : Set (SSet.π₀ (mapSpace (stageClass capStages).sub.toDiagram (Local.model C)))}

/-- Extensions between sets of stages compose. -/
theorem StagesExtend.trans {D D' E : LowerSet Stage} (hDD' : D ≤ D') (hD'E : D' ≤ E)
    (h₁ : StagesExtend T D D') (h₂ : StagesExtend T D' E) : StagesExtend T D E := by
  intro h₀ _
  have h₂' := h₂ (h₀.trans hDD') hD'E
  rw [← Local.Sub.homOfLE_comp (AtomClass.sub_mono (stageClass_mono h₀))
    (AtomClass.sub_mono (stageClass_mono hDD')), ← classesOver_comp] at h₂'
  have := (h₁ h₀ hDD').comp h₂'
  rwa [Local.Sub.homOfLE_comp] at this

/-- A list of components with stages in a union lies in one member. -/
theorem exists_mem_stageClass {D : ℕ → LowerSet Stage} (hD : Monotone D) {k : ℕ}
    (A : List (List (Crossing k Unit))) (h : ∀ l ∈ A, ∃ n, stage l ∈ D n) :
    ∃ n, (stageClass (D n)).Mem A := by
  induction A with
  | nil => exact ⟨0, fun l hl ↦ by simp at hl⟩
  | cons x A ih =>
    obtain ⟨n, hn⟩ := h x (List.mem_cons_self ..)
    obtain ⟨m, hm⟩ := ih fun l hl ↦ h l (List.mem_cons_of_mem _ hl)
    refine ⟨max n m, fun l hl ↦ ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hD (le_max_left n m) hn
    · exact hD (le_max_right n m) (hm l hl)

/-- Extensions pass to the union of an increasing sequence of sets of stages. -/
theorem StagesExtend.iUnion {D : ℕ → LowerSet Stage} {E : LowerSet Stage} (hD : Monotone D)
    (hE : ∀ σ, σ ∈ E ↔ ∃ n, σ ∈ D n) (h : ∀ n, StagesExtend T (D n) (D (n + 1))) :
    StagesExtend T (D 0) E := by
  intro h₀ hle
  let s : ℕ → Local.Sub chainsDiagram := fun n ↦ (stageClass (D n)).sub
  have hs : ∀ n, s n ≤ s (n + 1) := fun n ↦ AtomClass.sub_mono (stageClass_mono (hD n.le_succ))
  have key := extendsOver_of_chain s hs
    (Local.classesOver (Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono h₀))) T) fun n ↦ by
      rw [classesOver_comp]
      exact h n (h₀.trans (hD n.zero_le)) (hD n.le_succ)
  have e : Local.Sub.iUnion s = (stageClass E).sub := Local.Sub.ext fun {d _} z ↦ by
    refine ⟨fun ⟨n, hz⟩ x hx l hl ↦ (hE _).2 ⟨n, hz x hx l hl⟩, fun hz ↦ ?_⟩
    rcases (show Element d from z).eq_none_or_eq_some with hzx | ⟨x, hzx⟩
    · exact ⟨0, fun x hx ↦ (Option.some_ne_none x (hx.symm.trans hzx)).elim⟩
    · obtain ⟨n, hn⟩ := exists_mem_stageClass hD _ fun l hl ↦ (hE _).1 (hz x hzx l hl)
      exact ⟨n, fun y hy ↦ Option.some.inj (hzx.symm.trans hy) ▸ hn⟩
  revert hle
  have key' : ∀ (X : Local.Sub chainsDiagram) (hX : s 0 ≤ X), Local.Sub.iUnion s = X →
      Local.ExtendsOver C (Local.classesOver
        (Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono h₀))) T)
        (Local.Sub.homOfLE hX) := by
    rintro X hX rfl
    exact key
  exact fun hle ↦ key' _ _ e

/-- **If every stage above that of the cap extends, straight walks and caps extend to all
chains.** -/
theorem extendsOver_stages
    (step : ∀ σ, mkStage 1 1 1 < σ → StagesExtend T (LowerSet.Iio σ) (LowerSet.Iic σ)) :
    Local.ExtendsOver C T (stageClass capStages).sub.ι := by
  have h := stages_induction (R := StagesExtend T) StagesExtend.trans StagesExtend.iUnion step
    le_rfl (le_top (a := capStages))
  have htop : (stageClass ⊤).sub = Local.Sub.full chainsDiagram :=
    Local.Sub.ext fun _ ↦ iff_of_true (fun _ _ _ _ ↦ trivial) trivial
  have := Local.Sub.isIso_ι_full chainsDiagram
  have hι : IsIso (stageClass ⊤).sub.ι := htop ▸ Local.Sub.isIso_ι_full chainsDiagram
  rw [← Local.Sub.homOfLE_ι (AtomClass.sub_mono (stageClass_mono (le_top (a := capStages))))]
  refine Local.ExtendsOver.comp (h.mono fun c hc ↦ ?_) ?_
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [Local.mk_mem_classesOver]
    rwa [show Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono (le_refl capStages))) =
      𝟙 (stageClass capStages).sub.toDiagram from rfl, Canon.mapSpace.precomp_id]
  · intro A B i _ u v e _
    refine ⟨v ≫ mapSpace.precomp (inv (stageClass ⊤).sub.ι) (Local.model C), ?_, ?_⟩
    · rw [← Category.assoc, ← e, Category.assoc, ← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id,
        Canon.mapSpace.precomp_id, Category.comp_id]
    · rw [Category.assoc, ← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id,
        Canon.mapSpace.precomp_id, Category.comp_id]

end CobordismProgram.Chains
