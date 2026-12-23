import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismProgram.Wall.Proofs.Collar.Decided
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.AppendVertex

/-!
# Locality among the bordisms with collars

The collar rides along the machine which compares subdiagrams of bordisms over small boxes: slabs
decide it, so the tower of stages over collared bordisms is the tower met with the collared ones,
and the robust families of such an intersection form Kan complexes, since a horn retraction pulls
collars back to collars.  So a hereditary class with margins is local among the collared members
of a larger one once the robust families of the larger one deform into those of the tower, with
collars all along.

## Main results

* `CobordismProgram.Collar.stageTower_inter_collarSub`: towers over collared bordisms.
* `CobordismProgram.Collar.mem_robustUnion_inter`: robust families of intersections.
* `CobordismProgram.Collar.kanComplex_robustUnion_inter_collarSub`: their Kan levels.
* `CobordismProgram.Collar.isLocal_inter_collarSub_of_deformation`: the locality.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismGeneral (labelType)
open CobordismLow (Opens.fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow
open CobordismLow.Tower (robust robustUnion Scale)
open CobordismLow.Stage (stageTower nextStage)

variable {n : ℕ} {L : Type} [TopologicalSpace L]

/-- A larger subdiagram has a larger next stage. -/
theorem nextStage_mono {D : FieldType n} {Y Y' : Local.Sub (Opens.fieldBord D)} (h : Y ≤ Y')
    (i : Fin n) : nextStage Y i ≤ nextStage Y' i := fun _ _ _ hz s ↦ by
  obtain ⟨S, O, hO, hs, hu⟩ := hz s
  exact ⟨S, O, hO, hs, fun u hu' ↦ ⟨(hu u hu').placed, (hu u hu').regular,
    fun a b hab hb d' L' τ c hτ hspan ↦ h _ ((hu u hu').fine a b hab hb τ c hτ hspan)⟩⟩

/-- The stages over the collared members of a subdiagram are the collared members of its
stages. -/
theorem stageTower_inter_collarSub (Y : Local.Sub (Opens.fieldBord (labelType (n + 1) L))) :
    ∀ j, stageTower (Local.Sub.inter Y (collarSub n L)) j =
      Local.Sub.inter (stageTower Y j) (collarSub n L) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rcases lt_or_ge j (n + 1) with hj | hj
    · refine le_antisymm ?_ ?_ <;> intro d l z hz
      · refine ⟨?_, stageTower_le_collarSub
          (Local.Sub.inter_le_right Y (collarSub n L)) (j + 1) z hz⟩
        rw [Stage.stageTower_succ hj] at hz
        rw [Stage.stageTower_succ hj]
        rw [ih] at hz
        exact nextStage_mono (Local.Sub.inter_le_left _ _) _ z hz
      · rw [Stage.stageTower_succ hj, ih]
        obtain ⟨hz, hcol⟩ := hz
        rw [Stage.stageTower_succ hj] at hz
        intro s
        obtain ⟨S, O, hO, hs, hu⟩ := hz s
        refine ⟨S, O, hO, hs, fun u hu' ↦ ⟨(hu u hu').placed, (hu u hu').regular,
          fun a b hab hb d' L' τ c hτ hspan ↦ ⟨(hu u hu').fine a b hab hb τ c hτ hspan,
            isHereditary_collarSub j _ τ c hτ (mem_pull_collarSub (l := l.unop.len) u hcol)⟩⟩⟩
    · have e : ∀ Y' : Local.Sub (Opens.fieldBord (labelType (n + 1) L)),
          stageTower Y' (j + 1) = stageTower Y' j := fun Y' ↦ dif_neg (not_lt.2 hj)
      rw [e, e, ih]

/-- A family is robust in an intersection exactly when it is so in both subdiagrams. -/
theorem mem_robustUnion_inter {D : FieldType n} {A B : Local.Sub (Opens.fieldBord D)}
    {d : Local.Index n} {l : SimplexCategoryᵒᵖ} {x : ((Opens.fieldBord D).obj d).obj l} :
    (robustUnion (Local.Sub.inter A B)).Mem x ↔
      (robustUnion A).Mem x ∧ (robustUnion B).Mem x := by
  refine ⟨fun ⟨j, h⟩ ↦ ⟨⟨j, fun u r hr ↦ (h u r hr).1⟩, ⟨j, fun u r hr ↦ (h u r hr).2⟩⟩,
    fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨max i j, fun u r hr ↦ ⟨hi u r fun s ↦ (hr s).trans ?_,
      hj u r fun s ↦ (hr s).trans ?_⟩⟩⟩
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left i j)
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right i j)

/-- **Robust collars pull back from faces.** A family pulled back along a map into faces whose
families have robust collars has one. -/
theorem mem_robustUnion_collarSub_pull {d : Local.Index (n + 1)} {l : ℕ}
    (ρ : C(TopologicalSimplex (l + 1), TopologicalSimplex (l + 1)))
    (x : ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋l + 1⦌)
    (h : ∀ s, ∃ j, (robustUnion (collarSub n L)).Mem
        (((Opens.fieldBord (labelType (n + 1) L)).obj d).map (SimplexCategory.δ j).op x) ∧
      ∃ t, ρ s = TopologicalSimplex.map (SimplexCategory.δ j) t) :
    (robustUnion (collarSub n L)).Mem
      ((Stage.fieldPullbacks (labelType (n + 1) L)).pull ρ x) := by
  classical
  let X := (Opens.fieldBord (labelType (n + 1) L)).obj d
  let J := Finset.univ.filter fun j : Fin (l + 2) ↦
    (robustUnion (collarSub n L)).Mem (X.map (SimplexCategory.δ j).op x)
  choose e he using fun j : J ↦
    (show ∃ e, (robust (collarSub n L) e).Mem (X.map (SimplexCategory.δ (j : Fin (l + 2))).op x)
      from (Finset.mem_filter.1 j.2).2)
  let N := Finset.univ.sup e
  have hc : ((1 : ℝ) / 2) ^ N ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  refine ⟨N, fun {l'} u r hr ↦ ?_⟩
  let xs : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ ⦋l + 1⦌ := x
  let τ : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ ⦋l'⦌ :=
    Tower.trim r (DimensionOne.pullField (ρ.comp u) xs)
  have hτ : Stage.IsPiece 0 xs τ ((ρ.comp u).comp (ContinuousMap.id _)) :=
    (Stage.isPiece_pullField 0 xs (ρ.comp u)).trans (Tower.isPiece_trim r _)
  change HasCollar τ
  refine HasCollar.of_cover hτ fun p hp ↦
    ⟨J.image fun j ↦ range (TopologicalSimplex.map (SimplexCategory.δ j)),
      Filter.Eventually.of_forall fun s ⟨t, ht⟩ ↦ ?_, fun R hR hcl ↦ ?_⟩
  · obtain ⟨j, hj, v, hv⟩ := h (u t)
    exact ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩, v,
      hv.symm.trans ht⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hR
  let v : C(TopologicalSimplex l, TopologicalSimplex (l + 1)) :=
    TopologicalSimplex.map (SimplexCategory.δ j)
  rw [(isCompact_range v.continuous).isClosed.closure_eq] at hcl
  obtain ⟨t, ht⟩ : ρ (u p.1.2) ∈ range v := hcl
  let π : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ ⦋l⦌ :=
    Tower.trim (Scale.const l _ hc) (DimensionOne.pullField v xs)
  have hπ : Stage.IsPiece 0 xs π (v.comp (ContinuousMap.id _)) :=
    (Stage.isPiece_pullField 0 xs v).trans (Tower.isPiece_trim _ _)
  have hcol : HasCollar π := by
    have hface := he ⟨j, hj⟩ (ContinuousMap.id _) (Scale.const l _ hc) fun _ ↦
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Finset.le_sup (f := e) (Finset.mem_univ _))
    rw [← (Stage.fieldPullbacks (labelType (n + 1) L)).pull_map (a := l) (b := l + 1)
      (SimplexCategory.δ j) x] at hface
    exact hface
  have hq : ((p.1.1, t) : Point (n + 1) l) ∈ π.family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    obtain ⟨hbox, hx⟩ := Tower.mem_trim_part_iff.1 hβ
    refine mem_iUnion.2 ⟨β, Tower.mem_trim_part_iff.2 ⟨fun i ↦ ?_, ?_⟩⟩
    · obtain ⟨h₁, h₂⟩ := hbox i
      let J₀ := xs.family.intervals i
      change (1 + (1 / 2) ^ N) / 2 * J₀.lo 0 (v t) + (1 - (1 / 2) ^ N) / 2 * J₀.hi 0 (v t) <
          p.1.1.2 i ∧ p.1.1.2 i < (1 - (1 / 2) ^ N) / 2 * J₀.lo (Fin.last _) (v t) +
          (1 + (1 / 2) ^ N) / 2 * J₀.hi (Fin.last _) (v t)
      change (1 + r.1 p.1.2) / 2 * J₀.lo 0 (ρ (u p.1.2)) +
          (1 - r.1 p.1.2) / 2 * J₀.hi 0 (ρ (u p.1.2)) < p.1.1.2 i at h₁
      change p.1.1.2 i < (1 - r.1 p.1.2) / 2 * J₀.lo (Fin.last _) (ρ (u p.1.2)) +
          (1 + r.1 p.1.2) / 2 * J₀.hi (Fin.last _) (ρ (u p.1.2)) at h₂
      rw [ht]
      constructor <;> nlinarith [hr p.1.2, J₀.lo_lt_hi 0 (ρ (u p.1.2)),
        J₀.lo_lt_hi (Fin.last _) (ρ (u p.1.2))]
    · change ((p.1.1, v t) : Point (n + 1) (l + 1)) ∈ xs.family.part β
      rw [ht]
      exact hx
  exact ⟨_, _, ⦋l⦌, π, v.comp (ContinuousMap.id _), ⟨_, hq⟩, hπ,
    (TopologicalSimplex.isClosedEmbedding_map (f := SimplexCategory.δ j)
      (Fin.succAbove_right_injective (p := j))).injective,
    fun _ hs ↦ hs, hcol, rfl, ht⟩

/-- The robust collared families of a subdiagram with margins form Kan complexes. -/
theorem kanComplex_robustUnion_inter_collarSub
    {A : Local.Sub (Opens.fieldBord (labelType (n + 1) L))} (hloc : Tower.IsLocalInParameter A)
    (hmargin : Tower.HasMargin A) (d : Local.Index (n + 1)) :
    SSet.KanComplex ((robustUnion (Local.Sub.inter A (collarSub n L))).set d : SSet.{0}) := by
  let P := Stage.fieldPullbacks (labelType (n + 1) L)
  have : SSet.KanComplex ((Opens.fieldBord (labelType (n + 1) L)).obj d) :=
    Canon.kanComplex_fieldStructure (labelType (n + 1) L) (Bridge.toCanonGamma.obj d.1, d.2)
  refine Stage.kanComplex_of_pullback _ P.pull
    (fun ρ x j hj ↦ by rw [← P.pull_map, P.pull_pull, hj, P.pull_map]) fun ρ x hρ ↦ ?_
  refine mem_robustUnion_inter.2 ⟨(Tower.mem_robustUnion_iff hloc hmargin).2 fun s ↦ ?_,
    mem_robustUnion_collarSub_pull ρ x fun s ↦ ?_⟩
  · obtain ⟨j, hj, t, ht⟩ := hρ s
    obtain ⟨c, hc, h⟩ :=
      (Tower.mem_robustUnion_iff hloc hmargin).1 (mem_robustUnion_inter.1 hj).1 t
    refine ⟨c, hc, ?_⟩
    rw [← P.pull_map, P.pull_pull, ContinuousMap.comp_const] at h
    rwa [P.pull_pull, ρ.comp_const, ht]
  · obtain ⟨j, hj, ht⟩ := hρ s
    exact ⟨j, (mem_robustUnion_inter.1 hj).2, ht⟩

variable {Y Z : Local.Sub (Opens.fieldBord (labelType (n + 1) L))}

/-- **Locality among collared bordisms.** A hereditary class with window margins is local in a
larger one with margins which contains its stages, both met with the collared bordisms, when the
robust collared families of the larger one with boundary robust for the last stage deform
relative to the boundary to collared ones robust for that stage, inside those of the larger
one. -/
theorem isLocal_inter_collarSub_of_deformation (hY : Stage.IsHereditary Y 0)
    (hYloc : Tower.IsLocalInParameter Y) (hYmargin : Tower.HasWindowMargin Y)
    (hZ : Stage.IsHereditary Z 0) (hZloc : Tower.IsLocalInParameter Z)
    (hZmargin : Tower.HasMargin Z) (hstages : stageTower Y (n + 1) ≤ Z)
    (hle : Local.Sub.inter Y (collarSub n L) ≤ Local.Sub.inter Z (collarSub n L))
    (hdeform : ∀ {d : Local.Index (n + 1)} {l : ℕ}
      (x : ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌),
      (robustUnion (Local.Sub.inter Z (collarSub n L))).Mem x →
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        (robustUnion (Local.Sub.inter (stageTower Y (n + 1)) (collarSub n L))).Mem
          (((Opens.fieldBord (labelType (n + 1) L)).obj d).map α.op x)) →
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
            (robustUnion (Local.Sub.inter (stageTower Y (n + 1)) (collarSub n L))).Mem (Φ w)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  let C' := collarSub n L
  let T := Local.Sub.inter (stageTower Y (n + 1)) C'
  let Y' := Local.Sub.inter Y C'
  let Z' := Local.Sub.inter Z C'
  have hT := Stage.isHereditary_stageTower hY (n + 1) le_rfl
  have hTloc : Tower.IsLocalInParameter (stageTower Y (n + 1)) :=
    Stage.isLocalInParameter_stageTower_of _ hYloc (n + 1)
  have hTmargin : Tower.HasMargin (stageTower Y (n + 1)) :=
    Tower.hasMargin_stageTower_of_windowMargin hYmargin
  have hY' : Stage.IsHereditary Y' 0 := fun _ _ _ _ y τ c hτ h ↦
    ⟨hY y τ c hτ h.1, isHereditary_collarSub 0 y τ c hτ h.2⟩
  have hZ' : Stage.IsHereditary Z' 0 := fun _ _ _ _ y τ c hτ h ↦
    ⟨hZ y τ c hτ h.1, isHereditary_collarSub 0 y τ c hτ h.2⟩
  have hT' : Stage.IsHereditary T (n + 1) := fun _ _ _ _ y τ c hτ h ↦
    ⟨hT y τ c hτ h.1, isHereditary_collarSub (n + 1) y τ c hτ h.2⟩
  have htower : stageTower Y' (n + 1) = T := stageTower_inter_collarSub Y (n + 1)
  have hYT : Y' ≤ T := htower ▸ Stage.le_stageTower hY' (n + 1) le_rfl
  have hlocYT : Local.IsLocal (Local.Sub.homOfLE hYT) := by
    have key : ∀ {W : Local.Sub (Opens.fieldBord (labelType (n + 1) L))}
        (_ : stageTower Y' (n + 1) = W) (h : Y' ≤ W), Local.IsLocal (Local.Sub.homOfLE h) := by
      rintro _ rfl h
      exact Stage.isLocal_le_stageTower hY' (n + 1) le_rfl
    exact key htower hYT
  have hYR : Local.IsLocal (Local.Sub.homOfLE (Tower.le_robustUnion hYT
      (Tower.isTrimClosed_of_isHereditary hY') (Tower.mem_pull_of_isHereditary hY'))) :=
    Tower.isLocal_le_robustUnion hYT (Tower.isTrimClosed_of_isHereditary hY')
      (Tower.mem_pull_of_isHereditary hY') (Tower.mem_pull_of_isHereditary hT')
      (fun r x hr h ↦ ⟨Tower.mem_trim_of_hasMargin (Tower.mem_pull_of_isHereditary hT) hTloc
        hTmargin r hr h.1,
        Tower.isTrimClosed_of_isHereditary (isHereditary_collarSub 0) r h.2⟩) hlocYT
  have hZid : Local.IsLocal (Local.Sub.homOfLE (le_refl Z')) := by
    have : IsIso (Local.Sub.homOfLE (le_refl Z')) :=
      inferInstanceAs (IsIso (CategoryStruct.id Z'.toDiagram))
    exact Local.isLocal_of_isIso _
  have hZR : Local.IsLocal (Local.Sub.homOfLE (Tower.le_robustUnion le_rfl
      (Tower.isTrimClosed_of_isHereditary hZ') (Tower.mem_pull_of_isHereditary hZ'))) :=
    Tower.isLocal_le_robustUnion le_rfl (Tower.isTrimClosed_of_isHereditary hZ')
      (Tower.mem_pull_of_isHereditary hZ') (Tower.mem_pull_of_isHereditary hZ')
      (fun r _ _ h ↦ Tower.isTrimClosed_of_isHereditary hZ' r h) hZid
  have hRR : robustUnion T ≤ robustUnion Z' :=
    fun _ _ _ ⟨j, h⟩ ↦ ⟨j, fun u r hr ↦ ⟨hstages _ (h u r hr).1, (h u r hr).2⟩⟩
  have hrobust : Local.IsLocal (Local.Sub.homOfLE hRR) := Local.isLocal_of_levelwise fun d ↦ by
    have : SSet.KanComplex ((Opens.fieldBord (labelType (n + 1) L)).obj d) :=
      Canon.kanComplex_fieldStructure (labelType (n + 1) L) (Bridge.toCanonGamma.obj d.1, d.2)
    have := kanComplex_robustUnion_inter_collarSub hTloc hTmargin d
    have := kanComplex_robustUnion_inter_collarSub hZloc hZmargin d
    refine (Stage.fieldPullbacks _).isWeakEquivalence_homOfLE_of_deformations hRR
      (fun {_ _ b} u {x} ⟨j, hj⟩ ↦ ⟨j, fun v r hr ↦ ?_⟩) fun x hxZ hx ↦ hdeform x hxZ hx
    rw [(Stage.fieldPullbacks _).pull_pull]
    exact hj _ r hr
  refine hZR.of_comp_right ?_
  have h := hYR.comp hrobust
  rw [Local.Sub.homOfLE_comp] at h ⊢
  exact h

end CobordismProgram.Collar
