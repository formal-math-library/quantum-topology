import Canon.CobordismProgram.Collapse.Proofs.CollapseLadder
import Canon.CobordismProgram.Collapse.Proofs.ColouredSpectrum
import Canon.CobordismProgram.Excision.Proofs.ThomFamily
import Canon.CobordismLow.Structured.Proofs.Local.Basic

/-!
# The collapse from the infinite loop space of the Madsen–Tillmann spectrum

Collapsing the coloured stages gives a strict map of Γ-spaces from the infinite loop space of
`Σ^d MTθ(d)` to the loops of closed submanifolds.  It carries the simplices with values over a
subset `T` of the base into those over `T` and is, on them, a levelwise weak equivalence.

## Main definitions

* `CobordismProgram.Collapse.collapseMap θ`: the map of Γ-spaces.

## Main results

* `CobordismProgram.Collapse.mapsInto_collapseMap`
* `CobordismProgram.Collapse.isWeakEquivalence_restrictMap_collapseMap`
* `CobordismProgram.Collapse.isLocal_restrictMap_collapseMap`
* `CobordismProgram.Collapse.isWeakEquivalence_collapseMap`
-/

open CategoryTheory Limits Simplicial Opposite Set CobordismLow CobordismProgram.Submanifolds
  CobordismProgram.Stages CobordismProgram.MadsenTillmann CobordismProgram.StableGluing
  CobordismProgram.Excision
open HigherCat (SegalGamma)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- A coloured value of the stage after a map of pointed sets. -/
theorem collapseAt_addColour_map {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (n : ℕ)
    (j : Fin m) (a : ThomSpace θ n) :
    collapseAt (colours θ m') 1 (stageThom (colours θ m') n
        (Fin.cases (ThomSpace.base _ n) (fun k ↦ addColour θ n k a) (α.hom.toFun j.succ))) =
      recolour θ α
        (collapseAt (colours θ m) 1 (stageThom (colours θ m) n (addColour θ n j a))) := by
  have hbase : ∀ i : Fin (m' + 1),
      Fin.cases (ThomSpace.base (colours θ m') n) (fun k ↦ addColour θ n k (ThomSpace.base θ n)) i =
        ThomSpace.base _ n := fun i ↦ by
    induction i using Fin.cases <;> rfl
  induction a using Quot.ind with
  | mk a =>
    rcases a with p | u
    · by_cases hp : ‖p.1.2‖ < 1
      swap
      · rw [show (Quot.mk _ (Sum.inl p) : ThomSpace θ n) = ThomSpace.base θ n from
          ThomSpace.mk_eq_base θ (le_antisymm p.2.2.2 (not_lt.1 hp)), hbase]
        rfl
      have hkey : ∀ {k : ℕ} (c : Fin k), thomKey _ (stageThom (colours θ k) n
          (addColour θ n c (Quot.mk _ (Sum.inl p)))) =
            some (stageNormalDisc (colours θ k) n ⟨((p.1.1, c), p.1.2), p.2⟩).1 :=
        fun c ↦ if_pos hp
      rw [collapseAt, collapseAt, hkey]
      funext e
      rcases hc : colourImage α j with _ | k
      · rw [show α.hom.toFun j.succ = 0 by by_contra h; simp [colourImage, h] at hc]
        show none = Option.bind _ _
        simp only [Option.map_some, toMember, planeMember]
        split_ifs
        · show none = ((colourImage α j).map _).map _
          rw [hc]
          rfl
        · rfl
      · rw [colourImage_eq_some.1 hc, Fin.cases_succ, hkey]
        show _ = Option.bind _ _
        simp only [Option.map_some, toMember, planeMember]
        split_ifs with h₁ h₂ h₂
        · show some _ = ((colourImage α j).map _).map _
          rw [hc]
          rfl
        · exact absurd h₁ h₂
        · exact absurd h₂ h₁
        · rfl
    · show collapseAt (colours θ m') 1 (stageThom (colours θ m') n
        (Fin.cases (ThomSpace.base _ n) (fun k ↦ addColour θ n k (ThomSpace.base θ n))
          (α.hom.toFun j.succ))) = _
      rw [hbase]
      rfl

/-- The collapse of a coloured stage. -/
abbrev colouredCollapse (m : ℕ) :
    loopSystem ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj m) ⟶
      closedLadder (colours θ m) :=
  loopSystemMap (colouredMap θ m) ≫ collapseLadder (colours θ m)

/-- The collapse commutes with maps of pointed sets at every stage. -/
theorem colouredCollapse_recolourStage {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (q : ℕ) :
    (loopSystemMap ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).map α)).app q ≫
        (colouredCollapse θ m').app q = (colouredCollapse θ m).app q ≫ recolourStage θ α q := by
  ext L x
  refine Subtype.ext (funext fun s ↦ funext fun y ↦ ?_)
  show collapseAt (colours θ m') 1 (stageThom (colours θ m') (d + q) (colouredPoint θ m' q
      (SequentialSpectrum.Hom.app ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).map α) q
        (loopValue x s y)))) =
    recolour θ α (collapseAt (colours θ m) 1 (stageThom (colours θ m) (d + q)
      (colouredPoint θ m q (loopValue x s y))))
  induction loopValue x s y using Quot.ind with
  | mk p =>
    obtain ⟨a, i⟩ := p
    induction i using Fin.cases with
    | zero =>
      show collapseAt (colours θ m') 1 (stageThom _ _ (Fin.cases (ThomSpace.base _ (d + q))
        (fun k ↦ addColour θ (d + q) k a) (α.hom.toFun 0))) = _
      rw [show α.hom.toFun 0 = 0 from α.hom.map_point]
      rfl
    | succ j => exact collapseAt_addColour_map θ α (d + q) j a

/-- **The collapse**, from the Γ-space of `Ω^∞ Σ^d MTθ(d)` to the loops of closed submanifolds. -/
def collapseMap : infiniteLoopGamma (spectrumShift (madsenTillmann θ) d) ⟶ loopGamma θ where
  app m := colimMap (colouredCollapse θ (show ℕ from m))
  naturality {m m'} α := by
    refine colimit.hom_ext fun q ↦ ?_
    show colimit.ι _ q ≫ colimMap (loopSystemMap _) ≫ colimMap (colouredCollapse θ _) =
      colimit.ι _ q ≫ colimMap (colouredCollapse θ _) ≫ colimMap (recolourLadder θ α)
    rw [ι_colimMap_assoc, ι_colimMap, ι_colimMap_assoc, ι_colimMap, ← Category.assoc,
      colouredCollapse_recolourStage θ (m := show ℕ from m) (m' := show ℕ from m') α q]
    exact Category.assoc _ _ _

variable (T : Set X) (m : ℕ)

/-- The loops over the subset in the loops of all. -/
def overIncl :
    colimit (closedPartLadder (colours θ m) (Prod.fst ⁻¹' T)) ⟶ (loopGamma θ).obj m :=
  colimMap (inclClosedPart (colours θ m) (Prod.fst ⁻¹' T))

/-- A representative of a simplex over the subset. -/
theorem exists_rep_closedPartLadder {l : SimplexCategoryᵒᵖ}
    (z : (colimit (closedPartLadder (colours θ m) (Prod.fst ⁻¹' T))).obj l) :
    ∃ q v, (colimit.ι (closedPartLadder (colours θ m) (Prod.fst ⁻¹' T)) q).app l v = z :=
  Types.jointly_surjective _ (isColimitOfPreserves ((evaluation _ _).obj l)
    (colimit.isColimit (closedPartLadder (colours θ m) (Prod.fst ⁻¹' T)))) z

/-- On a stage it is the inclusion. -/
theorem overIncl_ι (q : ℕ) {l : SimplexCategoryᵒᵖ}
    (v : (closedPart (colours θ m) (Prod.fst ⁻¹' T) q (d + q)).space.obj l) :
    (overIncl θ T m).app l
        ((colimit.ι (closedPartLadder (colours θ m) (Prod.fst ⁻¹' T)) q).app l v) =
      (stageIncl θ m q).app l ((inclClosedPartStage (colours θ m) (Prod.fst ⁻¹' T) q).app l v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (ι_colimMap (inclClosedPart (colours θ m) (Prod.fst ⁻¹' T)) q) l) v

/-- It is injective. -/
theorem overIncl_injective (l : SimplexCategoryᵒᵖ) :
    Function.Injective ((overIncl θ T m).app l) := fun z z' h ↦ by
  obtain ⟨q, v, rfl⟩ := exists_rep_closedPartLadder θ T m z
  obtain ⟨q', v', rfl⟩ := exists_rep_closedPartLadder θ T m z'
  replace h := ((overIncl_ι θ T m q v).symm.trans h).trans (overIncl_ι θ T m q' v')
  obtain ⟨r, f, g, hr⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves ((evaluation _ _).obj l)
      (colimit.isColimit (closedLadder (colours θ m))))).1 h
  refine (Types.FilteredColimit.isColimit_eq_iff _ (isColimitOfPreserves ((evaluation _ _).obj l)
    (colimit.isColimit (closedPartLadder (colours θ m) (Prod.fst ⁻¹' T))))).2 ⟨r, f, g, ?_⟩
  have e := fun {k : ℕ} (f : k ⟶ r)
      (w : (closedPart (colours θ m) (Prod.fst ⁻¹' T) k (d + k)).space.obj l) ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((inclClosedPart (colours θ m) (Prod.fst ⁻¹' T)).naturality f) l) w
  exact Subtype.ext ((congrArg Subtype.val (e f v)).trans
    ((congrArg Subtype.val hr).trans (congrArg Subtype.val (e g v')).symm))

variable {m}

/-- It has the simplices over the subset as its image. -/
theorem mem_overSub_iff {i : Local.Index 0} {l : SimplexCategoryᵒᵖ}
    (z : ((loopGamma θ).obj i.1).obj l) :
    (overSub θ T).Mem (d := i) z ↔ ∃ w, (overIncl θ T (show ℕ from i.1)).app l w = z := by
  refine ⟨fun ⟨q, v, hv, e⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · refine ⟨(colimit.ι (closedPartLadder _ _) q).app l ⟨v.1, ⟨v.2.1, fun p ↦ hv p.1 p.2⟩, v.2.2⟩,
      (overIncl_ι θ T _ q _).trans e⟩
  · obtain ⟨q, v, rfl⟩ := exists_rep_closedPartLadder θ T _ w
    exact ⟨q, (inclClosedPartStage (colours θ (show ℕ from i.1)) _ q).app l v,
      fun s y ↦ v.2.1.2 (s, y), (overIncl_ι θ T _ q v).symm.trans hw⟩

/-- The part over the subset collapses to the simplices over it. -/
theorem colimMap_partCollapse_overIncl (i : Local.Index 0) :
    colimMap (loopSystemMap (partColouredMap θ T (show ℕ from i.1)) ≫
        partCollapse (colours θ (show ℕ from i.1)) (Prod.fst ⁻¹' T)) ≫
        overIncl θ T (show ℕ from i.1) =
      (gammaDiagramMap (restrictInclusion (Y := spectrumShift (madsenTillmann θ) d)
        (R := fun k ↦ part θ T (d + k)))).app i ≫
          (collapseMap θ).app i.1 := by
  refine colimit.hom_ext fun q ↦ ?_
  show colimit.ι _ q ≫ colimMap _ ≫ colimMap _ =
    colimit.ι _ q ≫ colimMap (loopSystemMap (partWedge θ T (show ℕ from i.1))) ≫ colimMap _
  rw [ι_colimMap_assoc, ι_colimMap, ι_colimMap_assoc, ι_colimMap, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ colimit.ι (closedLadder (colours θ (show ℕ from i.1))) q) ?_
  ext L x
  exact Subtype.ext (funext fun s ↦ funext fun y ↦ rfl)

/-- **The collapse keeps the subsets of the base.** -/
theorem mapsInto_collapseMap :
    Local.Sub.MapsInto (Functor.whiskerLeft (CategoryTheory.Prod.fst _ _) (collapseMap θ))
      (thomFamily θ d T) (overSub θ T) := by
  rintro i l _ ⟨u, rfl⟩
  exact (mem_overSub_iff θ T _).2 ⟨_, ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimMap_partCollapse_overIncl θ T i) l) u⟩

/-- **The collapse over a subset** is a levelwise weak equivalence. -/
theorem isWeakEquivalence_restrictMap_collapseMap (i : Local.Index 0) :
    HigherCat.IsWeakEquivalence
      ((Local.Sub.restrictMap _ _ _ (mapsInto_collapseMap θ T)).app i) := by
  let C := colimit (closedPartLadder (colours θ (show ℕ from i.1)) (Prod.fst ⁻¹' T))
  let e : C ⟶ (overSub θ T).toDiagram.obj i :=
    { app := fun l ↦ ↾fun w ↦ ⟨(overIncl θ T _).app l w, (mem_overSub_iff θ T _).2 ⟨w, rfl⟩⟩
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        Subtype.ext (NatTrans.naturality_apply (overIncl θ T _) f w) }
  have : IsIso e := by
    have : ∀ l, IsIso (e.app l) := fun l ↦ (isIso_iff_bijective _).2
      ⟨fun w w' h ↦ overIncl_injective θ T _ l (congrArg Subtype.val h), fun z ↦ by
        obtain ⟨w, hw⟩ := (mem_overSub_iff θ T z.1).1 z.2
        exact ⟨w, Subtype.ext hw⟩⟩
    exact NatIso.isIso_of_isIso_app e
  have := isIso_partColouredMap θ T (show ℕ from i.1)
  have h₁ : HigherCat.IsWeakEquivalence (infiniteLoop.map (partColouredMap θ T (show ℕ from i.1)) ≫
      colimMap (partCollapse (colours θ (show ℕ from i.1)) (Prod.fst ⁻¹' T)) ≫ e) :=
    (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((isWeakEquivalence_colimMap_partCollapse _ _).comp (HigherCat.isWeakEquivalence_of_isIso e))
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso ((thomFamilyIso θ d T).hom.app i)) ?_
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp h₁
  symm
  ext l u
  refine Subtype.ext ?_
  have h₂ : colimMap (loopSystemMap (partColouredMap θ T (show ℕ from i.1)) ≫
      partCollapse (colours θ (show ℕ from i.1)) (Prod.fst ⁻¹' T)) =
      infiniteLoop.map (partColouredMap θ T (show ℕ from i.1)) ≫
        colimMap (partCollapse (colours θ (show ℕ from i.1)) (Prod.fst ⁻¹' T)) :=
    colimit.hom_ext fun q ↦ by
      show colimit.ι _ q ≫ colimMap (_ ≫ _) = colimit.ι _ q ≫ colimMap _ ≫ colimMap _
      rw [ι_colimMap, ι_colimMap_assoc, ι_colimMap, NatTrans.comp_app, Category.assoc]
  have h₃ := colimMap_partCollapse_overIncl θ T i
  rw [h₂] at h₃
  replace h₃ := (Category.assoc _ _ _).symm.trans h₃
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ l) u).symm

/-- The collapse is local on every member. -/
theorem isLocal_restrictMap_collapseMap :
    Local.IsLocal (Local.Sub.restrictMap _ _ _ (mapsInto_collapseMap θ T)) :=
  Local.isLocal_of_levelwise (isWeakEquivalence_restrictMap_collapseMap θ T)

/-- Over the whole base the member is everything. -/
theorem thomFamily_univ :
    thomFamily θ d univ = Local.Sub.full (gammaDiagram (spectrumShift (madsenTillmann θ) d)) :=
  le_antisymm (fun _ _ _ _ ↦ trivial) fun i l z _ ↦ by
    obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop z
    refine (mem_gammaPart_iff _).2 ⟨q, x, rfl, fun t v ↦ ?_⟩
    obtain ⟨⟨a, j⟩, ha⟩ := Quot.exists_rep (loopValue x t v)
    refine (congrArg (· ∈ _) ha).mp ?_
    exact (mk_mem_range_smashRestrict a j).2 (.inl ((part_univ θ _).symm ▸ mem_univ a))

/-- Over the whole base every simplex of loops is one over it. -/
theorem overSub_univ :
    overSub θ univ = Local.Sub.full (CategoryTheory.Prod.fst _ _ ⋙ loopGamma θ) :=
  le_antisymm (fun _ _ _ _ ↦ trivial) fun i l z _ ↦ by
    obtain ⟨q, v, hv⟩ := exists_stageIncl_eq θ (show ℕ from i.1) z
    exact ⟨q, v, fun _ _ _ _ _ ↦ trivial, hv⟩

/-- **The collapse is a levelwise weak equivalence.** -/
theorem isWeakEquivalence_collapseMap (m : SegalGamma) :
    HigherCat.IsWeakEquivalence ((collapseMap θ).app m) := by
  let ψ : gammaDiagram (spectrumShift (madsenTillmann θ) d) ⟶
      CategoryTheory.Prod.fst _ _ ⋙ loopGamma θ :=
    Functor.whiskerLeft _ (collapseMap θ)
  let i : Local.Index 0 := (m, op fun k ↦ k.elim0)
  have key : ∀ {s t} (h : Local.Sub.MapsInto ψ s t), s = Local.Sub.full _ → t = Local.Sub.full _ →
      HigherCat.IsWeakEquivalence ((Local.Sub.restrictMap ψ s t h).app i) →
        HigherCat.IsWeakEquivalence (ψ.app i) := by
    rintro s t h rfl rfl hw
    have := Local.Sub.isIso_ι_full (gammaDiagram (spectrumShift (madsenTillmann θ) d))
    have := Local.Sub.isIso_ι_full (CategoryTheory.Prod.fst _ _ ⋙ loopGamma θ :
      Local.Diagram 0)
    exact HigherCat.IsWeakEquivalence.of_comp_left
      (HigherCat.isWeakEquivalence_of_isIso ((Local.Sub.full _).ι.app i))
      (hw.comp (HigherCat.isWeakEquivalence_of_isIso
        ((Local.Sub.full (CategoryTheory.Prod.fst _ _ ⋙ loopGamma θ)).ι.app i)))
  exact key _ (thomFamily_univ θ) (overSub_univ θ)
    (isWeakEquivalence_restrictMap_collapseMap θ univ i)

end CobordismProgram.Collapse
