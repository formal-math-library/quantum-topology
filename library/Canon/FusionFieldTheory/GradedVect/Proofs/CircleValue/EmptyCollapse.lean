/-
Shifted cells of curves made constant on the curves without points.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.FusionFieldTheory.Proofs.Rotation.EmptyPart

/-!
# Values constant on empty curves

The unit intervals are a grid kept by all reindexings, so the curves without points contract
naturally to a point. Hence shifted cells natural in curves, whose outer faces are the rows of a
theory constant on empty curves, are joined, keeping first columns and outer faces, to cells
constant on empty curves, which are cells natural in the curves with the empty ones collapsed.

## Main definitions

* `FusionFieldTheory.CircleValue.collapsedCurves`, `collapse`: the empty curves made a point.

## Main results

* `FusionFieldTheory.CircleValue.exists_homotopy_extension`: homotopies extend from a part.
* `FusionFieldTheory.CircleValue.exists_constant_on_contracted`: the deformation.
* `FusionFieldTheory.CircleValue.exists_collapsedLift`: **the cells on collapsed curves.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
  Canon.Bordism CobordismLow
open CobordismLow.Local (Index model)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- The projection of a cylinder. -/
def cylinderProj (X : Local.Diagram 2) : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ X where
  app _ := fst _ _
  naturality _ _ _ := whiskerRight_fst _ _

/-- An end of a cylinder. -/
def cylinderStart (X : Local.Diagram 2) : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) where
  app _ := SSet.ι₀

/-- The other end of a cylinder. -/
def cylinderStop (X : Local.Diagram 2) : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) where
  app _ := SSet.ι₁

/-- An end of a cylinder is a section of the projection. -/
theorem cylinderStart_proj (X : Local.Diagram 2) : cylinderStart X ≫ cylinderProj X = 𝟙 X :=
  NatTrans.ext (funext fun _ ↦ SSet.ι₀_fst _)

/-- The other end too. -/
theorem cylinderStop_proj (X : Local.Diagram 2) : cylinderStop X ≫ cylinderProj X = 𝟙 X :=
  NatTrans.ext (funext fun _ ↦ SSet.ι₁_fst _)

/-- An end of a cylinder is mono. -/
instance mono_cylinderStart (X : Local.Diagram 2) : Mono (cylinderStart X) :=
  mono_of_mono_fac (cylinderStart_proj X)

variable {X E : Local.Diagram 2} (i : E ⟶ X)

/-- The start of the cylinder on a diagram with the whole cylinder on a part, in the cylinder. -/
abbrev cylinderDesc : pushout (cylinderStart E) i ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) :=
  pushout.desc (Functor.whiskerRight i (tensorRight (Δ[1] : SSet.{0}))) (cylinderStart X)
    (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ rfl))

/-- This part of the cylinder is in it. -/
instance mono_cylinderDesc [Mono i] : Mono (cylinderDesc i) := by
  have : ∀ d, Mono ((cylinderDesc i).app d) := fun d ↦ by
    have : ∀ l, Mono (((cylinderDesc i).app d).app l) := fun l ↦ by
      have hp := ((IsPushout.of_hasPushout (cylinderStart E) i).map
        ((evaluation (Index 2) SSet.{0}).obj d)).map
          ((evaluation SimplexCategoryᵒᵖ Type).obj l)
      have hi : Function.Injective ((i.app d).app l) := (mono_iff_injective _).1 inferInstance
      have hr : Function.Injective (((cylinderStart X).app d).app l) :=
        (mono_iff_injective _).1 inferInstance
      have hf : Function.Injective
          (((Functor.whiskerRight i (tensorRight (Δ[1] : SSet.{0}))).app d).app l) :=
        fun a b h ↦ Prod.ext (hi (congrArg Prod.fst h))
          (congrArg (fun p : (X.obj d).obj l × (Δ[1] : SSet.{0}).obj l ↦ p.2) h)
      have : Mono (((Functor.whiskerRight i (tensorRight (Δ[1] : SSet.{0}))).app d).app l) :=
        (mono_iff_injective _).2 hf
      refine Types.mono_of_isPushout_of_isPullback hp
        (r' := ((Functor.whiskerRight i (tensorRight (Δ[1] : SSet.{0}))).app d).app l)
        (b' := ((cylinderStart X).app d).app l) ?_ ?_ ?_ ?_
      · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
        · exact NatTrans.congr_app (NatTrans.congr_app (show cylinderStart E ≫
              Functor.whiskerRight i (tensorRight (Δ[1] : SSet.{0})) = i ≫ cylinderStart X from
            NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ rfl)) d) l
        · exact fun x y h ↦ hi h.2
        · intro a b h
          exact ⟨a.1, Prod.ext rfl (congrArg (fun p : (X.obj d).obj l × (Δ[1] : SSet.{0}).obj l ↦
            p.2) h).symm, congrArg Prod.fst h⟩
      · change ((pushout.inl (cylinderStart E) i ≫ cylinderDesc i).app d).app l = _
        rw [cylinderDesc, pushout.inl_desc]
      · change ((pushout.inr (cylinderStart E) i ≫ cylinderDesc i).app d).app l = _
        rw [cylinderDesc, pushout.inr_desc]
      · exact fun a b _ _ h ↦ hr h
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- This part of the cylinder is weakly equivalent to the cylinder. -/
theorem isLevelwiseWeakEquivalence_cylinderDesc :
    Canon.IsLevelwiseWeakEquivalence (cylinderDesc i) := fun d ↦ by
  have : Mono (((evaluation (Index 2) SSet.{0}).obj d).map (cylinderStart E)) :=
    inferInstanceAs (Mono ((cylinderStart E).app d))
  have h₁ := Canon.IsWeakEquivalence.of_isPushout
    ((IsPushout.of_hasPushout (cylinderStart E) i).map ((evaluation (Index 2) SSet.{0}).obj d)).flip
    (Canon.isWeakEquivalence_ι (X := E.obj d)).1
  refine (Canon.IsWeakEquivalence.comp_iff_right h₁).1 ?_
  change Canon.IsWeakEquivalence ((pushout.inr (cylinderStart E) i ≫ cylinderDesc i).app d)
  rw [cylinderDesc, pushout.inr_desc]
  exact (Canon.isWeakEquivalence_ι (X := X.obj d)).1

variable {P : Local.Diagram 2} {M : Local.Diagram 2}

/-- **Homotopies of cells on a part.** A homotopy on a part of shifted cells with first column at
a point, which keeps first column and outer faces, extends to one of the shifted cells. -/
theorem exists_homotopy_extension [Mono i] (hM : Canon.IsInjectivelyFibrant M)
    (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)
    (W : X ⟶ onLevels shiftLevels ⋙ M) (hW : W ≫ headRestrict M = pointFrom X ≫ z)
    (G : E ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M)
    (hG₀ : cylinderStart E ≫ G = i ≫ W) (hGh : G ≫ headRestrict M = pointFrom _ ≫ z)
    (hGt : G ≫ tailRestrict M = cylinderProj E ≫ i ≫ W ≫ tailRestrict M) :
    ∃ H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M,
      cylinderStart X ≫ H = W ∧ H ≫ headRestrict M = pointFrom _ ≫ z ∧
        H ≫ tailRestrict M = cylinderProj X ≫ W ≫ tailRestrict M ∧
        i ≫ cylinderStop X ≫ H = cylinderStop E ≫ G := by
  let u : pushout (cylinderStart E) i ⟶ onLevels shiftLevels ⋙ M := pushout.desc G W hG₀
  have hu : u ≫ headRestrict M = pointFrom _ ≫ z := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, hGh, ← Category.assoc,
        pointFrom_unique (pushout.inl _ _ ≫ _)]
    · rw [pushout.inr_desc_assoc, hW, ← Category.assoc,
        pointFrom_unique (pushout.inr _ _ ≫ _)]
  obtain ⟨H, hH, hHh, hHt⟩ := Codiagonal.exists_headed_tail_extension hM z (cylinderDesc i)
    (isLevelwiseWeakEquivalence_cylinderDesc i) u
    (fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hu) (cylinderProj X ≫ W ≫ tailRestrict M) (by
      refine pushout.hom_ext ?_ ?_
      · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, hGt]
        rfl
      · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, ← Category.assoc (cylinderStart X),
          cylinderStart_proj, Category.id_comp])
  refine ⟨H, ?_, NatTrans.ext (funext hHh), hHt, ?_⟩
  · calc cylinderStart X ≫ H = pushout.inr (cylinderStart E) i ≫ cylinderDesc i ≫ H := by
          rw [pushout.inr_desc_assoc]
      _ = W := by rw [hH, pushout.inr_desc]
  · calc i ≫ cylinderStop X ≫ H =
          cylinderStop E ≫ pushout.inl (cylinderStart E) i ≫ cylinderDesc i ≫ H := by
          rw [pushout.inl_desc_assoc]
          exact NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ rfl)
      _ = cylinderStop E ≫ G := by rw [hH, pushout.inl_desc]

/-- **Cells constant on a contracted part.** If a part contracts naturally to the image of `σ`,
shifted cells with first column at a point and outer faces `R`, which on the part come from that
image, are joined keeping both to ones which on the part come from that image. -/
theorem exists_constant_on_contracted [Mono i] (hM : Canon.IsInjectivelyFibrant M)
    (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M) (c : E ⟶ P) (σ : P ⟶ E)
    (K : E ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ E) (hK₀ : cylinderStart E ≫ K = 𝟙 E)
    (hK₁ : cylinderStop E ≫ K = c ≫ σ) (W : X ⟶ onLevels shiftLevels ⋙ M)
    (hW : W ≫ headRestrict M = pointFrom X ≫ z)
    (hR : K ≫ i ≫ W ≫ tailRestrict M = cylinderProj E ≫ i ≫ W ≫ tailRestrict M) :
    ∃ (W' : X ⟶ onLevels shiftLevels ⋙ M)
      (H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M),
      cylinderStart X ≫ H = W ∧ cylinderStop X ≫ H = W' ∧
        H ≫ headRestrict M = pointFrom _ ≫ z ∧
        H ≫ tailRestrict M = cylinderProj X ≫ W ≫ tailRestrict M ∧
        i ≫ W' = c ≫ σ ≫ i ≫ W := by
  obtain ⟨H, hH₀, hHh, hHt, hH₁⟩ := exists_homotopy_extension i hM z W hW (K ≫ i ≫ W)
    (by rw [reassoc_of% hK₀])
    (by rw [Category.assoc, Category.assoc, hW, ← Category.assoc i, ← Category.assoc K,
      pointFrom_unique (K ≫ i ≫ _)])
    (by rw [Category.assoc, Category.assoc, hR])
  exact ⟨cylinderStop X ≫ H, H, hH₀, rfl, hHh, hHt, by rw [hH₁, reassoc_of% hK₁]⟩

/-! ### The collapsed curves -/

/-- The curves without points. -/
abbrev emptyLines : Local.Diagram 1 := (Rotation.emptyPart (frameType 1 1)).toDiagram

/-- The diagram of one point, in one direction. -/
abbrev pointLines : Local.Diagram 1 := (Functor.const _).obj Δ[0]

/-- The map to the point. -/
def toPointLines (F : Local.Diagram 1) : F ⟶ pointLines where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The empty curves over the unit intervals, at every index. -/
def unitLines : pointLines ⟶ emptyLines where
  app _ :=
    { app := fun _ ↦ ↾fun _ ↦ ⟨Rotation.emptyFamily (frameType 1 1) Rotation.unitGrid,
        Rotation.total_emptyFamily _⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        Subtype.ext (Rotation.reindex_emptyFamily (D := frameType 1 1) Rotation.unitGrid some
          (fun _ ↦ OrderHom.id) f.unop).symm }
  naturality _ _ f := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext ((fieldBord_map_apply f (Rotation.emptyFamily (frameType 1 1)
      Rotation.unitGrid)).trans (Rotation.reindex_emptyFamily _ _ _ _)).symm

/-- **The contraction of the empty curves**, straight towards the unit intervals. -/
def emptyContraction : emptyLines ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ emptyLines where
  app d :=
    { app := fun L ↦ ↾fun z ↦ ⟨Rotation.emptyFamily (frameType 1 1)
        ((z.1.1 : StructuredFamily (fieldStructure (frameType 1 1)) _ _
          L.unop).family.intervals.combine Rotation.unitGrid (edgeParam z.2)),
        Rotation.total_emptyFamily _⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
        refine Eq.trans ?_ (Rotation.reindex_emptyFamily _ _ _ _).symm
        rw [Rotation.reindex_combine, ← edgeParam_map]
        rfl) }
  naturality d d' f := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
    refine Eq.trans ?_ (fieldBord_map_apply f _).symm
    refine Eq.trans ?_ (Rotation.reindex_emptyFamily _ _ _ _).symm
    refine congrArg (Rotation.emptyFamily (frameType 1 1)) ?_
    rw [Rotation.reindex_combine]
    simp only [Canon.TopologicalSimplex.map_id, ContinuousMap.comp_id]
    exact congrArg₂ (fun I J ↦ IntervalGrid.combine I J (edgeParam z.2))
      (congrArg (fun t : StructuredFamily (fieldStructure (frameType 1 1))
        (Bridge.toCanonGamma.obj d'.1).card _ L.unop ↦ t.family.intervals)
          (fieldBord_map_apply f z.1.1)) rfl)

/-- It starts at the identity and ends at the unit intervals. -/
theorem emptyContraction_ends (d : Index 1) :
    SSet.ι₀ ≫ emptyContraction.app d = 𝟙 _ ∧
      SSet.ι₁ ≫ emptyContraction.app d = (toPointLines emptyLines ≫ unitLines).app d :=
  ⟨SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    ((congrArg (Rotation.emptyFamily _)
      (Rotation.combine_of_zero _ _ fun s ↦ edgeParam_ι₀ x s)).trans
      (Rotation.eq_emptyFamily rfl x.2).symm),
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (congrArg (Rotation.emptyFamily _)
      (Rotation.combine_of_one _ _ fun s ↦ edgeParam_ι₁ x s))⟩

/-- **The curves with the empty ones collapsed.** -/
abbrev collapsedCurves : Local.Diagram 1 :=
  pushout (Rotation.emptyPart (frameType 1 1)).ι (toPointLines emptyLines)

/-- A curve as a collapsed one. -/
abbrev collapse : curves ⟶ collapsedCurves := pushout.inl _ _

/-- **Cells on collapsed curves.** Shifted cells natural in curves, with first column at a point
and outer faces the rows of `φ`, which is a point on empty curves, are joined keeping both to the
restriction of cells natural in the collapsed curves. -/
theorem exists_collapsedLift (hM : Canon.IsInjectivelyFibrant M)
    (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)
    {φ : forgetLast ⋙ curves ⟶ M} {π : forgetLast ⋙ pointLines ⟶ M}
    (hφ : Functor.whiskerLeft forgetLast (Rotation.emptyPart (frameType 1 1)).ι ≫ φ =
      Functor.whiskerLeft forgetLast (toPointLines emptyLines) ≫ π)
    (W : joinCurves ⟶ onLevels shiftLevels ⋙ M) (hW : W ≫ headRestrict M = pointFrom _ ≫ z)
    (htail : W ≫ tailRestrict M = Functor.whiskerRight joinRight curves ≫ φ) :
    ∃ (φ₀ : forgetLast ⋙ collapsedCurves ⟶ M)
      (W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ M)
      (H : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M),
      Functor.whiskerLeft forgetLast collapse ≫ φ₀ = φ ∧
        Functor.whiskerLeft forgetLast (pushout.inr _ _) ≫ φ₀ = π ∧
        W₀ ≫ headRestrict M = pointFrom _ ≫ z ∧
        W₀ ≫ tailRestrict M = Functor.whiskerRight joinRight collapsedCurves ≫ φ₀ ∧
        cylinderStart joinCurves ≫ H = W ∧
        cylinderStop joinCurves ≫ H = Functor.whiskerLeft joinIndex collapse ≫ W₀ ∧
        H ≫ headRestrict M = pointFrom _ ≫ z ∧
        H ≫ tailRestrict M = cylinderProj joinCurves ≫ W ≫ tailRestrict M := by
  let e := (Rotation.emptyPart (frameType 1 1)).ι
  let c := toPointLines emptyLines
  let i := Functor.whiskerLeft joinIndex e
  have : Mono i := by
    have : ∀ d, Mono (i.app d) := fun d ↦ inferInstanceAs (Mono (e.app (joinIndex.obj d)))
    exact NatTrans.mono_of_mono_app _
  have hright : ∀ {F F' : Local.Diagram 1} (f : F ⟶ F'),
      Functor.whiskerLeft joinIndex f ≫ Functor.whiskerRight joinRight F' =
        Functor.whiskerRight joinRight F ≫ Functor.whiskerLeft forgetLast f := fun f ↦
    NatTrans.ext (funext fun d ↦ (f.naturality (joinRight.app d)).symm)
  have hiR : i ≫ W ≫ tailRestrict M = Functor.whiskerLeft joinIndex c ≫
      Functor.whiskerRight joinRight pointLines ≫ π := by
    rw [htail, ← Category.assoc, hright, Category.assoc, hφ, ← Category.assoc,
      ← hright, Category.assoc]
  obtain ⟨W', H, hH₀, hH₁, hHh, hHt, hW'⟩ := exists_constant_on_contracted i hM z
    (Functor.whiskerLeft joinIndex c) (Functor.whiskerLeft joinIndex unitLines)
    (Functor.whiskerLeft joinIndex emptyContraction)
    (NatTrans.ext (funext fun d ↦ (emptyContraction_ends (joinIndex.obj d)).1))
    (NatTrans.ext (funext fun d ↦ (emptyContraction_ends (joinIndex.obj d)).2)) W hW (by
      rw [hiR, ← Category.assoc, ← Category.assoc (cylinderProj _)]
      exact congrArg (· ≫ _) (NatTrans.ext (funext fun d ↦
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  let w₀ := Functor.whiskerLeft joinIndex unitLines ≫ i ≫ W
  have sq : ∀ Φ : Index 2 ⥤ Index 1, IsPushout (Functor.whiskerLeft Φ e)
      (Functor.whiskerLeft Φ c) (Functor.whiskerLeft Φ collapse)
      (Functor.whiskerLeft Φ (pushout.inr e c)) := fun Φ ↦
    (IsPushout.of_hasPushout e c).map ((Functor.whiskeringLeft _ _ _).obj Φ)
  let φ₀ := (sq forgetLast).desc φ π hφ
  let W₀ := (sq joinIndex).desc W' w₀ hW'
  have hW'h : W' ≫ headRestrict M = pointFrom _ ≫ z := by
    rw [← hH₁, Category.assoc, hHh, ← Category.assoc, pointFrom_unique (cylinderStop _ ≫ _)]
  refine ⟨φ₀, W₀, H, (sq forgetLast).inl_desc _ _ _, (sq forgetLast).inr_desc _ _ _, ?_, ?_, hH₀,
    hH₁.trans ((sq joinIndex).inl_desc _ _ _).symm, hHh, hHt⟩
  · refine (sq joinIndex).hom_ext ?_ ?_
    · rw [(sq joinIndex).inl_desc_assoc, hW'h, ← Category.assoc,
        pointFrom_unique (Functor.whiskerLeft joinIndex collapse ≫ _)]
    · rw [(sq joinIndex).inr_desc_assoc, Category.assoc, Category.assoc, hW]
      simp only [← Category.assoc]
      exact congrArg (· ≫ z) (NatTrans.ext (funext fun _ ↦ toUnit_unique _ _))
  · refine (sq joinIndex).hom_ext ?_ ?_
    · rw [(sq joinIndex).inl_desc_assoc, ← hH₁, Category.assoc, hHt, ← Category.assoc,
        cylinderStop_proj, Category.id_comp, htail, ← Category.assoc (Functor.whiskerLeft _ _),
        hright, Category.assoc, (sq forgetLast).inl_desc]
    · rw [(sq joinIndex).inr_desc_assoc, Category.assoc, Category.assoc, hiR,
        ← Category.assoc (Functor.whiskerLeft joinIndex (pushout.inr e c)), hright, Category.assoc,
        (sq forgetLast).inr_desc, ← Category.assoc]
      exact (congrArg (· ≫ _) (NatTrans.ext (funext fun d ↦
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))).trans (Category.id_comp _)

end FusionFieldTheory.CircleValue
