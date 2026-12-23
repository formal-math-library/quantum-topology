import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarSplit
import Canon.CobordismSingularities.Structured.Proofs.Collar.ForgetLocal
import Canon.CobordismSingularities.Structured.Proofs.Collar.SideOrbits

/-!
# The lifts over the non-empty links

Over the side of the base with the non-empty links a collar family whose shadow lies over this
side lies on it, and, with the shadows forgetting to the class configurations there by an
equivalence, lifts of the pairings to collar families with these shadows are equivalences for
every target, for configurations and for those without wall.  The collar families on this side
with compressed deepest stratum include in those on it by a weak equivalence.

## Main results

* `CobordismSingularities.Collar.IsShadow.mem_topSide`: the side of a collar family with shadow.
* `CobordismSingularities.Collar.isWeakEquivalence_compressedLinkedSub`: compressed members.
* `CobordismSingularities.Collar.isEquivFor_linkedLift`, `isEquivFor_linkedLowerLift`: the lifts.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
  MonoidalCategory
open CobordismLow
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Excision (anyWeight IsRestrictionClosed isMemberwise_valueSub)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep TopDatum collarType
  collarSub collarLowerSub forgetCollar mkValue foldedPoint IsGlued HasGluedSmoothWalls
  HasGluedCollarWalls isGlued_recordedSub isGlued_anyWeight isGlued_configSub
  isRestrictionClosed_collarSub isRestrictionClosed_anyWeight)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : ConfigShape n (k + 1)} {B : Type} [TopologicalSpace B]
  {π : C(X.Frame (Fin.last k).succ, B)} {B₁ : Set B}
  {hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u}

/-- **A collar family whose shadow lies over the side of `B₁` lies on it.** -/
theorem IsShadow.mem_topSide {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
    {τ : StructuredFamily (fieldStructure (collarType X)) m K a} (h : IsShadow σ τ)
    (hσ : ∀ p, classPointBase π hπ (value σ p) ∈ clopenSide B₁ true) (p : τ.family.total) :
    value τ p ∈ topSide π B₁ := by
  intro r hr
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨zS, ⟨q, hq, hv, -⟩, -, -, h₂⟩ := (h.top β).symm.subset
    (show ((foldedPoint p.1 (value (forgetCollar τ) p)).1, collarFrameClass r) ∈ topShadow τ β from
      ⟨r, rfl, p.1, hβ, Prod.ext rfl hr.symm⟩)
  have hside := hσ ⟨q, σ.family.mem_total_of_mem_part hq⟩
  rw [hv, classPointBase_classMk] at hside
  have hu : r.frame = zS.2.2 := congrArg Prod.snd h₂
  rw [hu]
  exact hside.2 rfl

/-- A lift with the shadows of an equivalence, along forgetting to the shadows by an equivalence,
is an equivalence. -/
theorem isEquivFor_of_shadow (hk : k < n)
    {W : Local.Sub (fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ)))}
    (hW : W ≤ classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ))
    {E : Local.Sub (fieldBord (collarType X))} {F : E.toDiagram ⟶ W.toDiagram}
    (hF : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : (E.set d : SSet.{0}).obj L),
      IsShadow (((F.app d).app L x).1 : StructuredFamily _ _ _ _)
        (x.1 : StructuredFamily _ _ _ _))
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hFC : IsEquivFor C F)
    {A : Local.Diagram n} (q : A ⟶ E.toDiagram) {ψ : A ⟶ W.toDiagram} (hψ : IsEquivFor C ψ)
    (hq : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : (A.obj d).obj L),
      IsShadow (((ψ.app d).app L z).1 : StructuredFamily _ _ _ _)
        (((q.app d).app L z).1 : StructuredFamily _ _ _ _)) : IsEquivFor C q := by
  refine hFC.of_comp_right ?_
  have e : q ≫ F = ψ := NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (IsShadow.eq hk
      (hW _ ((F.app d).app L _).2) (hW _ ((ψ.app d).app L z).2) (hF _) (hq z)))
  rw [e]
  exact hψ

variable [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ)]

variable (X π B₁) in
/-- The collar families on the side of `B₁`. -/
abbrev linkedCollarSub : Local.Sub (fieldBord (collarType X)) :=
  clopenPart (collarSub X) (topSide π B₁) true

variable (X π B₁) in
/-- Those without deepest stratum. -/
abbrev linkedCollarLowerSub : Local.Sub (fieldBord (collarType X)) :=
  clopenPart (collarLowerSub X) (topSide π B₁) true

variable (X π B₁) in
/-- Those with compressed deepest stratum. -/
abbrev compressedLinkedSub : Local.Sub (fieldBord (collarType X)) :=
  Local.Sub.inter (linkedCollarSub X π B₁) (anyWeight (TopDatum X) (topCompressedSub X))

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ)] in
/-- The deformation of the deepest stratum keeps the side. -/
theorem linkedCollarSub_mem_compress {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (collarType X)).obj d).obj L)
    (v : C(Canon.TopologicalSimplex L.unop.len, unitInterval))
    (h : (linkedCollarSub X π B₁).Mem z) :
    (linkedCollarSub X π B₁).Mem (d := d) (l := L)
      (compressCollar v (z : StructuredFamily (fieldStructure (collarType X)) _ _ _)) := by
  let z' : StructuredFamily (fieldStructure (collarType X)) _ _ L.unop := z
  refine ⟨fun p ↦ iff_of_true (fun r hr ↦ ?_) rfl, collarSub_mem_compress z v h.2⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨q, -, -, hval⟩ := exists_oldPoint_compress (u := v) (ρ := forgetCollar z') hβ
  obtain ⟨r₀, hr₀, rfl⟩ := Structured.Excision.exists_mapValueVec_eq (hval.symm.trans hr)
  exact (h.1 q).2 rfl r₀ hr₀

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ)] in
/-- **The members with compressed deepest stratum include by a weak equivalence** in those on the
side, at every index: both form Kan complexes, and the deformation moves each member on the side
to a compressed one there, keeping those. -/
theorem isWeakEquivalence_compressedLinkedSub (hsmooth : HasGluedSmoothWalls X)
    (hcollar : HasGluedCollarWalls X) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (Local.Sub.inter_le_left
      (linkedCollarSub X π B₁) (anyWeight (TopDatum X) (topCompressedSub X)))).app d) := by
  have hP := isMemberwise_valueSub (D := collarType X) fun v ↦ v ∈ topSide π B₁ ↔ true = true
  have hT := isMemberwise_topCompressedSub (X := X)
  have hg : IsGlued (linkedCollarSub X π B₁) := IsGlued.inter
    (Structured.Excision.IsBandedClass.isGlued hP.isBandedClass)
    (IsGlued.inter (isGlued_recordedSub X hcollar)
      (isGlued_anyWeight _ (isGlued_configSub X hsmooth)))
  have hr : IsRestrictionClosed (linkedCollarSub X π B₁) :=
    IsRestrictionClosed.inter hP.isRestrictionClosed (isRestrictionClosed_collarSub X)
  let A : (((fieldBord (collarType X)).obj d : SSet.{0})).Subcomplex :=
    (compressedLinkedSub X π B₁).set d
  let B : (((fieldBord (collarType X)).obj d : SSet.{0})).Subcomplex :=
    (linkedCollarSub X π B₁).set d
  have : SSet.KanComplex (A : SSet.{0}) := (Structured.Excision.IsExcisionClass.of_glued
    (IsGlued.inter hg
      (isGlued_anyWeight _ (Structured.Excision.IsBandedClass.isGlued hT.isBandedClass)))
    (IsRestrictionClosed.inter hr
      (isRestrictionClosed_anyWeight _ hT.isRestrictionClosed))).kanComplex d
  have : SSet.KanComplex (B : SSet.{0}) :=
    (Structured.Excision.IsExcisionClass.of_glued hg hr).kanComplex d
  let D : (B : SSet.{0}) ⊗ Δ[1] ⟶ (B : SSet.{0}) :=
    { app := fun L ↦ ↾fun w ↦ ⟨compressCollar (edgeParam w.2)
          (w.1.1 : StructuredFamily (fieldStructure (collarType X)) _ _ _),
        linkedCollarSub_mem_compress w.1.1 _ w.1.2⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        Subtype.ext (NatTrans.naturality_apply (B.ι ▷ _ ≫ compressCollarMap X d) f w) }
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 <|
    Canon.isWeakEquivalence_homOfLe_of_deformations (A := A) (B := B)
      (fun _ _ h ↦ h.1) fun l t ↦ ⟨D, ?_, fun L w hw ↦
        ⟨linkedCollarSub_mem_compress w.1.1 _ w.1.2,
          topCompressedSub_mem_compress w.1.1 _ (Or.inl hw.2)⟩,
        linkedCollarSub_mem_compress t.1 _ t.2, ?_⟩
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext
      (compressCollar_zero fun s ↦ Subtype.ext (edgeParam_ι₀ w s))
  · exact topCompressedSub_mem_compress t.1 _
      (Or.inr fun s ↦ Subtype.ext (edgeParam_ι₁ t s))

variable (hk : k < n)
  {S : SSet.{0}} [ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S]
  (v : S ⟶ extComplex (X.Frame (Fin.last k).succ))
  [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v] (hB : IsClopen B₁)
  {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : Local.IsTarget C)
  (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) π)
  (hv : HigherCat.IsWeakEquivalence v)
include hC hv

/-- **The lift over the non-empty links is an equivalence.** -/
theorem isEquivFor_linkedLift
    (hsmooth : HasGluedSmoothWalls X) (hcollar : HasGluedCollarWalls X)
    (hS : Local.IsLocal
      (classOrbitMap (isRotationStable_pointShape hk) (X.Frame (Fin.last k).succ)))
    {F : (compressedLinkedSub X π B₁).toDiagram ⟶
      (overBase (classPointBase π h.map_smul)
        (classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ))
        (clopenSide B₁ true)).toDiagram}
    (hF : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (x : ((compressedLinkedSub X π B₁).set d : SSet.{0}).obj L),
      IsShadow (((F.app d).app L x).1 : StructuredFamily _ _ _ _)
        (x.1 : StructuredFamily _ _ _ _))
    (hFl : Local.IsLocal F)
    (q : configSideOrbits (isRotationStable_pointShape hk) π v hB h.map_smul true ⟶
      (linkedCollarSub X π B₁).toDiagram)
    (hq : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (z : ((configSideOrbits (isRotationStable_pointShape hk) π v hB h.map_smul true).obj d).obj
        L),
      IsShadow ((((classSideMap (isRotationStable_pointShape hk) π v hB h.map_smul true).app d).app
          L z).1 : StructuredFamily _ _ _ _)
        (((q.app d).app L z).1 : StructuredFamily _ _ _ _)) :
    IsEquivFor C q := by
  let ψ := classSideMap (isRotationStable_pointShape hk) π v hB h.map_smul true
  let q' := Local.Sub.lift (q ≫ (linkedCollarSub X π B₁).ι) (compressedLinkedSub X π B₁)
    fun {d L} z ↦ ⟨((q.app d).app L z).2,
      IsShadow.isTopCompressed ((ψ.app d).app L z).2.1 (hq z)⟩
  have hi : Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_left (linkedCollarSub X π B₁)
      (anyWeight (TopDatum X) (topCompressedSub X)))) :=
    Local.isLocal_of_levelwise (isWeakEquivalence_compressedLinkedSub hsmooth hcollar)
  rw [show q = q' ≫ Local.Sub.homOfLE (Local.Sub.inter_le_left _ _) from
    (cancel_mono (linkedCollarSub X π B₁).ι).1 rfl]
  refine IsEquivFor.comp ?_ (.of_isLocal hi hC)
  exact isEquivFor_of_shadow hk (Local.Sub.inter_le_left _ _) hF (.of_isLocal hFl hC) q'
    (ψ := ψ) (isEquivFor_classSideMap (isRotationStable_pointShape hk) π v hB hk hC h hv hS true)
    hq

/-- **The lift without wall over the non-empty links is an equivalence.** -/
theorem isEquivFor_linkedLowerLift
    (hS : Local.IsLocal
      (classLowerOrbitMap (isRotationStable_pointShape hk) (X.Frame (Fin.last k).succ)))
    {F : (linkedCollarLowerSub X π B₁).toDiagram ⟶
      (overBase (classPointBase π h.map_smul)
        (classLowerSub (pointShape n k) (X.Frame (Fin.last k).succ))
        (clopenSide B₁ true)).toDiagram}
    (hF : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (x : ((linkedCollarLowerSub X π B₁).set d : SSet.{0}).obj L),
      IsShadow (((F.app d).app L x).1 : StructuredFamily _ _ _ _)
        (x.1 : StructuredFamily _ _ _ _))
    (hFl : Local.IsLocal F)
    (p : lowerSideOrbits (isRotationStable_pointShape hk) π v hB h.map_smul true ⟶
      (linkedCollarLowerSub X π B₁).toDiagram)
    (hp : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (z : ((lowerSideOrbits (isRotationStable_pointShape hk) π v hB h.map_smul true).obj d).obj
        L),
      IsShadow
        ((((classLowerSideMap (isRotationStable_pointShape hk) π v hB h.map_smul true).app d).app
          L z).1 : StructuredFamily _ _ _ _)
        (((p.app d).app L z).1 : StructuredFamily _ _ _ _)) :
    IsEquivFor C p :=
  isEquivFor_of_shadow hk
    ((Local.Sub.inter_le_left _ _).trans (Local.Sub.inter_le_left _ _)) hF (.of_isLocal hFl hC) p
    (ψ := classLowerSideMap (isRotationStable_pointShape hk) π v hB h.map_smul true)
    (isEquivFor_classLowerSideMap (isRotationStable_pointShape hk) π v hB hk hC h hv hS true) hp

end CobordismSingularities.Collar

end
