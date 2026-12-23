import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedSide
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowMap

/-!
# Forgetting the identifications over the non-empty links

Let the linked frames of the deepest bundle be those over a clopen part of the base.  The classes
under a collar family on this side then lie over it: those on the wall as its deepest stratum
does, the others because a recorded class has a link with a point.  So forgetting the
identifications maps the collar families on this side to the class configurations over it, and
with the lifts and extensions of identifications it is local.

## Main definitions

* `CobordismSingularities.Collar.linkedForget`, `linkedForgetLower`: the two maps.

## Main results

* `CobordismSingularities.Collar.isLinked_of_get`: recorded frames are linked.
* `CobordismSingularities.Collar.IsShadow.isLinked`: so are the frames of a shadow.
* `CobordismSingularities.Collar.isLocal_linkedForget`, `isLocal_linkedForgetLower`: locality.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Excision (IsExcisionClass IsRestrictionClosed anyWeight
  isMemberwise_valueSub)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep TopDatum IsLinkData
  mkValue collarType collarSub collarLowerSub forgetCollar IsCollarFamily HasGluedSmoothWalls
  HasGluedCollarWalls IsGlued isGlued_anyWeight isGlued_configSub isGlued_lowerSub
  isGlued_recordedSub isRestrictionClosed_anyWeight isRestrictionClosed_collarSub
  isRestrictionClosed_collarLowerSub)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}

/-- **Recorded frames are linked**: the product of a recorded class has a point. -/
theorem isLinked_of_get (hτ : IsCollarFamily τ) {p : τ.family.total}
    {r : StratumRep X (Fin.last k).succ} (h : (value τ p).2.get = some (Quotient.mk _ r)) :
    IsLinked X r.frame := by
  obtain ⟨β, -, -, hall, -⟩ := hτ.product p (codim_le_of_get hτ h) (mem_univ _)
  obtain ⟨⟨w, rfl, j, e, rE, hE, -⟩, hget⟩ := hall p rfl (codim_le_of_get hτ h)
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1
    (Quotient.exact (Option.some.inj (h.symm.trans (hget (mem_univ _)))))
  exact (isLinked_smul_iff X g _).2 ⟨j, _, hE⟩

/-- **The frames of a shadow are linked** when those of the deepest stratum are. -/
theorem IsShadow.isLinked {σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
    (h : IsShadow σ τ) (hτ : IsCollarFamily τ)
    (hlink : ∀ (p : τ.family.total) (r : StratumRep X (Fin.last k).succ),
      value (forgetCollar τ) p = mkValue (Fin.last k).succ r → IsLinked X r.frame)
    {β : Fin m} {z : Point n a.len × (Excision.ConfigValue (pointShape n k) ×
      X.Frame (Fin.last k).succ)} (hz : z ∈ liftStrata σ β) : IsLinked X z.2.2 := by
  rcases codim_pointShape z.2.1 with hc | hc
  · obtain ⟨p, hp, r, hget, hr, -⟩ := (h.collar β).subset
      (show ((((collarMove k z.1.1.1), z.1.1.2), z.1.2), (moveFrame k z.2.1.2, z.2.2)) ∈
        movedLift σ β k from ⟨z, hz, hc, rfl, rfl⟩)
    exact congrArg Prod.snd hr ▸ isLinked_of_get hτ hget
  · obtain ⟨r, hr, q, hq, he⟩ := (h.top β).subset
      (show ((((collarMove k z.1.1.1), z.1.1.2), z.1.2), (moveFrame k z.2.1.2, z.2.2)) ∈
        movedLift σ β (k + 1) from ⟨z, hz, hc, rfl, rfl⟩)
    exact congrArg Prod.snd hr ▸
      hlink ⟨q, τ.family.mem_total_of_mem_part hq⟩ r (congrArg Prod.snd he).symm

variable {B : Type} [TopologicalSpace B] {π : C(X.Frame (Fin.last k).succ, B)} {B₁ : Set B}
  {hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u}
  (hB₁ : ∀ f, IsLinked X f ↔ π f ∈ B₁)

include hB₁

/-- The deepest frames on the side of `B₁` are linked. -/
theorem isLinked_of_mem_topSide {ρ : StructuredFamily (fieldStructure (collarType X)) m K a}
    (h : ∀ p, value ρ p ∈ topSide π B₁) (p : ρ.family.total)
    (r : StratumRep X (Fin.last k).succ)
    (hr : value (forgetCollar ρ) p = mkValue (Fin.last k).succ r) : IsLinked X r.frame :=
  (hB₁ _).2 (h p r hr)

/-- The shadow of a collar family on the side of `B₁` lies over it. -/
theorem mem_clopenSide_of_isShadow {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {y : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d).obj L}
    {x : ((fieldBord (collarType X)).obj d).obj L} (hx : (linkedCollarSub X π B₁).Mem x)
    (h : IsShadow (y : StructuredFamily _ _ _ _) (x : StructuredFamily _ _ _ _)) :
    (valueSub _ fun v ↦ classPointBase π hπ v ∈ clopenSide B₁ true).Mem y := by
  intro p
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨v, u, hv, hz⟩ := exists_mem_liftStrata hβ
  show classPointBase π hπ (value _ _) ∈ _
  rw [hv, classPointBase_classMk]
  exact iff_of_true ((hB₁ u).1 (h.isLinked hx.2.1
    (isLinked_of_mem_topSide hB₁ fun q ↦ (hx.1 q).2 rfl) hz)) rfl

/-- The class configurations over `B₁` have linked frames only. -/
theorem isLinked_of_mem_overBase {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {W : Local.Sub (fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ)))}
    {y : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d).obj L}
    (hy : (overBase (classPointBase π hπ) W (clopenSide B₁ true)).Mem y) (β : Fin _)
    {z : Point n L.unop.len × (Excision.ConfigValue (pointShape n k) ×
      X.Frame (Fin.last k).succ)}
    (hz : z ∈ liftStrata (y : StructuredFamily _ _ _ L.unop) β) : IsLinked X z.2.2 := by
  obtain ⟨p, hp, hv, -⟩ := hz
  have h := hy.2
    ⟨p, (y : StructuredFamily (fieldStructure _) _ _ L.unop).family.mem_total_of_mem_part
    hp⟩
  rw [hv, classPointBase_classMk] at h
  exact (hB₁ _).2 (h.2 rfl)

omit hB₁ in
/-- The compressed collar families on the side are compressed collar families. -/
theorem compressedLinkedSub_le : compressedLinkedSub X π B₁ ≤
    Local.Sub.inter (collarSub X) (anyWeight (TopDatum X) (topCompressedSub X)) :=
  fun _ _ _ h ↦ ⟨h.1.2, h.2⟩

omit hB₁ in
/-- Those without deepest stratum on the side are compressed collar families. -/
theorem linkedCollarLowerSub_le : linkedCollarLowerSub X π B₁ ≤
    Local.Sub.inter (collarSub X) (anyWeight (TopDatum X) (topCompressedSub X)) :=
  fun _ _ z h ↦ collarLowerSub_le_topCompressed X z h.2

/-- The compressed collar families on the side have linked deepest frames. -/
theorem isLinked_of_mem_compressedLinkedSub {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : ((fieldBord (collarType X)).obj d).obj L) (h : (compressedLinkedSub X π B₁).Mem x)
    (p) (r : StratumRep X (Fin.last k).succ)
    (hr : value (forgetCollar (x : StructuredFamily (fieldStructure (collarType X)) _ _ _)) p =
      mkValue (Fin.last k).succ r) : IsLinked X r.frame :=
  isLinked_of_mem_topSide hB₁ (fun q ↦ (h.1.1 q).2 rfl) p r hr

/-- Those without deepest stratum on the side, likewise. -/
theorem isLinked_of_mem_linkedCollarLowerSub {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : ((fieldBord (collarType X)).obj d).obj L) (h : (linkedCollarLowerSub X π B₁).Mem x)
    (p) (r : StratumRep X (Fin.last k).succ)
    (hr : value (forgetCollar (x : StructuredFamily (fieldStructure (collarType X)) _ _ _)) p =
      mkValue (Fin.last k).succ r) : IsLinked X r.frame :=
  isLinked_of_mem_topSide hB₁ (fun q ↦ (h.1 q).2 rfl) p r hr

variable (hk : k < n) (hX : IsLinkData X)

include hk hX

variable (hπ) in
/-- **Forgetting the identifications over the non-empty links.** -/
def linkedForget : (compressedLinkedSub X π B₁).toDiagram ⟶
    (overBase (classPointBase π hπ) (classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ))
      (clopenSide B₁ true)).toDiagram :=
  Local.Sub.lift
    (forgetShadow hk hX compressedLinkedSub_le (isLinked_of_mem_compressedLinkedSub hB₁) ≫
      (classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ)).ι) _
    fun z ↦ ⟨(((forgetShadow hk hX compressedLinkedSub_le
      (isLinked_of_mem_compressedLinkedSub hB₁)).app _).app _ z).2,
      mem_clopenSide_of_isShadow hB₁ z.2.1 (isShadow_forgetShadow hk hX compressedLinkedSub_le
        (isLinked_of_mem_compressedLinkedSub hB₁) z)⟩

/-- It sends families to their shadows. -/
theorem isShadow_linkedForget {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : ((compressedLinkedSub X π B₁).set d : SSet.{0}).obj L) :
    IsShadow ((((linkedForget hπ hB₁ hk hX).app d).app L x).1 : StructuredFamily _ _ _ _)
      (x.1 : StructuredFamily _ _ _ _) :=
  isShadow_forgetShadow hk hX compressedLinkedSub_le (isLinked_of_mem_compressedLinkedSub hB₁) x

variable (hπ) in
/-- Forgetting without deepest stratum over the non-empty links. -/
def linkedForgetLower : (linkedCollarLowerSub X π B₁).toDiagram ⟶
    (overBase (classPointBase π hπ) (classLowerSub (pointShape n k) (X.Frame (Fin.last k).succ))
      (clopenSide B₁ true)).toDiagram :=
  Local.Sub.lift
    (forgetShadowLower hk hX linkedCollarLowerSub_le (isLinked_of_mem_linkedCollarLowerSub hB₁)
        (clopenPart_le _ _ _) ≫
      (classLowerSub (pointShape n k) (X.Frame (Fin.last k).succ)).ι) _
    fun z ↦ ⟨(((forgetShadowLower hk hX linkedCollarLowerSub_le
      (isLinked_of_mem_linkedCollarLowerSub hB₁) (clopenPart_le _ _ _)).app _).app _ z).2,
      mem_clopenSide_of_isShadow hB₁
        ⟨z.2.1, Structured.Excision.collarLowerSub_le_collarSub X _ z.2.2⟩
        (isShadow_forgetShadowLower hk hX linkedCollarLowerSub_le
          (isLinked_of_mem_linkedCollarLowerSub hB₁) (clopenPart_le _ _ _) z)⟩

/-- It sends families to their shadows. -/
theorem isShadow_linkedForgetLower {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : ((linkedCollarLowerSub X π B₁).set d : SSet.{0}).obj L) :
    IsShadow ((((linkedForgetLower hπ hB₁ hk hX).app d).app L x).1 : StructuredFamily _ _ _ _)
      (x.1 : StructuredFamily _ _ _ _) :=
  isShadow_forgetShadowLower hk hX linkedCollarLowerSub_le
    (isLinked_of_mem_linkedCollarLowerSub hB₁) (clopenPart_le _ _ _) x

variable (hsmooth : HasGluedSmoothWalls X) (hcollar : HasGluedCollarWalls X)
  (hex : HasRecordedFamilies X) (hglue : HasGluedIdentifications X)
  (hext : HasExtendedIdentifications X)
include hsmooth hcollar hex hglue hext

/-- **Forgetting over the non-empty links is local.** -/
theorem isLocal_linkedForget : Local.IsLocal (linkedForget hπ hB₁ hk hX) := by
  have hside := isMemberwise_valueSub (D := collarType X) fun v ↦ v ∈ topSide π B₁ ↔ true = true
  refine isLocal_forget_of_lifts hk hex hglue hext
    ((Local.Sub.inter_le_left _ _).trans (clopenPart_le _ _ _))
    (Structured.Excision.IsExcisionClass.of_glued
      (IsGlued.inter (IsGlued.inter (Structured.Excision.IsBandedClass.isGlued hside.isBandedClass)
          (IsGlued.inter (isGlued_recordedSub X hcollar)
            (isGlued_anyWeight _ (isGlued_configSub X hsmooth))))
        (isGlued_anyWeight _ (isGlued_topCompressedSub X)))
      (IsRestrictionClosed.inter
        (IsRestrictionClosed.inter hside.isRestrictionClosed (isRestrictionClosed_collarSub X))
        (isRestrictionClosed_anyWeight _ (isRestrictionClosed_topCompressedSub X))))
    (overBase_clopenSide_le B₁ _ _ true)
    (fun y hy β z hz ↦ isLinked_of_mem_overBase hB₁ hy β hz)
    (isExcisionClass_overBase _ (isBandedClass_classConfigSub _ _)
      (isRestrictionClosed_classConfigSub _ _) _)
    (fun y x hy hx h ↦ ⟨⟨fun p ↦ iff_of_true (h.mem_topSide (fun q ↦ hy.2 q) p) rfl, hx⟩,
      h.isTopCompressed hy.1⟩)
    _ (isShadow_linkedForget hB₁ hk hX)

/-- **Forgetting without deepest stratum over the non-empty links is local.** -/
theorem isLocal_linkedForgetLower : Local.IsLocal (linkedForgetLower hπ hB₁ hk hX) := by
  have hside := isMemberwise_valueSub (D := collarType X) fun v ↦ v ∈ topSide π B₁ ↔ true = true
  refine isLocal_forget_of_lifts hk hex hglue hext
    ((clopenPart_le _ _ _).trans (Structured.Excision.collarLowerSub_le_collarSub X))
    (Structured.Excision.IsExcisionClass.of_glued
      (IsGlued.inter (Structured.Excision.IsBandedClass.isGlued hside.isBandedClass)
        (IsGlued.inter (isGlued_recordedSub X hcollar)
          (isGlued_anyWeight _ (isGlued_lowerSub X hsmooth))))
      (IsRestrictionClosed.inter hside.isRestrictionClosed (isRestrictionClosed_collarLowerSub X)))
    ((overBase_clopenSide_le B₁ _ _ true).trans (Local.Sub.inter_le_left _ _))
    (fun y hy β z hz ↦ isLinked_of_mem_overBase hB₁ hy β hz)
    (isExcisionClass_overBase _ (isBandedClass_classLowerSub _ _)
      (isRestrictionClosed_classLowerSub _ _) _)
    (fun y x hy hx h ↦ ⟨fun p ↦ iff_of_true (h.mem_topSide (fun q ↦ hy.2 q) p) rfl,
      mem_collarLowerSub_of_isShadow hy.1 hx h⟩)
    _ (isShadow_linkedForgetLower hB₁ hk hX)

end CobordismSingularities.Collar
