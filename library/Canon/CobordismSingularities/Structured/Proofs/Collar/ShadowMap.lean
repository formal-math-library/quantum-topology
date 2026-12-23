import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowExists
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowUnique

/-!
# Forgetting the identifications with the links

On a class of collar families with compressed deepest stratum over linked frames, sending a family
to its shadow is a natural map to the class configurations: shadows exist, are unique and commute
with reindexing.  It sends collar families without deepest stratum to class configurations
without wall.

## Main definitions

* `CobordismSingularities.Collar.forgetShadow`: the map to class configurations.
* `CobordismSingularities.Collar.forgetShadowLower`: it on a class without deepest stratum.

## Main results

* `CobordismSingularities.Collar.IsShadow.reindex`: shadows commute with reindexing.
* `CobordismSingularities.Collar.isShadow_forgetShadow`: it sends families to shadows.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)
open CobordismSingularities.Excision (anyWeight)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep TopDatum IsLinkData
  mkValue collarType collarSub collarLowerSub forgetCollar)
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory} {X : ConfigShape n (k + 1)}

/-- Shadows commute with reindexing. -/
theorem IsShadow.reindex
    {σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K b}
    {τ : StructuredFamily (fieldStructure (collarType X)) m K b} (h : IsShadow σ τ)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (f : a ⟶ b) :
    IsShadow (σ.reindex φ g f) (τ.reindex φ g f) := by
  refine h.of_pullback _ _ (Canon.TopologicalSimplex.map f)
    (fun γ ↦ Finset.univ.filter fun β ↦ φ β = some γ) ?_
    (fun _ _ ↦ ⟨fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
      fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hφ).2, hp⟩⟩) (fun _ _ ↦ rfl)
    (fun _ _ ↦ ⟨fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
      fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hφ).2, hp⟩⟩) fun _ _ ↦ rfl
  show τ.family.intervals.reindex g f = σ.family.intervals.reindex g f
  rw [h.intervals_eq]

variable (hk : k < n) (hX : IsLinkData X) {E : Local.Sub (fieldBord (collarType X))}
  (hE : E ≤ Local.Sub.inter (collarSub X) (anyWeight (TopDatum X) (topCompressedSub X)))
  (hlink : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : ((fieldBord (collarType X)).obj d).obj
    L), E.Mem x → ∀ p (r : StratumRep X (Fin.last k).succ),
      value (forgetCollar (x : StructuredFamily (fieldStructure (collarType X)) _ _ _)) p =
        mkValue (Fin.last k).succ r → IsLinked X r.frame)

include hk hX hE hlink

/-- A member of the class has a shadow. -/
theorem exists_isShadow_member {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : (E.set d : SSet.{0}).obj L) :
    ∃ y : ((classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ)).set d : SSet.{0}).obj L,
      IsShadow (y.1 : StructuredFamily _ _ _ _) (x.1 : StructuredFamily _ _ _ _) :=
  let ⟨σ, hσ, hs⟩ := exists_isShadow (τ := (x.1 : StructuredFamily _ _ _ _)) hk hX (hE _ x.2).1.2
    (hE _ x.2).1.1 (hE _ x.2).2 (hlink x.1 x.2)
  ⟨⟨σ, hσ⟩, hs⟩

/-- The shadow of a member of the class. -/
def shadowMember {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : (E.set d : SSet.{0}).obj L) :
    ((classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ)).set d : SSet.{0}).obj L :=
  (exists_isShadow_member hk hX hE hlink x).choose

/-- Every shadow of it among the class configurations is this one. -/
theorem shadowMember_eq {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : (E.set d : SSet.{0}).obj L}
    (y : ((classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ)).set d : SSet.{0}).obj L)
    (h : IsShadow (y.1 : StructuredFamily _ _ _ _) (x.1 : StructuredFamily _ _ _ _)) :
    shadowMember hk hX hE hlink x = y :=
  Subtype.ext (IsShadow.eq hk (shadowMember hk hX hE hlink x).2 y.2
    (exists_isShadow_member hk hX hE hlink x).choose_spec h)

/-- **Forgetting the identifications**: a collar family goes to its shadow. -/
def forgetShadow :
    E.toDiagram ⟶ (classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ)).toDiagram where
  app d :=
    { app := fun L ↦ ↾fun x ↦ shadowMember hk hX hE hlink x
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine shadowMember_eq hk hX hE hlink _ ?_
        exact (exists_isShadow_member hk hX hE hlink x).choose_spec.reindex some
          (fun _ ↦ OrderHom.id)
          f.unop }
  naturality d d' f := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine shadowMember_eq hk hX hE hlink _ ?_
    show IsShadow (((fieldBord _).map f).app L (shadowMember hk hX hE hlink x).1 :
        StructuredFamily _ _ _ _)
      (((fieldBord (collarType X)).map f).app L x.1 : StructuredFamily _ _ _ _)
    rw [fieldBord_map_apply, fieldBord_map_apply]
    exact (exists_isShadow_member hk hX hE hlink x).choose_spec.reindex _ _ _)

/-- It sends families to their shadows. -/
theorem isShadow_forgetShadow {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : (E.set d : SSet.{0}).obj L) :
    IsShadow ((((forgetShadow hk hX hE hlink).app d).app L x).1 : StructuredFamily _ _ _ _)
      (x.1 : StructuredFamily _ _ _ _) :=
  (exists_isShadow_member hk hX hE hlink x).choose_spec

omit hk hX hE hlink in
/-- The shadow of a collar family without deepest stratum has no wall. -/
theorem mem_classLowerSub_of_isShadow {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {y : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d).obj L}
    {x : ((fieldBord (collarType X)).obj d).obj L} (hx : (collarLowerSub X).Mem x)
    (hy : (classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ)).Mem y)
    (h : IsShadow (y : StructuredFamily _ _ _ _) (x : StructuredFamily _ _ _ _)) :
    (classLowerSub (pointShape n k) (X.Frame (Fin.last k).succ)).Mem y := by
  refine ⟨hy, fun p ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨v, u, hv, hz⟩ := exists_mem_liftStrata hβ
  rw [hv, classCodim_classMk]
  rcases codim_pointShape v with hc | hc
  · exact hc.le
  have hm : (((((collarMove k (Excision.foldedCoord p.1.1.1 v)), p.1.1.2), p.1.2) : Point n _),
      (moveFrame k v.2, u)) ∈ movedLift (y : StructuredFamily _ _ _ _) β (k + 1) :=
    ⟨_, hz, hc, rfl, rfl⟩
  obtain ⟨r, -, q, hq, he⟩ := (h.top β).subset hm
  have hle : k + 1 ≤ k := (congrArg Structured.Excision.codim (congrArg Prod.snd he :)).trans_le
    (hx.2.2 ⟨q, (x : StructuredFamily (fieldStructure (collarType X)) _ _
      _).family.mem_total_of_mem_part hq⟩)
  omega

/-- **Forgetting the identifications** without deepest stratum. -/
def forgetShadowLower (hlow : E ≤ collarLowerSub X) : E.toDiagram ⟶
    (classLowerSub (pointShape n k) (X.Frame (Fin.last k).succ)).toDiagram :=
  Local.Sub.lift
    (forgetShadow hk hX hE hlink ≫
      (classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ)).ι) _
    fun z ↦ mem_classLowerSub_of_isShadow (hlow _ z.2) (shadowMember hk hX hE hlink _).2
      (isShadow_forgetShadow hk hX hE hlink z)

/-- It sends families to their shadows. -/
theorem isShadow_forgetShadowLower (hlow : E ≤ collarLowerSub X) {d : Local.Index n}
    {L : SimplexCategoryᵒᵖ} (x : (E.set d : SSet.{0}).obj L) :
    IsShadow ((((forgetShadowLower hk hX hE hlink hlow).app d).app L x).1 :
        StructuredFamily _ _ _ _)
      (x.1 : StructuredFamily _ _ _ _) :=
  isShadow_forgetShadow hk hX hE hlink x

end CobordismSingularities.Collar
