import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.TangleGeneral.Continuous.Proofs.Comparison
import Canon.TangleGeneral.Labels.Proofs.UnionTransfer
import Canon.TangleGeneral.Descent.Proofs.Reading

/-!
# Labelled tangles whose labels end at one point of each parameter

A picture into the cell of a point has one rotation at each parameter, while the labels of a
tangle may end anywhere.  So beside the continuous families of tangles with labels in a space over
the planes we consider the pairs of a singular simplex of the space and such a family, all whose
labels at a parameter end at the point of the simplex there.  Over open sets of the space these
are glued as singular simplices are: small simplices model all of them.

## Main definitions

* `HigherFusion.endSub π S`: the pairs with simplex in a set.
* `HigherFusion.endForget π S`: forgetting the simplex.

## Main results

* `HigherFusion.isWeakEquivalence_union_endSub`, `HigherFusion.isWeakEquivalence_iUnion_endSub`:
  they are glued along open sets.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set HigherBord
open TangleGeneral TangleGeneral.Continuous TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Labels (labelModel memberLabelSub regridLabels label_regridLabels_of_mem
  label_regridLabels_of_notMem)
open TangleGeneral.Descent (singularSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- The continuous families of labelled tangles with a singular simplex of the labels. -/
abbrev endAmbient : Local.Diagram (k + n) :=
  (labelModel π).diagram ⋙ tensorRight (singularSpace X)

/-- The map of a singular simplex. -/
abbrev simplexPoint {L : SimplexCategoryᵒᵖ} (γ : (singularSpace X).obj L) :
    C(Canon.TopologicalSimplex L.unop.len, X) :=
  (TopCat.of X).toSSetObjEquiv L γ

/-- The point of a face of a singular simplex. -/
theorem simplexPoint_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (γ : (singularSpace X).obj L)
    (s : Canon.TopologicalSimplex L'.unop.len) :
    simplexPoint ((singularSpace X).map f γ) s =
      simplexPoint γ (Canon.TopologicalSimplex.map f.unop s) :=
  HigherCat.toSSet_map_apply (TopCat.of X) f γ s

variable {π} in
/-- All labels of a member end at a point. -/
def EndsAt {K : Fin (k + n) → ℕ} (x : X) (μ : TangMember π K) : Prop :=
  ∀ e, ∀ z ∈ μ.label e, z.1.1 = x

/-- **The families whose labels at a parameter end at the point of a singular simplex there**,
with simplex in a set. -/
def endSub (S : Set X) : Local.Sub (endAmbient π) :=
  Local.Sub.ofMem
    (fun {d L} (z : ((labelModel π).level fun i ↦ (d.unop i).len).obj L ×
      (singularSpace X).obj L) ↦
      (∀ s, simplexPoint z.2 s ∈ S) ∧ ∀ s, EndsAt (simplexPoint z.2 s) (z.1.1 s))
    (fun f z h ↦ ⟨fun s ↦ (simplexPoint_map f z.2 s).symm ▸ h.1 _,
      fun s ↦ (simplexPoint_map f z.2 s).symm ▸ h.2 _⟩)
    fun {d d'} a {L} z h ↦ ⟨h.1, fun s e w hw ↦ by
      refine h.2 s e w ?_
      by_contra hne
      have hw' : (regridLabels (fun i j ↦ (z.1.1 s).base.lo i ((a.unop i).toOrderHom j))
        (fun i j ↦ (z.1.1 s).base.hi i ((a.unop i).toOrderHom j)) (z.1.1 s)).label e = some w := hw
      by_cases hin : e ∈ timesInside (fun i j ↦ (z.1.1 s).base.lo i ((a.unop i).toOrderHom j))
        (fun i j ↦ (z.1.1 s).base.hi i ((a.unop i).toOrderHom j))
      · exact hne ((label_regridLabels_of_mem _ hin).symm.trans hw')
      · exact Option.some_ne_none w (hw'.symm.trans (label_regridLabels_of_notMem _ hin))⟩

/-- A larger set has more simplices. -/
theorem endSub_mono {S T : Set X} (h : S ⊆ T) : endSub π S ≤ endSub π T :=
  fun _ _ _ hz ↦ ⟨fun s ↦ h (hz.1 s), hz.2⟩

/-- Forgetting the simplex leaves families with labels over the set. -/
theorem mem_memberLabelSub_of_mem_endSub {S : Set X} {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((endAmbient π).obj d).obj L) (h : (endSub π S).Mem z) :
    (memberLabelSub π S).Mem z.1 := fun s e w hw ↦ h.2 s e w hw ▸ h.1 s

/-- Forgetting the simplex, on the diagrams. -/
def endFst : endAmbient π ⟶ (labelModel π).diagram where
  app d := fst ((labelModel π).diagram.obj d) (singularSpace X)
  naturality _ _ _ := whiskerRight_fst _ _

/-- Forgetting the simplex. -/
abbrev endForget (S : Set X) : (endSub π S).toDiagram ⟶ (memberLabelSub π S).toDiagram :=
  Local.Sub.restrictAlong (endFst π) fun z h ↦ mem_memberLabelSub_of_mem_endSub π z h

/-- Pullback of a pair along a continuous map of parameters. -/
def endPull {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {S : Set X} {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    (z : ((endSub π S).set d : SSet.{0}) _⦋b⦌) : ((endSub π S).set d : SSet.{0}) _⦋a⦌ :=
  ⟨(((labelModel π).pullbacks _).pull u z.1.1, CobordismLow.topPull u z.1.2),
    fun s ↦ (CobordismLow.topPull_apply u z.1.2 s).symm ▸ z.2.1 (u s),
    fun s ↦ (CobordismLow.topPull_apply u z.1.2 s).symm ▸ z.2.2 (u s)⟩

/-- The simplices of a union of two open sets are modelled by those inside one of them. -/
theorem isWeakEquivalence_union_endSub {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (h : Local.Sub.union (endSub π U) (endSub π V) ≤ endSub π (U ∪ V))
    (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE h).app d) := by
  let A : ((endSub π (U ∪ V)).set d : SSet.{0}).Subcomplex :=
    ((Local.Sub.union (endSub π U) (endSub π V)).set d).preimage ((endSub π (U ∪ V)).set d).ι
  have hA : Canon.IsWeakEquivalence A.ι := by
    refine Canon.AffinePullback.isWeakEquivalence_of_openCover (fun u z ↦ endPull π u z)
      (fun α z ↦ ?_) (fun v u z ↦ ?_) (fun u z hz ↦ ?_) fun m z ↦ ?_
    · refine Subtype.ext (Prod.ext (((labelModel π).pullbacks _).pull_map α z.1.1) ?_)
      refine ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun s ↦ ?_)
      exact (CobordismLow.topPull_apply _ z.1.2 s).trans
        (simplexPoint_map α.op z.1.2 s).symm
    · refine Subtype.ext (Prod.ext rfl ?_)
      refine ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun s ↦ ?_)
      exact (CobordismLow.topPull_apply v _ s).trans ((CobordismLow.topPull_apply u z.1.2 _).trans
        (CobordismLow.topPull_apply (u.comp v) z.1.2 s).symm)
    · rcases hz with h | h
      · exact Or.inl ⟨fun s ↦ (CobordismLow.topPull_apply u z.1.2 s).symm ▸ h.1 (u s),
          (endPull π u z).2.2⟩
      · exact Or.inr ⟨fun s ↦ (CobordismLow.topPull_apply u z.1.2 s).symm ▸ h.1 (u s),
          (endPull π u z).2.2⟩
    · let q := simplexPoint z.1.2
      refine ⟨Bool, fun i ↦ cond i (q ⁻¹' U) (q ⁻¹' V), fun i ↦ ?_, fun x ↦ ?_,
        fun m u i hu ↦ ?_⟩
      · cases i
        · exact hV.preimage q.continuous
        · exact hU.preimage q.continuous
      · exact (z.2.1 x).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
      · cases i
        · exact Or.inr ⟨fun s ↦ (CobordismLow.topPull_apply u z.1.2 s).symm ▸ hu ⟨s, rfl⟩,
            (endPull π u z).2.2⟩
        · exact Or.inl ⟨fun s ↦ (CobordismLow.topPull_apply u z.1.2 s).symm ▸ hu ⟨s, rfl⟩,
            (endPull π u z).2.2⟩
  let φ : (Local.Sub.union (endSub π U) (endSub π V)).toDiagram.obj d ⟶ (A : SSet.{0}) :=
    { app := fun _ ↦ ↾fun z ↦ ⟨⟨z.1, h z.1 z.2⟩, z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso φ := ⟨{ app := fun _ ↦ ↾fun z ↦ ⟨z.1.1, z.2⟩, naturality := fun _ _ _ ↦ rfl },
    rfl, rfl⟩
  exact (HigherCat.isWeakEquivalence_of_isIso φ).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff A.ι).1 hA)

/-- The simplices of an increasing union of open sets lie in one of them. -/
theorem isWeakEquivalence_iUnion_endSub {U : ℕ → Set X} (hU : ∀ m, IsOpen (U m))
    (hmono : Monotone U) (h : Local.Sub.iUnion (fun m ↦ endSub π (U m)) ≤ endSub π (⋃ m, U m))
    (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE h).app d) := by
  have : ∀ L, IsIso (((Local.Sub.homOfLE h).app d).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun z z' e ↦ Subtype.ext (congrArg Subtype.val e :), fun z ↦ by
      let q := simplexPoint z.1.2
      obtain ⟨m, hm⟩ := (isCompact_range q.continuous).elim_directed_cover U hU
        (by rintro _ ⟨s, rfl⟩; exact z.2.1 s) hmono.directed_le
      exact ⟨⟨z.1, m, fun s ↦ hm ⟨s, rfl⟩, z.2.2⟩, Subtype.ext rfl⟩⟩
  have := NatIso.isIso_of_isIso_app ((Local.Sub.homOfLE h).app d)
  exact HigherCat.isWeakEquivalence_of_isIso _

end HigherFusion

end
