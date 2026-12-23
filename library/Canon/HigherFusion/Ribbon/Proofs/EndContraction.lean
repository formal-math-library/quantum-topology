import Canon.HigherFusion.Ribbon.Proofs.EndDiagram
import Canon.HigherFusion.Ribbon.Proofs.LabelSlide
import Canon.TangleGeneral.Continuous.Proofs.LabelHomotopy
import Mathlib.Topology.Homotopy.Contractible

/-!
# Over a contractible piece the end may be forgotten

When a piece of the space of labels contracts to a point, the labels of a family over the piece
slide to this point, and the simplex of ends may be the constant one: this inverts, up to the
homotopy of sliding, forgetting the simplex of ends.

## Main results

* `HigherFusion.isWeakEquivalence_endForget_of_contraction`
* `HigherFusion.isWeakEquivalence_endForget_of_contractible`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord
open TangleGeneral TangleGeneral.Continuous TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Labels (labelModel memberLabelSub)
open TangleGeneral.Descent (singularSpace)
open Canon.Bordism (edgeParam edgeParam_map edgeParam_ι₀ edgeParam_ι₁)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)} {S : Set X}
  (H : C(I × S, S)) (h₀ : ∀ x, H (0, x) = x) {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}

/-- A family over the piece with its labels slid along the homotopy. -/
def slideFamily (θ : C(Canon.TopologicalSimplex L.unop.len, I))
    (v : ((memberLabelSub π S).set d : SSet.{0}).obj L) :
    ((memberLabelSub π S).set d : SSet.{0}).obj L :=
  ⟨⟨fun s ↦ slideMember H h₀ (θ s) (v.1.1 s), isTangFamily_slideMember H h₀ v.1.2 v.2 θ⟩,
    fun s _ w hw ↦ by
      obtain ⟨z, hz, e⟩ := slideMember_label H h₀ (θ s) (v.2 s) hw
      rw [e]
      exact Subtype.coe_prop _⟩

/-- The simplex of ends moved along the homotopy. -/
def collarSlideEnd (θ : C(Canon.TopologicalSimplex L.unop.len, I))
    (γ : C(Canon.TopologicalSimplex L.unop.len, X)) (hγ : ∀ s, γ s ∈ S) :
    (singularSpace X).obj L :=
  ((TopCat.of X).toSSetObjEquiv L).symm ⟨fun s ↦ (H (θ s, ⟨γ s, hγ s⟩)).1,
    continuous_subtype_val.comp (H.continuous.comp (θ.continuous.prodMk
      (γ.continuous.subtype_mk hγ)))⟩

/-- The points of a moved simplex of ends. -/
theorem simplexPoint_slideEnd (θ : C(Canon.TopologicalSimplex L.unop.len, I))
    (γ : C(Canon.TopologicalSimplex L.unop.len, X)) (hγ : ∀ s, γ s ∈ S)
    (s : Canon.TopologicalSimplex L.unop.len) :
    simplexPoint (collarSlideEnd H θ γ hγ) s = (H (θ s, ⟨γ s, hγ s⟩)).1 :=
  congrArg (fun c : C(Canon.TopologicalSimplex L.unop.len, X) ↦ c s)
    (((TopCat.of X).toSSetObjEquiv L).apply_symm_apply _)

/-- A pair moved along the homotopy. -/
def slidePair (θ : C(Canon.TopologicalSimplex L.unop.len, I))
    (z : ((endSub π S).set d : SSet.{0}).obj L) : ((endSub π S).set d : SSet.{0}).obj L :=
  ⟨((slideFamily H h₀ θ ⟨z.1.1, mem_memberLabelSub_of_mem_endSub π z.1 z.2⟩).1,
      collarSlideEnd H θ (simplexPoint z.1.2) z.2.1),
    fun s ↦ (simplexPoint_slideEnd H θ _ z.2.1 s).symm ▸ Subtype.coe_prop _, fun s e w hw ↦ by
      obtain ⟨w', hw', hw''⟩ := slideMember_label H h₀ (θ s)
        (mem_memberLabelSub_of_mem_endSub π z.1 z.2 s) hw
      rw [hw'', simplexPoint_slideEnd H θ _ z.2.1 s]
      exact congrArg (fun x : S ↦ (H (θ s, x)).1) (Subtype.ext (z.2.2 s e w' hw'))⟩

/-- Sliding families commutes with faces. -/
theorem slideFamily_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (θ : C(Canon.TopologicalSimplex L.unop.len, I))
    (v : ((memberLabelSub π S).set d : SSet.{0}).obj L) :
    ((memberLabelSub π S).set d : SSet.{0}).map f (slideFamily H h₀ θ v) =
      slideFamily H h₀ (θ.comp (Canon.TopologicalSimplex.map f.unop))
        (((memberLabelSub π S).set d : SSet.{0}).map f v) :=
  rfl

/-- Moving pairs commutes with faces. -/
theorem slidePair_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (θ : C(Canon.TopologicalSimplex L.unop.len, I))
    (z : ((endSub π S).set d : SSet.{0}).obj L) :
    ((endSub π S).set d : SSet.{0}).map f (slidePair H h₀ θ z) =
      slidePair H h₀ (θ.comp (Canon.TopologicalSimplex.map f.unop))
        (((endSub π S).set d : SSet.{0}).map f z) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  refine ((TopCat.of X).toSSetObjEquiv L').injective (ContinuousMap.ext fun s ↦ ?_)
  refine (simplexPoint_map f _ s).trans ((simplexPoint_slideEnd H θ _ z.2.1 _).trans ?_)
  refine Eq.trans ?_ (simplexPoint_slideEnd H _ _ _ s).symm
  exact congrArg (fun x : S ↦ (H (θ (Canon.TopologicalSimplex.map f.unop s), x)).1)
    (Subtype.ext (simplexPoint_map f z.1.2 s).symm)

/-- The constant simplex of ends. -/
def constEnd (L : SimplexCategoryᵒᵖ) (x : X) : (singularSpace X).obj L :=
  ((TopCat.of X).toSSetObjEquiv L).symm (ContinuousMap.const _ x)

/-- The points of the constant simplex of ends. -/
theorem simplexPoint_constEnd (x : X) (s : Canon.TopologicalSimplex L.unop.len) :
    simplexPoint (constEnd L x) s = x :=
  congrArg (fun c : C(Canon.TopologicalSimplex L.unop.len, X) ↦ c s)
    (((TopCat.of X).toSSetObjEquiv L).apply_symm_apply _)

/-- The constant simplices of ends form a map. -/
theorem constEnd_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : X) :
    (singularSpace X).map f (constEnd L x) = constEnd L' x :=
  ((TopCat.of X).toSSetObjEquiv L').injective (ContinuousMap.ext fun s ↦
    (simplexPoint_map f _ s).trans
      ((simplexPoint_constEnd x _).trans (simplexPoint_constEnd x s).symm))

variable (x₀ : S) (h₁ : ∀ x, H (1, x) = x₀)

include h₁ in
/-- The labels slid to the point end there. -/
theorem endsAt_slideMember_one {K : Fin (k + n) → ℕ} {μ : TangMember π K}
    (hμ : ∀ e, ∀ z ∈ μ.label e, z.1.1 ∈ S) : EndsAt x₀.1 (slideMember H h₀ 1 μ) := fun e w hw ↦ by
  obtain ⟨w', hw', hw''⟩ := slideMember_label H h₀ 1 hμ hw
  exact hw''.trans (congrArg Subtype.val (h₁ _))

/-- The pair of the labels slid to the point and the constant simplex of ends. -/
def endInverseValue (v : ((memberLabelSub π S).set d : SSet.{0}).obj L) :
    ((endSub π S).set d : SSet.{0}).obj L :=
  ⟨((slideFamily H h₀ (ContinuousMap.const _ 1) v).1, constEnd L x₀.1),
    fun s ↦ (simplexPoint_constEnd x₀.1 s).symm ▸ x₀.2,
    fun s ↦ (simplexPoint_constEnd x₀.1 s).symm ▸ endsAt_slideMember_one H h₀ x₀ h₁ (v.2 s)⟩

variable (π d) in
/-- The inverse: labels slid to the point, and the constant simplex of ends. -/
def endInverse : ((memberLabelSub π S).toDiagram.obj d) ⟶ (endSub π S).toDiagram.obj d where
  app L := ↾endInverseValue H h₀ x₀ h₁ (d := d) (L := L)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext <| Prod.ext rfl
    (constEnd_map f x₀.1).symm

include h₀ h₁ in
/-- **Over a piece that contracts to a point forgetting the simplex of ends is a weak
equivalence.** -/
theorem isWeakEquivalence_endForget_of_contraction (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((endForget π S).app d) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (endInverse π H h₀ d x₀ h₁) ?_ ?_
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (⟨{ h :=
            { app := fun L ↦ ↾fun (p : ((endSub π S).set d : SSet.{0}).obj L ×
                (Δ[1] : SSet.{0}).obj L) ↦ slidePair H h₀ (edgeParam p.2) p.1
              naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
                refine Eq.trans ?_ (slidePair_map H h₀ f (edgeParam p.2) p.1).symm
                exact congrArg (slidePair H h₀ · _) (edgeParam_map f p.2) }
          h₀ := ?_
          h₁ := ?_
          rel := by
            ext _ ⟨⟨_, hx⟩, _⟩
            simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some).symm
    · ext L z
      refine Subtype.ext (Prod.ext (Subtype.ext (funext fun s ↦ ?_)) ?_)
      · exact (congrArg (fun u ↦ slideMember H h₀ u (z.1.1.1 s))
          (Subtype.ext (edgeParam_ι₀ z s))).trans (slideMember_zero H h₀ _)
      · refine ((TopCat.of X).toSSetObjEquiv L).injective (ContinuousMap.ext fun s ↦ ?_)
        refine (simplexPoint_slideEnd H _ _ z.2.1 s).trans ?_
        exact (congrArg (fun u ↦ (H (u, (⟨_, z.2.1 s⟩ : S))).1)
          (Subtype.ext (edgeParam_ι₀ z s))).trans (congrArg Subtype.val (h₀ _))
    · ext L z
      refine Subtype.ext (Prod.ext (Subtype.ext (funext fun s ↦ ?_)) ?_)
      · exact congrArg (fun u ↦ slideMember H h₀ u (z.1.1.1 s))
          (Subtype.ext (edgeParam_ι₁ z s))
      · refine ((TopCat.of X).toSSetObjEquiv L).injective (ContinuousMap.ext fun s ↦ ?_)
        refine (simplexPoint_slideEnd H _ _ z.2.1 s).trans ?_
        refine Eq.trans ?_ (simplexPoint_constEnd x₀.1 s).symm
        exact (congrArg (fun u ↦ (H (u, (⟨_, z.2.1 s⟩ : S))).1)
          (Subtype.ext (edgeParam_ι₁ z s))).trans (congrArg Subtype.val (h₁ _))
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (⟨{ h :=
            { app := fun L ↦ ↾fun (p : ((memberLabelSub π S).set d : SSet.{0}).obj L ×
                (Δ[1] : SSet.{0}).obj L) ↦ slideFamily H h₀ (edgeParam p.2) p.1
              naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
                refine Eq.trans ?_ (slideFamily_map H h₀ f (edgeParam p.2) p.1).symm
                exact congrArg (slideFamily H h₀ · _) (edgeParam_map f p.2) }
          h₀ := ?_
          h₁ := ?_
          rel := by
            ext _ ⟨⟨_, hx⟩, _⟩
            simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some).symm
    · ext L z
      refine Subtype.ext (Subtype.ext (funext fun s ↦ ?_))
      exact (congrArg (fun u ↦ slideMember H h₀ u (z.1.1 s))
        (Subtype.ext (edgeParam_ι₀ z s))).trans (slideMember_zero H h₀ _)
    · ext L z
      refine Subtype.ext (Subtype.ext (funext fun s ↦ ?_))
      exact congrArg (fun u ↦ slideMember H h₀ u (z.1.1 s))
        (Subtype.ext (edgeParam_ι₁ z s))

/-- Over a contractible piece forgetting the simplex of ends is a weak equivalence. -/
theorem isWeakEquivalence_endForget_of_contractible (π : C(X, Plane k n)) (S : Set X)
    [ContractibleSpace S] (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((endForget π S).app d) := by
  obtain ⟨x₀, ⟨F⟩⟩ := id_nullhomotopic (↥S)
  exact isWeakEquivalence_endForget_of_contraction (π := π) F.toContinuousMap F.map_zero_left x₀
    F.map_one_left d

end HigherFusion

end
