import Canon.Bridge.Proofs.FactorizationHomology.Agree.Total
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Cocones of equivalent sections

A section over a product with the interval gives at every vertex a homotopy between the cocones
of its two ends on the slices over the vertex, moving the cone point along its value at the
interval over the vertex.  So equivalent sections have colimit cocones at the same vertices.

## Main results

* `Canon.RelativeExtension.PartialSection.ofSection_of_toNerveSection`
* `Canon.RelativeExtension.isColimitCylinder_sliceCocone_iff_of_isEquivalentTo`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X₀ : SSet.{0}} {p₀ : X₀ ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- A total section is the section it gives, read as a total section. -/
theorem PartialSection.ofSection_of_toNerveSection
    (Φ : PartialSection (upMap.{u} p₀) F fun {_} _ ↦ True) :
    ofSection Φ.toNerveSection = Φ := by
  obtain ⟨val, h₁, h₂⟩ := Φ
  let Φ : PartialSection (upMap.{u} p₀) F fun {_} _ ↦ True := ⟨val, h₁, h₂⟩
  change ofSection Φ.toNerveSection = Φ
  have e : (ofSection Φ.toNerveSection).val = @PartialSection.val _ _ _ _ _ _ Φ := by
    funext c m x h
    exact (ofSection_val _ x).trans (val_eq_toNerveSection Φ x).symm
  generalize ofSection Φ.toNerveSection = Ψ at e
  obtain ⟨val', _, _⟩ := Ψ
  obtain rfl : val' = val := e
  rfl

/-- A simplex over an object with a simplex of the interval, over the object. -/
def cylinderOver (c : I) : (over (upMap.{u} p₀) c : SSet.{u}) ⊗ Δ[1] ⟶
    over (upMap.{u} (fst X₀ (Δ[1] : SSet.{0}) ≫ p₀)) c where
  app m := ↾fun z ↦ (⟨(⟨((under z.1).down,
      SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2))⟩, z.1.1.2), z.1.2⟩ :
    (over (upMap.{u} (fst X₀ (Δ[1] : SSet.{0}) ≫ p₀)) c : SSet.{u}).obj m)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The value at a simplex over an object with an end of the interval. -/
theorem ofSection_val_cylinderOver {H : NerveSection (fst X₀ (Δ[1] : SSet.{0}) ≫ p₀) F}
    {s : NerveSection p₀ F} (i : Fin 2) (hs : ∀ {m : SimplexCategoryᵒᵖ} (x : X₀.obj m),
      H.app (m := m) (x, SSet.stdSimplex.const 1 i m) = s.app x)
    {c : I} {m : SimplexCategoryᵒᵖ} (y : (over (upMap.{u} p₀) c : SSet.{u}).obj m) :
    (PartialSection.ofSection H).val c
        ((cylinderOver c).app m (y, SSet.stdSimplex.const 1 i m)) trivial =
      (PartialSection.ofSection s).val c y trivial := by
  refine (PartialSection.ofSection_val H _).trans
    (Eq.trans ?_ (PartialSection.ofSection_val s y).symm)
  exact congrArg _ (hs _)

variable {c : I} {P : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌ → Prop}
  {x : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌}

/-- At the end the cylinder of a slice is constant at the vertex. -/
theorem ι₁_comp_sliceCylinder {X : SSet.{u}} {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)}
    {P : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (h : vertexObj p x ⟶ c) :
    SSet.ι₁ ≫ sliceCylinder p h (P := P) = SSet.const (mk p x h) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  refine Eq.trans ?_ (congrArg ((over p c : SSet.{u}).map
    (SimplexCategory.const m.unop ⦋0⦌ 0).op) (map_last_extendOver h σ))
  refine Eq.trans ?_ ((over p c : SSet.{u}).map_comp_apply _ _ _)
  refine congrArg (fun θ ↦ (over p c : SSet.{u}).map θ (extendOver p h σ))
    (Quiver.Hom.unop_inj ?_)
  ext i : 3
  show (if (1 : Fin 2) = 0 then i.castSucc else Fin.last _) = Fin.last _
  exact if_neg (by decide)

variable [SSet.Quasicategory (F.obj c)]

open SSet in
/-- The cocones of equivalent sections at a vertex are colimit cocones at the same time. -/
theorem isColimitCylinder_sliceCocone_iff_of_isEquivalentTo {s t : NerveSection p₀ F}
    (hst : s.IsEquivalentTo t.app) (g : vertexObj (upMap.{u} p₀) x ⟶ c) :
    IsColimitCylinder (sliceCocone _ (P := P) (PartialSection.ofSection s) x g)
        (vertexValue _ (PartialSection.ofSection s) x g) ↔
      IsColimitCylinder (sliceCocone _ (P := P) (PartialSection.ofSection t) x g)
        (vertexValue _ (PartialSection.ofSection t) x g) := by
  obtain ⟨H, h₀, h₁, hH⟩ := hst
  let value : (over (upMap.{u} p₀) c : SSet.{u}) ⊗ Δ[1] ⟶ F.obj c :=
    (PartialSection.ofSection H).lift _ (cylinderOver c) fun _ _ ↦ trivial
  let L : Homotopy (sliceCocone _ (P := P) (PartialSection.ofSection s) x g)
      (sliceCocone _ (P := P) (PartialSection.ofSection t) x g) :=
    Homotopy.ofCylinder (sliceCylinder (upMap.{u} p₀) g ▷ Δ[1] ≫ value)
      (NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        ofSection_val_cylinderOver 0 h₀ _))
      (NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        ofSection_val_cylinderOver 1 h₁ _))
  have hedge : ∀ (y : (over (upMap.{u} p₀) c : SSet.{u}) _⦋0⦌),
      IsEquivalenceEdge_o (Edge.mk' (value.app (op ⦋1⦌)
        ((over (upMap.{u} p₀) c : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y,
          stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := fun y ↦ by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      (PartialSection.ofSection_val H _).symm (isEquivalenceEdge_mk'_app ?_ _)
    exact hH (under y).down
  have hσ : ∀ {Y : SSet.{u}} (y : Y _⦋0⦌),
      Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = Y.σ 0 y := fun {Y} y ↦
    congrArg (fun k ↦ Y.map k y)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hi : (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋1⦌) = stdSimplex.objMk₁ 1 :=
    stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
  let point : (over (upMap.{u} p₀) c : SSet.{u}) _⦋0⦌ := mk (upMap.{u} p₀) x g
  let path : Δ[1] ⟶ F.obj c :=
    CartesianMonoidalCategory.lift (SSet.const point) (𝟙 _) ≫ value
  have hpath : ∀ (i : Fin 2) {r : NerveSection p₀ F},
      (∀ {m : SimplexCategoryᵒᵖ} (z : X₀.obj m), H.app (z, stdSimplex.const 1 i m) = r.app z) →
      path.app (op ⦋0⦌) (stdSimplex.const 1 i _) =
        vertexValue _ (PartialSection.ofSection r) x g := fun i r hr ↦ by
    refine Eq.trans ?_ (ofSection_val_cylinderOver i hr point)
    refine congrArg (fun z ↦ value.app (op ⦋0⦌) (z, stdSimplex.const 1 i _)) ?_
    refine Eq.trans ?_ ((over (upMap.{u} p₀) c : SSet.{u}).map_id_apply (X := op ⦋0⦌) point)
    exact congrArg (fun k ↦ (over (upMap.{u} p₀) c : SSet.{u}).map k point)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  let e : Edge (vertexValue _ (PartialSection.ofSection s) x g)
      (vertexValue _ (PartialSection.ofSection t) x g) :=
    Edge.mk (yonedaEquiv path)
      ((NatTrans.naturality_apply path (SimplexCategory.δ 1).op _).symm.trans
        ((congrArg (path.app _) (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)).trans
          (hpath 0 h₀)))
      ((NatTrans.naturality_apply path (SimplexCategory.δ 0).op _).symm.trans
        ((congrArg (path.app _) (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)).trans
          (hpath 1 h₁)))
  refine IsColimitCylinder.iff_of_homotopy L (fun z ↦ ?_) e ?_ ?_
  · have hy : (over (upMap.{u} p₀) c : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        ((sliceCylinder (upMap.{u} p₀) g).app _ z) =
        (sliceCylinder (upMap.{u} p₀) g).app _ (Edge.id z).edge :=
      (hσ _).trans (SSet.σ_naturality_apply (sliceCylinder (upMap.{u} p₀) g) 0 z).symm
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      (congrArg₂ (fun a b ↦ value.app (op ⦋1⦌) (a, b)) hy hi)
      (hedge ((sliceCylinder (upMap.{u} p₀) g).app _ z))
  · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hedge point)
    exact congrArg (value.app _) (Prod.ext rfl rfl)
  · show SSet.ι₁ ▷ Δ[1] ≫ sliceCylinder (upMap.{u} p₀) g ▷ Δ[1] ≫ value =
      snd _ _ ≫ yonedaEquiv.symm (yonedaEquiv path)
    rw [Equiv.symm_apply_apply, ← comp_whiskerRight_assoc, ι₁_comp_sliceCylinder]
    rfl

end Canon.RelativeExtension
