/-
The extension of two sections agreeing on some vertices along a span, in any universe.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Span.LegEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The extension of two sections along a span

Two total sections over a quasicategory of any size which agree on the simplices with all vertices
having a property, the second with colimit cocones at the other vertices, extend to a section over
the product with a span. It is an equivalence along the leg to the second section, and along the
leg to the first at the vertices with the property and those where the first has a colimit cocone.

## Main results

* `Canon.RelativeExtension.Span.exists_legExtension`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst)
open SSet.overVertex (collapseMap initialFace)

universe u

namespace Canon.RelativeExtension.Span

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}} {P : X _⦋0⦌ → Prop}

/-- The cocone of a section ends in the middle in the diagram of its restriction. -/
theorem ι₀_comp_sliceCocone {Φ₀ : PartialSection p F fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m}
    (Φ : PartialSection p F fun {_} _ ↦ True)
    (h₀ : ∀ {c : I} {m : SimplexCategoryᵒᵖ} (y : (over p c : SSet.{u}).obj m) hy,
      Φ₀.val c y hy = Φ.val c y trivial) (x : X _⦋0⦌) {c : I} (h : vertexObj p x ⟶ c) :
    SSet.ι₀ ≫ sliceCocone p (P := P) Φ x h = sliceDiagram p Φ₀ x h := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  refine Eq.trans ?_ (h₀ _ _).symm
  refine Φ.val_congr ?_ _ trivial
  refine congrArg (fun θ : m.unop ⟶ ⦋m.unop.len + 1⦌ ↦
    (over p c : SSet.{u}).map θ.op (extendOver p h σ)) (RelativeJoin.hom_ext fun i ↦ ?_)
  have key : ∀ t : m.unop ⟶ ⦋1⦌, t.toOrderHom i = 0 →
      (collapseMap m.unop t).toOrderHom i = (initialFace m.unop).toOrderHom i :=
    fun t ht ↦ if_pos ht
  exact key _ rfl

/-- The value of a section at a degenerate edge is an equivalence. -/
theorem isEquivalenceEdge_val_degenerate (Φ : PartialSection p F fun {_} _ ↦ True)
    (x : X _⦋0⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (Φ.val _ (mk p (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) (𝟙 _)) trivial)) := by
  obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom (p := p)
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x rfl
  have e : mk p (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) (𝟙 _) =
      (over p _ : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (mk p x (eqToHom q.symm)) := by
    rw [map_mk, hq, eqToHom_trans, eqToHom_refl]
  rw [Φ.val_congr e _ trivial, Φ.val_map _ _ trivial trivial]
  have key : ∀ (g : ⦋1⦌ ⟶ ⦋0⦌) {W : SSet.{u}} (v : W _⦋0⦌),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (W.map g.op v)) := fun g W v ↦ by
    rw [show g = SimplexCategory.σ 0 from Subsingleton.elim _ _]
    exact SSet.isEquivalenceEdge_σ _
  exact key _ _

variable (Ψ : PartialSection (fst X upSpan.{u} ≫ p) F fun {_} _ ↦ True) {b : WalkingSpan}
  (j : WalkingSpan.zero ⟶ b) (Φ : PartialSection p F fun {_} _ ↦ True)

/-- Along a leg the edge at a vertex with the property goes to an equivalence. -/
theorem isEquivalenceEdge_legEdge_of_mem
    (hval : ∀ {c : I} {m : SimplexCategoryᵒᵖ}
      (y : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m),
      under y ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj m →
      (lastPlace (under y) = b ∨ lastPlace (under y) = WalkingSpan.zero) →
        Ψ.val c y trivial = (Φ.pullTotal (fst _ _)).val c y trivial)
    {x : X _⦋0⦌} (hx : P x) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (Ψ.val _ (mk _ (m := op ⦋1⦌) (legEdge x j) (𝟙 _)) trivial)) := by
  have hmem : legEdge x j ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj (op ⦋1⦌) :=
    fun i ↦ Or.inl ((congrArg P (legEnd_fst x j i)).mpr hx)
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (hval (mk _ (m := op ⦋1⦌) (legEdge x j) (𝟙 _)) hmem (Or.inl rfl)).symm ?_
  exact isEquivalenceEdge_val_degenerate Φ x

variable [∀ i, SSet.Quasicategory (F.obj i)]
  (Φs Φt : PartialSection p F fun {_} _ ↦ True)
  (hagree : ∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m),
    under x ∈ (X.fullSubcomplex_o P).obj m → Φs.val c x trivial = Φt.val c x trivial)

/-- The section at the ends of the span extends with colimit cocones in the middle. -/
theorem exists_spanExtension [SSet.Quasicategory X]
    (hcol : ∀ x : X _⦋0⦌, ¬ P x → ∀ (c : I) (h : vertexObj p x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone p (P := P) Φt x h) (vertexValue p Φt x h)) :
    ∃ Ψ : PartialSection (fst X upSpan.{u} ≫ p) F fun {_} _ ↦ True,
      (∀ (c : I) {m : SimplexCategoryᵒᵖ}
        (y : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m)
        (h : under y ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj m),
          Ψ.val c y trivial = (startSection Φs Φt hagree).val c y h) ∧
      ∀ y, ¬ IsFixed P y → ∀ (c : I) (h : vertexObj (fst X upSpan.{u} ≫ p) y ⟶ c),
          SSet.IsColimitCylinder
            (sliceCocone (fst X upSpan.{u} ≫ p) (P := IsFixed P) Ψ y h)
            (vertexValue (fst X upSpan.{u} ≫ p) Ψ y h) := by
  have : SSet.Quasicategory upSpan.{u} := SSet.quasicategory_uliftFunctor (nerve WalkingSpan)
  exact exists_extension (startSection Φs Φt hagree) fun y hy ↦ by
    have hy₀ : y.2.down.obj 0 = WalkingSpan.zero := not_not.1 fun h ↦ hy (Or.inr h)
    let x : X _⦋0⦌ := (fst X upSpan.{u}).app _ y
    have hx : ¬ P x := fun h ↦ hy (Or.inl h)
    have := isIso_toFirst P hy₀
    refine ⟨toFirst P hy₀ ▷ Δ[1] ≫ sliceCocone p (P := P) Φt x (𝟙 _),
      vertexValue p Φt x (𝟙 _), ?_, fun c h ↦ ?_⟩
    · rw [SSet.ι₀_comp_assoc]
      refine ((congrArg (toFirst P hy₀ ≫ ·) (ι₀_comp_sliceCocone (Φ₀ :=
        { val := fun c {_} z _ ↦ Φt.val c z trivial
          val_map := fun g z _ _ ↦ Φt.val_map g z trivial trivial
          val_push := fun a _ z _ ↦ Φt.val_push a z trivial })
        Φt (fun _ _ ↦ rfl) x (𝟙 _))).trans ?_)
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
      refine Eq.trans ?_ (startSection_val_right Φs Φt hagree _
        (forget_mem _ σ) (Or.inr ?_)).symm
      · refine Φt.val_congr ?_ _ trivial
        refine ((NatTrans.naturality_apply (overPull (fst X upSpan.{u}) p _)
          (initialFace m.unop).op _).trans ?_).symm
        exact congrArg ((over p _ : SSet.{u}).map (initialFace m.unop).op)
          (Subtype.ext (Prod.ext rfl rfl))
      · exact spanChain_eq_zero (lastPlace_slice σ hy₀) _
    · refine (congrArg₂ SSet.IsColimitCylinder ?_ ?_).mpr
        (isColimitCylinder_precomp_of_isIso (toFirst P hy₀) (hcol x hx c h))
      · rw [Category.assoc]
        exact congrArg (_ ▷ _ ≫ ·) ((sliceCocone_comp _ Φt x (𝟙 _) h).symm.trans
          (congrArg (sliceCocone _ Φt x) (Category.id_comp h)))
      · exact (vertexValue_comp _ Φt x (𝟙 _) h).symm.trans
          (congrArg (vertexValue _ Φt x) (Category.id_comp h))

include hagree in
/-- The extended section agrees with the two sections at the ends of the span, is an equivalence
along the leg to the second, and along the leg to the first at the vertices with the property and
those where the first has a colimit cocone. -/
theorem exists_legExtension [SSet.Quasicategory X]
    (hcol : ∀ x : X _⦋0⦌, ¬ P x → ∀ (c : I) (h : vertexObj p x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone p (P := P) Φt x h) (vertexValue p Φt x h)) :
    ∃ Ψ : PartialSection (fst X upSpan.{u} ≫ p) F fun {_} _ ↦ True,
      (∀ {c : I} {m : SimplexCategoryᵒᵖ} (y : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m),
        under y ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj m →
        (lastPlace (under y) = WalkingSpan.left ∨ lastPlace (under y) = WalkingSpan.zero) →
          Ψ.val c y trivial = (Φs.pullTotal (fst _ _)).val c y trivial) ∧
      (∀ {c : I} {m : SimplexCategoryᵒᵖ} (y : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m),
        under y ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj m →
        (lastPlace (under y) = WalkingSpan.right ∨ lastPlace (under y) = WalkingSpan.zero) →
          Ψ.val c y trivial = (Φt.pullTotal (fst _ _)).val c y trivial) ∧
      (∀ x : X _⦋0⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Ψ.val _
        (mk _ (m := op ⦋1⦌) (legEdge x WalkingSpan.Hom.snd) (𝟙 _)) trivial))) ∧
      ∀ x : X _⦋0⦌, (¬ P x → SSet.IsColimitCylinder (sliceCocone p (P := P) Φs x (𝟙 _))
          (vertexValue p Φs x (𝟙 _))) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Ψ.val _
          (mk _ (m := op ⦋1⦌) (legEdge x WalkingSpan.Hom.fst) (𝟙 _)) trivial)) := by
  obtain ⟨Ψ, hΨ, hΨcol⟩ := exists_spanExtension Φs Φt hagree hcol
  have hs : ∀ {c : I} {m : SimplexCategoryᵒᵖ}
      (y : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m),
      under y ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj m →
      (lastPlace (under y) = WalkingSpan.left ∨ lastPlace (under y) = WalkingSpan.zero) →
        Ψ.val c y trivial = (Φs.pullTotal (fst _ _)).val c y trivial := fun y hy he ↦
    (hΨ _ y hy).trans (startSection_val_left Φs Φt hagree y hy fun h ↦
      he.elim (fun e ↦ nomatch h.symm.trans e) fun e ↦ nomatch h.symm.trans e)
  have ht : ∀ {c : I} {m : SimplexCategoryᵒᵖ}
      (y : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m),
      under y ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj m →
      (lastPlace (under y) = WalkingSpan.right ∨ lastPlace (under y) = WalkingSpan.zero) →
        Ψ.val c y trivial = (Φt.pullTotal (fst _ _)).val c y trivial := fun y hy he ↦
    (hΨ _ y hy).trans (startSection_val_right Φs Φt hagree y hy he)
  have free : ∀ {b : WalkingSpan} (j : WalkingSpan.zero ⟶ b) (x : X _⦋0⦌), ¬ P x →
      ¬ IsFixed P (legEnd x j 0) := fun j x hx h ↦
    h.elim (fun h ↦ hx ((congrArg P (legEnd_fst x j 0)).mp h)) fun h ↦ h (legEnd_zero x j)
  have hl : WalkingSpan.left ≠ WalkingSpan.zero := fun e ↦ nomatch e
  have hr : WalkingSpan.right ≠ WalkingSpan.zero := fun e ↦ nomatch e
  refine ⟨Ψ, hs, ht, fun x ↦ ?_, fun x hx' ↦ ?_⟩
  · by_cases hx : P x
    · exact isEquivalenceEdge_legEdge_of_mem Ψ _ Φt ht hx
    · exact isEquivalenceEdge_legEdge Ψ Φt hr ht (hΨcol _ (free _ x hx)) (hcol _ hx _ _)
  · by_cases hx : P x
    · exact isEquivalenceEdge_legEdge_of_mem Ψ _ Φs hs hx
    · exact isEquivalenceEdge_legEdge Ψ Φs hl hs (hΨcol _ (free _ x hx)) (hx' hx)

end Canon.RelativeExtension.Span
