import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.LoopsPeel
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Fibrewise

/-!
# Full faithfulness depends on components

A map of Kan fibrations is a weak equivalence on the fibres over a point as soon as it is one on
the fibres over some point of the same component. So a map of discretely fibrant simplicial spaces
that is fully faithful on two objects is fully faithful on objects in the same components.

## Main results

* `Canon.IsWeakEquivalence.fibre_of_π₀_eq`
* `Canon.SimplicialSpace.isWeakEquivalence_edgesBetweenMap_of_π₀_eq`
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- A map of Kan fibrations that is a weak equivalence on the fibres over a point is one on the
fibres over every point of its component. -/
theorem IsWeakEquivalence.fibre_of_π₀_eq {E E' B B' : SSet.{u}} [SSet.KanComplex B]
    [SSet.KanComplex B'] {p : E ⟶ B} {p' : E' ⟶ B'} [Fibration p] [Fibration p'] {f : E ⟶ E'}
    {φ : B ⟶ B'} (w : f ≫ p' = p ≫ φ) {b b' : B _⦋0⦌} (h : SSet.π₀.mk b = SSet.π₀.mk b')
    (hb : IsWeakEquivalence (pullback.map p (SSet.const (X := Δ[0]) b) p'
      (SSet.const (X := Δ[0]) b ≫ φ) f (𝟙 _) φ w.symm (Category.id_comp _).symm)) :
    IsWeakEquivalence (pullback.map p (SSet.const (X := Δ[0]) b') p'
      (SSet.const (X := Δ[0]) b' ≫ φ) f (𝟙 _) φ w.symm (Category.id_comp _).symm) := by
  have := kanComplex_point.{u}
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp (SSet.const (X := Δ[0]) b)
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq h
  have h₀ : d.p.app _ (SSet.yonedaEquiv d.i) = b := by
    rw [← SSet.yonedaEquiv_comp, d.fac, SSet.yonedaEquiv_const]
  obtain ⟨y, -, hy⟩ := exists_lift_edge d.p (SSet.yonedaEquiv d.i) 1 γ.edge
    (γ.src_eq.trans h₀.symm)
  let t : (Δ[0] : SSet.{u}) ⟶ d.Z := SSet.yonedaEquiv.symm (d.Z.δ 0 y)
  have ht : t ≫ d.p = SSet.const b' := SSet.yonedaEquiv.injective <| by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact (NatTrans.naturality_apply d.p _ y).trans ((congrArg _ hy).trans γ.tgt_eq)
  have hi : IsWeakEquivalence d.i := .of_anodyne d.hi
  have hout : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from d.Z) := by
    refine (IsWeakEquivalence.comp_iff_right hi).1 ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (d.i ≫ _) (𝟙 _)]
    exact .of_isIso _
  have hpt : ∀ s : (Δ[0] : SSet.{u}) ⟶ d.Z, IsWeakEquivalence s := fun s ↦ by
    refine (IsWeakEquivalence.comp_iff_left hout).1 ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (s ≫ _) (𝟙 _)]
    exact .of_isIso _
  -- the fibres over points of the contractible space agree with the base change along it
  let Ψ := pullback.map p d.p p' (d.p ≫ φ) f (𝟙 _) φ w.symm (Category.id_comp _).symm
  have key : ∀ (s : (Δ[0] : SSet.{u}) ⟶ d.Z) (a : B _⦋0⦌) (ha : s ≫ d.p = SSet.const a),
      IsWeakEquivalence (pullback.map p (SSet.const (X := Δ[0]) a) p'
        (SSet.const (X := Δ[0]) a ≫ φ) f (𝟙 _) φ w.symm (Category.id_comp _).symm) ↔
        IsWeakEquivalence Ψ := by
    intro s a ha
    let incl := pullback.map p (SSet.const (X := Δ[0]) a) p d.p (𝟙 E) s (𝟙 B) (by simp)
      (by simp [ha])
    let incl' := pullback.map p' (SSet.const (X := Δ[0]) a ≫ φ) p' (d.p ≫ φ) (𝟙 E') s (𝟙 B')
      (by simp) (by rw [Category.comp_id, ← ha, Category.assoc])
    have h₁ : IsWeakEquivalence incl :=
      IsWeakEquivalence.pullback_map _ _ (.of_isIso _) (hpt s) (.of_isIso _)
    have h₂ : IsWeakEquivalence incl' :=
      IsWeakEquivalence.pullback_map _ _ (.of_isIso _) (hpt s) (.of_isIso _)
    rw [← IsWeakEquivalence.comp_iff_left h₂, ← IsWeakEquivalence.comp_iff_right h₁ (g := Ψ)]
    refine iff_of_eq (congrArg IsWeakEquivalence ?_)
    apply pullback.hom_ext <;> simp only [incl, incl', Ψ, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      Category.comp_id]
  exact (key t b' ht).2 ((key d.i b d.fac).1 hb)

namespace SimplicialSpace

variable {X Y : SimplicialSpace.{u}}

/-- Full faithfulness on two objects depends only on their components. -/
theorem isWeakEquivalence_edgesBetweenMap_of_π₀_eq (hF : X.IsDiscretelyFibrant)
    (hG : Y.IsDiscretelyFibrant) [SSet.KanComplex (X _⦋0⦌)] [SSet.KanComplex (Y _⦋0⦌)] (f : X ⟶ Y)
    {x x' y y' : (X _⦋0⦌) _⦋0⦌} (hx : SSet.π₀.mk x = SSet.π₀.mk x')
    (hy : SSet.π₀.mk y = SSet.π₀.mk y') (h : IsWeakEquivalence (edgesBetweenMap f x y)) :
    IsWeakEquivalence (edgesBetweenMap f x' y') := by
  have := hF.fibration_edgeEnds
  have := hG.fibration_edgeEnds
  have : SSet.KanComplex (X _⦋0⦌ ⊗ X _⦋0⦌) := kanComplex_tensor
  have : SSet.KanComplex (Y _⦋0⦌ ⊗ Y _⦋0⦌) := kanComplex_tensor
  have w := IsDiscreteFibration.edgeEnds_naturality f
  let φ := f.app (op ⦋0⦌) ⊗ₘ f.app (op ⦋0⦌)
  let pt : (X _⦋0⦌) _⦋0⦌ → (X _⦋0⦌) _⦋0⦌ → (X _⦋0⦌ ⊗ X _⦋0⦌) _⦋0⦌ := fun a b ↦ (b, a)
  have key : ∀ a b, IsWeakEquivalence (edgesBetweenMap f a b) ↔
      IsWeakEquivalence (pullback.map (edgeEnds X) (SSet.const (X := Δ[0]) (pt a b)) (edgeEnds Y)
        (SSet.const (X := Δ[0]) (pt a b) ≫ φ) (f.app (op ⦋1⦌)) (𝟙 _) φ w.symm
        (Category.id_comp _).symm) := by
    intro a b
    have pX := isPullback_edgesBetween a b
    have pY := isPullback_edgesBetween ((f.app _).app _ a) ((f.app _).app _ b)
    have ec : SSet.const (X := Δ[0]) (pt a b) ≫ φ = SSet.const
        (show (Y _⦋0⦌ ⊗ Y _⦋0⦌) _⦋0⦌ from ((f.app _).app _ b, (f.app _).app _ a)) :=
      SSet.const_comp _ _
    rw [← ec] at pY
    rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso pY.isoPullback.hom),
      ← IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso pX.isoPullback.hom)
        (g := pullback.map _ _ _ _ _ _ _ _ _)]
    refine iff_of_eq (congrArg IsWeakEquivalence (pullback.hom_ext ?_ ?_))
    · simp only [pullback.map, Category.assoc, pullback.lift_fst, pY.isoPullback_hom_fst,
        pX.isoPullback_hom_fst_assoc, edgesBetweenMap_ι]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine (key x' y').2 (IsWeakEquivalence.fibre_of_π₀_eq w ?_ ((key x y).1 h))
  obtain ⟨ex⟩ := nonempty_edge_of_π₀_mk_eq hx
  obtain ⟨ey⟩ := nonempty_edge_of_π₀_mk_eq hy
  exact SSet.π₀.sound (SSet.Edge.mk (X := X _⦋0⦌ ⊗ X _⦋0⦌) (x₀ := pt x y) (x₁ := pt x' y')
    (ey.edge, ex.edge) (Prod.ext ey.src_eq ex.src_eq) (Prod.ext ey.tgt_eq ex.tgt_eq))

end SimplicialSpace

end Canon
