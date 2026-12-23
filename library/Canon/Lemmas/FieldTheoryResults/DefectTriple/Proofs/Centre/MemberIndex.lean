/-
The indices of arrows out of one object, as maps out of one pointed set.
-/
import Canon.Lemmas.InfinityCat.StructuredArrowDescent
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.ArrowLabels
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.CellArrows
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.MemberSquare

/-!
# Indices of arrows out of one object

Over pointed finite sets the arrows out of an object `σ` are pointed maps out of its index `a`.
So a map `k` to these arrows gives a map to the nerve of the pointed maps out of `a`, and the
members that an arrow uses and whether it is fine are read there.

## Main results

* `FieldTheoryResults.DefectTriple.MemberIndex.exists_lift_index`.
* `MemberIndex.usesOnly_iff`, `MemberIndex.isFine_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- Components of transformations through equal homotopies. -/
theorem mk₁_app_of_whiskerRight_eq {J C : Type u} [Category.{0} J] [Category.{0} C]
    {F G : J ⥤ C} (α : F ⟶ G) {Z L : SSet.{u}} (j : Z ⟶ nerve J) (k : Z ⟶ L)
    (H : L ⊗ Δ[1] ⟶ nerve C) (h : j ▷ Δ[1] ≫ nerveHomotopy α = k ▷ Δ[1] ≫ H) (z : Z _⦋0⦌) :
    ComposableArrows.mk₁ (α.app (nerveEquiv (j.app _ z))) =
      H.app _ ((L.σ 0 (k.app _ z), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) :
        (L ⊗ Δ[1]) _⦋1⦌) := by
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
    ((Z.σ 0 z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (Z ⊗ Δ[1]) _⦋1⦌)
  refine (component_nerveHomotopy α _).symm.trans ?_
  rw [show nerveEquiv.symm (nerveEquiv (j.app _ z)) = j.app _ z from
    nerveEquiv.symm_apply_apply _, component_eq_app_σ]
  refine Eq.trans ?_ (h'.trans ?_)
  · exact congrArg (fun v => (nerveHomotopy α).app (op ⦋1⦌) v)
      (Prod.ext (σ_naturality_apply j 0 z).symm rfl)
  · exact congrArg (fun v => H.app (op ⦋1⦌) v) (Prod.ext (σ_naturality_apply k 0 z) rfl)

namespace MemberIndex

open ArrowLabels

variable {D Z : SSet.{u}} (t : D ⟶ NFin.{u}) (σ : (Δ[0] : SSet.{u}) ⟶ D)

/-- The index of the object. -/
abbrev source : FinPtd.{u} :=
  nerveEquiv (t.app _ (σ.app _ (stdSimplex.obj₀Equiv.symm 0)))

/-- The indices of the arrows, as a homotopy. -/
abbrev arrowHomotopy : Squares.cells (𝟙 D) σ ⊗ Δ[1] ⟶ NFin.{u} :=
  arrowsFrom.homotopy (Squares.cellArrows (𝟙 D) σ) ≫ t

/-- A map to the pointed maps out of the index is over the arrows. -/
def IsIndexLift (k : Z ⟶ Squares.cells (𝟙 D) σ)
    (j : Z ⟶ nerve (StructuredArrow (source t σ) (𝟭 FinPtd.{u}))) : Prop :=
  j ≫ nerveMap (StructuredArrow.proj (source t σ) (𝟭 FinPtd.{u})) = k ≫ altSlice.forget _ ≫ t ∧
    j ▷ Δ[1] ≫ nerveHomotopy (structuredArrowHom (source t σ) (𝟭 FinPtd.{u})) =
      k ▷ Δ[1] ≫ arrowHomotopy t σ

/-- The arrows have indices. -/
theorem exists_lift_index (k : Z ⟶ Squares.cells (𝟙 D) σ) :
    ∃ j, IsIndexLift t σ k j := by
  obtain ⟨j, hj, hjG⟩ := exists_lift_structuredArrow (source t σ) (𝟭 FinPtd.{u})
    (k ≫ altSlice.forget _ ≫ t) (k ▷ Δ[1] ≫ arrowHomotopy t σ) (by
      refine (ι₀_comp_assoc _ _).trans ?_
      refine (congrArg (k ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t)
        ((arrowsFrom.ι₀_homotopy _).trans (congrArg (· ≫ 𝟙 D) (Squares.cellArrows_base σ)))))).trans
        ?_
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
      change t.app d (σ.app d _) = _
      have he : ∀ a : (Δ[0] : SSet.{u}).obj d, a = (Δ[0] : SSet.{u}).map
          (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0) := fun _ =>
        SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
      refine (congrArg (fun a => t.app d (σ.app d a)) (he _)).trans ?_
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ (nerveEquiv.symm_apply_apply _).symm) (by
      refine (ι₁_comp_assoc _ _).trans ?_
      refine (congrArg (k ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t)
        ((arrowsFrom.ι₁_homotopy _).trans (Squares.cellArrows_π σ))))).trans ?_
      exact (Category.comp_id _).symm)
  exact ⟨j, hj, hjG⟩

variable {t σ} {k : Z ⟶ Squares.cells (𝟙 D) σ}
  {j : Z ⟶ nerve (StructuredArrow (source t σ) (𝟭 FinPtd.{u}))}

/-- The index of an object of `Z`. -/
abbrev objectAt (j : Z ⟶ nerve (StructuredArrow (source t σ) (𝟭 FinPtd.{u}))) (z : Z _⦋0⦌) :
    StructuredArrow (source t σ) (𝟭 FinPtd.{u}) :=
  nerveEquiv (j.app _ z)

omit k in
/-- The arrow of a vertex of the slice is its edge. -/
theorem homotopy_cellArrows_app (c : (Squares.cells (𝟙 D) σ) _⦋0⦌) :
    (arrowsFrom.homotopy (Squares.cellArrows (𝟙 D) σ)).app _
        (((Squares.cells (𝟙 D) σ).σ 0 c, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) :
          (Squares.cells (𝟙 D) σ ⊗ Δ[1]) _⦋1⦌) =
      altSlice.legEdge c (stdSimplex.obj₀Equiv.symm 0) := by
  let f := SSet.yonedaEquiv.symm c
  let sq : Squares.Square (𝟙 D) (SSet.stdSimplex.obj ⦋0⦌) := Squares.cellSquare σ
    (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) c
  have hf : f ≫ Squares.cellArrows (𝟙 D) σ = sq.arrow := SSet.yonedaEquiv.injective <| by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine congrArg (fun z => SSet.yonedaEquiv (Squares.cellSquare σ (SSet.yonedaEquiv.symm z) c).arrow)
      ?_
    exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have hG := arrowsFrom.homotopy_comp f (Squares.cellArrows (𝟙 D) σ)
  rw [hf, show arrowsFrom.homotopy sq.arrow = _ from arrowsFrom.homotopy_mk _ _ _] at hG
  let w : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌ :=
    ((Δ[0] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 _)), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋1⦌)) w
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine congrArg (fun w => (arrowsFrom.homotopy (Squares.cellArrows (𝟙 D) σ)).app _ w)
      (Prod.ext ?_ rfl)
    refine Eq.trans ?_ (σ_naturality_apply f 0 _).symm
    exact congrArg (fun v => (Squares.cells (𝟙 D) σ).σ 0 v) (((SSet.yonedaEquiv_comp (𝟙 _) f).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp f)).trans (Equiv.apply_symm_apply _ c))).symm)
  · refine congrArg (fun w => c.1.1.app _ w) (Prod.ext (Prod.ext ?_ rfl) rfl)
    exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- The index of an arrow is its pointed map. -/
theorem chain_eq (hj : IsIndexLift t σ k j) (z : Z _⦋0⦌) :
    chain t (k.app _ z) = ComposableArrows.mk₁ (objectAt j z).hom := by
  refine Eq.trans ?_ (mk₁_app_of_whiskerRight_eq (structuredArrowHom (source t σ) (𝟭 FinPtd.{u}))
    j k (arrowHomotopy t σ) hj.2 z).symm
  exact (congrArg (fun v => t.app (op ⦋1⦌) v) (homotopy_cellArrows_app (k.app _ z))).symm

/-- The members that an arrow uses, in its pointed map. -/
theorem usesOnly_iff (hj : IsIndexLift t σ k j) (z : Z _⦋0⦌) (S : Set ℕ) :
    UsesOnly t S (k.app _ z) ↔
      ∀ i : Fin (source t σ).card, (i : ℕ) ∉ S → (objectAt j z).hom i = none :=
  iff_of_eq (congrArg (fun w : ComposableArrows FinPtd.{u} 1 =>
    ∀ i : Fin (w.obj 0).card, (i : ℕ) ∉ S → (ComposableArrows.hom w) i = none) (chain_eq hj z))

/-- Fine arrows, in their pointed maps. -/
theorem isFine_iff (hj : IsIndexLift t σ k j) (z : Z _⦋0⦌) :
    IsFine t (k.app _ z) ↔ ∀ i i' : Fin (source t σ).card,
      (objectAt j z).hom i = (objectAt j z).hom i' → (objectAt j z).hom i ≠ none → i = i' :=
  iff_of_eq (congrArg (fun w : ComposableArrows FinPtd.{u} 1 =>
    ∀ i i' : Fin (w.obj 0).card, (ComposableArrows.hom w) i = (ComposableArrows.hom w) i' →
      (ComposableArrows.hom w) i ≠ none → i = i') (chain_eq hj z))

/-- Index lifts compose with maps. -/
theorem IsIndexLift.comp (hj : IsIndexLift t σ k j) {W : SSet.{u}} (i : W ⟶ Z) :
    IsIndexLift t σ (i ≫ k) (i ≫ j) := by
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, hj.1, Category.assoc]
    rfl
  · refine (comp_whiskerRight_assoc _ _ _ _).trans ((congrArg (_ ≫ ·) hj.2).trans ?_)
    exact (comp_whiskerRight_assoc _ _ _ _).symm

/-- Pointed maps with one chain are one structured arrow. -/
theorem mk_eq_of_mk₁_eq {a : FinPtd.{u}} (X X' : StructuredArrow a (𝟭 FinPtd.{u}))
    (h : ComposableArrows.mk₁ X.hom = ComposableArrows.mk₁ X'.hom) : X = X' := by
  obtain ⟨⟨⟨⟩⟩, b, f⟩ := X
  obtain ⟨⟨⟨⟩⟩, b', f'⟩ := X'
  obtain rfl : b = b' := congrArg (fun w : ComposableArrows FinPtd.{u} 1 => w.obj 1) h
  obtain rfl : f = f' :=
    eq_of_heq (congr_arg_heq (fun w : ComposableArrows FinPtd.{u} 1 => ComposableArrows.hom w) h)
  rfl

/-- Arrows have one index. -/
theorem IsIndexLift.hom_ext (hj : IsIndexLift t σ k j)
    {j' : Z ⟶ nerve (StructuredArrow (source t σ) (𝟭 FinPtd.{u}))}
    (hj' : IsIndexLift t σ k j') : j = j' := by
  refine MemberSquare.nerve_ext_of_edges fun e => ?_
  have hobj : ∀ i : Fin 2, (j.app _ e : ComposableArrows _ 1).obj i =
      (j'.app _ e : ComposableArrows _ 1).obj i := fun i => by
    have hv : ∀ k : Z ⟶ nerve (StructuredArrow (source t σ) (𝟭 FinPtd.{u})),
        objectAt k (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e) =
          (k.app _ e : ComposableArrows _ 1).obj i := fun k =>
      congrArg nerveEquiv
        (NatTrans.naturality_apply k (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e)
    exact (hv j).symm.trans
      ((mk_eq_of_mk₁_eq _ _ ((chain_eq hj _).symm.trans (chain_eq hj' _))).trans (hv j'))
  refine CategoryTheory.Functor.ext hobj fun i i' φ => StructuredArrow.ext _ _ ?_
  refine (Functor.congr_hom (ConcreteCategory.congr_hom
    (NatTrans.congr_app (hj.1.trans hj'.1.symm) (op ⦋1⦌)) e) φ).trans ?_
  simp only [StructuredArrow.comp_right]
  erw [StructuredArrow.eqToHom_right, StructuredArrow.eqToHom_right]
  rfl

end MemberIndex

end FieldTheoryResults.DefectTriple

end
