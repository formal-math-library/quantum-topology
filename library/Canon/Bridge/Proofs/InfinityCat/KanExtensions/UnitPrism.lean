import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Universality

/-!
# The unit of a pointwise left Kan extension on a slice

On the slice `C ×_D D_{/d}` the transformation from the inclusion of `C` in the collage to the
inclusion of `D` after `f`, followed by the tautological cone at `d`, composes to the tautological
cone of the collage at `d`, by an explicit prism.  So for a map extended at `d` the unit followed by
the cone of its values on `D` composes to a colimit cocone.

## Main definitions

* `InfinityCat.KanExtensions.commaCone`, `InfinityCat.KanExtensions.unitPrism`

## Main results

* `InfinityCat.KanExtensions.exists_unit_comp_commaCone`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase toSlice)

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}} (f : C ⟶ D) (d : D _⦋0⦌)

/-- The slice of the base over a vertex pulled back along `f`. -/
abbrev comma : SSet.{u} :=
  SSet.baseChange.complex f (SSet.overVertex.forget d)

/-- The projection of a comma simplicial set to the source. -/
abbrev commaProj : comma f d ⟶ C :=
  (SSet.baseChange.complex f (SSet.overVertex.forget d)).ι ≫ snd _ _

/-- The tautological cone in the base on a comma simplicial set. -/
def commaCone : comma f d ⊗ Δ[1] ⟶ D :=
  ((SSet.baseChange.complex f (SSet.overVertex.forget d)).ι ≫ fst _ _) ▷ Δ[1] ≫
    (SSet.overVertex.toConst d).h

/-- The tautological cone of the collage on a comma simplicial set. -/
abbrev collageCone : comma f d ⊗ Δ[1] ⟶ mapCollage f :=
  toSlice f d ▷ Δ[1] ≫ sliceCylinder (IsSource f) ((inclBase f).app _ d)

theorem ι₀_collageCone : SSet.ι₀ ≫ collageCone f d = commaProj f d ≫ inclSource f := by
  rw [SSet.ι₀_comp_assoc, ι₀_sliceCylinder]
  exact (SSet.mapCollage.toSlice_forget f d).trans (Category.assoc _ _ _).symm

theorem collageCone_proj : collageCone f d ≫ proj f = commaCone f d :=
  rfl

/-- The prism composing the unit with the tautological cone. -/
def unitPrism : comma f d ⊗ Δ[2] ⟶ mapCollage f :=
  lift (_ ◁ SSet.stdSimplex.σ (0 : Fin 2) ≫ collageCone f d)
    (snd _ _ ≫ SSet.stdSimplex.σ (1 : Fin 2)) ≫ toBase f

private theorem σ_δ_apply {i : Fin 3} {k : Fin 2} {v : Fin 2 → Fin 2}
    (h : ∀ r, k.predAbove (i.succAbove r) = v r) {l : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj l) (r : Fin (l.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.σ k).app l ((SSet.stdSimplex.δ i).app l t)) r =
      v (SSet.stdSimplex.asOrderHom t r) :=
  h _

theorem δ_two_unitPrism : _ ◁ SSet.stdSimplex.δ 2 ≫ unitPrism f d =
    commaProj f d ▷ Δ[1] ≫ inclSource f ▷ Δ[1] ≫ toBase f := by
  rw [← comp_whiskerRight_assoc, ← ι₀_collageCone, unitPrism, ← Category.assoc]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    congrArg ((toBase f).app m) ?_
  refine Prod.ext (congrArg ((collageCone f d).app m)
    (a₂ := SSet.ι₀.app m z.1) (Prod.ext rfl ?_)) ?_
  · exact SSet.stdSimplex.ext _ _ fun r ↦
      σ_δ_apply (i := 2) (k := 0) (v := fun _ ↦ 0) (by decide) z.2 r
  · exact SSet.stdSimplex.ext _ _ fun r ↦ σ_δ_apply (i := 2) (k := 1) (v := id) (by decide) z.2 r

theorem δ_zero_unitPrism : _ ◁ SSet.stdSimplex.δ 0 ≫ unitPrism f d =
    commaCone f d ≫ inclBase f := by
  rw [← collageCone_proj, Category.assoc, ← SSet.mapCollage.ι₁_toBase, unitPrism,
    ← Category.assoc, ← Category.assoc]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    congrArg ((toBase f).app m) ?_
  refine Prod.ext (congrArg ((collageCone f d).app m) (a₂ := z) (Prod.ext rfl ?_)) ?_
  · exact SSet.stdSimplex.ext _ _ fun r ↦ σ_δ_apply (i := 0) (k := 0) (v := id) (by decide) z.2 r
  · exact SSet.stdSimplex.ext _ _ fun r ↦
      σ_δ_apply (i := 0) (k := 1) (v := fun _ ↦ 1) (by decide) z.2 r

/-- The time of the collage cone is the parameter of the cylinder. -/
theorem time_collageCone {m : SimplexCategoryᵒᵖ} (z : (comma f d ⊗ Δ[1]).obj m) :
    ((collageCone f d).app m z).time = z.2 := by
  refine SSet.stdSimplex.ext _ _ fun r ↦ ?_
  show (SSet.imageCylinder.lastTime m.unop).toOrderHom
    ((SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv z.2)).toOrderHom r) = _
  show (SSet.imageCylinder.lastTime m.unop).toOrderHom
    (if (SSet.stdSimplex.objEquiv z.2).toOrderHom r = 0 then r.castSucc else Fin.last _) =
      (SSet.stdSimplex.objEquiv z.2).toOrderHom r
  split_ifs with h
  · exact (SSet.imageCylinder.lastTime_castSucc _ _).trans h.symm
  · exact (SSet.imageCylinder.lastTime_last _).trans
      ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left h).symm

theorem toBase_app_time {m : SimplexCategoryᵒᵖ} (w : (mapCollage f).obj m) :
    (toBase f).app m (w, w.time) = w :=
  SSet.mapCollage.Simplex.eq_of (z := (toBase f).app m (w, w.time)) (z' := w) rfl
    (SSet.stdSimplex.ext _ _ fun _ ↦ max_self _) fun _ _ _ _ ↦ rfl

theorem δ_one_unitPrism : _ ◁ SSet.stdSimplex.δ 1 ≫ unitPrism f d = collageCone f d := by
  rw [unitPrism, ← Category.assoc]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine Eq.trans (congrArg ((toBase f).app m) ?_)
    (toBase_app_time f ((collageCone f d).app m z))
  refine Prod.ext (congrArg ((collageCone f d).app m) (a₂ := z) (Prod.ext rfl ?_))
    (Eq.trans ?_ (time_collageCone f d z).symm)
  · exact SSet.stdSimplex.ext _ _ fun r ↦ σ_δ_apply (i := 1) (k := 0) (v := id) (by decide) z.2 r
  · exact SSet.stdSimplex.ext _ _ fun r ↦ σ_δ_apply (i := 1) (k := 1) (v := id) (by decide) z.2 r

variable {d} [SSet.Quasicategory E]

/-- For a map extended at `d`, the unit on the slice followed by the cone of the values on the base
composes to a colimit cocone. -/
theorem exists_unit_comp_commaCone {G : mapCollage f ⟶ E}
    (hG : IsExtendedAt (IsSource f) G ((inclBase f).app _ d)) :
    ∃ σ : comma f d ⊗ Δ[2] ⟶ E,
      _ ◁ SSet.stdSimplex.δ 2 ≫ σ =
          commaProj f d ▷ Δ[1] ≫ inclSource f ▷ Δ[1] ≫ toBase f ≫ G ∧
        _ ◁ SSet.stdSimplex.δ 0 ≫ σ = commaCone f d ≫ inclBase f ≫ G ∧
          SSet.IsColimitCylinder (_ ◁ SSet.stdSimplex.δ 1 ≫ σ)
            ((inclBase f ≫ G).app _ d) := by
  refine ⟨unitPrism f d ≫ G, by rw [reassoc_of% δ_two_unitPrism],
    by rw [reassoc_of% δ_zero_unitPrism], ?_⟩
  rw [reassoc_of% δ_one_unitPrism]
  exact Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _ hG

end InfinityCat.KanExtensions
