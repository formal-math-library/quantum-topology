import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit

/-!
# Colimit cones and cofinal functors

Along a functor `Φ : K' ⥤ K` with cofinal nerve, a cone on `K` is a colimit cone over a
coCartesian fibration over the nerve of a category exactly when its restriction to `K'` is one.
Both move to the fibre over the apex, where the statement is that for colimit cocones (Lurie,
*Higher topos theory*, Propositions 4.1.1.8 and 4.3.1.7).

## Main results

* `InfinityCat.NerveCone.isColimitOver_restrictIndex_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable {K K' : Type u} [Category.{0} K] [Category.{0} K'] (Φ : K' ⥤ K)

/-- The map of cones of a functor of index categories. -/
abbrev restrictIndex : nerve (Join K' (Fin 1)) ⟶ nerve (Join K (Fin 1)) :=
  nerveMap (Join.mapPair Φ (𝟭 (Fin 1)))

/-- The cylinder on the cone is natural in the index category. -/
theorem cylinder_restrictIndex :
    cylinder K' ≫ restrictIndex Φ = nerveMap Φ ▷ Δ[1] ≫ cylinder K := by
  have h : Cyl.topIncl (K := K') (r := 0) ⋙ Cyl.foldFirst ⋙ Join.mapPair Φ (𝟭 (Fin 1)) =
      (Functor.prod (Functor.prod Φ (𝟭 (Fin (0 + 1)))) (𝟭 (Fin 2))) ⋙
        Cyl.topIncl (K := K) (r := 0) ⋙ Cyl.foldFirst := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨⟨k, i⟩, e⟩
      match e with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨⟨k, i⟩, e⟩ ⟨⟨k', i'⟩, e'⟩ f
      match e, e' with
      | 0, 0 => rfl
      | 0, 1 => rfl
      | 1, 0 => exact absurd (leOfHom f.2) (show ¬ ((1 : Fin 2) ≤ 0) by decide)
      | 1, 1 => rfl
  ext ⟨⟨d⟩⟩ ⟨σ, e⟩
  exact congrArg
    (((σ.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve K' ⟶ Δ[0]).app _ σ))).toFunctor).prod'
        (SimplexCategory.toCat.map (stdSimplex.objEquiv e)).toFunctor) ⋙ ·) h

variable {Φ} (hΦ : IsCofinal (nerveMap Φ))

include hΦ

/-- The cocone of a cone is a colimit cocone exactly when that of its restriction is one. -/
theorem isColimitCocone_cylinder_restrictIndex_iff {C : SSet.{u}} [Quasicategory C]
    (F : nerve (Join K (Fin 1)) ⟶ C) :
    IsColimitCocone (cylinder K' ≫ restrictIndex Φ ≫ F)
        ((restrictIndex Φ ≫ F).app _ (rightVertex K' 0 0)) ↔
      IsColimitCocone (cylinder K ≫ F) (F.app _ (rightVertex K 0 0)) := by
  have hv : (restrictIndex Φ).app _ (rightVertex K' 0 0) = rightVertex K 0 0 :=
    ComposableArrows.ext₀ rfl
  rw [NatTrans.comp_app, CategoryTheory.comp_apply, hv, ← Category.assoc,
    cylinder_restrictIndex, Category.assoc]
  exact hΦ.isColimitCocone_precomp_iff (by rw [← Category.assoc, ι₁_cylinder, const_comp])

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}
  (hp : IsCoCartesianFibration p)

include hp

/-- A cone in a fibre is a colimit cone over the fibration exactly when its restriction is. -/
theorem isColimitOver_fibre_restrictIndex_iff {s : D}
    (F : nerve (Join K (Fin 1)) ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u})) :
    IsColimitOver p ((restrictIndex Φ ≫ F) ≫ (fibre p _).ι) ↔
      IsColimitOver p (F ≫ (fibre p _).ι) := by
  have := hp.1
  rw [isColimitOver_fibre_iff hp, isColimitOver_fibre_iff hp]
  refine forall_congr' fun t ↦ forall_congr' fun φ ↦ forall_congr' fun G ↦
    forall_congr' fun _ ↦ ?_
  have : Quasicategory (fibre p (nerveEquiv.symm t) : SSet.{u}) := quasicategory_fibre p _
  rw [Category.assoc]
  exact isColimitCocone_cylinder_restrictIndex_iff hΦ (F ≫ G)

/-- **Colimit cones and cofinal functors.**  A cone is a colimit cone over a coCartesian fibration
exactly when its restriction along a functor with cofinal nerve is one. -/
theorem isColimitOver_restrictIndex_iff (F : nerve (Join K (Fin 1)) ⟶ X) :
    IsColimitOver p (restrictIndex Φ ≫ F) ↔ IsColimitOver p F := by
  have := hp.1
  let γ := functorOfNerveMap (F ≫ p)
  obtain ⟨H, hHp, hH₀, hH⟩ := hp.exists_transport_homotopy F (toApex γ)
    ((atEnd_zero_leftHomotopy _).trans (nerveMap_functorOfNerveMap _))
  let H' : Δ[1] ⊗ nerve (Join K' (Fin 1)) ⟶ X := Δ[1] ◁ restrictIndex Φ ≫ H
  have hH' : ∀ v, IsCoCartesianEdge p (component H' v) := fun v ↦ by
    rw [component_comp]
    exact hH _
  have hH'p : H' ≫ p = toApex (Join.mapPair Φ (𝟭 (Fin 1)) ⋙ γ) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hHp).trans
      ((whiskerLeft_comp_leftHomotopy _ _).trans (leftHomotopy_congr rfl ?_ fun z ↦ ?_)))
    · exact congrArg (· ⋙ γ) (functor_ext_right
        (Join.mapPair Φ (𝟭 (Fin 1)) ⋙ position K 0 ⋙ Join.inclRight K (Fin 1))
        (position K' 0 ⋙ Join.inclRight K' (Fin 1) ⋙ Join.mapPair Φ (𝟭 (Fin 1)))
        (fun _ ↦ 0) (fun z ↦ congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _))
        fun z ↦ congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _))
    · rcases z with a | j
      · rfl
      · exact heq_of_eq (congrArg γ.map ((Join.mapPair Φ (𝟭 (Fin 1))).map_id (.right j)).symm)
  have hend : atEnd 1 H' = restrictIndex Φ ≫ atEnd 1 H := atEnd_whiskerLeft 1 _ H
  have hstart : atEnd 0 H' = restrictIndex Φ ≫ F :=
    (atEnd_whiskerLeft 0 _ H).trans (congrArg (restrictIndex Φ ≫ ·) hH₀)
  have h₁ : atEnd 1 H ≫ p = SSet.const (nerveEquiv.symm (γ.obj (.right 0))) :=
    (Category.assoc _ _ _).trans ((congrArg _ hHp).trans (atEnd_one_toApex γ))
  let F₁ := Subcomplex.lift (atEnd 1 H) (range_le_fibre p _ _ h₁)
  have hF₁ : F₁ ≫ (fibre p _).ι = atEnd 1 H := Subcomplex.lift_ι _ _
  have key : IsColimitOver p (atEnd 1 H') ↔ IsColimitOver p (atEnd 1 H) := by
    rw [hend, ← hF₁, ← Category.assoc]
    exact isColimitOver_fibre_restrictIndex_iff hΦ hp F₁
  rw [← hstart]
  constructor
  · intro h
    rw [← hH₀]
    exact isColimitOver_of_toApex hp γ hH hHp (key.1 (h.atEnd_one_of_nerve hH'))
  · intro h
    rw [← hH₀] at h
    exact isColimitOver_of_toApex hp _ hH' hH'p (key.2 (h.atEnd_one_of_nerve hH))

end InfinityCat.NerveCone
