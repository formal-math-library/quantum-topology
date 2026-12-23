import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Bridge.Proofs.InfinityCat.NerveCone.JoinToCocone
import Canon.Lemmas.InfinityCat.KanExtension.ColimitRetract

/-!
# Colimit cones pulled back along cofinal functors

Over a coCartesian fibration over the nerve of a category, a colimit cone in a fibre is sent to
colimit cocones by the associated functors.  So a colimit cone over the fibration stays one when
it is pulled back along a functor of the index categories that keeps colimit cylinders (Lurie,
*Higher topos theory*, Propositions 4.3.1.7 and 4.3.1.10).

## Main results

* `InfinityCat.NerveCone.IsColimitOver.isColimitCocone_comp`
* `InfinityCat.NerveCone.IsColimitOver.mapPair`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable {K K' D : Type u} [Category.{0} K] [Category.{0} K'] [Category.{0} D] {X : SSet.{u}}
  {p : X ⟶ nerve D}

/-- The cylinder on a cone is natural in the index category. -/
theorem whiskerRight_comp_cylinder (Φ : K' ⥤ K) :
    nerveMap Φ ▷ Δ[1] ≫ cylinder K = cylinder K' ≫ nerveMap (Join.mapPair Φ (𝟭 (Fin 1))) := by
  have e : (Functor.prod (Functor.prod Φ (𝟭 (Fin (0 + 1)))) (𝟭 (Fin 2))) ⋙
      Cyl.topIncl (K := K) (r := 0) ⋙ Cyl.foldFirst =
        Cyl.topIncl (K := K') (r := 0) ⋙ Cyl.foldFirst ⋙ Join.mapPair Φ (𝟭 (Fin 1)) := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨⟨k, i⟩, e⟩
      match e with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨⟨k, i⟩, e⟩ ⟨⟨k', i'⟩, e'⟩ f
      have h := leOfHom f.2
      match e, e' with
      | 0, 0 => rfl
      | 0, 1 => rfl
      | 1, 0 => exact absurd h (show ¬ ((1 : Fin 2) ≤ 0) by decide)
      | 1, 1 => rfl
  ext ⟨⟨d⟩⟩ ⟨σ, t⟩
  exact congrArg (fun Ψ : (K' × Fin (0 + 1)) × Fin 2 ⥤ Join K (Fin 1) ↦
    (((σ : ComposableArrows K' d).prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve K' ⟶ Δ[0]).app _ σ))).toFunctor).prod'
        (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor ⋙ Ψ :
          ComposableArrows _ d)) e

/-- **Associated functors send colimit cones in a fibre to colimit cocones.** -/
theorem IsColimitOver.isColimitCocone_comp (hp : IsCoCartesianFibration p) {s t : D}
    {F : nerve (Join K (Fin 1)) ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u})}
    (hF : IsColimitOver p (F ≫ (fibre p _).ι)) {φ : s ⟶ t}
    {G : (fibre p (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm t)}
    (hG : IsAssociatedFunctor p (nerve.edgeMk φ) G) :
    IsColimitCocone ((cylinder K ≫ F) ≫ G) (G.app _ (F.app _ (rightVertex K 0 0))) := by
  have := hp.1
  have : Quasicategory (fibre p (nerveEquiv.symm t) : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨h, ⟨-, hc⟩, h₀, h₁⟩ := hG
  let H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X := lift (snd _ _) (fst _ _) ≫ F ▷ Δ[1] ≫ h
  have e₀ : atEnd 0 H = F ≫ (fibre p _).ι := by
    refine Eq.trans ?_ (congrArg (F ≫ ·) h₀)
    exact Eq.trans rfl (ι₀_comp_assoc F h)
  have e₁ : atEnd 1 H = (F ≫ G) ≫ (fibre p _).ι := by
    refine Eq.trans ?_ ((congrArg (F ≫ ·) h₁).trans (Category.assoc _ _ _).symm)
    exact Eq.trans rfl (ι₁_comp_assoc F h)
  have hH : ∀ v, IsCoCartesianEdge p (component H v) := fun v ↦ by
    change IsCoCartesianEdge p (SSet.yonedaEquiv _)
    rw [← Category.assoc, comp_lift, lift_snd, lift_fst, lift_whiskerRight_assoc, const_comp]
    exact hc _
  have hend : IsColimitOver p ((F ≫ G) ≫ (fibre p _).ι) := by
    rw [← e₁]
    exact IsColimitOver.atEnd_one_of_nerve (by rw [e₀]; exact hF) hH
  rw [Category.assoc]
  exact isColimitCocone_of_isColimitOver Limits.terminalIsTerminal _
    (IsColimitOver.of_fibre p (Limits.terminal.from _) hend)

/-- **Colimit cones pull back along functors that keep colimit cylinders.** -/
theorem IsColimitOver.mapPair (hp : IsCoCartesianFibration p) {Φ : K' ⥤ K}
    (hΦ : ∀ (Y : SSet.{u}) [Quasicategory Y] (k : nerve K ⊗ Δ[1] ⟶ Y) (z : Y _⦋0⦌),
      IsColimitCylinder k z → IsColimitCylinder (nerveMap Φ ▷ Δ[1] ≫ k) z)
    {γ : Join K (Fin 1) ⥤ D} {F : nerve (Join K (Fin 1)) ⟶ X} (hF : F ≫ p = nerveMap γ)
    (h : IsColimitOver p F) :
    IsColimitOver p (nerveMap (Join.mapPair Φ (𝟭 (Fin 1))) ≫ F) := by
  have := hp.1
  let Ψ := Join.mapPair Φ (𝟭 (Fin 1))
  obtain ⟨H, hHp, hH₀, hH⟩ := hp.exists_transport_homotopy F (toApex γ) (by
    rw [hF]
    exact atEnd_zero_leftHomotopy _)
  obtain ⟨F', hF'⟩ : ∃ F' : nerve (Join K (Fin 1)) ⟶
      (fibre p (nerveEquiv.symm (γ.obj (.right 0))) : SSet.{u}),
      F' ≫ (fibre p _).ι = atEnd 1 H :=
    ⟨Subcomplex.lift (atEnd 1 H) (range_le_fibre p _ _
      ((Category.assoc _ _ _).trans ((congrArg _ hHp).trans (atEnd_one_toApex γ)))),
      Subcomplex.lift_ι _ _⟩
  have hend : IsColimitOver p (F' ≫ (fibre p _).ι) := by
    rw [hF']
    exact IsColimitOver.atEnd_one_of_nerve (Eq.mpr (congrArg (IsColimitOver p) hH₀) h) hH
  have hHΨ : (Δ[1] ◁ nerveMap Ψ ≫ H) ≫ p = toApex (Ψ ⋙ γ) := by
    rw [Category.assoc, hHp, whiskerLeft_comp_leftHomotopy]
    refine leftHomotopy_congr rfl ?_ fun z ↦ ?_
    · exact congrArg (· ⋙ γ) (functor_ext_right (Ψ ⋙ position K 0 ⋙ Join.inclRight K (Fin 1))
        (position K' 0 ⋙ Join.inclRight K' (Fin 1) ⋙ Ψ) (fun _ ↦ 0)
        (fun z ↦ congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _))
        fun z ↦ congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _))
    · rcases z with a | j
      · rfl
      · exact heq_of_eq (congrArg γ.map (Ψ.map_id (.right j)).symm)
  refine Eq.mp (congrArg (IsColimitOver p) ?_) (isColimitOver_of_toApex hp (Ψ ⋙ γ)
    (H := Δ[1] ◁ nerveMap Ψ ≫ H) (fun v ↦ ?_) hHΨ ?_)
  · rw [atEnd_whiskerLeft]
    exact congrArg (nerveMap Ψ ≫ ·) hH₀
  · rw [component_comp]
    exact hH _
  · rw [atEnd_whiskerLeft, ← hF', ← Category.assoc]
    refine isColimitOver_of_isColimitCocone_comp hp fun {t} φ G hG ↦ ?_
    have : Quasicategory (fibre p (nerveEquiv.symm t) : SSet.{u}) := quasicategory_fibre p _
    rw [← Category.assoc (cylinder K'), ← whiskerRight_comp_cylinder, Category.assoc,
      Category.assoc]
    have hc := hΦ _ _ _ (isColimitCocone_iff_isColimitCylinder.1
      (hend.isColimitCocone_comp hp hG))
    rw [Category.assoc] at hc
    exact isColimitCocone_iff_isColimitCylinder.2 hc

end InfinityCat.NerveCone
