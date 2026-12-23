import Canon.Bridge.Proofs.InfinityCat.NerveCone.InducedCocone
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare

/-!
# Strict transports of cones to their apex

Let a map `Φ` from the nerve of a category `A` to the source of `p` lie over a functor to the
category of the base.  A strict transformation of cones in `A`, coCartesian at every object and over
the transformation of a cone in the base to its apex, shows that the first cone is a colimit cone
over `p` when the second is one (Lurie, *Higher topos theory*, Proposition 4.3.1.9).

## Main results

* `InfinityCat.NerveCone.transformationHomotopy_comp_base`
* `InfinityCat.NerveCone.isColimitOver_of_strict_transport`
* `InfinityCat.NerveCone.isColimitOver_pullback_of_strict_transport`: over the pullback to the
  shape of the cone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable {J : Type (u + 1)} [Category.{0} J] {A : Type (u + 1)} [Category.{u} A]
  {D : Type (u + 1)} [Category.{0} D] {X : SSet.{u + 1}} {p : X ⟶ nerve D}
  (Φ : (nerve A : SSet.{u + 1}) ⟶ X) (π : A ⥤ D)
  (hΦ : ∀ (d : SimplexCategoryᵒᵖ) (x : ComposableArrows A d.unop.len),
    p.app d (Φ.app d x) = (x ⋙ π : ComposableArrows D d.unop.len))

include hΦ

/-- The homotopy of a transformation lies over the homotopy of its image. -/
theorem transformationHomotopy_comp_base {F G : J ⥤ A} (τ : F ⟶ G) :
    transformationHomotopy Φ τ ≫ p = nerveHomotopy (Functor.whiskerRight τ π) := by
  ext d ⟨x, t⟩
  refine (hΦ d _).trans ?_
  have key : ∀ (T : Fin (d.unop.len + 1) ⥤ Fin 2) (y : Fin (d.unop.len + 1) ⥤ J),
      ((T ⋙ ComposableArrows.mk₁ τ).prod' y ⋙ Functor.uncurry.obj (𝟭 (J ⥤ A))) ⋙ π =
        T.prod' y ⋙ transformationFunctor (Functor.whiskerRight τ π) := by
    intro T y
    refine CategoryTheory.Functor.hext (fun i => ?_) fun i i' f => ?_
    · change π.obj (((ComposableArrows.mk₁ τ).obj (T.obj i)).obj (y.obj i)) =
        ((ComposableArrows.mk₁ (Functor.whiskerRight τ π)).obj (T.obj i)).obj (y.obj i)
      generalize T.obj i = a
      fin_cases a <;> rfl
    · change HEq (π.map (((ComposableArrows.mk₁ τ).map (T.map f)).app (y.obj i) ≫
          ((ComposableArrows.mk₁ τ).obj (T.obj i')).map (y.map f)))
        (((ComposableArrows.mk₁ (Functor.whiskerRight τ π)).map (T.map f)).app (y.obj i) ≫
          ((ComposableArrows.mk₁ (Functor.whiskerRight τ π)).obj (T.obj i')).map (y.map f))
      rw [π.map_comp]
      generalize T.map f = g
      generalize T.obj i = a at g
      generalize T.obj i' = b at g
      fin_cases a <;> fin_cases b
      · exact heq_of_eq (congrArg (· ≫ π.map (F.map (y.map f))) (π.map_id _))
      · exact HEq.rfl
      · exact absurd (leOfHom g) (by decide)
      · exact heq_of_eq (congrArg (· ≫ π.map (G.map (y.map f))) (π.map_id _))
  exact key _ _

omit hΦ in
/-- The component of the homotopy of a transformation. -/
theorem component_transformationHomotopy {F G : J ⥤ A} (τ : F ⟶ G) (j : J) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
        transformationHomotopy Φ τ) =
      Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app j)) := by
  rw [transformationHomotopy, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (Φ.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  change ((ComposableArrows.mk₁ τ).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).app j ≫
      G.map (𝟙 j) = 𝟙 _ ≫ τ.app j ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, G.map_id]
  exact Category.comp_id (τ.app j)

variable {K : Type (u + 1)} [Category.{0} K]

/-- The homotopy of a transformation to a cone at the apex lies over the homotopy to the apex. -/
theorem apexHomotopy_comp_base (γ : Join K (Fin 1) ⥤ D) {Γ Γ' : Join K (Fin 1) ⥤ A} (τ : Γ ⟶ Γ')
    (hγ : Γ ⋙ π = γ) (hγ' : Γ' ⋙ π = position K 0 ⋙ Join.inclRight K (Fin 1) ⋙ γ)
    (happ : ∀ z, HEq (π.map (τ.app z)) (γ.map ((toPosition K 0).app z))) :
    (lift (snd _ _) (fst _ _) ≫ transformationHomotopy Φ τ) ≫ p = toApex γ := by
  rw [Category.assoc, transformationHomotopy_comp_base Φ π hΦ τ]
  exact congrArg (lift (snd _ _) (fst _ _) ≫ ·) (nerveHomotopy_congr hγ hγ' fun z => happ z)

omit hΦ in
/-- The components of the homotopy of a transformation, with the interval first. -/
theorem component_apexHomotopy {F G : J ⥤ A} (τ : F ⟶ G) (z : J) :
    component (lift (snd _ _) (fst _ _) ≫ transformationHomotopy Φ τ) (nerveEquiv.symm z) =
      Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app z)) := by
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (component_transformationHomotopy Φ τ z)
  rw [← Category.assoc, comp_lift, lift_snd, lift_fst]

/-- **A strict coCartesian transport to the apex reflects colimit cones.** -/
theorem isColimitOver_of_strict_transport (hp : IsCoCartesianFibration p)
    (γ : Join K (Fin 1) ⥤ D) {Γ Γ' : Join K (Fin 1) ⥤ A} (τ : Γ ⟶ Γ')
    (hτ : ∀ z, IsCoCartesianEdge p (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app z))))
    (hγ : Γ ⋙ π = γ) (hγ' : Γ' ⋙ π = position K 0 ⋙ Join.inclRight K (Fin 1) ⋙ γ)
    (happ : ∀ z, HEq (π.map (τ.app z)) (γ.map ((toPosition K 0).app z)))
    (h : IsColimitOver p (diagramChains Γ' ≫ Φ)) :
    IsColimitOver p (diagramChains Γ ≫ Φ) := by
  let H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X :=
    lift (snd _ _) (fst _ _) ≫ transformationHomotopy Φ τ
  have h₀ : atEnd 0 H = diagramChains Γ ≫ Φ := Eq.trans rfl (ι₀_transformationHomotopy Φ τ)
  have h₁ : atEnd 1 H = diagramChains Γ' ≫ Φ := Eq.trans rfl (ι₁_transformationHomotopy Φ τ)
  rw [← h₀]
  refine isColimitOver_of_toApex hp γ (fun v => ?_)
    (apexHomotopy_comp_base Φ π hΦ γ τ hγ hγ' happ) (h₁ ▸ h)
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective v
  rw [component_apexHomotopy]
  exact hτ z

/-- **A strict coCartesian transport to the apex reflects colimit cones over the pullback to
the shape of the cone.** -/
theorem isColimitOver_pullback_of_strict_transport (hp : IsCoCartesianFibration p)
    (γ : Join K (Fin 1) ⥤ D) {Γ Γ' : Join K (Fin 1) ⥤ A} (τ : Γ ⟶ Γ')
    (hτ : ∀ z, IsCoCartesianEdge p (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app z))))
    (hγ : Γ ⋙ π = γ) (hγ' : Γ' ⋙ π = position K 0 ⋙ Join.inclRight K (Fin 1) ⋙ γ)
    (happ : ∀ z, HEq (π.map (τ.app z)) (γ.map ((toPosition K 0).app z)))
    (h : ∀ e, IsColimitOver (pullback.snd p (nerveMap γ))
      (pullback.lift (diagramChains Γ' ≫ Φ) (SSet.const (nerveEquiv.symm (Join.right 0))) e))
    (e : (diagramChains Γ ≫ Φ) ≫ p = 𝟙 (nerve (Join K (Fin 1))) ≫ nerveMap γ) :
    IsColimitOver (pullback.snd p (nerveMap γ))
      (pullback.lift (diagramChains Γ ≫ Φ) (𝟙 _) e) := by
  let H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X :=
    lift (snd _ _) (fst _ _) ≫ transformationHomotopy Φ τ
  have h₀ : atEnd 0 H = diagramChains Γ ≫ Φ := Eq.trans rfl (ι₀_transformationHomotopy Φ τ)
  have h₁ : atEnd 1 H = diagramChains Γ' ≫ Φ := Eq.trans rfl (ι₁_transformationHomotopy Φ τ)
  have hH : H ≫ p = toApex (𝟭 (Join K (Fin 1))) ≫ nerveMap γ := by
    refine (apexHomotopy_comp_base Φ π hΦ γ τ hγ hγ' happ).trans ?_
    rw [toApex, toApex, leftHomotopy, leftHomotopy, Category.assoc, ← nerveHomotopy_whiskerRight]
    rfl
  have hend : ∀ b, atEnd b (pullback.lift H (toApex (𝟭 (Join K (Fin 1)))) hH) =
      pullback.lift (atEnd b H) (atEnd b (toApex (𝟭 (Join K (Fin 1)))))
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hH).trans (Category.assoc _ _ _).symm)) :=
    fun b => pullback.hom_ext ((Category.assoc _ _ _).trans (by
      rw [pullback.lift_fst, pullback.lift_fst])) ((Category.assoc _ _ _).trans (by
      rw [pullback.lift_snd, pullback.lift_snd]))
  refine (congrArg (IsColimitOver _) ((hend 0).trans (pullback.hom_ext (by
    rw [pullback.lift_fst, pullback.lift_fst, h₀]) (by
    rw [pullback.lift_snd, pullback.lift_snd]
    exact (atEnd_zero_leftHomotopy _).trans rfl)))).mp ?_
  refine isColimitOver_of_toApex (IsCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback _ _) hp) (𝟭 _) (fun v => ?_) (pullback.lift_snd _ _ _) ?_
  · obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective v
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    refine (congrArg (IsCoCartesianEdge p) ?_).mpr (hτ z)
    refine Eq.trans ?_ (component_apexHomotopy Φ τ z)
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [Category.assoc, pullback.lift_fst]
  · refine (congrArg (IsColimitOver _) ((hend 1).trans (pullback.hom_ext (by
      rw [pullback.lift_fst, pullback.lift_fst, h₁]) (by
      rw [pullback.lift_snd, pullback.lift_snd, atEnd_one_toApex]; rfl)))).mpr (h ?_)
    rw [← h₁]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hH).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ nerveMap γ) (atEnd_one_toApex _)

end InfinityCat.NerveCone
