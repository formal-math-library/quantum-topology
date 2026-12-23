import Canon.Lemmas.DerivedGeometry.ReducedPoints.PointExtension
import Canon.Lemmas.InfinityCat.MarkedArrowExtension

/-!
# The ends of arrows out of a diagram lift homotopies from their start

A homotopy of the ends of a family of arrows is composed with the arrows, their sources staying
fixed.  So the ends of the arrows out of a diagram of animated algebras lift homotopies from the
end `0`, and so do the dg algebras of the dg points of the de Rham prestacks of a family.

## Main results

* `DerivedGeometry.arrowsFrom.exists_lift_target`.
* `DerivedGeometry.deRhamPointsOfFamily.exists_lift_algebra`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}} (p : K ⟶ animatedAlgebras k)

/-- The ends of the arrows lift homotopies from the end `0`, by composition. -/
theorem arrowsFrom.exists_lift_target {P : SSet.{u + 1}}
    (x : P ⟶ (arrowsFrom p : SSet.{u + 1})) (h : P ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hh : ι₀ ≫ h = x ≫ arrowsFrom.target p) :
    ∃ Φ : P ⊗ Δ[1] ⟶ (arrowsFrom p : SSet.{u + 1}),
      ι₀ ≫ Φ = x ∧ Φ ≫ arrowsFrom.target p = h := by
  have := animatedAlgebras.quasicategory k
  let a : P ⊗ Δ[1] ⟶ animatedAlgebras k := (β_ P Δ[1]).hom ≫ uncurry (x ≫ arrow p)
  have ha₁ : ι₁ ≫ a = x ≫ arrowsFrom.target p := by
    have e : ι₁ ≫ (β_ P Δ[1]).hom = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
      ext <;> rfl
    rw [reassoc_of% e, ← SSet.curry_comp_evalAt, curry_uncurry, Category.assoc]
    simp only [arrow, arrowsFrom.target, InfinityCat.arrowTarget_eq, Category.assoc]
  have ha₀ : ι₀ ≫ a = x ≫ base p ≫ p := by
    have e : ι₀ ≫ (β_ P Δ[1]).hom = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      ext <;> rfl
    rw [reassoc_of% e, uncurry_natural_left, ← uncurry_arrow_zero p, comp_lift_assoc,
      SSet.comp_const, Category.comp_id, lift_whiskerLeft_assoc, Category.id_comp]
  obtain ⟨G, hG₀, -, hG⟩ := InfinityCat.arrowsInto.exists_square a h (ha₁.trans hh.symm)
  let ψ : Δ[1] ⊗ (P ⊗ Δ[1]) ⟶ animatedAlgebras k :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ InfinityCat.minOne)
      (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫ G
  have hψ₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (P ⊗ Δ[1])) ≫ ψ =
      fst _ _ ≫ x ≫ base p ≫ p := by
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (P ⊗ Δ[1])) ≫ ψ =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (fst P Δ[1]) ≫
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] ⊗ P)) ≫ G := by
      simp only [ψ, comp_lift_assoc, comp_lift, lift_fst, lift_snd_assoc, Category.id_comp,
        SSet.comp_const, Category.comp_id, const_zero_lift_minOne]
    rw [this, hG₀, ← ha₀]
    simp only [comp_lift_assoc, lift_fst, lift_snd]
    rw [← Category.assoc (fst P Δ[1]) ι₀]
    congr 1
  have hle : Subcomplex.range (lift (fst _ _ ≫ x ≫ base p) (curry ψ)) ≤ arrowsFrom p := by
    rintro d _ ⟨z, rfl⟩
    have e : (fst _ _ ≫ x ≫ base p) ≫ p = curry ψ ≫ InfinityCat.arrowSource _ := by
      rw [InfinityCat.arrowSource_eq, SSet.curry_comp_evalAt, hψ₀]
      simp only [Category.assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e d) z
  refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
  · rw [← cancel_mono (arrowsFrom p).ι, Category.assoc, Subcomplex.lift_ι, comp_lift,
      ι₀_fst_assoc]
    refine Eq.trans ?_ (lift_comp_fst_snd _)
    rw [Category.assoc, Category.assoc]
    refine congrArg (lift (x ≫ base p)) ?_
    rw [← curry_natural_left]
    refine uncurry_injective ?_
    rw [uncurry_curry]
    have : Δ[1] ◁ ι₀ ≫ ψ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] ⊗ P)) ≫
        G := by
      rw [← Category.assoc]
      refine congrArg (· ≫ G) ?_
      ext ⟨⟨m⟩⟩ ⟨s, z⟩ <;>
        first | rfl | exact congrArg Fin.val (min_eq_right (Fin.zero_le _))
    rw [this, hG₀]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ uncurry (x ≫ arrow p)) ?_).trans (Category.id_comp _)
    ext <;> rfl
  · rw [arrowsFrom.target, Subcomplex.lift_ι_assoc, lift_snd_assoc, InfinityCat.arrowTarget_eq,
      SSet.curry_comp_evalAt]
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (P ⊗ Δ[1])) ≫ ψ =
        lift (snd P Δ[1]) (fst P Δ[1]) ≫
          Δ[1] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 P) ≫ G := by
      rw [← Category.assoc, ← Category.assoc (lift (snd P Δ[1]) (fst P Δ[1]))]
      refine congrArg (· ≫ G) ?_
      ext ⟨⟨m⟩⟩ ⟨z, s⟩ <;>
        first | rfl | exact congrArg Fin.val (min_eq_right (Fin.le_last _))
    rw [this, hG, ← Category.assoc]
    refine (congrArg (· ≫ h) ?_).trans (Category.id_comp h)
    ext <;> rfl

/-- The dg algebras of the dg points of a family lift homotopies from the end `0`. -/
theorem deRhamPointsOfFamily.exists_lift_algebra [Algebra ℚ k] {P : SSet.{u + 1}}
    (φ : P ⟶ (deRhamPointsOfFamily (arrowsFrom.target p) : SSet.{u + 1}))
    (h : P ⊗ Δ[1] ⟶ DGAlgebra k)
    (hh : ι₀ ≫ h = φ ≫ deRhamPointsOfFamily.algebra (arrowsFrom.target p)) :
    ∃ Φ : P ⊗ Δ[1] ⟶ (deRhamPointsOfFamily (arrowsFrom.target p) : SSet.{u + 1}),
      ι₀ ≫ Φ = φ ∧ Φ ≫ deRhamPointsOfFamily.algebra (arrowsFrom.target p) = h := by
  have sq := isPullback_fibreProduct (arrowsFrom.target p)
    (toAnimated k ≫ animatedAlgebras.reducedPoints k)
  obtain ⟨Φ, hΦ₀, hΦ⟩ := arrowsFrom.exists_lift_target p
    (φ ≫ (deRhamPointsOfFamily (arrowsFrom.target p)).ι ≫ fst _ _)
    (h ≫ toAnimated k ≫ animatedAlgebras.reducedPoints k)
    (by
      have e := congrArg (φ ≫ ·) sq.w.symm
      simp only [reassoc_of% hh, Category.assoc] at e ⊢
      exact e)
  refine ⟨sq.lift Φ h hΦ, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hΦ₀]
  · rw [Category.assoc, sq.lift_snd, hh]

end DerivedGeometry

end
