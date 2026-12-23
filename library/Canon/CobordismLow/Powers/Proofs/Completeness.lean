import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.CobordismLow.Powers.Proofs.Cotensor
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.CobordismLow.Structured.Proofs.Local.Basic

/-!
# Powers of models by simplicial sets

The cobar construction on a symmetric monoidal complete `n`-fold Segal space and its levelwise
powers by simplicial sets are symmetric monoidal complete `n`-fold Segal spaces, in any
dimension: a power is globular since powers of Kan complexes preserve weak equivalences, and it is
complete as the power by a constant space.

## Main results

* `CobordismLow.Local.isSymmetricMonoidalComplete_of_levelwise`
* `CobordismLow.Local.isSymmetricMonoidalComplete_curry_model`
* `CobordismLow.Local.isSymmetricMonoidalComplete_curry_power`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat

namespace CobordismLow.Local

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ}

/-- Symmetric monoidality with completeness passes along levelwise weak equivalences between
functors with Kan levels. -/
theorem isSymmetricMonoidalComplete_of_levelwise
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (f : A ⟶ B)
    (hA : IsSymmetricMonoidalComplete A) (kB : ∀ m k, SSet.KanComplex ((B.obj m).obj k))
    (hf : ∀ m k, IsWeakEquivalence ((f.app m).app k)) : IsSymmetricMonoidalComplete B :=
  have kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k) := fun m k => (hA.2 m).2.1 k.unop
  ⟨(isSymmetricMonoidal_iff_of_levelwise f kA kB hf).1 hA.1, fun m =>
    (isCompleteNFoldSegal_iff_of_levelwise (f.app m) (kA _) (kB _) (hf _)).1 (hA.2 m)⟩

/-- The cobar construction on a symmetric monoidal complete `n`-fold Segal space is one. -/
theorem isSymmetricMonoidalComplete_curry_model {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (model C)) :=
  isSymmetricMonoidalComplete_of_levelwise
    (Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)))
    hC (fun m k => (isInjectivelyFibrant_model
      (isTarget_of_isSymmetricMonoidalComplete hC)).kanComplex_obj (m, k))
    fun m k => (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k)))

section Power

variable {W : Canon.GammaSpace.{0} n} (L : SSet.{0})

/-- The levelwise power is the power by the constant space. -/
noncomputable def powerConstIso (W : Canon.GammaSpace.{0} n) :
    W ⋙ ihom L ≅ Powers.cotensor W ((Functor.const _).obj L) where
  hom := curry
    ({ app := fun p => (ihom.ev L).app (W.obj p)
       naturality := fun p q a => by
        change (𝟙 L ⊗ₘ (ihom L).map (W.map a)) ≫ _ = _
        rw [id_tensorHom]
        exact (ihom.ev L).naturality (W.map a) } :
      Canon.GammaSpace.constantLevels ((Functor.const _).obj L) ⊗ (W ⋙ ihom L) ⟶ W)
  inv :=
    { app := fun p => curry (((ihom.ev (Canon.GammaSpace.constantLevels
        ((Functor.const _).obj L))).app W).app p)
      naturality := fun p q a => by
        refine (curry_natural_left _ _).symm.trans (Eq.trans ?_ (curry_natural_right _ _))
        refine congrArg curry (Eq.trans (congrArg (· ≫ _) ?_)
          (((ihom.ev (Canon.GammaSpace.constantLevels ((Functor.const _).obj L))).app W).naturality
            a))
        exact (id_tensorHom _ _).symm }
  hom_inv_id := by
    ext p : 2
    refine uncurry_injective ?_
    refine (uncurry_natural_left _ _).trans ((congrArg (_ ≫ ·) (uncurry_curry _)).trans ?_)
    refine Eq.trans ?_ (uncurry_id_eq_ev L (W.obj p)).symm
    exact NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app
      (A := Canon.GammaSpace.constantLevels ((Functor.const _).obj L)) _ _) p
  inv_hom_id := by
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    ext p : 2
    exact MonoidalClosed.whiskerLeft_curry_ihom_ev_app _ _ _

/-- A power of a weak equivalence of Kan complexes is one. -/
theorem isWeakEquivalence_ihom_map {S T : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex T]
    {f : S ⟶ T} (hf : Canon.IsWeakEquivalence f) :
    Canon.IsWeakEquivalence ((ihom L).map f) := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopy_inverse
  have key : ∀ {S' : SSet.{0}} [SSet.KanComplex S'] {φ ψ : S' ⟶ S'}, Canon.IsHomotopic φ ψ →
      Canon.IsHomotopic ((ihom L).map φ) ((ihom L).map ψ) := by
    intro S' _ φ ψ h
    have e : ∀ χ : S' ⟶ S', (ihom L).map χ = curry ((ihom.ev L).app S' ≫ χ) := fun χ ↦ by
      apply uncurry_injective
      rw [uncurry_curry, uncurry_eq, ihom.ev_naturality]
    rw [e, e]
    exact (h.precomp _).curry
  refine .of_isHomotopic (g := (ihom L).map g) ?_ ?_
  · rw [← Functor.map_comp, ← (ihom L).map_id]
    exact key h₁
  · rw [← Functor.map_comp, ← (ihom L).map_id]
    exact key h₂

/-- In each direction a level of a power is a complete Segal space. -/
theorem isCompleteSegalSpace_direction_power
    (hW : W.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hW' : Canon.IsInjectivelyFibrant W)
    (m : ℕ) (i : Fin n) (k : Canon.MultiSimplex n) :
    ((Canon.GammaSpace.level (W ⋙ ihom L) m).direction i k).IsCompleteSegalSpace := by
  let F : Canon.GammaSpace.level (W ⋙ ihom L) m ⟶
      Canon.GammaSpace.level (Powers.cotensor W ((Functor.const _).obj L)) m :=
    (Functor.curry.map (powerConstIso L W).hom).app (Canon.SegalGamma.mk m)
  have hF : ∀ j, Canon.IsWeakEquivalence (F.app j) := fun j ↦
    Canon.IsWeakEquivalence.of_isIso ((powerConstIso L W).hom.app (Canon.SegalGamma.mk m, j))
  exact (Powers.isCompleteSegalSpace_direction_cotensor hW hW' _ m i k).of_levelwise_target
    (Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_direction (F := F) hF i k)
    fun _ ↦ (DimensionOne.isInjectivelyFibrant_power L hW').kanComplex_obj _

/-- The levels of a power are `n`-fold Segal spaces. -/
theorem isNFoldSegalSpace_power
    (hW : W.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hW' : Canon.IsInjectivelyFibrant W)
    (m : ℕ) : (Canon.GammaSpace.level (W ⋙ ihom L) m).IsNFoldSegalSpace := by
  refine ⟨⟨fun k ↦ (DimensionOne.isInjectivelyFibrant_power L hW').kanComplex_obj _,
    fun i k ↦ (isCompleteSegalSpace_direction_power L hW hW' m i k).toIsSegalSpace⟩,
    fun i k hk ↦ ?_⟩
  have h := (hW.isNFold m).essentiallyConstant i k hk
  exact @isWeakEquivalence_ihom_map L _ _ (hW'.kanComplex_obj _) (hW'.kanComplex_obj _) _ h

/-- The Segal maps of a power are weak equivalences. -/
theorem isWeakEquivalence_segalMap_power
    (hW : W.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hW' : Canon.IsInjectivelyFibrant W)
    (m : ℕ) (k : (Canon.MultiSimplex n)ᵒᵖ) :
    Canon.IsWeakEquivalence (Canon.GammaSpace.segalMap (W ⋙ ihom L) m k) := by
  have hs := Powers.isWeakEquivalence_segalMap_cotensor hW hW' ((Functor.const _).obj L) m k
  let φ : ∀ _ : Fin m, (Canon.GammaSpace.level (W ⋙ ihom L) 1).obj k ⟶
      (Canon.GammaSpace.level (Powers.cotensor W ((Functor.const _).obj L)) 1).obj k :=
    fun _ ↦ (powerConstIso L W).hom.app (Canon.SegalGamma.mk 1, k)
  let ψ : (Canon.GammaSpace.level (W ⋙ ihom L) m).obj k ⟶
      (Canon.GammaSpace.level (Powers.cotensor W ((Functor.const _).obj L)) m).obj k :=
    (powerConstIso L W).hom.app (Canon.SegalGamma.mk m, k)
  have hψ : Canon.IsWeakEquivalence ψ :=
    Canon.IsWeakEquivalence.of_isIso ((powerConstIso L W).hom.app (Canon.SegalGamma.mk m, k))
  have hn : ∀ β : Fin m,
      (Canon.GammaSpace.levelMap (W ⋙ ihom L) (Canon.SegalGamma.proj m β)).app k ≫ φ β =
        ψ ≫ ((Powers.cotensor W ((Functor.const _).obj L)).levelMap
          (Canon.SegalGamma.proj m β)).app k :=
    fun β ↦ (powerConstIso L W).hom.naturality
      (X := (Canon.SegalGamma.mk m, k)) (Y := (Canon.SegalGamma.mk 1, k))
      (Canon.SegalGamma.proj m β, 𝟙 k)
  have e : Canon.GammaSpace.segalMap (W ⋙ ihom L) m k ≫ Limits.Pi.map φ =
      ψ ≫ (Powers.cotensor W ((Functor.const _).obj L)).segalMap m k := by
    refine Limits.Pi.hom_ext _ _ fun β ↦ ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
    erw [Limits.Pi.lift_π]
    rw [← Category.assoc]
    erw [Limits.Pi.lift_π]
    exact hn β
  let φ' : ∀ _ : Fin m,
      (Canon.GammaSpace.level (Powers.cotensor W ((Functor.const _).obj L)) 1).obj k ⟶
        (Canon.GammaSpace.level (W ⋙ ihom L) 1).obj k :=
    fun _ ↦ (powerConstIso L W).inv.app (Canon.SegalGamma.mk 1, k)
  have h₁ : ∀ β, φ β ≫ φ' β = 𝟙 _ := fun _ ↦ Iso.hom_inv_id_app _ _
  have h₂ : ∀ β, φ' β ≫ φ β = 𝟙 _ := fun _ ↦ Iso.inv_hom_id_app _ _
  have hφ : Canon.IsWeakEquivalence (Limits.Pi.map φ) :=
    Canon.IsWeakEquivalence.of_isIso
      (Limits.Pi.mapIso fun β ↦ (⟨φ β, φ' β, h₁ β, h₂ β⟩ : _ ≅ _)).hom
  have h : Canon.IsWeakEquivalence
      (Canon.GammaSpace.segalMap (W ⋙ ihom L) m k ≫ Limits.Pi.map φ) :=
    e.symm ▸ (hψ.comp hs :)
  exact (Canon.IsWeakEquivalence.comp_iff_left hφ).1 h

/-- A power of an injectively fibrant symmetric monoidal complete `n`-fold Segal space is one. -/
theorem isSymmetricMonoidalCompleteNFoldSegalSpace_power
    (hW : W.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hW' : Canon.IsInjectivelyFibrant W) :
    Canon.GammaSpace.IsSymmetricMonoidalCompleteNFoldSegalSpace (W ⋙ ihom L) :=
  ⟨⟨isNFoldSegalSpace_power L hW hW', isWeakEquivalence_segalMap_power L hW hW'⟩,
    fun m ↦ ⟨isNFoldSegalSpace_power L hW hW' m,
      fun i k _ ↦ isCompleteSegalSpace_direction_power L hW hW' m i k⟩⟩

end Power

/-- A power of an injectively fibrant symmetric monoidal complete `n`-fold Segal space is one,
for functors on Segal's category. -/
theorem isSymmetricMonoidalComplete_curry_power {Z : Diagram n} (hZ : Canon.IsInjectivelyFibrant Z)
    (h : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) (L : SSet.{0}) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (Z ⋙ ihom L)) := by
  let W : Canon.GammaSpace.{0} n := (Powers.indexEquivalence n).inverse ⋙ Z
  have hW : Canon.IsInjectivelyFibrant W :=
    hZ.comp_equivalence (Powers.indexEquivalence n).symm
  let u : Bridge.toGammaSpace (Functor.curry.obj Z) ≅ W :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} a => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (Z.map_comp _ _).symm.trans
        (congrArg Z.map (Prod.ext (Category.comp_id _) (Category.id_comp _)))
  have hu : Canon.IsLevelwiseWeakEquivalence u.hom := fun p =>
    Canon.IsWeakEquivalence.of_isIso (u.hom.app p)
  have hB := Powers.isSymmetricMonoidalCompleteNFoldSegalSpace_toGammaSpace h
  have hP := isSymmetricMonoidalCompleteNFoldSegalSpace_power L (W := W)
    ⟨hB.toIsSymmetricMonoidalNFoldSegalSpace.of_levelwise hu hW.kanComplex_obj,
      fun m => (hB.isComplete m).of_levelwise
        (F := (Functor.curry.map u.hom).app (Canon.SegalGamma.mk m))
        (fun K => hu (Canon.SegalGamma.mk m, K)) fun _ => hW.kanComplex_obj _⟩ hW
  let c : Powers.ofIndex (W ⋙ ihom L) ≅ Z ⋙ ihom L :=
    Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Powers.indexEquivalence n).unitIso.symm Z ≪≫ Z.leftUnitor) (ihom L)
  let e := Functor.currying.unitIso.app (Bridge.ofGammaSpace (W ⋙ ihom L)) ≪≫
    Functor.curry.mapIso (Powers.uncurryOfGammaSpaceIso _ ≪≫ c)
  exact isSymmetricMonoidalComplete_of_levelwise e.hom
    (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hP)
    (fun m k => (DimensionOne.isInjectivelyFibrant_power L hZ).kanComplex_obj (m, k))
    fun m k => isWeakEquivalence_of_isIso ((e.hom.app m).app k)

end CobordismLow.Local
