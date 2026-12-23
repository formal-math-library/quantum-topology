import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleFinalObjects
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelSheaf
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.RestrictionBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictSection
import Canon.Lemmas.InfinityCat.CartesianHomotopy

/-!
# Sections pushed forward along a transformation of diagrams of algebras

A strict diagram of modules over a diagram of algebras, pulled back along a transformation to it
from another diagram by restriction of scalars, is a section over the other diagram.  It is
coCartesian when the transformation is bijective on homology rings of degree zero and every index
receives a map from a class of indices, the maps out of which go to derived base changes of
modules and to flat maps of algebras: flat base change commutes with restriction of scalars, and
the other maps follow by two out of three.  Over dg
points of a prestack along which sections descend this gives the pushed sheaf.

## Main results

* `DerivedGeometry.isCoCartesianFibration_op_moduleOneProj`: restriction of scalars.
* `DerivedGeometry.DGModulePair.exists_pushedSection`: the section.
* `DerivedGeometry.DGModulePair.exists_pushedSheaf`: the sheaf.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The family of single modules is a Cartesian fibration, by restriction of scalars. -/
theorem isCoCartesianFibration_op_moduleOneProj :
    IsCoCartesianFibration (opFunctor.map (moduleOneProj k)) := by
  have := quasicategory_dgAlgebra k
  have := ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj).1
  refine ⟨SSet.JoyalHorn.innerFibration_op, fun x f hf => ?_⟩
  obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
  obtain ⟨f, rfl⟩ := opObjEquiv.symm.surjective f
  obtain ⟨g, hg, hg₀, hgc⟩ := exists_cartesianEdge_moduleOneProj f x (by
    have h := congrArg opObjEquiv hf
    rw [op_δ] at h
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm)
  refine ⟨opObjEquiv.symm g, ?_, congrArg opObjEquiv.symm hg,
    (isCartesianEdge_iff_isCoCartesianEdge_op g).1 hgc⟩
  rw [op_δ, Equiv.apply_symm_apply]
  exact congrArg opObjEquiv.symm hg₀

namespace DGModulePair

variable {J : Type (u + 1)} [SmallCategory J]

/-- The transformation evaluated on the square of an edge, at a component. -/
theorem component_edgeSquare {C X : SSet.{u + 1}} (b : C ⊗ Δ[1] ⟶ X) (e : C _⦋1⦌) (a : Fin 2) :
    (SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ b).app _ (unitSquareEdge a 0 a 1 le_rfl).edge =
      SSet.yonedaEquiv (lift (SSet.const ((SSet.yonedaEquiv.symm e).app _
        (stdSimplex.obj₀Equiv.symm a))) (𝟙 Δ[1]) ≫ b) := by
  rw [← const_comp, ← lift_whiskerRight_assoc, SSet.yonedaEquiv_comp]
  refine congrArg ((SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ b).app (op ⦋1⦌)) (Prod.ext ?_ ?_) <;>
    refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> fin_cases a <;> rfl

/-- The transformation evaluated on the square of an edge, at an end. -/
theorem end_edgeSquare {C X : SSet.{u + 1}} (b : C ⊗ Δ[1] ⟶ X) (e : C _⦋1⦌) (j : Fin 2) :
    (SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ b).app _ (unitSquareEdge 0 j 1 j (by decide) le_rfl).edge =
      (lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ b).app _ e := by
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine congrArg (b.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ (SSet.yonedaEquiv_symm_app_id e)
    refine congrArg ((SSet.yonedaEquiv.symm e).app (op ⦋1⦌)) (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l <;> rfl
  · refine SSet.stdSimplex.ext _ _ fun l => ?_
    fin_cases l <;> fin_cases j <;> rfl

/-- **The pushed section.**  A strict diagram of modules pulls back along a transformation to
its algebras to a section, which is coCartesian when the maps out of a class of indices reaching
every index give base changes along flat maps and the transformation is bijective on homology
rings of degree zero. -/
theorem exists_pushedSection (D : J ⥤ DGModulePair k) (P : J → Prop)
    (hP : ∀ b, ∃ a, P a ∧ Nonempty (a ⟶ b)) (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k)
    (h₁ : ι₁ ≫ H = CoherentNerve.nerveToCoherent ((D ⋙ toAlgebra k) ⋙ algebraConstantForms k))
    (hflat : ∀ {a b : J} (f : a ⟶ b), P a → ∀ (i : Fin 2)
      {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
      (algebraEdge φ).edge = (lift (𝟙 (nerve J)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        H).app (op ⦋1⦌) (ComposableArrows.mk₁ f) → CommDGAlgCat.IsFlatMap φ)
    (hzero : ∀ (j : (nerve J) _⦋0⦌) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (φ : R.1 ⟶ S.1), (algebraEdge φ).edge =
        SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H) →
          Function.Bijective (CommDGAlgCat.zeroHomologyMap φ))
    (hbc : ∀ {a b : J} (f : a ⟶ b), P a → DGModule.quasiIsomorphisms _
      (DGModule.baseChangeLift _ ((resolution k).map (D.map f)).map)) :
    ∃ σ : nerve J ⊗ Δ[1] ⟶ (singleModules k : SSet.{u + 1}),
      σ ≫ moduleOneProj k = H ∧ ι₁ ≫ σ ≫ (singleModules k).ι = sectionMap D ∧
      (∀ j : (nerve J) _⦋0⦌, SSet.IsCartesianEdge (moduleOneProj k)
        (SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ σ))) ∧
      ι₀ ≫ σ ≫ (singleModules k).ι ≫ moduleFamilyProj k =
        lift (ι₀ ≫ H) (SSet.const (NFin.pt.{u + 1} 1)) ∧
      ∀ e : (nerve J) _⦋1⦌, IsCoCartesianEdge (moduleFamilyProj k)
        ((ι₀ ≫ σ ≫ (singleModules k).ι).app _ e) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  let t : nerve J ⟶ (singleModules k : SSet.{u + 1}) := isPullback_moduleOneProj.lift (sectionMap D)
    (ι₁ ≫ H) (by rw [sectionMap_proj, comp_lift, Category.comp_id, comp_const, h₁]; rfl)
  obtain ⟨σ, hσ, hσ₁, hσe⟩ := exists_cartesian_transport
    isCoCartesianFibration_op_moduleOneProj t H (isPullback_moduleOneProj.lift_snd _ _ _).symm
  have hend : ι₁ ≫ σ ≫ (singleModules k).ι = sectionMap D := by
    rw [← Category.assoc, hσ₁]
    exact isPullback_moduleOneProj.lift_fst _ _ _
  have hcart : ∀ j : (nerve J) _⦋0⦌, SSet.IsCartesianEdge (moduleOneProj k)
      (SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ σ)) := fun j =>
    (isCartesianEdge_iff_isCoCartesianEdge_op _).2 (hσe j)
  -- the maps out of the class
  have hgood : ∀ {a b : J} (f : a ⟶ b), P a →
      IsCoCartesianEdge (moduleOneProj k) ((ι₀ ≫ σ).app _ (ComposableArrows.mk₁ f)) := by
    intro a b f ha
    let z := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve J) _⦋1⦌) ▷ Δ[1] ≫ σ
    refine (congrArg (IsCoCartesianEdge _) (end_edgeSquare σ (ComposableArrows.mk₁ f) 0)).mp ?_
    have hz : z ≫ moduleOneProj k =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve J) _⦋1⦌) ▷ Δ[1] ≫ H := by
      rw [Category.assoc, hσ]
    refine isCoCartesianEdge_of_restrictionSquare z (fun i R S φ hφ => hflat f ha i φ ?_)
      (fun i R S φ hφ => hzero ((SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ f : (nerve J) _⦋1⦌)).app _
          (stdSimplex.obj₀Equiv.symm i)) φ ?_) ?_ ?_ ?_
    · rw [hφ, hz]
      exact end_edgeSquare H (ComposableArrows.mk₁ f) i
    · rw [hφ, hz]
      exact component_edgeSquare H (ComposableArrows.mk₁ f) i
    · refine (congrArg (IsCoCartesianEdge _) ((end_edgeSquare σ (ComposableArrows.mk₁ f) 1).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₁ (op ⦋1⦌)) _))).mpr ?_
      refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hM isPullback_moduleOneProj _).1
        ?_
      refine (congrArg (IsCoCartesianEdge _) ?_).mp
        (isCoCartesianEdge_sectionMap D (ComposableArrows.mk₁ f) (hbc f ha))
      exact ((NatTrans.comp_app_apply _ _ _ _).symm.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (isPullback_moduleOneProj.lift_fst _ _ _) _) _)).symm
    · exact (congrArg (SSet.IsCartesianEdge _)
        (component_edgeSquare σ (ComposableArrows.mk₁ f) 0)).mpr (hcart _)
    · exact (congrArg (SSet.IsCartesianEdge _)
        (component_edgeSquare σ (ComposableArrows.mk₁ f) 1)).mpr (hcart _)
  have hall : ∀ {a b : J} (f : a ⟶ b),
      IsCoCartesianEdge (moduleOneProj k) ((ι₀ ≫ σ).app _ (ComposableArrows.mk₁ f)) := by
    intro b c g
    obtain ⟨a, ha, ⟨f⟩⟩ := hP b
    have hface : ∀ i : Fin 3, (singleModules k : SSet.{u + 1}).δ i
        ((ι₀ ≫ σ).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
          (ι₀ ≫ σ).app (op ⦋1⦌) ((nerve J).δ i (ComposableArrows.mk₂ f g)) :=
      fun i => (SSet.δ_naturality_apply (ι₀ ≫ σ) i _).symm
    have h := IsCoCartesianEdge.second_of_triangle hq.1
      ((ι₀ ≫ σ).app (op ⦋2⦌) (ComposableArrows.mk₂ f g))
      (by rw [hface, nerve.δ₂_mk₂_eq]; exact hgood f ha)
      (by rw [hface, nerve.δ₁_mk₂_eq]; exact hgood (f ≫ g) ha)
    rwa [hface, nerve.δ₀_mk₂_eq] at h
  refine ⟨σ, hσ, hend, hcart, ?_, fun e => ?_⟩
  · rw [isPullback_moduleOneProj.w, ← Category.assoc σ (moduleOneProj k), hσ, comp_lift, comp_lift,
      Category.comp_id, comp_const, comp_const]
  · rw [← Category.assoc]
    refine (congrArg (IsCoCartesianEdge _) (NatTrans.comp_app_apply _ _ _ _).symm).mp
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hM isPullback_moduleOneProj _).2 ?_)
    refine (congrArg (fun e' : (nerve J) _⦋1⦌ => IsCoCartesianEdge (moduleOneProj k)
      ((ι₀ ≫ σ).app _ e')) ?_).mp (hall e.hom)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The pushed sheaf.**  Along a diagram of dg points with descent and a transformation from
its algebras to the algebras of a strict diagram of modules, a sheaf has as values the
restrictions of scalars of the modules. -/
theorem exists_pushedSheaf (Y : Prestack k) (L : nerve J ⟶ (Prestack.dgPoints Y : SSet.{u + 1}))
    (hd : MarkedPair.Descends (moduleFamilyProj k) (MarkedPair.baseAt
      (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) L)
    (D : J ⥤ DGModulePair k) (P : J → Prop) (hP : ∀ b, ∃ a, P a ∧ Nonempty (a ⟶ b))
    (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) (h₀ : ι₀ ≫ H = L ≫ Prestack.dgPoints.algebra Y)
    (h₁ : ι₁ ≫ H = CoherentNerve.nerveToCoherent ((D ⋙ toAlgebra k) ⋙ algebraConstantForms k))
    (hflat : ∀ {a b : J} (f : a ⟶ b), P a → ∀ (i : Fin 2)
      {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
      (algebraEdge φ).edge = (lift (𝟙 (nerve J)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        H).app (op ⦋1⦌) (ComposableArrows.mk₁ f) → CommDGAlgCat.IsFlatMap φ)
    (hzero : ∀ (j : (nerve J) _⦋0⦌) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (φ : R.1 ⟶ S.1), (algebraEdge φ).edge =
        SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H) →
          Function.Bijective (CommDGAlgCat.zeroHomologyMap φ))
    (hbc : ∀ {a b : J} (f : a ⟶ b), P a → DGModule.quasiIsomorphisms _
      (DGModule.baseChangeLift _ ((resolution k).map (D.map f)).map)) :
    ∃ (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
      (σ : nerve J ⊗ Δ[1] ⟶ (singleModules k : SSet.{u + 1})),
      σ ≫ moduleOneProj k = H ∧ ι₁ ≫ σ ≫ (singleModules k).ι = sectionMap D ∧
      (∀ j : (nerve J) _⦋0⦌, SSet.IsCartesianEdge (moduleOneProj k)
        (SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ σ))) ∧
      ∀ j : (nerve J) _⦋0⦌,
        ∃ e : Edge ((Prestack.evaluation Y (L.app _ j) ≫ (Mod _).ι).app _ F.1)
          ((ι₀ ≫ σ ≫ (singleModules k).ι).app _ j), IsInvertibleEdge e ∧
            (moduleFamilyProj k).app _ e.edge = (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0
              ((moduleFamilyProj k).app _ ((ι₀ ≫ σ ≫ (singleModules k).ι).app _ j)) := by
  obtain ⟨σ, hσ, hσ₁, hc, hσ₀, hσe⟩ := exists_pushedSection D P hP H h₁ hflat hzero hbc
  obtain ⟨F, hF⟩ := exists_sheaf_of_section Y L hd _
    (by simpa only [Category.assoc, h₀] using hσ₀) hσe
  exact ⟨F, σ, hσ, hσ₁, hc, hF⟩

end DGModulePair

end DerivedGeometry
