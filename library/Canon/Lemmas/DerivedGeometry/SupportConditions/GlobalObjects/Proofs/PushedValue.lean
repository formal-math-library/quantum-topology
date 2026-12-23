import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.PairSimplices
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.Proofs.PushSection

/-!
# The values of a pushed section

A pushed section starts, at each index, with a Cartesian edge into the resolved module of the
strict diagram.  So its value there is a semifree resolution of the restriction of scalars of that
module along the map of algebras of the transformation.

## Main results

* `DerivedGeometry.SemifreePair.exists_resolution_of_isCartesianEdge`: Cartesian edges into pairs.
* `DerivedGeometry.DGModulePair.exists_resolution_pushedValue`: values of pushed sections.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A pair gives the vertex of its one module. -/
theorem SemifreePair.toFamily_app_mk₀ (X : SemifreePair k) :
    (SemifreePair.toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ X) = tupleVertex X.tuple :=
  congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- Pairs with one vertex are equal. -/
theorem SemifreePair.eq_of_toFamily_app_mk₀ {X Y : SemifreePair k}
    (h : (SemifreePair.toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
      (SemifreePair.toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ Y)) : X = Y := by
  rw [SemifreePair.toFamily_app_mk₀, SemifreePair.toFamily_app_mk₀] at h
  have h' : X.tuple = Y.tuple := congrArg tupleOf h
  obtain ⟨A, M⟩ := X
  obtain ⟨B, N⟩ := Y
  obtain ⟨rfl, h₂⟩ : A = B ∧ HEq (fun _ : Fin 1 => M) (fun _ : Fin 1 => N) :=
    ⟨congrArg SemifreeTuple.alg h', (SemifreeTuple.mk.inj h').2.2⟩
  obtain rfl := congrFun (eq_of_heq h₂) 0
  rfl

variable [Algebra ℚ k]

/-- **A Cartesian edge into the vertex of a pair starts at a resolution of its restriction of
scalars.** -/
theorem SemifreePair.exists_resolution_of_isCartesianEdge {Y : SemifreePair k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ Y.alg.1}
    {g : (singleModules k : SSet.{u + 1}) _⦋1⦌} (hg : SSet.IsCartesianEdge (moduleOneProj k) g)
    (hφ : (moduleOneProj k).app _ g = (algebraEdge φ).edge)
    (hY : ((singleModules k : SSet.{u + 1}).δ 0 g).1 =
      (SemifreePair.toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ Y)) :
    ∃ (X : SemifreeModule R.1.obj)
      (q : X.toDGModule ⟶ Y.module.toDGModule.restrictScalars φ.hom),
      DGModule.quasiIsomorphisms R.1.obj q ∧
        ((singleModules k : SSet.{u + 1}).δ 1 g).1 = tupleVertex (oneTuple R X) := by
  obtain ⟨X, Y', f, rfl⟩ := SemifreePair.exists_edgeOne_eq g
  have hend : ∀ j : Fin 2, ((singleModules k : SSet.{u + 1}).δ j (SemifreePair.edgeOne f)).1 =
      (SemifreePair.toFamily k).app (op ⦋0⦌)
        ((nerve (SemifreePair k)).δ j (ComposableArrows.mk₁ f)) := fun j =>
    (congrArg Subtype.val (SSet.δ_naturality_apply (SemifreePair.toSingle k) j _).symm).trans rfl
  have h₀ : (nerve (SemifreePair k)).δ 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ Y' :=
    ComposableArrows.ext₀ rfl
  have h₁ : (nerve (SemifreePair k)).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ X :=
    ComposableArrows.ext₀ rfl
  rw [hend, h₀] at hY
  obtain rfl := SemifreePair.eq_of_toFamily_app_mk₀ hY
  have he : (algebraEdge (SemifreePair.algMap f)).edge = (algebraEdge φ).edge :=
    (SemifreePair.toAlgebra_edge f).symm.trans hφ
  obtain ⟨S, M⟩ := X
  obtain rfl : S = R := eq_of_algebraVertex_eq ((algebraEdge (SemifreePair.algMap f)).src_eq.symm.trans
    ((congrArg ((DGAlgebra k).δ 1) he).trans (algebraEdge φ).src_eq))
  obtain rfl := eq_of_algebraEdge_eq he
  refine ⟨M, DGModuleOver.Hom.map f, (SemifreePair.isCartesianEdge_edgeOne_iff f).1 hg, ?_⟩
  rw [hend, h₁, SemifreePair.toFamily_app_mk₀]

namespace DGModulePair

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]

/-- **The value of a pushed section is a resolution of the restricted module.** -/
theorem exists_resolution_pushedValue (D : J ⥤ DGModulePair k) {H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k}
    {σ : nerve J ⊗ Δ[1] ⟶ (singleModules k : SSet.{u + 1})} (hσ : σ ≫ moduleOneProj k = H)
    (hσ₁ : ι₁ ≫ σ ≫ (singleModules k).ι = sectionMap D) (j : J)
    (hc : SSet.IsCartesianEdge (moduleOneProj k)
      (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j : (nerve J) _⦋0⦌)) (𝟙 Δ[1]) ≫ σ)))
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ (D.obj j).alg.1}
    (hφ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j : (nerve J) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge φ).edge) :
    ∃ (X : SemifreeModule R.1.obj)
      (q : X.toDGModule ⟶ (D.obj j).module.restrictScalars φ.hom),
      DGModule.quasiIsomorphisms R.1.obj q ∧
        (ι₀ ≫ σ ≫ (singleModules k).ι).app (op ⦋0⦌) (nerveEquiv.symm j) =
          tupleVertex (oneTuple R X) := by
  let g := SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j : (nerve J) _⦋0⦌)) (𝟙 Δ[1]) ≫ σ)
  have hg : (moduleOneProj k).app _ g = (algebraEdge φ).edge := by
    rw [← hφ, ← hσ, ← Category.assoc, SSet.yonedaEquiv_comp]
  have hδ : ∀ i : Fin 2, ((singleModules k : SSet.{u + 1}).δ i g).1 =
      ((lift (SSet.const (nerveEquiv.symm j : (nerve J) _⦋0⦌)) (𝟙 Δ[1]) ≫ σ ≫ (singleModules k).ι).app _
        (stdSimplex.obj₀Equiv.symm (Fin.succAbove i 0))) := by
    intro i
    rw [← Category.assoc, NatTrans.comp_app_apply]
    refine congrArg Subtype.val ?_
    show (singleModules k : SSet.{u + 1}).δ i ((lift _ _ ≫ σ).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
    rw [← SSet.δ_naturality_apply]
    refine congrArg ((lift _ _ ≫ σ).app _) (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases i <;> fin_cases l <;> rfl
  have h₀ : ((singleModules k : SSet.{u + 1}).δ 0 g).1 =
      (sectionMap D).app (op ⦋0⦌) (nerveEquiv.symm j) := by
    rw [hδ, ← hσ₁]
    exact congrArg ((σ ≫ (singleModules k).ι).app (op ⦋0⦌))
      (Prod.ext (by rfl) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have h₁ : ((singleModules k : SSet.{u + 1}).δ 1 g).1 =
      (ι₀ ≫ σ ≫ (singleModules k).ι).app (op ⦋0⦌) (nerveEquiv.symm j) := by
    rw [hδ]
    exact congrArg ((σ ≫ (singleModules k).ι).app (op ⦋0⦌))
      (Prod.ext (by rfl) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  obtain ⟨X, q, hq, hX⟩ := SemifreePair.exists_resolution_of_isCartesianEdge
    (Y := (resolution k).obj (D.obj j)) hc hg (h₀.trans (congrArg
      ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  let r : ((resolution k).obj (D.obj j)).module.toDGModule ⟶ (D.obj j).module :=
    (DGModuleOver.resolutionMap (D.obj j).toDGModuleOver).map
  refine ⟨X, q ≫ DGModule.restrictHom φ.hom r,
    (DGModule.quasiIsomorphisms R.1.obj).comp_mem _ _ hq ?_, h₁.symm.trans hX⟩
  exact DGModule.quasiIsomorphisms_restrictHom φ.hom
    (DGModuleOver.isAcyclicSurjection_resolutionMap (D.obj j).toDGModuleOver).quasiIsomorphisms

end DGModulePair

end DerivedGeometry
