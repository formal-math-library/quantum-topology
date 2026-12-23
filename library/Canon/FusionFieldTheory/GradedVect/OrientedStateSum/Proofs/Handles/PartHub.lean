/-
The hub of a part of a target is cartesian on edges in the hub of the target.
-/
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetCartesian
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Part
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLabels

/-!
# The hub of a part

A part of a target has all cells whose edges lie in a set of classes.  Where it contains the unit,
its arrows at the units contain every cell whose vertices they contain, so their 1-morphisms
between two marks are those of the target, though their marks are only those of the part.  So the
closed cells of a diagram equivalent to the part are, in the hub of a model of the target,
cartesian on edges.

## Main results

* `FusionFieldTheory.Handles.isCartesianOnEdges_partHub`: **the part in the target.**
* `FusionFieldTheory.Handles.isCartesianOnEdges_hubLabel`: **the closed cells in a model.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open FusionFieldTheory.Dualizable (EdgeClasses HasEdgesIn hasEdgesIn_of_cover edgeIndex)

noncomputable section

namespace FusionFieldTheory.Handles

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidal A)
  (hD : IsSymmetricMonoidal D) {F₀ : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F₀ m K z)

/-- The arrows at the units of the part in those of the target. -/
abbrev partHub (ι : D ⟶ A) : relHom (D.map (SegalGamma.unitHom (1 : ℕ))) ⟶
    relHom (A.map (SegalGamma.unitHom (1 : ℕ))) :=
  relHomMap (ι.app (0 : ℕ)) (ι.app (1 : ℕ)) (ι.naturality _)

/-- The square of the ends of the part in those of the target. -/
theorem partHub_ends (ι : D ⟶ A) :
    ((curryMap (D.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌) ⊗ₘ
        (curryMap (D.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌)) ≫
      ((curryMap (ι.app (1 : ℕ))).app (op ⦋0⦌) ⊗ₘ (curryMap (ι.app (1 : ℕ))).app (op ⦋0⦌)) =
    ((curryMap (ι.app (0 : ℕ))).app (op ⦋0⦌) ⊗ₘ (curryMap (ι.app (0 : ℕ))).app (op ⦋0⦌)) ≫
      ((curryMap (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌) ⊗ₘ
        (curryMap (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌)) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← NatTrans.comp_app,
    ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp,
    ι.naturality (SegalGamma.unitHom (1 : ℕ))]

include hι in
/-- It is an inclusion of components. -/
theorem isComponentInclusion_partHub_app (M : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion ((partHub ι).app M) :=
  (hι _ _).1.hoPullback_map ((hι _ _).1.tensorHom (hι _ _).1) ((hι _ _).1.tensorHom (hι _ _).1)
    (NatTrans.congr_app (ends_comp_tensorHom (ι.app ((1 : ℕ) : SegalGamma))) M)
    (NatTrans.congr_app (partHub_ends ι) M)

include hA hD hι in
/-- Every point of the unit is in the part. -/
theorem mem_range_unit (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (x : ((A.obj (0 : ℕ)).obj K) _⦋0⦌) :
    x ∈ Set.range (((ι.app (0 : ℕ)).app K).app (op ⦋0⦌)) := by
  obtain ⟨c, -⟩ := (hD.isWeakEquivalence_toUnit_obj_zero K).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective c
  refine ((hι _ K).1.mem_range_of_π₀_eq (x := x) (y := ((ι.app _).app K).app _ d) ?_).2 ⟨d, rfl⟩
  exact (hA.isWeakEquivalence_toUnit_obj_zero K).bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ _).trans ((congrArg SSet.π₀.mk (Subsingleton.elim (α := PUnit) _ _)).trans
      (SSet.mapπ₀_mk _ _).symm))

include hA hD hι in
/-- **A cell of the arrows at the units whose vertices lie in the part lies in it**, so the part
is cartesian on edges in the target. -/
theorem isCartesianOnEdges_partHub
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) :
    IsCartesianOnEdges (HigherCat.Bridge.cellsMap 1 (partHub ι)) := by
  refine isCartesianOnEdges_of_componentInclusion
    (fun s a => isComponentInclusion_partHub_app hι _)
    (fun s a => kanComplex_relHom_obj _ (fun K => kA _ K) (fun K => kA _ K) _)
    fun b w hw => ?_
  obtain ⟨r, hr⟩ := hw
  let u := A.map (SegalGamma.unitHom (1 : ℕ))
  let K : Fin 2 → SimplexCategory := (cellIndexFunctor 1 2).obj (⦋1⦌, b.unop)
  let X := A.obj ((1 : ℕ) : SegalGamma)
  let x : (X.obj (op ((consFunctor 2).obj (⦋1⦌, K)))) _⦋0⦌ :=
    ((hoPullbackFunctor.fst _ _ : relHom u ⟶ X.curry _⦋1⦌).app (op K)).app (op ⦋0⦌) w
  have hx : x ∈ Set.range (((ι.app ((1 : ℕ) : SegalGamma)).app
      (op ((consFunctor 2).obj (⦋1⦌, K)))).app (op ⦋0⦌)) := by
    refine ((hι _ _).2 _).2 (hasEdgesIn_of_cover x fun v => ?_)
    let j : ⦋0⦌ ⟶ ⦋1⦌ := v 1
    let q : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (j.toOrderHom 0)
    let L : Fin 2 → SimplexCategory := (cellIndexFunctor 1 2).obj (⦋0⦌, b.unop)
    let g : L ⟶ K := (cellIndexFunctor 1 2).map ((q, 𝟙 b.unop) : (⦋0⦌, b.unop) ⟶ (⦋1⦌, b.unop))
    refine ⟨(consFunctor 2).obj (⦋1⦌, L), (consFunctor 2).map ((𝟙 ⦋1⦌, g) :
      (⦋1⦌, L) ⟶ (⦋1⦌, K)), ((hι _ _).2 _).1 ?_, fun i => match i with
        | ⟨0, _⟩ => v 0
        | ⟨1, _⟩ => (𝟙 ⦋0⦌ : edgeIndex 1 ⟶ (consFunctor 2).obj (⦋1⦌, L) 1)
        | ⟨2, _⟩ => v 2, ?_⟩
    · let rj := r (j.toOrderHom 0)
      refine ⟨((hoPullbackFunctor.fst _ _ : relHom (D.map (SegalGamma.unitHom (1 : ℕ))) ⟶
        (D.obj ((1 : ℕ) : SegalGamma)).curry _⦋1⦌).app (op L)).app (op ⦋0⦌) rj, ?_⟩
      have e₁ := congrFun hr (j.toOrderHom 0)
      have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (show partHub ι ≫ hoPullbackFunctor.fst _ _ = hoPullbackFunctor.fst _ _ ≫
          (curryMap (ι.app ((1 : ℕ) : SegalGamma))).app (op ⦋1⦌) from
            hoPullbackFunctor.map_fst _ _ _ _ _) (op L)) (op ⦋0⦌)) rj
      refine e₂.symm.trans ?_
      refine (congrArg (((hoPullbackFunctor.fst _ _ : relHom u ⟶ X.curry _⦋1⦌).app (op L)).app
        (op ⦋0⦌)) e₁).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        ((hoPullbackFunctor.fst _ _ : relHom u ⟶ X.curry _⦋1⦌).naturality g.op) (op ⦋0⦌)) w
    · funext i
      fin_cases i
      · exact Category.comp_id (v 0)
      · exact (Category.id_comp q).trans (SimplexCategory.eq_const_of_zero j).symm
      · exact Category.comp_id (v 2)
  obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback
    (iX := ((curryMap (ι.app ((1 : ℕ) : SegalGamma))).app (op ⦋1⦌)).app (op K))
    (hι _ _).1 ((hι _ _).1.tensorHom (hι _ _).1) ((hι _ _).1.tensorHom (hι _ _).1)
    (NatTrans.congr_app (ends_comp_tensorHom (ι.app ((1 : ℕ) : SegalGamma))) (op K))
    (NatTrans.congr_app (partHub_ends ι) (op K))
    (SSet.yonedaEquiv.symm w)
    (fun t => by
      erw [symm_comp_eq_const]
      exact (const_app_vertex _ t).symm ▸ hx)
    (fun t => by
      erw [symm_comp_eq_const]
      rw [const_app_vertex]
      obtain ⟨a₁, h₁⟩ := mem_range_unit hA hD hι _ (((hoPullback.snd _ _).app (op ⦋0⦌) w).1)
      obtain ⟨a₂, h₂⟩ := mem_range_unit hA hD hι _ (((hoPullback.snd _ _).app (op ⦋0⦌) w).2)
      exact ⟨(a₁, a₂), Prod.ext h₁ h₂⟩)
  exact ⟨SSet.yonedaEquiv ψ, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))⟩

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z) (y : ((CosliceTwo.stepCells Z 0 ⦋1⦌).obj
    (op (zeroIndex 2))) _⦋0⦌)
  {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K))
  {Φ : D ⟶ Bridge.ofGammaSpace Z} (hΦ : ∀ m K, IsWeakEquivalence ((Φ.app m).app K))
  {θ : A ⟶ F} (hθ : ∀ m K, IsWeakEquivalence ((θ.app m).app K))
  (ω : Bridge.ofGammaSpace Z ⟶ F) (hω : Φ ≫ ω = ι ≫ θ)

include hA hD hι hZ hZ' kF hΦ hθ hω in
/-- **The closed cells of a diagram equivalent to the part are cartesian on edges in the hub of a
model of the target.** -/
theorem isCartesianOnEdges_hubLabel :
    IsCartesianOnEdges (CosliceTwo.hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
      (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _))) := by
  have kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K) := fun m K => (hA.1 m).1.kanComplex_obj 0 K.unop
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K => (hD.1 m).1.kanComplex_obj 0 K.unop
  have kZ : ∀ m M, SSet.KanComplex (((Bridge.ofGammaSpace Z).obj m).obj M) := fun m M ↦
    ((Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).1.1 m).1.kanComplex_obj 0 M.unop
  have hs := CosliceTwo.isSegalSpace_stepSpace_closedSteps (Z := Z) 1
    (CosliceTwo.unitStep y 1) hZ
  let u := fun (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) => B.map (SegalGamma.unitHom (1 : ℕ))
  have k : ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3),
      (∀ m K, SSet.KanComplex ((B.obj m).obj K)) → ∀ s a,
        SSet.KanComplex ((((relHom (u B)).cells 1).obj s).obj a) :=
    fun B kB s a => kanComplex_relHom_obj _ (fun K => kB _ K) (fun K => kB _ K) _
  have e : relHomMap (ι.app (0 : ℕ)) (ι.app (1 : ℕ)) (ι.naturality (SegalGamma.unitHom (1 : ℕ))) ≫
      relHomMap (θ.app (0 : ℕ)) (θ.app (1 : ℕ)) (θ.naturality _) =
      relHomMap (Φ.app (0 : ℕ)) (Φ.app (1 : ℕ)) (Φ.naturality _) ≫
        relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _) := by
    rw [← relHomMap_comp, ← relHomMap_comp]
    exact relHomMap_congr _ (NatTrans.congr_app hω _).symm (NatTrans.congr_app hω _).symm
  have hω' := (isCartesianOnEdges_iff_of_square
    (χ := HigherCat.Bridge.cellsMap 1 (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))
    (p := HigherCat.Bridge.cellsMap 1 (relHomMap (Φ.app (0 : ℕ)) (Φ.app (1 : ℕ)) (Φ.naturality _)))
    (q := HigherCat.Bridge.cellsMap 1 (relHomMap (θ.app (0 : ℕ)) (θ.app (1 : ℕ)) (θ.naturality _)))
    (congrArg (HigherCat.Bridge.cellsMap 1) e)
    (fun s a => isWeakEquivalence_relHomMap_app _ _ (Φ.naturality (SegalGamma.unitHom (1 : ℕ)))
      (kD _) (kD _) (kZ _) (kZ _) (hΦ _) (hΦ _) _)
    (fun s a => isWeakEquivalence_relHomMap_app _ _ (θ.naturality (SegalGamma.unitHom (1 : ℕ)))
      (kA _) (kA _) (kF _) (kF _) (hθ _) (hθ _) _)
    (k A kA) (k D kD) (k F kF) (k _ kZ)).1 (isCartesianOnEdges_partHub hA hD hι kA)
  exact (isCartesianOnEdges_iff_of_square (p := CosliceTwo.hubLabel 1 y) (q := 𝟙 _)
    (Category.comp_id _) (CosliceTwo.isWeakEquivalence_hubLabel y hZ hZ')
    (fun _ _ => isWeakEquivalence_id _) (k F kF) (fun s a => (hs.1 s).kanComplex_obj a)
    (k F kF) (k _ kZ)).2 hω'

end FusionFieldTheory.Handles
