import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.CompactValues
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ConeExactness
import Canon.Bridge.Proofs.InfinityCat.FreeSections.ConeLocality
import Canon.Bridge.Proofs.InfinityCat.FreeSections.LegDescent

/-!
# Arrows of sections are local along a cone of smooth points

On a cone of smooth points over a category filled up by the semisimplices, with a faithfully flat
first leg and pushouts of homology rings in degree zero, the maps out of supported values descend.
So arrows between coCartesian sections of the fibrewise Ind-completion of the supported coherent
modules are local along the base of the cone.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2.

## Main results

* `DerivedGeometry.Prestack.isLocalAlong_sectionArrows_of_cone`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open CategoryTheory.Limits (pullback)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.FreeSections
open InfinityCat.ConeIndex (start finish base leg toCone finishMap)
open DerivedGeometry.SupportConditions (sectionMap)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  (hN : IsConicalSupportCondition Y N)
  (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
    (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
  (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
    (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
      Function.Bijective (DG.tangentClassMap φ))
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
  [Quasicategory (smoothPoints Y : SSet.{u + 1})]
  {B : Type (u + 1)} [Category.{0} B]
  {c : cylinderCone (nerve B : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1})}
  (Δ' : SemiSimplexCategory ⥤ B) [Δ'.Full] [Δ'.Faithful]
  (hΔ : ∀ b, ∃ n : ℕ, Δ'.obj ⦋n⦌ₛ = b) (hfinB : ∀ (n : ℕ) d, Finite (Δ'.obj ⦋n⦌ₛ ⟶ d))
  (v : ∀ n : ℕ, Δ'.obj ⦋0⦌ₛ ⟶ Δ'.obj ⦋n⦌ₛ)
  (hv : ∀ (n : ℕ) (i : Fin (n + 2)),
    v (n + 1) ≫ Δ'.map (SemiSimplexCategory.semiFace i.succ) = v (n + 2))
  (hv₁ : Δ'.map (SemiSimplexCategory.semiFace (1 : Fin 2)) = v 1)
  (hface : ∀ (n : ℕ) (i : Fin (n + 2)),
    Δ'.map (SemiSimplexCategory.semiFace (0 : Fin (n + 2))) ≫
        Δ'.map (SemiSimplexCategory.semiFace i.succ) =
      Δ'.map (SemiSimplexCategory.semiFace i) ≫
        Δ'.map (SemiSimplexCategory.semiFace (0 : Fin (n + 1 + 2))))

include hN hnoeth hfin hrel hi hΔ hfinB hv hv₁ hface in
/-- **Arrows between coCartesian sections are local along the cone.** -/
theorem isLocalAlong_sectionArrows_of_cone
    (hpush : ∀ (n : ℕ) (φ₁ : (levelAlgebra (toCone B ≫ c) (start (Δ'.obj ⦋0⦌ₛ))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (Δ'.obj ⦋0⦌ₛ))).1)
      (φ₂ : (levelAlgebra (toCone B ≫ c) (start (Δ'.obj ⦋0⦌ₛ))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (Δ'.obj ⦋n⦌ₛ))).1)
      (ψ₁ : (levelAlgebra (toCone B ≫ c) (finish (Δ'.obj ⦋0⦌ₛ))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (Δ'.obj ⦋n + 1⦌ₛ))).1)
      (ψ₂ : (levelAlgebra (toCone B ≫ c) (finish (Δ'.obj ⦋n⦌ₛ))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (Δ'.obj ⦋n + 1⦌ₛ))).1),
      (algebraEdge φ₁).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk (leg (𝟙 (Δ'.obj ⦋0⦌ₛ)))).edge) →
      (algebraEdge φ₂).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk (leg (v n))).edge) →
      (algebraEdge ψ₁).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk (base (v (n + 1)))).edge) →
      (algebraEdge ψ₂).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk
          (base (Δ'.map (SemiSimplexCategory.semiFace (0 : Fin (n + 2)))))).edge) →
      IsPushout (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₁))
        (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₂))
        (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ₁))
        (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ₂)))
    (hff : ∀ φ : (levelAlgebra (toCone B ≫ c) (start (Δ'.obj ⦋0⦌ₛ))).1 ⟶
        (levelAlgebra (toCone B ≫ c) (finish (Δ'.obj ⦋0⦌ₛ))).1,
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _
        ((toCone B ≫ c).app _ (nerve.edgeMk (leg (𝟙 (Δ'.obj ⦋0⦌ₛ)))).edge) →
      (CommDGAlgCat.zeroHomologyMap φ).toRingHom.FaithfullyFlat)
    (A A' : (smoothPoints Y : SSet.{u + 1}) ⟶ Z) (hA : A ≫ q = 𝟙 _) (hA' : A' ≫ q = 𝟙 _)
    (hAc : ∀ e, IsCoCartesianEdge q (A.app _ e)) (hA'c : ∀ e, IsCoCartesianEdge q (A'.app _ e)) :
    IsLocalAlong (Over.homMk (cylinderCone.base _) rfl :
        Over.mk (cylinderCone.base _ ≫ c) ⟶ Over.mk c)
      (Over.mk (sectionArrows.proj q A A')) := by
  have hst : ∀ y, IsStableCategory
      (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) :=
    fun y => have := hnoeth y; isStableCategory_supportedModulesFibre
  have hsmall := exists_small_equivalence_supportedModules Y N
  have hex : ∀ {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge s t), ∃ F,
      IsAssociatedFunctor (supportedModulesProj Y N) f F ∧ SSet.IsRightExact F := fun f =>
    let ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.1 f
    ⟨F, hF, isRightExact_supportedModulesTransport hN hnoeth hfin hrel hF⟩
  have hq := hi.2.1
  have := hq.1
  have hq' : ∀ y, IsStableCategory (InfinityCat.fibre q y : SSet.{u + 1}) := fun y =>
    (hi.isStableCategory_isPresentable_fibre hst hsmall y).1
  have hfib : ∀ y, ∃ _ : (InfinityCat.fibre q y : SSet.{u + 1}).Quasicategory,
      InfinityCat.IsPresentable.{u} (InfinityCat.fibre q y : SSet.{u + 1}) := fun y =>
    (hi.isStableCategory_isPresentable_fibre hst hsmall y).2
  have hF : ∀ (s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge s t)
      (T : (InfinityCat.fibre q s : SSet.{u + 1}) ⟶ InfinityCat.fibre q t),
      IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{u} T :=
    fun s t f T hT => hi.preservesSmallColimits_transport hst hsmall hex hT
  let K := cylinderCone (nerve B : SSet.{u + 1})
  let e : B ⥤ ConeIndex B := Prod.sectL B (⟨1⟩ : ULift.{u + 1} (Fin 2))
  have hφ : finishMap B ≫ toCone B = cylinderCone.base _ := ConeIndex.finishMap_comp_toCone B
  let j := finishMap B ≫ toCone B ≫ c
  have hj : cylinderCone.base _ ≫ c = j :=
    (congrArg (· ≫ c) hφ.symm).trans (Category.assoc _ _ _)
  obtain ⟨u, w, hu, huw, hval, hcoc, hsec⟩ :=
    exists_restriction_sectionsIn_along hq j (cylinderCone.base _) c hj
  let k₀ := (toCone B).app (op ⦋0⦌) (nerveEquiv.symm (start (Δ'.obj ⦋0⦌ₛ)))
  have hk : leftAnodyne (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K) :=
    (congrArg (fun z : K _⦋0⦌ => leftAnodyne (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))
      (ConeIndex.toCone_start (Δ'.obj ⦋0⦌ₛ))).mpr (cylinderCone.leftAnodyne_const_apex _)
  refine isLocalAlong_sectionArrows_of_bijective hq hfib hF j hq' _ c k₀ hk hu huw hj hval
    (generatesUnderFilteredColimits_range_of_isIndCompletion (hi.2.2.2.1.choose_spec _)) ?_
    A A' hA hA' hAc hA'c
  intro x z z' hz hz' hzz
  have hXc : ∀ (t : (coCartesianSections q (fst K (Δ[0] : SSet.{u + 1}) ≫ c) :
      SSet.{u + 1}) _⦋0⦌) f,
      IsCoCartesianEdge q (((homVertexEquiv K Z).symm t.1.1).app (op ⦋1⦌) f) := fun t f =>
    (vertex_mem_fullSubcomplex_iff _).1 t.2.2 f
  -- the value at the apex is supported
  have hx₀ : ∃ b, Nonempty (nerveSectionObj (sectionAlong (q := q) (toCone B) c x)
      (sectionAlong_comp (toCone B) c x) (start (Δ'.obj ⦋0⦌ₛ)) ≅ HomotopyCategory.mk
        ((fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) b)) := by
    obtain ⟨b, rfl⟩ := hz
    obtain ⟨I⟩ := hzz
    refine ⟨b, ⟨eqToIso (congrArg (HomotopyCategory.mk (V := (truncation 2).obj
      (InfinityCat.fibre q (c.app _ k₀) : SSet.{u + 1}))) (Subtype.ext ?_)) ≪≫ I.symm⟩⟩
    exact ((coCartesianSectionsEval_app_eq q c k₀ x).symm.trans hz'.symm)
  have hne : ∀ a : B, Nonempty (Δ'.obj ⦋0⦌ₛ ⟶ a) := fun a => by
    obtain ⟨n, rfl⟩ := hΔ a
    exact ⟨v n⟩
  refine bijective_map_of_exact_sectionMap hq hfib hF hq' (φ := finishMap B) (e := e)
    ConeIndex.finishMap_app_vertex (fun θ => ConeIndex.finishMap_app_edge θ) (toCone B) c Δ' hΔ
    hfinB (leg (𝟙 (Δ'.obj ⦋0⦌ₛ))) hk w (fun b => ?_) hcoc (fun t => ?_) x (fun _ => hXc x _)
    (fun t => exact_sectionMap_of_cone hN hnoeth hfin hrel hi (homVertexEquiv_symm_comp_eq q c x)
      (homVertexEquiv_symm_comp_eq q c t) (hXc x) (hXc t) (fun n : ℕ => Δ'.obj ⦋n⦌ₛ) v
      (fun n i => Δ'.map (SemiSimplexCategory.semiFace i)) hface hv hv₁ hne hpush hff hx₀)
  · exact (hval b).trans (congrArg (fun f : nerve B ⟶ K =>
      coCartesianSectionsEval q (fst K Δ[0] ≫ c) (f.app _ (nerveEquiv.symm b))) hφ.symm)
  · exact (hsec t).trans ((congrArg (· ≫ (homVertexEquiv K Z).symm t.1.1) hφ.symm).trans
      (Category.assoc _ _ _))

end DerivedGeometry.Prestack

end
