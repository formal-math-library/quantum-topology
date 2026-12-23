/-
The left half of a map of pairs into the attachments at a puncture and a marked point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.TwistedLaws
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarBilinear
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.DiscLabelsAssoc
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LiftedTransfer
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDiscLabels
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OuterCoherence
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PlanesTriple
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureComparison
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureLabels
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureLift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureTwice
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SiteLeftMap

/-!
# A universal action as attaching at a puncture

The value at a punctured surface of a factorization homology of marked surfaces is a factorization
homology of the copy, so the universal looped action is equivalent to attaching at the puncture,
compatibly with associativity, the unit and the loop, the products of discs being read in the
labels of planes.

* `labelledPlanesMul`, `labelledPlanesOne`: the product and the unit of the plane in labels.
* `Puncture.exists_punctureLeftMap`: the left half of the map of pairs.
-/

universe w

open CategoryTheory Limits MonoidalCategory Topology InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology.Disk2Op PrTensor PrTensor.PrOp.Fam
open Canon (DiscEmbeddings PresentableLinearCategory)

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] Canon.MarkedInterval.BoundaryAction.monoidal

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  {eA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A}
  {K : PlaneCoordinates (unmarkedPart 𝔾) A.carrier} (η : K.one ≅ oneIncl eA)
  (N : StripMultiplication K)

/-- The category of the plane into the discs of the plane operations. -/
abbrev discIncl (eA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A) :
    A.carrier ⥤ (markedReading 𝔾).obj (planeOperations h hG planesBraidPath).disc :=
  oneIncl eA

/-- The product of planes in the labels of the category of the plane. -/
abbrev labelledPlanesMul (a b : A.carrier) :
    ((planeOperations h hG planesBraidPath).mul.obj ((oneIncl eA).obj a)).obj
      ((oneIncl eA).obj b) ≅ (oneIncl eA).obj (a ⊗ b) :=
  (planeOperations h hG planesBraidPath).relabelMul
    (markedLabelIso h hG planesBraidPath K ≪≫ η)
    ((markedLabels h hG planesBraidPath K).mulIso N)
    a b

/-- No plane in the labels of the category of the plane. -/
abbrev labelledPlanesOne :
    (planeOperations h hG planesBraidPath).one ≅ (oneIncl eA).obj (𝟙_ A.carrier) :=
  (markedLabels h hG planesBraidPath K).oneIso N ≪≫
    (markedLabelIso h hG planesBraidPath K ≪≫ η).app (𝟙_ A.carrier)

theorem labelledPlanesMul_eq {ℓ : A.carrier ⥤ (markedReading 𝔾).obj
      (planeOperations h hG planesBraidPath).disc}
    (hℓ : (markedLabels h hG planesBraidPath K).label = ℓ) {η' : ℓ ≅ discIncl h hG eA}
    (hη : η' ≍ markedLabelIso h hG planesBraidPath K ≪≫ η)
    {m : ∀ a b : A.carrier, ((planeOperations h hG planesBraidPath).mul.obj (ℓ.obj a)).obj
      (ℓ.obj b) ≅ ℓ.obj (a ⊗ b)}
    (hm : m ≍ (markedLabels h hG planesBraidPath K).mulIso N)
    {u : (planeOperations h hG planesBraidPath).one ≅ ℓ.obj (𝟙_ A.carrier)}
    (hu : u ≍ (markedLabels h hG planesBraidPath K).oneIso N) :
    (fun a b => (planeOperations h hG planesBraidPath).relabelMul η' m a b) =
        labelledPlanesMul h hG η N ∧
      u ≪≫ η'.app (𝟙_ A.carrier) = labelledPlanesOne h hG η N := by
  subst hℓ
  obtain rfl := eq_of_heq hη
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hu
  exact ⟨rfl, rfl⟩

namespace Puncture

variable [BraidedCategory A.carrier] [Canon.BalancedBraided A.carrier]
  (hS : N.HasCells (fun a b c => α_ a b c) (fun a => λ_ a) (fun a => ρ_ a) (fun a b => β_ a b)
    fun a => Canon.BalancedBraided.twist a)
  {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
  [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
  (hS₀ : S ≃ₜ M₀) {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'} (hc : Surface.IsPlaneBesidePuncture e j c)
  (hp : Surface.IsProperAtEnd c) {D : Pr.{w, w, w + 1} k}
  (eD : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single D)
  [(discIncl h hG eA).IsEquivalence]

include hS in
omit [BoundarylessManifold S.corners S] [BoundarylessManifold S'.corners S'] in
/-- The labels of planes at a puncture are associative and unital. -/
theorem labels_laws {ℓ : A.carrier ⥤ (markedReading 𝔾).obj
      (planeOperations h hG planesBraidPath).disc}
    (hℓ : (markedLabels h hG planesBraidPath K).label = ℓ)
    {m : ∀ a b : A.carrier, ((planeOperations h hG planesBraidPath).mul.obj (ℓ.obj a)).obj
      (ℓ.obj b) ≅ ℓ.obj (a ⊗ b)}
    (hm : m ≍ (markedLabels h hG planesBraidPath K).mulIso N)
    {u : (planeOperations h hG planesBraidPath).one ≅ ℓ.obj (𝟙_ A.carrier)}
    (hu : u ≍ (markedLabels h hG planesBraidPath K).oneIso N)
    (hr : Set.range ((Surface.forget false).map j) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ) :
    (∀ a b c : A.carrier,
      ((punctureThrice h hG hr).assocDisc (ℓ.obj a) (ℓ.obj b) (ℓ.obj c)).hom ≫
          ((planeOperations h hG planesBraidPath).mul.obj (ℓ.obj a)).map (m b c).hom ≫
            (m a (b ⊗ c)).hom =
        ((planeOperations h hG planesBraidPath).mul.map (m a b).hom).app (ℓ.obj c) ≫
          (m (a ⊗ b) c).hom ≫ ℓ.map (α_ a b c).hom) ∧
      ∀ a : A.carrier, ((punctureLastNone h hG hr).unitDisc (ℓ.obj a)).hom =
        ((planeOperations h hG planesBraidPath).mul.obj (ℓ.obj a)).map u.hom ≫
          (m a (𝟙_ A.carrier)).hom ≫ ℓ.map (ρ_ a).hom := by
  subst hℓ
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hu
  exact ⟨fun a b c => (markedLabels h hG planesBraidPath K).assoc_mulIso N
      (punctureThrice h hG hr) hS planesTripleHom planesTripleHom_fst
      (planesTripleHom_snd.trans (Category.comp_id _).symm)
      (fun t => (planesTripleHom_assoc t).trans (Category.comp_id _).symm) a b c,
    fun a => (markedLabels h hG planesBraidPath K).unitRight_eq N hS
      (punctureLastNone h hG hr).addOne_fst (punctureLastNone h hG hr).addOne_snd
      (punctureLastNone h hG hr).unitDiscPath
      (fun _ => (Category.id_comp _).trans (Category.comp_id _).symm) a⟩

-- Matching the labels of the two pairs of attachments unfolds both readings.
set_option maxHeartbeats 1000000 in
include hS hp in
/-- **The left half at a puncture**: the universal looped action is attaching at the puncture. -/
theorem exists_punctureLeftMap
    {ν : Canon.DiscCocone k A.carrier (asPresentable D).carrier (punctured (chartDisc hS₀ e))}
    (hν : ν.IsFactorizationHomology)
    (κ : DiscSystem.Comparison
      (N.toPlane.surfaceOps (singleEquiv eD : D.carrier ≌
          (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩)
        (smoothModel S' K.mem))
      (⟨ν.relabel, ν.fuse, ν.unit⟩ : DiscSystem.Ops (S := DiscSystem.disc
        (punctured (chartDisc hS₀ e))) ν.value)
      (copyMap hS₀ hc) (𝟭 _))
    {E₀ : PresentableLinearCategory.{w, w, w + 1} k} [HasCoequalizers E₀.carrier]
    {σ₀ : Canon.DiscCocone k A.carrier E₀.carrier (punctured (chartDisc hS₀ e))}
    (hσ₀ : σ₀.IsUniversal) (B : (chartDisc hS₀ e).punctureInterval.BoundaryAction σ₀)
    (L : Canon.LoopedAction B.act)
    (hL : ∀ {r : ℕ} (x : DiscEmbeddings (punctured (chartDisc hS₀ e)) r) (a : A.carrier)
      (X : Fin r → A.carrier),
      (L.loop a).hom.app (σ₀.value.obj x X) = (B.insertion.loopIso x a X).hom)
    {Gr : E₀.carrier ⥤ A.carrier} (adj : B.act.flip.obj σ₀.distinguished ⊣ Gr)
    [Gr.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair Gr]
    {N₀ : Type (w + 1)} [Category.{w} N₀] [MonoidalLeftAction A.carrier N₀]
    [Canon.BraidedModuleCategory A.carrier N₀] :
    ∃ (left : E₀.carrier ⥤ (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
      (out : ∀ (P : E₀.carrier) (a : A.carrier), left.obj ((B.act.obj a).obj P) ≅
        ((punctureAttachments h hG hc.1 eA).out.obj a).obj (left.obj P)),
      left.IsEquivalence ∧ Canon.IsCocontinuousLinear k (left ⋙ oneEval eD) ∧
      Nonempty ((left ⋙ oneEval eD).obj σ₀.distinguished ≅ ν.distinguished) ∧
      (∀ {P P' : E₀.carrier} (g : P ⟶ P') (a : A.carrier),
        left.map ((B.act.obj a).map g) ≫ (out P' a).hom =
          (out P a).hom ≫ ((punctureAttachments h hG hc.1 eA).out.obj a).map (left.map g)) ∧
      (∀ (P : E₀.carrier) {a a' : A.carrier} (f : a ⟶ a'),
        left.map ((B.act.map f).app P) ≫ (out P a').hom =
          (out P a).hom ≫ ((punctureAttachments h hG hc.1 eA).out.map f).app (left.obj P)) ∧
      (∀ (P : E₀.carrier) (a b : A.carrier),
        left.map ((moduleAttachments N₀ L).assocOut P a b).hom ≫ (out P (a ⊗ b)).hom ≫
            ((punctureAttachments h hG hc.1 eA).out.map
              (labelMulIso (attachmentPair (punctureSite h hG hc.1) (pointSite h hG))
                (discIncl h hG eA)
                (oneEval eA) (eqToIso (oneEval_comp_oneIncl eA))
                (labelledPlanesMul h hG η N) a b).hom).app (left.obj P) =
          (out ((B.act.obj a).obj P) b).hom ≫
            ((punctureAttachments h hG hc.1 eA).out.obj b).map (out P a).hom ≫
              ((punctureAttachments h hG hc.1 eA).assocOut (left.obj P) a b).hom) ∧
      (∀ P : E₀.carrier, left.map ((moduleAttachments N₀ L).unitOut P).hom =
        (out P (𝟙_ A.carrier)).hom ≫
          ((punctureAttachments h hG hc.1 eA).out.map
            (labelOneIso (attachmentPair (punctureSite h hG hc.1) (pointSite h hG))
                (discIncl h hG eA)
              (oneEval eA) (eqToIso (oneEval_comp_oneIncl eA))
              (labelledPlanesOne h hG η N)).hom).app (left.obj P) ≫
            ((punctureAttachments h hG hc.1 eA).unitOut (left.obj P)).hom) ∧
      ∀ (P : E₀.carrier) (a : A.carrier),
        left.map ((moduleAttachments N₀ L).loopOut P a).hom ≫ (out P a).hom =
          (out P a).hom ≫ ((punctureAttachments h hG hc.1 eA).loopOut (left.obj P) a).hom := by
  have hr := hc.1
  have hcj := hc.2
  have := isEquivalence_unmarkedPairing h hG S' K
  have := locallyCompactSpace_copy hS₀ hc
  let eM : D.carrier ≌ (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩ := singleEquiv eD
  let T := punctureMorphisms hr hp h hG K eM hcj
  let Bd : (collarElements K (h₀ := trivial) trivial eM c hp).Beside (smoothModel S' K.mem)
      (copyCollarLift hS₀ hc hp).join := collarBeside K trivial eM c hp
  let c' : (copyCollarLift hS₀ hc hp).LiftedIso
      (N.toPlane.surfaceOps eM (smoothModel S' K.mem))
      (collarAction K (h₀ := trivial) trivial eM c hp) :=
    DiscElements.Beside.liftedIso (D := collarElements K (h₀ := trivial) trivial eM c hp)
      (R := smoothModel S' K.mem) N.toPlane Bd
  have hF := isCocontinuousBilinear_collarAction h hG hr hp eD eA K η hcj
  obtain ⟨Φ, ω, ψ, hΦ, -, hμ, hl⟩ := exists_comparison hS₀ hc hp hσ₀ B
    (fun a => (L.loop a).hom)
    (fun a _ x X => hL x a X) hν (D := asPresentable D) hF (c'.toJoiningIso ν κ)
  let y₀ : TamePlanes S' 0 := ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  obtain ⟨δ, hδ⟩ := exists_tameLoop hc hp y₀
  let H := punctureTwice h hG hr hp hcj K eM (L := copyCollarLift hS₀ hc hp) Bd y₀ rfl
  let μ₂ := punctureMulBack h hG hr hp hcj K eM (L := copyCollarLift hS₀ hc hp) Bd y₀ rfl
  obtain ⟨Δ, hΔ, hh⟩ := exists_punctureTwice_assoc h hG hr hp hcj K eM
    (L := copyCollarLift hS₀ hc hp) Bd y₀ rfl (tameAssocPath y₀ c hp) fun _ => rfl
  obtain ⟨Δ', hΔ', hh'⟩ := exists_punctureTwice_loop h hG hr hp hcj K eM
    (L := copyCollarLift hS₀ hc hp) Bd y₀ rfl δ hδ
  have := isEquivalence_punctureCarry h hG hr hp eD K hcj
  let lab := markedLabels h hG planesBraidPath K
  let η' : T.labels ≅ discIncl h hG eA := markedLabelIso h hG planesBraidPath K ≪≫ η
  have : T.labels.IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ η'.symm ‹(discIncl h hG eA).IsEquivalence›
  have hm : ∀ a b : A.carrier,
      (H.mulIso (O := N.toPlane) a b μ₂).hom = (lab.mulIso N a b).hom :=
    fun a b => congrArg Iso.hom (H.mulIso_eq N (planesPairHom_mul.trans (Category.comp_id _).symm)
      lab.ofNone lab.ofNone_one μ₂
      (fun t => (punctureMulBack_apply h hG hr hp hcj K eM Bd y₀ rfl t).trans
        (Category.comp_id _).symm) a b)
  have hlab : lab.label = T.labels := rfl
  obtain ⟨hα, hρ⟩ := labels_laws h hG N hS hlab (m := lab.mulIso N) HEq.rfl
    (u := lab.oneIso N) HEq.rfl hr
  obtain ⟨eμ, eι⟩ := labelledPlanesMul_eq h hG η N hlab (η' := η') HEq.rfl
    (m := lab.mulIso N)
    HEq.rfl (u := lab.oneIso N) HEq.rfl
  let L' := copyCollarLift hS₀ hc hp
  let p := (δ.map ((copyMap hS₀ hc).toMap 2).continuous).cast
    (DiscSystem.JoinLift.LiftedIso.toMap_twice L' y₀).symm
    (DiscSystem.JoinLift.LiftedIso.toMap_twice L' y₀).symm
  let o := DiscSystem.JoinLift.LiftedIso.atValue (φ := copyMap hS₀ hc) ν κ ω y₀
  have htensor := fun a b => c'.tensor_at_value ν κ ψ ω y₀ a b (tameAssocPath y₀ c hp)
    (assocPath hS₀ hc hp) (copyMap_tameAssocPath hc hp y₀) (hμ a b)
  have hloop := fun a b => c'.loop_at_value ν κ ψ ω y₀ a b δ p (fun _ => rfl)
    (hl (fun t => (δ t).planes) hδ p (fun t => copyMap_toMap hS₀ hc (δ t)) a b)
  have (a : A.carrier) : PreservesColimitsOfShape WalkingParallelPair (B.act.obj a) :=
    have := (B.colinear.cocontinuousLinear_left a).preservesColimits
    have := preservesSmallestColimits_of_preservesColimits (B.act.obj a)
    inferInstance
  obtain ⟨h₁, h₂, h₃⟩ := H.leftIso_comm (T := T) (I := discIncl h hG eA) (O := N.toPlane)
    (Φ₀ := Φ.functor) ψ η' L
    (N₀ := N₀) adj o (oneEval eA) (eqToIso (oneEval_comp_oneIncl eA)) (pointSite h hG) μ₂
    (lab.mulIso N) hm (lab.oneIso N) (punctureThrice h hG hr) (punctureThrice_homotopic h hG hr) hα
    (punctureLastNone h hG hr) (punctureLastNone_homotopic h hG hr) hρ (tameAssocPath y₀ c hp)
    htensor (punctureHalvesBack h hG hr hp hcj K eM (L := copyCollarLift hS₀ hc hp) Bd y₀ rfl)
    (punctureHalvesBack_fst h hG hr hp hcj K eM Bd y₀ rfl)
    (punctureHalvesBack_snd h hG hr hp hcj K eM Bd y₀ rfl) Δ hΔ hh δ hloop Δ' hΔ' hh'
  let i : (Φ.functor ⋙ T.carry) ⋙ oneEval eD ≅ Φ.functor :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ.functor
      (Functor.isoWhiskerRight (punctureCarryIso h hG hr hp eD K hcj) (oneEval eD) ≪≫
        eqToIso (oneIncl_comp_oneEval eD)) ≪≫ Φ.functor.rightUnitor
  rw [← eμ, ← eι]
  refine ⟨Φ.functor ⋙ T.carry, T.leftIso ψ η',
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hΦ
      (isEquivalence_punctureCarry h hG hr hp eD K hcj),
    isCocontinuousLinear_of_iso i.symm ⟨Φ.additive, Φ.linear, Φ.preservesColimits⟩,
    ⟨i.app _ ≪≫ ω⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun g a => T.leftIso_natural ψ η' g a
  · exact fun P _ _ f => T.leftIso_natural_disc ψ η' P f
  · exact h₁
  · exact h₂
  · exact h₃

end Puncture

end FactorizationHomology.Bridge

end
