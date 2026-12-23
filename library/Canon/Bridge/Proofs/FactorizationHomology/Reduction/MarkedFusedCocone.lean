/-
Cocones on first-marked families as cocones on unions of marked discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ImageLegs
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Choice
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusedIso

/-!
# Fused cocones

A cocone on the first-marked families over a surface with one mark, with legs of several
variables, gives one with actions of paths on the unions of marked discs over the surface.  A
functor out of the value at the surface which fills the second fills the first.

* `Bridge.coveredReading`: the reading on unions of marked discs.
* `Bridge.exists_fusedCocone`: the fused cocone.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor PrTensor PrTensor.PrOp.Fam MarkedPointSurface

variable {k : Type w} [Field k] (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)

/-- The reading of a map on marked surfaces on the unions of marked discs. -/
abbrev coveredReading :
    DiskFunctor.{w, w + 1} (C := CoveredSurface.{w + 1}) CoveredSurface.continuous_comp
      IsMarkedDiscs :=
  (markedReading 𝔾).comap coveredSingle continuous_coveredSingle_map fun _ _ => trivial

/-- The cocone of the value at a surface on the unions of marked discs over it. -/
abbrev coveredTaut (M : CoveredSurface.{w + 1}) :
    (coveredReading 𝔾).PathCocone M ((markedReading 𝔾).obj ⟨coveredSingle.obj M, trivial⟩) :=
  ((markedReading 𝔾).tautCocone ⟨coveredSingle.obj M, trivial⟩).comap coveredSingle
    continuous_coveredSingle_map fun _ _ => trivial

variable {𝔾} {T : Pr.{w, w, w + 1} k}
  {hId : ∀ X Y : coveringClass.{w + 1}.Wide, Continuous fun f : X ⟶ Y => (𝟭 _).map f}

/-- **The fused cocone**: it has legs of several variables, and a functor that fills it fills
the cocone on the first-marked families. -/
theorem exists_fusedCocone (h𝔾 : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) {M : CoveredSurface.{w + 1}}
    {q : M.marked.surface} (hq : M.marked.marks = {q})
    (G₀ : ((markedReading 𝔾).comap (hC := coveringClass.continuous_comp) (𝟭 _) hId
      (P := IsFirstMarkedFamily) fun _ _ => trivial).SliceCocone (coveredSingle.obj M)
        (PrOp.Fam.single T).total)
    (hleg : ∀ (X : {X : coveringClass.{w + 1}.Wide // IsFirstMarkedFamily X})
      (f : X.1 ⟶ coveredSingle.obj M),
      (∀ i, OperadicNerve.Fam.Hom.index f.1 i = some (0 : Fin 1)) →
        IsUnaryLeg 𝔾 T ⟨X.1, trivial⟩ (G₀.leg X f)) :
    ∃ H : (coveredReading 𝔾).PathCocone M (PrOp.Fam.single T).total,
      (∀ D f, IsUnaryLeg 𝔾 T (comapObj coveredSingle (fun _ _ => trivial) D)
        (H.cocone.leg D f)) ∧
      ∀ Φ : (markedReading 𝔾).obj ⟨coveredSingle.obj M, trivial⟩ ⥤ (PrOp.Fam.single T).total,
        Nonempty ((coveredTaut 𝔾 M).postcomp Φ ≅ H) →
          Nonempty (PathCocone.postcompCocone (PathCocone.comapCocone (𝟭 _) hId
            (fun _ _ => trivial)
              ((markedReading 𝔾).tautSliceCocone ⟨coveredSingle.obj M, trivial⟩)) Φ ≅ G₀) := by
  obtain ⟨G, e, hgood, hcell⟩ := exists_markedDescent h𝔾 hG M hId G₀ hleg
  have h₁ : ∀ D : {D : CoveredSurface.{w + 1} // IsMarkedDiscs D}, (D.1 ⟶ M) →
      IsOneMarkedDiscs D.1 := fun D f => isOneMarkedDiscs_of_hom D.2 f hq
  let S : (coveredReading 𝔾).SliceCocone M (PrOp.Fam.single T).total := G.ofForall h₁
  let H : (coveredReading 𝔾).PathCocone M (PrOp.Fam.single T).total :=
    ⟨S, (markedShrinkSystem (coveredReading 𝔾) M).pathAction S⟩
  refine ⟨H, fun D f => hgood ⟨D.1, h₁ D f⟩ f, fun Φ ⟨i⟩ => ?_⟩
  let src (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}) :
      {_X : coveringClass.{w + 1}.Wide // True} :=
    comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src K)
  let one (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}) :
      {_X : coveringClass.{w + 1}.Wide // True} := ⟨coveredSingle.obj K.1, trivial⟩
  let top : {_X : coveringClass.{w + 1}.Wide // True} := ⟨coveredSingle.obj M, trivial⟩
  let ε (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}) (f : K.1 ⟶ M) :
      ((markedReading 𝔾).map (src K) top).obj
          ⟨markedFusionSystem.fuse K ≫ coveredSingle.map f⟩ ⋙ Φ ≅
        G₀.leg (markedFusionSystem.src K) (markedFusionSystem.fuse K ≫ coveredSingle.map f) :=
    Functor.isoWhiskerRight ((markedReading 𝔾).mapComp (D := src K) (D' := one K) (D'' := top)
      (markedFusionSystem.fuse K) (coveredSingle.map f) _ rfl) Φ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (PathCocone.appIso i ⟨K.1, K.2.1⟩ f) ≪≫ e K f
  refine exists_iso_of_fused hq ε fun {K K'} a f' f w => NatTrans.ext (funext fun x => ?_)
  let y := (markedFusionSystem.fuseMap (markedReading 𝔾) (fun _ _ => trivial)
    (fun _ _ => trivial) K).obj x
  let sq := ((markedReading 𝔾).squareIso (X := src K) (X' := src K') (Y := one K) (Y' := one K')
    (markedFusionSystem.lift a) (markedFusionSystem.fuse K') (markedFusionSystem.fuse K)
    (coveredSingle.map a) (markedFusionSystem.lift_comp a)).app x
  have hwa : coveredSingle.map a ≫ coveredSingle.map f' = coveredSingle.map f :=
    (coveredSingle.map_comp a f').symm.trans (congrArg coveredSingle.map w)
  have A₁ := (markedReading 𝔾).mapComp_assoc (D₀ := src K) (D₁ := one K)
    (D₂ := one K') (D₃ := top) (markedFusionSystem.fuse K) (coveredSingle.map a)
    (coveredSingle.map f') _ (coveredSingle.map f)
    (markedFusionSystem.fuse K ≫ coveredSingle.map f) rfl hwa
    (by rw [Category.assoc, hwa]) rfl x
  have A₂ := (markedReading 𝔾).mapComp_assoc (D₀ := src K) (D₁ := src K')
    (D₂ := one K') (D₃ := top) (markedFusionSystem.lift a) (markedFusionSystem.fuse K')
    (coveredSingle.map f') _ (markedFusionSystem.fuse K' ≫ coveredSingle.map f')
    (markedFusionSystem.fuse K ≫ coveredSingle.map f)
    (markedFusionSystem.lift_comp a) rfl (by rw [Category.assoc, hwa])
    (markedFusionSystem.lift_comp_map w) x
  have hi := NatTrans.congr_app (i.hom.hom.comm (D := ⟨K.1, K.2.1⟩) (D' := ⟨K'.1, K'.2.1⟩)
    a f' f w) y
  have hn := (i.hom.hom.app ⟨K'.1, K'.2.1⟩ f').naturality sq.inv
  have hG₀ : (e K f).hom.app x ≫
      (G₀.cell (markedFusionSystem.lift a) _ _ (markedFusionSystem.lift_comp_map w)).hom.app x =
        (G.cell a f' f w).hom.app y ≫ (G.leg K' f').map sq.inv ≫ (e K' f').hom.app _ := by
    rw [hcell a f' f w x]
    have alg : ∀ {u₀ u₁ u₂ u₃ u₄ : (PrOp.Fam.single T).total} (e₀ : u₀ ⟶ u₁) (g : u₁ ⟶ u₂)
        (c : u₃ ≅ u₂) (d : u₃ ≅ u₄),
        e₀ ≫ g = (e₀ ≫ g ≫ c.inv ≫ d.hom) ≫ d.inv ≫ c.hom := fun e₀ g c d => by simp
    exact alg _ _ ((e K' f').app _) ((G.leg K' f').mapIso sq)
  have alg : ∀ {u₀ u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ w₀ : (PrOp.Fam.single T).total} (m₁ : u₀ ⟶ u₁)
      (iK : u₁ ⟶ u₂) (eK : u₂ ⟶ u₃) (gc : u₃ ⟶ u₄) (p₂ : u₁ ⟶ v₁) (r : v₁ ⟶ v₂) (iK' : v₂ ⟶ v₃)
      (eK' : v₃ ⟶ u₄) (cell : u₂ ⟶ u₅) (lm : u₅ ⟶ v₃) (jK : v₁ ⟶ u₅)
      (n₂ : u₀ ⟶ w₀) (n₃ : w₀ ⟶ v₂),
      eK ≫ gc = cell ≫ lm ≫ eK' → iK ≫ cell = (p₂ ≫ 𝟙 _) ≫ jK → r ≫ iK' = jK ≫ lm →
        m₁ ≫ p₂ ≫ r = n₂ ≫ n₃ →
          (m₁ ≫ 𝟙 _ ≫ iK ≫ eK) ≫ gc = (n₂ ≫ 𝟙 _) ≫ n₃ ≫ 𝟙 _ ≫ iK' ≫ eK' := by
    intro u₀ u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ w₀ m₁ iK eK gc p₂ r iK' eK' cell lm jK n₂ n₃ h₁ h₂ h₃ h₄
    simp only [Category.assoc, Category.id_comp, Category.comp_id] at *
    rw [h₁, reassoc_of% h₂, ← reassoc_of% h₃, reassoc_of% h₄]
  refine alg _ _ _ _ _ _ _ _ _ _ _ _ _ hG₀ hi hn ?_
  refine (congrArg (_ ≫ ·) (Φ.map_comp _ _).symm).trans ((Φ.map_comp _ _).symm.trans
    ((congrArg Φ.map ?_).trans (Φ.map_comp _ _)))
  have alg' : ∀ {u₀ u₁ u₂ u₃ v₁ : ((markedReading 𝔾).obj top : Type (w + 1))} (m : u₀ ⟶ v₁)
      (p : v₁ ⟶ u₁) (c : u₀ ⟶ u₂) (a₁ : u₂ ≅ u₁) (a₂ : u₂ ⟶ u₃) (r : u₁ ⟶ u₃),
      m ≫ p = c ≫ a₁.hom → r = a₁.inv ≫ a₂ → m ≫ p ≫ r = c ≫ a₂ := fun m p c a₁ a₂ r h h' => by
    rw [h', reassoc_of% h, Iso.hom_inv_id_assoc]
  refine (alg' _ _ _ (((markedReading 𝔾).map (one K') top).obj ⟨coveredSingle.map f'⟩ |>.mapIso
    (((markedReading 𝔾).mapComp (D := src K) (D' := one K) (D'' := one K')
      (markedFusionSystem.fuse K) (coveredSingle.map a) _ rfl).app x))
    (((markedReading 𝔾).map (one K') top).obj ⟨coveredSingle.map f'⟩ |>.map
      (((markedReading 𝔾).mapComp (D := src K) (D' := src K') (D'' := one K')
        (markedFusionSystem.lift a) (markedFusionSystem.fuse K') _
        (markedFusionSystem.lift_comp a)).hom.app x)) _ A₁.symm ?_).trans A₂
  exact Functor.map_comp _ _ _

end FactorizationHomology.Bridge

end
