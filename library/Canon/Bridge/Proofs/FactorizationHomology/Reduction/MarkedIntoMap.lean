/-
Acting on the module is attaching at the marked point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftModule
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Action
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSiteLoop
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PointSiteUnits
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SiteIntoMap

/-!
# The half of a map of pairs at the marked point

Given a product and a unit of labelled discs read by coordinates at two planes and with the two
unit laws, the inclusion of the module at the marked plane carries the attachments of the module
to those at the marked point: associator, unitor and the inverse braiding.

* `FactorizationHomology.Bridge.exists_pointIntoIso`: at the site of the marked point.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve PrTensor
  PrTensor.PrOp.Fam
open scoped MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
  (hM : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E)

/-- The operations on discs at the planes of the reading. -/
abbrev planeDiscs : DiscOperations (markedReading 𝔾) := planeOperations h hG planesBraidPath

/-- The marked plane has a model with given coordinates at two planes, with the loop of the
module. -/
theorem exists_pointModel
    (dc : (planeObjIn hM).prod (planeObjIn hM) ⋙ (planeDiscs h hG).pair.value ≅ twoPlanesIn hM) :
    ∃ W : (pointSite h hG).Model (planeObjIn hM) (pointIn hM),
      (∀ a b : A.carrier, (W.mulIso a b).hom =
        ((markedReading 𝔾).app (planeDiscs h hG).mulMap).map (dc.hom.app (a, b)) ≫
          (planesMulIso hM).hom.app (a, b)) ∧
      ∀ (m : M.carrier) (a : A.carrier), Elements.move (W.attachF m a) (pointSite h hG).loopPath ≫
        Elements.lift ((pointIn hM).map (E.aut m a).inv) = W.attachF m a := by
  obtain ⟨c, hc⟩ := exists_pointCoord hM h hG
  exact ⟨pointModel hM h hG planesBraidPath dotAssocPath dotUnitPath dotLoopPath
      (γ := dotAssocPath.symm) forgetFam_dotAssocPath_symm (Path.Homotopic.refl _) c hc dc,
    fun _ _ => rfl, point_loop_eq hM⟩

/-- A disc and then no disc attached, in labels. -/
theorem pointLastNone_labels {x : (markedReading 𝔾).obj (pointSite h hG).base}
    {a : (markedReading 𝔾).obj (planeDiscs h hG).disc}
    {t : ((planeDiscs h hG).mul.obj a).obj (planeDiscs h hG).one ⟶ a}
    (ht : t = ((pointLastNone h hG).unitDisc a).hom) :
    ((pointSite h hG).assoc x a (planeDiscs h hG).one).hom ≫ ((pointSite h hG).act.map t).app x =
      ((pointSite h hG).unit (((pointSite h hG).act.obj a).obj x)).hom := by
  subst ht
  exact pointLastNone_triangle h hG x a

/-- No disc and then a disc attached, in labels. -/
theorem pointFirstNone_labels {x : (markedReading 𝔾).obj (pointSite h hG).base}
    {b : (markedReading 𝔾).obj (planeDiscs h hG).disc}
    {t : ((planeDiscs h hG).mul.obj (planeDiscs h hG).one).obj b ⟶ b}
    (ht : t = ((pointFirstNone h hG).unitDisc b).hom) :
    ((pointSite h hG).assoc x (planeDiscs h hG).one b).hom ≫ ((pointSite h hG).act.map t).app x =
      ((pointSite h hG).act.obj b).map ((pointSite h hG).unit x).hom := by
  subst ht
  exact pointFirstNone_triangle h hG x b

/-- Two equal pieces in a mapped composite. -/
theorem comp_three_eq {Q : Type*} [Category Q] {Q' : Type*} [Category Q'] {F : Q' ⥤ Q} {x y : Q'}
    {v z : Q} {g g' : x ⟶ y} {i i' : F.obj y ⟶ v} {r : v ⟶ z} {t : F.obj x ⟶ z} (hg : g = g')
    (hi : i = i') (ht : t = F.map g' ≫ i' ≫ r) : F.map g ≫ i ≫ r = t := by
  rw [hg, hi, ht]

/-- Two equal pieces in a composite with a mapped component. -/
theorem comp_three_eq' {Q : Type*} [Category Q] {Q' : Type*} [Category Q'] {Q'' : Type*}
    [Category Q''] {F : Q' ⥤ Q'' ⥤ Q} {x y : Q'} {c : Q''} {v z : Q} {g g' : x ⟶ y}
    {i i' : (F.obj y).obj c ⟶ v} {r : v ⟶ z} {t : (F.obj x).obj c ⟶ z} (hg : g = g')
    (hi : i = i') (ht : t = (F.map g').app c ≫ i' ≫ r) : (F.map g).app c ≫ i ≫ r = t := by
  rw [hg, hi, ht]

-- The objects of the site unfold to those of the model at every composite of the five equations.
set_option maxHeartbeats 800000 in
/-- **Acting is attaching at the marked point**, for a product and a unit of labels read by the
coordinates at two planes and with the two unit laws. -/
theorem exists_pointIntoIso {I : A.carrier ⥤ (markedReading 𝔾).obj (planeDiscs h hG).disc}
    (hI : planeObjIn hM = I) {J : (markedReading 𝔾).obj (planeDiscs h hG).disc ⥤ A.carrier}
    (e : J ⋙ I ≅ 𝟭 _)
    (p : ∀ a b : A.carrier,
      ((planeDiscs h hG).mul.obj (I.obj a)).obj (I.obj b) ≅ I.obj (a ⊗ b))
    (u : (planeDiscs h hG).one ≅ I.obj (𝟙_ A.carrier))
    (μ : ∀ a b : A.carrier,
      a ⊗ b ≅ J.obj (((planeDiscs h hG).mul.obj (I.obj a)).obj (I.obj b)))
    (ι : 𝟙_ A.carrier ≅ J.obj (planeDiscs h hG).one)
    (hp : ∀ a b : A.carrier, e.inv.app _ ≫ I.map (μ a b).inv = (p a b).hom)
    (hu : e.inv.app _ ≫ I.map ι.inv = u.hom)
    (hdc : ∃ dc : (planeObjIn hM).prod (planeObjIn hM) ⋙ (planeDiscs h hG).pair.value ≅
        twoPlanesIn hM,
      ∀ a b : A.carrier, ((markedReading 𝔾).app (planeDiscs h hG).mulMap).map (dc.hom.app (a, b)) ≫
          (planesMulIso hM).hom.app (a, b) ≍ (p a b).hom)
    (hright : ∀ a : A.carrier, ((pointLastNone h hG).unitDisc (I.obj a)).hom =
      ((planeDiscs h hG).mul.obj (I.obj a)).map u.hom ≫ (p a (𝟙_ A.carrier)).hom ≫
        I.map (ρ_ a).hom)
    (hleft : ∀ b : A.carrier, ((pointFirstNone h hG).unitDisc (I.obj b)).hom =
      ((planeDiscs h hG).mul.map u.hom).app (I.obj b) ≫ (p (𝟙_ A.carrier) b).hom ≫
        I.map (λ_ b).hom) :
    ∃ f : ∀ (m : M.carrier) (a : A.carrier),
        (pointIn hM).obj (m ⊙ᵣ a) ≅
          ((pointSite h hG).act.obj (I.obj a)).obj ((pointIn hM).obj m),
      (∀ {m m' : M.carrier} (g : m ⟶ m') (a : A.carrier),
        (pointIn hM).map (g ⊵ᵣ a) ≫ (f m' a).hom =
          (f m a).hom ≫ ((pointSite h hG).act.obj (I.obj a)).map ((pointIn hM).map g)) ∧
      (∀ (m : M.carrier) {a a' : A.carrier} (g : a ⟶ a'),
        (pointIn hM).map (m ⊴ᵣ g) ≫ (f m a').hom =
          (f m a).hom ≫ ((pointSite h hG).act.map (I.map g)).app ((pointIn hM).obj m)) ∧
      (∀ (m : M.carrier) (a b : A.carrier),
        (pointIn hM).map (αᵣ m a b).inv ≫ (f m (a ⊗ b)).hom ≫
            ((pointSite h hG).act.map (I.map (μ a b).hom)).app ((pointIn hM).obj m) =
          (f (m ⊙ᵣ a) b).hom ≫ ((pointSite h hG).act.obj (I.obj b)).map (f m a).hom ≫
            ((pointSite h hG).assoc ((pointIn hM).obj m) (I.obj a) (I.obj b)).hom ≫
              ((pointSite h hG).act.map (e.inv.app
                (((planeDiscs h hG).mul.obj (I.obj a)).obj (I.obj b)))).app
                  ((pointIn hM).obj m)) ∧
      (∀ m : M.carrier, (pointIn hM).map (ρᵣ[A.carrier] m).hom = (f m (𝟙_ A.carrier)).hom ≫
        ((pointSite h hG).act.map (I.map ι.hom)).app ((pointIn hM).obj m) ≫
          ((pointSite h hG).act.map (e.hom.app (planeDiscs h hG).one)).app ((pointIn hM).obj m) ≫
            ((pointSite h hG).unit ((pointIn hM).obj m)).hom) ∧
      ∀ (m : M.carrier) (a : A.carrier), (pointIn hM).map (E.aut m a).inv ≫ (f m a).hom =
        (f m a).hom ≫ ((pointSite h hG).loop ((pointIn hM).obj m) (I.obj a)).hom := by
  subst hI
  obtain ⟨dc, hdc⟩ := hdc
  obtain ⟨W, hW₀, hloop⟩ := exists_pointModel h hG hM dc
  have hW : ∀ a b : A.carrier, (W.mulIso a b).hom = e.inv.app _ ≫ (planeObjIn hM).map (μ a b).inv :=
    fun a b => ((hW₀ a b).trans (eq_of_heq (hdc a b))).trans (hp a b).symm
  have hr' := fun a => comp_three_eq (F := (planeDiscs h hG).mul.obj ((planeObjIn hM).obj a))
    hu ((hW a _).trans (hp a _)) (hright a)
  have hl' := fun b => comp_three_eq' (F := (planeDiscs h hG).mul)
    (c := (planeObjIn hM).obj b) hu ((hW _ b).trans (hp _ b)) (hleft b)
  exact W.exists_intoIso e μ ι hW
    (fun m a => pointLastNone_labels h hG (hr' a))
    (fun m b => pointFirstNone_labels h hG (hl' b))
    (l := fun m a => (E.aut m a).inv) hloop

end FactorizationHomology.Bridge

end
