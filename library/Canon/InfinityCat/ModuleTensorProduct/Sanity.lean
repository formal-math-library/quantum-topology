import Canon.FurtherTheory.RelativeTensor
import Canon.InfinityCat.ModuleTensorProduct
import Canon.InfinityCat.PresentablyMonoidal.Sanity
import Canon.Lemmas.Checks.InfinityCat.RestrictedModuleFunctors
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.FurtherTheory.RelativeTensor.ZeroFactor
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.BiCocontinuousTruthValues
import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.InfinityCat.BilinearDomain.EdgesIntoZero
import Canon.Lemmas.InfinityCat.BilinearDomain.PointTarget
import Canon.Lemmas.InfinityCat.BilinearDomain.Segal
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CocontinuousYoneda
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.CommutativeModuleEquivalence
import Canon.Lemmas.InfinityCat.CommutativeModules.Product
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.InfinityCat.ConstantTruthSection
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.InitialValuedFunctors
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OrderedMonoidZeroSection
import Canon.Lemmas.InfinityCat.PointModule
import Canon.Lemmas.InfinityCat.ProductWithOrder
import Canon.Lemmas.InfinityCat.RelativeTensor.BarIso
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TrivialDelta
import Canon.Lemmas.FurtherNotions.ModuleFunctors.IdealPart
import Canon.Lemmas.FurtherNotions.ModuleFunctors.LeftModules
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.LinearEquivalence
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Products
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Tensor
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Underlying
import Canon.Lemmas.FurtherNotions.ModuleUnit.Unique
import Canon.Lemmas.FurtherNotions.ModuleUnit.UnitEquivalence
import Canon.Lemmas.FurtherNotions.ModuleUnit.UnitTensor
import Canon.Lemmas.FurtherNotions.SelfModule.EquivalentModules
import Canon.Lemmas.FurtherNotions.SelfModule.Presentable
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Tests of bilinear functors and tensor products of modules

A pair of objects of two modules has one set and one image in the algebra: a point sent to the first
marked point acts on the first of them only.  For two infinity-categories tensored over a monoidal
one, read by the cuts of intervals, the pairs are their fibre product.  Over the intervals the
bilinear domain is the two-sided bar construction, and a linear functor of pairs is bilinear exactly
when the functor that it gives on this is balanced and preserves colimits in each variable.

For preorders with trivial action a map of nerves gives a linear functor exactly when it preserves
colimits, and a functor of two variables gives a bilinear functor exactly when it preserves them in
each variable: conjunction does, the first projection does not.  A section that does not keep the
coCartesian edges is neither linear nor bilinear, and neither is a functor that does not commute
with the maps to the algebra.  Modules over a symmetric monoidal infinity-category are left tensored
over it, and linear functors are the linear ones of these.  The product of subsets of a ring is
bilinear; intersecting them with an ideal is only lax linear, and makes the product lax bilinear.
With values in an infinity-category the bilinear functors are those of the two-sided bar
construction that are balanced; the balanced value of a bilinear functor of pairs is one.

The algebra is a unit of the tensor product, for instance rational vector spaces over themselves,
and the product with zero is zero.  Tensor products are universal and unique, and they are the
relative tensor products among infinity-categories with small colimits.  For the truth values with
conjunction as modules over themselves the zero pairing is bilinear and is not universal, as it does
not tell the identity from the zero functor.  Over the truth values with disjunction, which are not
presentably symmetric monoidal, there are no tensor products.
-/

namespace InfinityCat.ModuleTensorProductSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open ProductWithOrder

local instance : MulLeftMono PUnit.{1} := ⟨fun _ _ _ _ => le_rfl⟩

variable {V N M T : SSet.{u}} (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
  (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V) (sT : T ⟶ NMarked.{u} Unit) (rT : T ⟶ V)

/-! ### The bilinear domain -/

/-- A simplex of the bilinear domain is a simplex of the sets with two marked points with a
simplex of each module over its image with the other marked point forgotten, the two having one
image in the algebra. -/
theorem existsUnique_simplex (Δ : SimplexCategoryᵒᵖ) (x : N.obj Δ) (y : M.obj Δ)
    (c : (NMarked.{u} (Fin 2)).obj Δ)
    (hx : sN.app Δ x = (NMarked.relabel NMarked.keepFst).app Δ c)
    (hy : sM.app Δ y = (NMarked.relabel NMarked.keepSnd).app Δ c)
    (hr : rN.app Δ x = rM.app Δ y) :
    ∃! z : (modulePairs sN rN sM rM).obj Δ,
      (bilinearDomain.fstVar sN rN sM rM).app Δ z = x ∧
        (bilinearDomain.sndVar sN rN sM rM).app Δ z = y ∧
        (bilinearDomain.toBase sN rN sM rM).app Δ z = c := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback sN (NMarked.relabel NMarked.keepFst)) x c hx
  obtain ⟨b, hb₁, hb₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback sM (NMarked.relabel NMarked.keepSnd)) y c hy
  have hab : (overIndex sN rN (NMarked.relabel NMarked.keepFst)).app Δ a =
      (overIndex sM rM (NMarked.relabel NMarked.keepSnd)).app Δ b :=
    Prod.ext ((congrArg (rN.app Δ) ha₁).trans (hr.trans (congrArg (rM.app Δ) hb₁).symm))
      (ha₂.trans hb₂.symm)
  obtain ⟨z, hz₁, hz₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (overIndex sN rN (NMarked.relabel NMarked.keepFst))
    (overIndex sM rM (NMarked.relabel NMarked.keepSnd))) a b hab
  refine ⟨z, ⟨(congrArg _ hz₁).trans ha₁, (congrArg _ hz₂).trans hb₁,
    (congrArg _ hz₁).trans ha₂⟩, fun z' h => ?_⟩
  refine app_ext_of_isPullback (IsPullback.of_hasPullback
    (overIndex sN rN (NMarked.relabel NMarked.keepFst))
    (overIndex sM rM (NMarked.relabel NMarked.keepSnd))) ?_ ?_
  · rw [hz₁]
    exact app_ext_of_isPullback (IsPullback.of_hasPullback sN _) (h.1.trans ha₁.symm)
      (h.2.2.trans ha₂.symm)
  · rw [hz₂]
    refine app_ext_of_isPullback (IsPullback.of_hasPullback sM _) (h.2.1.trans hb₁.symm) ?_
    exact ((congrArg (fun φ => φ.app Δ z') (bilinearDomain.toBase_eq sN rN sM rM)).symm.trans
      h.2.2).trans hb₂.symm

/-- The two objects of a pair have the same image in the algebra. -/
theorem app_fstVar_eq (Δ : SimplexCategoryᵒᵖ) (z : (modulePairs sN rN sM rM).obj Δ) :
    rN.app Δ ((bilinearDomain.fstVar sN rN sM rM).app Δ z) =
      rM.app Δ ((bilinearDomain.sndVar sN rN sM rM).app Δ z) :=
  (congrArg (fun φ => φ.app Δ z) (bilinearDomain.sndVar_comp_algebra sN rN sM rM)).symm

/-- The edge from one point to none that sends the point to `a`. -/
abbrev pointTo {ι : Type} (a : MarkedPos ι 0) : (NMarked.{u} ι) _⦋1⦌ :=
  ComposableArrows.mk₁ (fun _ => a : MarkedFin.of.{u} (ι := ι) 1 ⟶ MarkedFin.of 0)

/-- Of two modules that are points over the sets, a point sent to the first marked point acts on
the first and is forgotten on the second, one sent to the second the reverse, and both act on the
target of a bilinear functor. -/
theorem acts_on_its_variable :
    (∃ z, (bilinearDomain.fstVar (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
          NMarked.collapse).app (op ⦋1⦌) z = pointTo (.marked ()) ∧
        (bilinearDomain.sndVar (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
          NMarked.collapse).app (op ⦋1⦌) z = pointTo .base ∧
        (bilinearDomain.toBase (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
          NMarked.collapse).app (op ⦋1⦌) z = pointTo (.marked 0) ∧
        (NMarked.relabel NMarked.keepBoth).app (op ⦋1⦌)
          (pointTo (.marked (0 : Fin 2))) = pointTo.{u} (.marked ())) ∧
      ∃ z, (bilinearDomain.fstVar (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
          NMarked.collapse).app (op ⦋1⦌) z = pointTo .base ∧
        (bilinearDomain.sndVar (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
          NMarked.collapse).app (op ⦋1⦌) z = pointTo (.marked ()) ∧
        (bilinearDomain.toBase (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
          NMarked.collapse).app (op ⦋1⦌) z = pointTo (.marked 1) ∧
        (NMarked.relabel NMarked.keepBoth).app (op ⦋1⦌)
          (pointTo (.marked (1 : Fin 2))) = pointTo.{u} (.marked ()) := by
  have key : ∀ (φ : Fin 2 → Option Unit) (a : Fin 2) (b : MarkedPos Unit 0),
      (φ a).map Sum.inl = b → (NMarked.relabel φ).app (op ⦋1⦌) (pointTo (.marked a)) =
        pointTo.{u} b := fun φ a b h =>
    (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ (funext fun _ => h))
  have hc : ∀ (φ ψ : Fin 2 → Option Unit) (e : (NMarked.{u} (Fin 2)) _⦋1⦌),
      NMarked.collapse.app _ ((NMarked.relabel φ).app _ e) =
        NMarked.collapse.app _ ((NMarked.relabel ψ).app _ e) := fun φ ψ e =>
    (congrArg (fun F => F.app (op ⦋1⦌) e) (NMarked.relabel_comp_collapse φ)).trans
      (congrArg (fun F => F.app (op ⦋1⦌) e) (NMarked.relabel_comp_collapse ψ)).symm
  constructor
  · obtain ⟨z, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_simplex (𝟙 (NMarked.{u} Unit)) NMarked.collapse
      (𝟙 _) NMarked.collapse (op ⦋1⦌) _ _ (pointTo (.marked 0)) rfl rfl (hc _ _ _)
    exact ⟨z, h₁.trans (key _ 0 _ rfl), h₂.trans (key _ 0 _ rfl), h₃, key _ 0 _ rfl⟩
  · obtain ⟨z, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_simplex (𝟙 (NMarked.{u} Unit)) NMarked.collapse
      (𝟙 _) NMarked.collapse (op ⦋1⦌) _ _ (pointTo (.marked 1)) rfl rfl (hc _ _ _)
    exact ⟨z, h₁.trans (key _ 1 _ rfl), h₂.trans (key _ 1 _ rfl), h₃, key _ 1 _ rfl⟩

/-- Take two modules that are points over the sets.  A point that is sent to the marked point `i`
*acts by* `a` on the first variable and by `b` on the second if it goes to these there; it always
acts on the target of a bilinear functor. -/
def ActsBy (i : Fin 2) (a b : MarkedPos Unit 0) : Prop :=
  ∃ z, (bilinearDomain.fstVar (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
        NMarked.collapse).app (op ⦋1⦌) z = pointTo a ∧
    (bilinearDomain.sndVar (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
        NMarked.collapse).app (op ⦋1⦌) z = pointTo b ∧
    (bilinearDomain.toBase (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
        NMarked.collapse).app (op ⦋1⦌) z = pointTo (.marked i) ∧
    (NMarked.relabel NMarked.keepBoth).app (op ⦋1⦌) (pointTo (.marked i)) = pointTo.{u} (.marked ())

/-- In short: a point acts on one variable and is forgotten on the other. -/
theorem actsBy_one_variable : ActsBy.{u} 0 (.marked ()) .base ∧ ActsBy.{u} 1 .base (.marked ()) :=
  acts_on_its_variable

/-- The edge of intervals from one step to none that keeps the end `i` of the step. -/
abbrev endOfStep (i : Fin 2) : (NDelta.{u} 1) _⦋1⦌ :=
  (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).edge

/-- In a module acted on from the left a step after the end that is kept goes to the marked point
and one before it to the base point; in one acted on from the right it is the reverse. -/
theorem cut_endOfStep (i : Fin 2) :
    NMarked.cut.app _ (endOfStep.{u} i) = pointTo (if i = 0 then .marked () else .base) ∧
      NMarked.cutFirst.app _ (endOfStep.{u} i) = pointTo (if i = 0 then .base else .marked ()) := by
  let f : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌ :=
    fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  have hf : ∀ c, MarkedFin.cutPos f c = if i = 0 then .marked () else .base := fun c => by
    rw [MarkedFin.cutPos]
    split
    · rename_i d _
      exact (d 0).elim0
    · fin_cases i
      · exact if_pos (Fin.zero_le _)
      · exact if_neg (not_le.2 (Fin.castSucc_lt_last _))
  constructor
  · exact (nerveMap_app_mk₁ MarkedFin.cut f.op).trans
      (congrArg ComposableArrows.mk₁ (funext fun c => hf _))
  · refine (nerveMap_app_mk₁ (MarkedFin.cut ⋙ MarkedFin.markBase ⋙ MarkedFin.relabel _) f.op).trans
      (congrArg ComposableArrows.mk₁ (funext fun c => ?_))
    refine (congrArg (fun x => (MarkedPos.markBase x).relabel NMarked.keepFst) (hf _)).trans ?_
    fin_cases i <;> rfl

/-- In the two-sided bar construction a step before the image of a map of intervals acts on the
object of the first module and is forgotten on that of the second; one after it does the reverse. -/
theorem step_acts_on_its_side {z : (bilinearDomain sN rN sM rM) _⦋1⦌} :
    ((pullback.fst _ _ ≫ pullback.snd _ _ : bilinearDomain sN rN sM rM ⟶ NDelta.{u} 1).app _ z =
        endOfStep 1 →
      ((pullback.fst _ _ ≫ pullback.fst _ _ : bilinearDomain sN rN sM rM ⟶ N) ≫ sN).app _ z =
          pointTo (.marked ()) ∧
        ((pullback.snd _ _ ≫ pullback.fst _ _ : bilinearDomain sN rN sM rM ⟶ M) ≫ sM).app _ z =
          pointTo .base) ∧
    ((pullback.fst _ _ ≫ pullback.snd _ _ : bilinearDomain sN rN sM rM ⟶ NDelta.{u} 1).app _ z =
        endOfStep 0 →
      ((pullback.fst _ _ ≫ pullback.fst _ _ : bilinearDomain sN rN sM rM ⟶ N) ≫ sN).app _ z =
          pointTo .base ∧
        ((pullback.snd _ _ ≫ pullback.fst _ _ : bilinearDomain sN rN sM rM ⟶ M) ≫ sM).app _ z =
          pointTo (.marked ())) := by
  have h₁ : (pullback.fst _ _ ≫ pullback.fst _ _ : bilinearDomain sN rN sM rM ⟶ N) ≫ sN =
      (pullback.fst _ _ ≫ pullback.snd _ _) ≫ NMarked.cutFirst := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  have h₂ : (pullback.snd _ _ ≫ pullback.fst _ _ : bilinearDomain sN rN sM rM ⟶ M) ≫ sM =
      (pullback.fst _ _ ≫ pullback.snd _ _) ≫ NMarked.cut := by
    have := congrArg (· ≫ snd _ _) (pullback.condition :
      pullback.fst (overIndex sN rN NMarked.cutFirst) (overIndex sM rM NMarked.cut) ≫ _ = _)
    simp only [Category.assoc, overIndex_snd] at this
    rw [Category.assoc, pullback.condition, ← reassoc_of% this, Category.assoc]
  rw [h₁, h₂]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · exact (congrArg (NMarked.cutFirst.app _) h).trans (cut_endOfStep 1).2
  · exact (congrArg (NMarked.cut.app _) h).trans (cut_endOfStep 1).1
  · exact (congrArg (NMarked.cutFirst.app _) h).trans (cut_endOfStep 0).2
  · exact (congrArg (NMarked.cut.app _) h).trans (cut_endOfStep 0).1

/-- An edge of the two-sided bar construction over one that has a single step *acts by* `a` on the
object of the first module and by `b` on that of the second if the step goes to these there. -/
def StepActsBy (z : (bilinearDomain sN rN sM rM) _⦋1⦌) (a b : MarkedPos Unit 0) : Prop :=
  (bilinearDomain.fstVar sN rN sM rM .intervals ≫ sN).app _ z = pointTo a ∧
    (bilinearDomain.sndVar sN rN sM rM .intervals ≫ sM).app _ z = pointTo b

/-- In short: a step acts on the object at its side. -/
theorem stepActsBy {z : (bilinearDomain sN rN sM rM) _⦋1⦌} :
    ((bilinearDomain.toBase sN rN sM rM .intervals).app _ z = endOfStep 1 →
        StepActsBy sN rN sM rM z (.marked ()) .base) ∧
      ((bilinearDomain.toBase sN rN sM rM .intervals).app _ z = endOfStep 0 →
        StepActsBy sN rN sM rM z .base (.marked ())) :=
  step_acts_on_its_side sN rN sM rM

/-- A point of a set with two marked points is determined by its images when one of them is
forgotten. -/
theorem eq_of_relabel_eq {n : ℕ} {x y : MarkedPos (Fin 2) n}
    (h₀ : x.relabel NMarked.keepFst = y.relabel NMarked.keepFst)
    (h₁ : x.relabel NMarked.keepSnd = y.relabel NMarked.keepSnd) : x = y := by
  rcases x with _ | i | k <;> rcases y with _ | j | l <;> (try fin_cases i) <;>
    (try fin_cases j) <;> simp_all [MarkedPos.relabel, NMarked.keepFst, NMarked.keepSnd]

/-- A functor to the sets with two marked points is determined by those in which one of the points
is forgotten. -/
theorem functor_eq_of_relabel_eq {J : Type} [Category.{0} J] {F G : J ⥤ MarkedFin.{u} (Fin 2)}
    (h₀ : F ⋙ MarkedFin.relabel NMarked.keepFst = G ⋙ MarkedFin.relabel NMarked.keepFst)
    (h₁ : F ⋙ MarkedFin.relabel NMarked.keepSnd = G ⋙ MarkedFin.relabel NMarked.keepSnd) :
    F = G := by
  obtain ⟨Fo, Fm, hF, hF'⟩ := F
  obtain ⟨Go, Gm, hG, hG'⟩ := G
  obtain rfl : Fo = Go := funext fun j => congrArg (fun H => H.obj j) h₀
  obtain rfl : @Fm = @Gm := by
    funext j k a
    have a₀ := congr_arg_heq (fun H : J ⥤ MarkedFin.{u} Unit => H.map a) h₀
    have a₁ := congr_arg_heq (fun H : J ⥤ MarkedFin.{u} Unit => H.map a) h₁
    exact funext fun i => eq_of_relabel_eq (congrFun (eq_of_heq a₀) i) (congrFun (eq_of_heq a₁) i)
  rfl

/-- A chain of sets with two marked points is determined by the two chains in which one of the
points is forgotten. -/
theorem twoPoints_hom_ext {X : SSet.{u}} {f g : X ⟶ NMarked.{u} (Fin 2)}
    (h₀ : f ≫ NMarked.relabel NMarked.keepFst = g ≫ NMarked.relabel NMarked.keepFst)
    (h₁ : f ≫ NMarked.relabel NMarked.keepSnd = g ≫ NMarked.relabel NMarked.keepSnd) : f = g := by
  ext Δ x
  exact functor_eq_of_relabel_eq (congrArg (fun φ => φ.app Δ x) h₀)
    (congrArg (fun φ => φ.app Δ x) h₁)

/-- **The terms of the bar construction.**  Over `n` points a pair of objects of two modules is a
family of `n` objects of the algebra, an object of the first module and one of the second. -/
theorem exists_isEquivalence_fibre {q : V ⟶ NFin.{u}} (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) (n : ℕ) :
    ∃ (F : (fibre sN (NMarked.pt n) : SSet.{u}) ⟶ fibre sN (NMarked.pt 0))
      (G : (fibre sM (NMarked.pt n) : SSet.{u}) ⟶ fibre sM (NMarked.pt 0)),
      IsAssociatedFunctor sN (NMarked.forgetEdge Unit n) F ∧
        IsAssociatedFunctor sM (NMarked.forgetEdge Unit n) G ∧
          IsEquivalence (lift
            (fibreMapOver NMarked.collapse (bilinearDomain.toAlgebra sN rN sM rM)
              (bilinearDomain.toAlgebra_comp hN.comp_eq) (NMarked.pt n))
            (lift (bilinearDomain.fstFibre sN rN sM rM n ≫ F)
              (bilinearDomain.sndFibre sN rN sM rM n ≫ G))) := by
  obtain ⟨F, hF, hFe⟩ := hN.segal n
  obtain ⟨G, hG, hGe⟩ := hM.segal n
  have := hN.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have := quasicategory_fibre sN (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre sM (NMarked.pt.{u} (ι := Unit) 0)
  exact ⟨F, G, hF, hG, bilinearDomain.isEquivalence_fibre n hN.comp_eq hM hFe hGe⟩

/-- **The fibre product of two tensored infinity-categories.**  Let `a : N ⟶ V` and `b : M ⟶ V` be
infinity-categories over a monoidal infinity-category `p : V ⟶ N(Δᵒᵖ)`, which acts on the first
from the right and on the second from the left.  Read over the marked sets by the cuts of intervals,
they have the bilinear domain `N ×_V M`. -/
theorem isPullback_tensored (p : V ⟶ NDelta.{u} 1) (a : N ⟶ V) (b : M ⟶ V) :
    IsPullback
      (bilinearDomain.fstVar (a ≫ p ≫ NMarked.cutFirst) a (b ≫ p ≫ NMarked.cut) b)
      (bilinearDomain.sndVar _ _ _ _) a b := by
  refine IsPullback.mk' (bilinearDomain.sndVar_comp_algebra _ _ _ _).symm (fun T φ ψ h₁ h₂ => ?_)
    fun T f g h => ⟨bilinearDomain.pair f g (f ≫ a ≫ p ≫ NMarked.cutBetween) ?_ ?_ h,
      bilinearDomain.pair_fstVar, bilinearDomain.pair_sndVar⟩
  · refine bilinearDomain.hom_ext h₁ h₂ (twoPoints_hom_ext ?_ ?_)
    · simp only [Category.assoc, ← bilinearDomain.fstVar_comp, reassoc_of% h₁]
    · simp only [Category.assoc, ← bilinearDomain.sndVar_comp, reassoc_of% h₂]
  · simp only [Category.assoc, NMarked.cutFirst]
  · simp only [Category.assoc, FurtherNotions.NMarked.cutBetween_comp_relabel_keepSnd, reassoc_of% h]

/-! ### Linear functors -/

/-- The identity of a module is a colimit-preserving linear functor. -/
theorem isCocontinuousModuleFunctor_id :
    IsCocontinuousModuleFunctor.{w} sN rN sN rN (𝟙 N) := by
  refine ⟨Category.id_comp _, Category.id_comp _, fun e he => he, ?_⟩
  have h : fibreMap (𝟙 N) (Category.id_comp sN) (NMarked.pt 0) = 𝟙 _ := by
    rw [← cancel_mono (fibre sN (NMarked.pt 0)).ι]
    simp [fibreMap]
  rw [h]
  exact TruthPair.preservesSmallColimits_id _

/-- The map of two modules with trivial action given by a map of preorders. -/
noncomputable abbrev alongMap {P Q : Type} [Preorder P] [Preorder Q] (g : nerve P ⟶ nerve Q) :
    nerve P ⊗ NMarked.{0} Unit ⟶ nerve Q ⊗ NMarked.{0} Unit :=
  lift (fst _ _ ≫ g) (snd _ _)

/-- A map of nerves of preorders carries an edge that goes back to one that goes back. -/
theorem app_le_of_le {P Q : Type} [Preorder P] [Preorder Q] (g : nerve P ⟶ nerve Q)
    {a : (nerve P) _⦋1⦌}
    (h : nerveEquiv ((nerve P).δ 0 a) ≤ nerveEquiv ((nerve P).δ 1 a)) :
    nerveEquiv ((nerve Q).δ 0 (g.app _ a)) ≤ nerveEquiv ((nerve Q).δ 1 (g.app _ a)) := by
  let a' := (nerve.edgeMk (homOfLE h)).map g
  have h' := le_of_edge a'.edge
  rw [a'.src_eq, a'.tgt_eq] at h'
  refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_))
  · exact congrArg nerveEquiv ((δ_naturality_apply g 0 a).symm.trans
      (congrArg (g.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _).symm))
  · exact congrArg nerveEquiv ((congrArg (g.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _)).trans
      (δ_naturality_apply g 1 a))

/-- A map of two variables carries two edges that go back to one that goes back. -/
theorem pair_le_of_le {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]
    (G : nerve P ⊗ nerve Q ⟶ nerve R) {a : (nerve P) _⦋1⦌} {b : (nerve Q) _⦋1⦌}
    (ha : nerveEquiv ((nerve P).δ 0 a) ≤ nerveEquiv ((nerve P).δ 1 a))
    (hb : nerveEquiv ((nerve Q).δ 0 b) ≤ nerveEquiv ((nerve Q).δ 1 b)) :
    nerveEquiv ((nerve R).δ 0 (G.app _ (a, b))) ≤ nerveEquiv ((nerve R).δ 1 (G.app _ (a, b))) := by
  let a' := nerve.edgeMk (homOfLE ha)
  let b' := nerve.edgeMk (homOfLE hb)
  let z : (nerve P ⊗ nerve Q) _⦋1⦌ := (a, b)
  let z' : (nerve P ⊗ nerve Q) _⦋1⦌ := (a'.edge, b'.edge)
  have h₁ : (nerve P ⊗ nerve Q).δ 1 z' = (nerve P ⊗ nerve Q).δ 0 z :=
    Prod.ext (a'.src_eq.trans (nerveEquiv.symm_apply_apply _))
      (b'.src_eq.trans (nerveEquiv.symm_apply_apply _))
  have h₀ : (nerve P ⊗ nerve Q).δ 0 z' = (nerve P ⊗ nerve Q).δ 1 z :=
    Prod.ext (a'.tgt_eq.trans (nerveEquiv.symm_apply_apply _))
      (b'.tgt_eq.trans (nerveEquiv.symm_apply_apply _))
  calc nerveEquiv ((nerve R).δ 0 (G.app _ z))
      = nerveEquiv ((nerve R).δ 1 (G.app _ z')) := congrArg nerveEquiv
        ((δ_naturality_apply G 0 z).symm.trans ((congrArg (G.app _) h₁.symm).trans
          (δ_naturality_apply G 1 z')))
    _ ≤ nerveEquiv ((nerve R).δ 0 (G.app _ z')) := le_of_edge _
    _ = nerveEquiv ((nerve R).δ 1 (G.app _ z)) := congrArg nerveEquiv
        ((δ_naturality_apply G 0 z').symm.trans ((congrArg (G.app _) h₀).trans
          (δ_naturality_apply G 1 z)))

/-- With trivial actions a map of nerves of partial orders is linear and colimit preserving
exactly when it preserves small colimits. -/
theorem isCocontinuousModuleFunctor_alongMap_iff {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (g : nerve P ⟶ nerve Q) :
    IsCocontinuousModuleFunctor.{w} (snd (nerve P) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (snd (nerve Q) _) (snd _ _ ≫ NMarked.collapse)
        (alongMap g) ↔ SSet.PreservesSmallColimits.{w} g := by
  have hF : ∀ h : alongMap g ≫ snd _ _ = snd _ _,
      fibreMap (alongMap g) h (NMarked.pt 0) =
        (fibreSndIso (NMarked.pt.{0} (ι := Unit) 0)).hom ≫ g ≫
          (fibreSndIso (NMarked.pt.{0} (ι := Unit) 0)).inv := fun h => by
    rw [← Category.assoc, Iso.eq_comp_inv]
    simp [fibreMap, fibreSndIso]
  constructor
  · rintro ⟨-, h, -, hc⟩
    rw [hF h] at hc
    intro K hK p c hcol
    have h₁ := MapsToColimit.comp (mapsToColimit_of_isIso
      (fibreSndIso (P := P) (NMarked.pt.{0} (ι := Unit) 0)).inv hcol) fun c' hc' =>
        MapsToColimit.comp (hc K hK _ c' hc') fun _ hc'' => mapsToColimit_of_isIso
          (fibreSndIso (P := Q) (NMarked.pt.{0} (ι := Unit) 0)).hom hc''
    simpa using h₁
  · intro hg
    refine ⟨by simp, lift_snd _ _, fun e he => ?_, ?_⟩
    · refine isCoCartesianEdge_snd_of_le _ ?_
      have := le_of_isCoCartesianEdge (fst _ _) he
        (h := (((nerve P).σ 0 ((nerve P).δ 1 e.1), e.2) : (nerve P ⊗ NMarked.{0} Unit) _⦋1⦌))
        (Prod.ext (δ_comp_σ_succ_apply (S := nerve P) 0 ((nerve P).δ 1 e.1) :) rfl) rfl rfl
      exact app_le_of_le g this
    · rw [hF]
      exact fun K hK p c hcol => MapsToColimit.comp (mapsToColimit_of_isIso _ hcol) fun c' hc' =>
        MapsToColimit.comp (hg K hK _ c' hc') fun _ hc'' => mapsToColimit_of_isIso _ hc''

/-- A section that moves a coCartesian edge is not linear, though it lies over both structure
maps and its functor of underlying infinity-categories preserves colimits. -/
theorem section_not_linear :
    TruthSection.map ≫ pullback.snd _ _ ≫ NMarked.collapse = NMarked.collapse ∧
      (∃ h : TruthSection.map ≫ pullback.snd _ _ = 𝟙 _,
        SSet.PreservesSmallColimits.{w} (fibreMap TruthSection.map h (NMarked.pt 0))) ∧
      ¬ IsCocontinuousModuleFunctor.{w} (𝟙 _) NMarked.collapse (pullback.snd _ _)
        (pullback.snd _ _ ≫ NMarked.collapse) TruthSection.map := by
  have hs : TruthSection.map ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨by rw [reassoc_of% hs], ⟨hs, TruthSection.preservesSmallColimits hs⟩, ?_⟩
  rintro ⟨-, -, hco, -⟩
  obtain ⟨e, -, he⟩ := TruthSection.exists_not_isCoCartesianEdge
  exact he (hco e (isCoCartesianEdge_id e))

/-- The constant functor at truth is not linear and colimit preserving. -/
theorem const_true_not_linear :
    ¬ IsCocontinuousModuleFunctor.{w} (snd (nerve Prop) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
        (lift (fst _ _ ≫ (SSet.const (nerveEquiv.symm True) : nerve Prop ⟶ nerve Prop))
          (snd _ _)) :=
  fun h => TruthPair.not_preservesSmallColimits_const_true
    ((isCocontinuousModuleFunctor_alongMap_iff _).1 h)

/-- A vertex of the infinity-category of colimit-preserving linear functors is one such
functor. -/
theorem mem_cocontinuousModuleFunctors_iff (x : ((ihom N).obj T) _⦋0⦌) :
    x ∈ (cocontinuousModuleFunctors.{w} sN rN sT rT).obj (op ⦋0⦌) ↔
      IsCocontinuousModuleFunctor.{w} sN rN sT rT ((homVertexEquiv N T).symm x) := by
  obtain ⟨F, rfl⟩ := (homVertexEquiv N T).surjective x
  rw [Equiv.symm_apply_apply]
  constructor
  · intro h
    have := (vertex_mem_fullSubcomplex_iff _).1 h.2
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at this
  · intro h
    refine ⟨(vertex_mem_fibre_iff _ _ _).2 ((homVertexEquiv N _).symm.injective ?_),
      (vertex_mem_fullSubcomplex_iff _).2 (by rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply])⟩
    rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, comp_lift,
      h.1, h.2.1]

/-- The colimit-preserving linear functors form simplices of functors over both structure
maps. -/
theorem cocontinuousModuleFunctors_over :
    (cocontinuousModuleFunctors.{w} sN rN sT rT).ι ≫ (ihom N).map (lift sT rT) =
      SSet.const (homVertexEquiv N _ (lift sN rN)) := by
  rw [cocontinuousModuleFunctors, ← Subcomplex.homOfLE_ι inf_le_left, Category.assoc,
    fibre_ι_comp, comp_const]

/-- A functor that does not commute with the maps to the algebra is not linear. -/
theorem not_over_algebra_linear :
    ¬ IsCocontinuousModuleFunctor.{w} (𝟙 (NMarked.{0} Unit))
        (SSet.const (nerveEquiv.symm True) : _ ⟶ nerve Prop) (𝟙 _)
        (SSet.const (nerveEquiv.symm False)) (𝟙 _) := fun h => by
  have := congrArg (fun φ => nerveEquiv (φ.app (op ⦋0⦌) (NMarked.pt.{0} (ι := Unit) 0))) h.1
  rw [Category.id_comp] at this
  exact cast this.symm trivial

/-! ### Linear functors of left modules -/

section Left

open Checks.RestrictedModuleFunctors

variable {sN rN sT rT} {q : V ⟶ NFin.{u}} {F : N ⟶ T} (hN : IsCommutativeModule q sN rN)
  (hT : IsCommutativeModule q sT rT)

/-- **Linear functors of left modules.**  Modules over a symmetric monoidal infinity-category are
left tensored over the underlying monoidal one, and a map of modules is a colimit-preserving linear
functor if and only if it is one of left tensored infinity-categories. -/
theorem isCocontinuousModuleFunctor_iff_isLinearFunctor (hs : F ≫ sT = sN) (hr : F ≫ rT = rN) :
    IsCocontinuousModuleFunctor.{w} sN rN sT rT F ↔
      ∃ h : IsLinearFunctor (associativeMonoidal q)
          (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq)
          (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq) (restrict hs),
        SSet.PreservesSmallColimits.{w} h.underlying :=
  isCocontinuousModuleFunctor_iff hN hT hs hr

/-- The same for the infinity-categories of linear functors. -/
theorem mem_cocontinuousModuleFunctors_iff_mem_cocontinuousLinearFunctors (hs : F ≫ sT = sN)
    (hr : F ≫ rT = rN) :
    homVertexEquiv N T F ∈ (cocontinuousModuleFunctors.{w} sN rN sT rT).obj (op ⦋0⦌) ↔
      homVertexEquiv _ _ (restrict hs) ∈ (cocontinuousLinearFunctors.{w} (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq)).obj (op ⦋0⦌) :=
  Checks.RestrictedModuleFunctors.mem_cocontinuousModuleFunctors_iff hN hT hs hr

/-- **The infinity-categories of linear functors agree**: restriction is an equivalence from the
linear functors between two modules to those between them as left tensored infinity-categories. -/
theorem exists_isEquivalence_restriction :
    ∃ R : (cocontinuousModuleFunctors.{w} sN rN sT rT : SSet.{u}) ⟶
        (cocontinuousLinearFunctors.{w} (associativeMonoidal q)
          (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq)
          (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq) : SSet.{u}),
      MonoidalClosed.uncurry (R ≫ Subcomplex.ι _) = FurtherNotions.restrictFamily _
        FurtherNotions.uncurry_cocontinuousModuleFunctors_base ∧ IsEquivalence R :=
  FurtherNotions.exists_isEquivalence_moduleFunctorsToLinear hN hT

/-- **A linear functor carries left modules over an algebra to left modules over it.** -/
theorem isLeftModule_comp_restrict (hF : IsCocontinuousModuleFunctor.{w} sN rN sT rT F)
    {X : NDelta.{u} 1 ⟶ commutativeModuleRestriction sN} (hX : IsLeftModule (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq) X) :
    IsLeftModule (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq) (X ≫ restrict hF.2.1) ∧
      (X ≫ restrict hF.2.1) ≫ commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq =
        X ≫ commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq := by
  obtain ⟨h, -⟩ := (isCocontinuousModuleFunctor_iff hN hT hF.2.1 hF.1).1 hF
  exact ⟨FurtherNotions.isLeftModule_comp h hX, by rw [Category.assoc, h.1]⟩

include hN hT

/-- **The forgetful functor is conservative**: a transformation of linear functors is invertible if
it is one of the functors of underlying infinity-categories. -/
theorem isConservative_forget :
    IsConservative (FurtherNotions.moduleFunctorsForget.{w} sN rN sT rT) ∧
      ∀ x (h : (homVertexEquiv N T).symm x.1 ≫ sT = sN),
        (homVertexEquiv _ _).symm ((FurtherNotions.moduleFunctorsForget sN rN sT rT).app _ x) =
          fibreMap ((homVertexEquiv N T).symm x.1) h (NMarked.pt 0) :=
  ⟨FurtherNotions.isConservative_moduleFunctorsForget hN hT,
    FurtherNotions.homVertexEquiv_symm_moduleFunctorsForget⟩

end Left

/-- **Tensoring with an object of a module is linear.**  For an object `x` of a module over `q` the
functor `a ↦ a ⊗ x` from `q` to the module is linear and preserves colimits.  The action is given as
a functor `T` of two variables, and an object of `q` over itself as the source `S` of an edge. -/
theorem exists_tensor {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
    (hM : IsPresentableCommutativeModule.{w} q s r)
    {P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q}
    (hP : P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r)
    {F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hF : IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F)
    (hD : IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D)
    {T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hT : AreNaturallyEquivalent D (lift P F ≫ T))
    {S : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) ⟶ underlying q}
    (hS : S ≫ (underlying q).ι =
      (fibre (selfModule.toBase q) (NMarked.pt 0)).ι ≫ selfModule.arrow q ≫ arrowEnd V 0)
    (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ (Φ : selfModule q ⟶ M) (hΦ : IsCocontinuousModuleFunctor.{w} (selfModule.toBase q)
        (selfModule.toAlgebra q) s r Φ),
      AreNaturallyEquivalent (fibreMap Φ hΦ.2.1 (NMarked.pt 0))
        (S ≫ lift (𝟙 _) (SSet.const x) ≫ T) :=
  FurtherNotions.exists_isCocontinuousModuleFunctor_tensor hM hP hF hD hT hS x

/-- `G` is the functor `a ↦ a ⊗ x` for an object `x` of a module.  Here `T` is the action: if the
point of `{1}` acts by `D`, is forgotten by `F` and is the object `P` of the algebra, then `D` is `T`
of `P` and `F`. -/
def IsTensoringWith (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
    (G : (underlying q : SSet.{u}) ⟶ fibre s (NMarked.pt 0)) : Prop :=
  ∃ (P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q)
    (F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0))
    (T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)),
    P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r ∧
      IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F ∧
      IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
        MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D ∧
      AreNaturallyEquivalent D (lift P F ≫ T) ∧ G = lift (𝟙 _) (SSet.const x) ≫ T

/-- In short: the functor `a ↦ a ⊗ x` from `q` to a module over it is linear and preserves colimits.
Here `S` reads an object of `q` over itself as the source of its edge. -/
theorem exists_isTensoringWith {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
    (hM : IsPresentableCommutativeModule.{w} q s r) {x} {G} (hG : IsTensoringWith q s r x G)
    {S : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) ⟶ underlying q}
    (hS : S ≫ (underlying q).ι =
      (fibre (selfModule.toBase q) (NMarked.pt 0)).ι ≫ selfModule.arrow q ≫ arrowEnd V 0) :
    ∃ (Φ : selfModule q ⟶ M) (hΦ : IsCocontinuousModuleFunctor.{w} (selfModule.toBase q)
        (selfModule.toAlgebra q) s r Φ),
      AreNaturallyEquivalent (fibreMap Φ hΦ.2.1 (NMarked.pt 0)) (S ≫ G) := by
  obtain ⟨P, F, D, T, hP, hF, hD, hT, rfl⟩ := hG
  exact exists_tensor hM hP hF hD hT hS x

/-! ### Intersecting with an ideal -/

section Ideal

open FurtherNotions
open scoped Pointwise

variable {R : Type} [CommRing R] {I : Ideal R}

/-- **Linearity is a condition.**  The subsets of a commutative ring are a module over themselves.
Intersecting with an ideal preserves unions and commutes with the two structure maps, but it is only
lax linear, as `A * (S ∩ I)` can be smaller than `(A * S) ∩ I`. -/
theorem ideal_not_linear (hI : I ≠ ⊤) :
    IsCommutativeModule (OrderedMonoidModule.proj (Set R)) (OrderedMonoidModule.toBase (Set R))
        (OrderedMonoidModule.toAlgebra (Set R)) ∧
      idealFunctor I ≫ OrderedMonoidModule.toAlgebra (Set R) =
        OrderedMonoidModule.toAlgebra (Set R) ∧
      (∃ h : idealFunctor I ≫ OrderedMonoidModule.toBase (Set R) =
          OrderedMonoidModule.toBase (Set R),
        SSet.PreservesSmallColimits.{w} (fibreMap (idealFunctor I) h (NMarked.pt 0))) ∧
      ¬ IsCocontinuousModuleFunctor.{w} (OrderedMonoidModule.toBase (Set R))
        (OrderedMonoidModule.toAlgebra (Set R)) (OrderedMonoidModule.toBase (Set R))
        (OrderedMonoidModule.toAlgebra (Set R)) (idealFunctor I) :=
  have h := mul_idealPart_le I
  ⟨OrderedMonoidModule.isCommutativeModule _, laxFunctor_toAlgebra h, ⟨laxFunctor_toBase h,
    preservesSmallColimits_laxFunctor h (isLUB_idealPart I)⟩, fun ⟨_, _, hc, _⟩ =>
    let ⟨e, he, he'⟩ := exists_not_isCoCartesianEdge_laxFunctor h (mul_idealPart_ne I hI)
    he' (hc e he)⟩

/-- So it is not an object of the infinity-category of linear functors. -/
theorem ideal_not_mem (hI : I ≠ ⊤) : homVertexEquiv _ _ (idealFunctor I) ∉
    (cocontinuousModuleFunctors.{w} (OrderedMonoidModule.toBase (Set R))
      (OrderedMonoidModule.toAlgebra (Set R)) (OrderedMonoidModule.toBase (Set R))
      (OrderedMonoidModule.toAlgebra (Set R))).obj (op ⦋0⦌) := fun h => by
  have := (mem_cocontinuousModuleFunctors_iff _ _ _ _ _).1 h
  rw [Equiv.symm_apply_apply] at this
  exact (ideal_not_linear hI).2.2.2 this

end Ideal

/-! ### Bilinear functors -/

/-- The map out of the bilinear domain of two modules with trivial action that a functor of two
variables gives. -/
noncomputable abbrev pairing {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]
    (G : nerve P ⊗ nerve Q ⟶ nerve R) :
    modulePairs (snd (nerve P) (NMarked.{0} Unit)) (snd _ _ ≫ NMarked.collapse)
        (snd (nerve Q) (NMarked.{0} Unit)) (snd _ _ ≫ NMarked.collapse) ⟶
      nerve R ⊗ NMarked.{0} Unit :=
  lift (lift (bilinearDomain.fstVar _ _ _ _ ≫ fst _ _) (bilinearDomain.sndVar _ _ _ _ ≫ fst _ _) ≫
      G)
    (bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth)

/-- Along a coCartesian edge of the bilinear domain of two trivial actions both variables go
back. -/
theorem variables_go_back {P Q : Type} [Preorder P] [Preorder Q]
    (e : (modulePairs (snd (nerve P) (NMarked.{0} Unit)) (snd _ _ ≫ NMarked.collapse)
      (snd (nerve Q) (NMarked.{0} Unit)) (snd _ _ ≫ NMarked.collapse)) _⦋1⦌)
    (he : IsCoCartesianEdge (bilinearDomain.toBase _ _ _ _) e) :
    nerveEquiv ((nerve P).δ 0 ((bilinearDomain.fstVar _ _ _ _ ≫ fst _ _).app _ e)) ≤
        nerveEquiv ((nerve P).δ 1 ((bilinearDomain.fstVar _ _ _ _ ≫ fst _ _).app _ e)) ∧
      nerveEquiv ((nerve Q).δ 0 ((bilinearDomain.sndVar _ _ _ _ ≫ fst _ _).app _ e)) ≤
        nerveEquiv ((nerve Q).δ 1 ((bilinearDomain.sndVar _ _ _ _ ≫ fst _ _).app _ e)) := by
  let sP := snd (nerve P) (NMarked.{0} Unit)
  let sQ := snd (nerve Q) (NMarked.{0} Unit)
  let D := modulePairs sP (sP ≫ NMarked.collapse) sQ (sQ ≫ NMarked.collapse)
  let x := (bilinearDomain.fstVar sP (sP ≫ NMarked.collapse) sQ (sQ ≫ NMarked.collapse)).app _ e
  let y := (bilinearDomain.sndVar sP (sP ≫ NMarked.collapse) sQ (sQ ≫ NMarked.collapse)).app _ e
  let c := (bilinearDomain.toBase sP (sP ≫ NMarked.collapse) sQ (sQ ≫ NMarked.collapse)).app _ e
  have hx : x.2 = (NMarked.relabel NMarked.keepFst).app _ c :=
    congrArg (fun φ => φ.app (op ⦋1⦌) e) (bilinearDomain.fstVar_comp _ _ _ _)
  have hy : y.2 = (NMarked.relabel NMarked.keepSnd).app _ c :=
    congrArg (fun φ => φ.app (op ⦋1⦌) e) (bilinearDomain.sndVar_comp _ _ _ _)
  have hr : NMarked.collapse.app _ x.2 = NMarked.collapse.app _ y.2 :=
    (congrArg (fun φ => φ.app (op ⦋1⦌) e) (bilinearDomain.sndVar_comp_algebra _ _ _ _)).symm
  obtain ⟨h, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_simplex sP (sP ≫ NMarked.collapse) sQ
    (sQ ≫ NMarked.collapse) (op ⦋1⦌) ((nerve P).σ 0 ((nerve P).δ 1 x.1), x.2)
    ((nerve Q).σ 0 ((nerve Q).δ 1 y.1), y.2) c hx hy hr
  have hs : D.δ 1 h = D.δ 1 e := by
    obtain ⟨z, -, huniq⟩ := existsUnique_simplex sP (sP ≫ NMarked.collapse) sQ
      (sQ ≫ NMarked.collapse) (op ⦋0⦌) ((nerve P ⊗ NMarked.{0} Unit).δ 1 x)
      ((nerve Q ⊗ NMarked.{0} Unit).δ 1 y) ((NMarked.{0} (Fin 2)).δ 1 c)
      (by rw [δ_naturality_apply, δ_naturality_apply]; exact congrArg _ hx)
      (by rw [δ_naturality_apply, δ_naturality_apply]; exact congrArg _ hy)
      (by rw [δ_naturality_apply, δ_naturality_apply]; exact congrArg _ hr)
    refine (huniq _ ⟨?_, ?_, ?_⟩).trans (huniq _ ⟨?_, ?_, ?_⟩).symm
    · rw [δ_naturality_apply, h₁]
      exact Prod.ext (δ_comp_σ_succ_apply (S := nerve P) 0 _ :) rfl
    · rw [δ_naturality_apply, h₂]
      exact Prod.ext (δ_comp_σ_succ_apply (S := nerve Q) 0 _ :) rfl
    · rw [δ_naturality_apply, h₃]
    · exact δ_naturality_apply _ 1 e
    · exact δ_naturality_apply _ 1 e
    · exact δ_naturality_apply _ 1 e
  exact ⟨le_of_isCoCartesianEdge _ he hs h₃ (congrArg Prod.fst h₁),
    le_of_isCoCartesianEdge _ he hs h₃ (congrArg Prod.fst h₂)⟩

/-- With trivial actions on partial orders a functor of two variables gives a bilinear functor
exactly when it preserves small colimits in each variable. -/
theorem isBilinearFunctor_pairing_iff {P Q R : Type} [PartialOrder P] [PartialOrder Q]
    [PartialOrder R] (G : nerve P ⊗ nerve Q ⟶ nerve R) :
    modulePairs.IsBilinearFunctor.{w} (snd (nerve P) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (snd (nerve Q) _) (snd _ _ ≫ NMarked.collapse)
        (snd (nerve R) _) (snd _ _ ≫ NMarked.collapse) (pairing G) ↔
      PreservesColimitsInEachVariable.{w} G := by
  let eP := fibreSndIso (P := P) (NMarked.pt.{0} (ι := Unit) 0)
  let eQ := fibreSndIso (P := Q) (NMarked.pt.{0} (ι := Unit) 0)
  let eR := fibreSndIso (P := R) (NMarked.pt.{0} (ι := Unit) 0)
  have hval : ∀ h, fibreMapOver (NMarked.relabel NMarked.keepBoth) (pairing G) h
      (NMarked.pt.{0} (ι := Fin 2) 0) ≫ eR.hom =
        bilinearDomain.ends _ _ _ _ ≫ (eP.hom ⊗ₘ eQ.hom) ≫ G := fun h => by
    simp only [eP, eQ, eR, fibreSndIso, fibreMapOver, bilinearDomain.ends, pairing]
    erw [lift_map_assoc]
    erw [Subcomplex.lift_ι_assoc]
  constructor
  · intro hG
    obtain ⟨-, h, -, H, hH, hnat⟩ := modulePairs.isBilinearFunctor_iff.1 hG
    let ends := bilinearDomain.ends (snd (nerve P) (NMarked.{0} Unit)) (snd _ _ ≫ NMarked.collapse)
      (snd (nerve Q) (NMarked.{0} Unit)) (snd _ _ ≫ NMarked.collapse)
    have h₁ : ends ≫ H ≫ eR.hom = ends ≫ (eP.hom ⊗ₘ eQ.hom) ≫ G := by
      refine Eq.trans ?_ (hval h)
      exact (eq_of_areNaturallyEquivalent_nerve (fun _ _ i => le_antisymm i.hom.le i.inv.le)
        (hnat.comp_right eR.hom)).symm
    have h₂ : H ≫ eR.hom = (eP.hom ⊗ₘ eQ.hom) ≫ G := by
      refine nerve_hom_ext_of_isThin fun k => ?_
      obtain ⟨a, b⟩ := k
      have ha : a.1.2 = NMarked.pt.{0} (ι := Unit) 0 := (vertex_mem_fibre_iff _ _ _).1 a.2
      have hb : b.1.2 = NMarked.pt.{0} (ι := Unit) 0 := (vertex_mem_fibre_iff _ _ _).1 b.2
      obtain ⟨z, ⟨hz₁, hz₂, hz₃⟩, -⟩ := existsUnique_simplex (snd (nerve P) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (snd (nerve Q) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (op ⦋0⦌) a.1 b.1 (NMarked.pt.{0} (ι := Fin 2) 0)
        (ha.trans (ComposableArrows.ext₀ rfl)) (hb.trans (ComposableArrows.ext₀ rfl))
        (congrArg (NMarked.collapse.app _) (ha.trans hb.symm))
      have hz : ends.app (op ⦋0⦌)
          ⟨z, (vertex_mem_fibre_iff _ _ _).2 hz₃⟩ = (a, b) :=
        Prod.ext (Subtype.ext hz₁) (Subtype.ext hz₂)
      have := congrArg (fun φ => φ.app (op ⦋0⦌) ⟨z, (vertex_mem_fibre_iff _ _ _).2 hz₃⟩) h₁
      exact (congrArg (fun k => (H ≫ eR.hom).app (op ⦋0⦌) k) hz.symm).trans (this.trans
        (congrArg (fun k => ((eP.hom ⊗ₘ eQ.hom) ≫ G).app (op ⦋0⦌) k) hz))
    have h₃ := (hH.conj eP.symm eQ.symm eR)
    rwa [h₂, tensorHom_comp_tensorHom_assoc, Iso.symm_hom, Iso.symm_hom, Iso.inv_hom_id,
      Iso.inv_hom_id, id_tensorHom_id, Category.id_comp] at h₃
  · intro hG
    refine modulePairs.isBilinearFunctor_iff.2
      ⟨by simp [pairing, bilinearDomain.toAlgebra, NMarked.relabel_comp_collapse,
        reassoc_of% bilinearDomain.fstVar_comp (snd (nerve P) (NMarked.{0} Unit))
          (snd _ _ ≫ NMarked.collapse) (snd (nerve Q) (NMarked.{0} Unit))
          (snd _ _ ≫ NMarked.collapse)],
      lift_snd _ _, fun e he => ?_, (eP.hom ⊗ₘ eQ.hom) ≫ G ≫ eR.inv,
      hG.conj eP eQ eR.symm, ?_⟩
    · obtain ⟨h₁, h₂⟩ := variables_go_back e he
      refine isCoCartesianEdge_snd_of_le _ (pair_le_of_le G ?_ ?_)
      · exact h₁
      · exact h₂
    · have h := hval (lift_snd _ _)
      have h' : ∀ {X : SSet.{0}} (a : X ⟶ _) (b : X ⟶ nerve R), a ≫ eR.hom = b →
          a = b ≫ eR.inv := fun a b hab => (Iso.eq_comp_inv eR).2 hab
      have e := (h' _ _ h).trans ((Category.assoc _ _ _).trans (congrArg
        (CategoryStruct.comp (bilinearDomain.ends _ _ _ _)) (Category.assoc _ _ _)))
      exact (congrArg (fun F => AreNaturallyEquivalent F _) e).mpr
        (areNaturallyEquivalent_refl _)

/-- Conjunction is bilinear, though it does not preserve colimits of pairs jointly; the first
projection is not bilinear. -/
theorem conjunction_bilinear_projection_not :
    modulePairs.IsBilinearFunctor.{w} (snd (nerve Prop) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
        (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse) (pairing TruthPair.andMap) ∧
      ¬ SSet.PreservesSmallColimits.{w} TruthPair.andMap ∧
      ¬ modulePairs.IsBilinearFunctor.{w} (snd (nerve Prop) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
        (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
          (pairing (fst (nerve Prop) (nerve Prop))) := by
  refine ⟨(isBilinearFunctor_pairing_iff _).2 TruthPair.preservesColimitsInEachVariable_andMap,
    TruthPair.not_preservesSmallColimits_andMap, fun h => ?_⟩
  refine TruthPair.not_preservesSmallColimits_const_true.{w} ?_
  have := ((isBilinearFunctor_pairing_iff _).1 h).2 (nerveEquiv.symm True)
  rwa [lift_fst] at this

/-- A functor of two variables *is bilinear* for trivial actions if it gives a bilinear functor. -/
def IsBilinearPairing {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]
    (G : nerve P ⊗ nerve Q ⟶ nerve R) : Prop :=
  modulePairs.IsBilinearFunctor.{w} (snd (nerve P) (NMarked.{0} Unit))
    (snd _ _ ≫ NMarked.collapse) (snd (nerve Q) _) (snd _ _ ≫ NMarked.collapse)
    (snd (nerve R) _) (snd _ _ ≫ NMarked.collapse) (pairing G)

/-- In short: conjunction is bilinear without preserving colimits of pairs, and the first projection
is not bilinear. -/
theorem isBilinearPairing_and_not_fst :
    IsBilinearPairing.{w} TruthPair.andMap ∧ ¬ SSet.PreservesSmallColimits.{w} TruthPair.andMap ∧
      ¬ IsBilinearPairing.{w} (fst (nerve Prop) (nerve Prop)) :=
  conjunction_bilinear_projection_not

/-- The constant functor at truth of two variables is not bilinear, though some functor of two
variables preserves colimits in each. -/
theorem const_true_not_bilinear :
    ¬ modulePairs.IsBilinearFunctor.{w} (snd (nerve Prop) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
        (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
        (lift (SSet.const (nerveEquiv.symm True))
          (bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth)) := fun h => by
  refine TruthPair.not_preservesSmallColimits_const_true.{w} ?_
  have := ((isBilinearFunctor_pairing_iff
    (SSet.const (nerveEquiv.symm True) : nerve Prop ⊗ nerve Prop ⟶ nerve Prop)).1
      (by
        have e : pairing (SSet.const (nerveEquiv.symm True) : nerve Prop ⊗ nerve Prop ⟶ nerve Prop)
            = lift (SSet.const (nerveEquiv.symm True))
              (bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth) :=
          congrArg (fun a => lift a _) (comp_const _ _)
        rw [e]
        exact h)).2 (nerveEquiv.symm True)
  erw [comp_const] at this
  exact this

/-- A functor of pairs of objects of two modules with values in a third is *linear* if it commutes
with the structure maps and carries coCartesian edges to coCartesian edges. -/
def IsLinear (P : modulePairs sN rN sM rM ⟶ T) : Prop :=
  P ≫ rT = bilinearDomain.toAlgebra sN rN sM rM ∧
    P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth ∧
    ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e → IsCoCartesianEdge sT (P.app _ e)

section AnyTarget

variable {B W : SSet.{u}} (tB : T ⟶ B) (tW : T ⟶ W) (I : TwoSidedIndex.{u}) (b : I.1 ⟶ B)
  (a : V ⟶ W)

/-- The bilinear functors form simplices of functors over both structure maps. -/
theorem bilinearFunctors_over :
    (bilinearFunctors.{w} sN rN sM rM tB tW I b a).ι ≫
        (ihom (bilinearDomain sN rN sM rM I)).map (lift tB tW) =
      SSet.const (homVertexEquiv _ _ (lift (bilinearDomain.toBase sN rN sM rM I ≫ b)
        (bilinearDomain.toAlgebra sN rN sM rM I ≫ a))) := by
  rw [bilinearFunctors, ← Subcomplex.homOfLE_ι inf_le_left, Category.assoc, fibre_ι_comp,
    comp_const]

/-- A vertex of the infinity-category of bilinear functors is one such functor. -/
theorem mem_bilinearFunctors_iff (x : ((ihom (bilinearDomain sN rN sM rM I)).obj T) _⦋0⦌) :
    x ∈ (bilinearFunctors.{w} sN rN sM rM tB tW I b a).obj (op ⦋0⦌) ↔
      IsBilinearFunctor.{w} sN rN sM rM tB tW I b a ((homVertexEquiv _ T).symm x) := by
  obtain ⟨F, rfl⟩ := (homVertexEquiv _ T).surjective x
  rw [Equiv.symm_apply_apply]
  constructor
  · intro h
    have := (vertex_mem_fullSubcomplex_iff _).1 h.2
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at this
  · intro h
    refine ⟨(vertex_mem_fibre_iff _ _ _).2 ((homVertexEquiv _ _).symm.injective ?_),
      (vertex_mem_fullSubcomplex_iff _).2 (by rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply])⟩
    rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, comp_lift,
      h.1, h.2.1]

/-- Bilinear functors are full among the functors over the structure maps. -/
theorem range_le_bilinearFunctors {Y : SSet.{u}}
    (z : Y ⟶ (ihom (bilinearDomain sN rN sM rM I)).obj T)
    (h : z ≫ (ihom (bilinearDomain sN rN sM rM I)).map (lift tB tW) =
      SSet.const (homVertexEquiv _ _ (lift (bilinearDomain.toBase sN rN sM rM I ≫ b)
        (bilinearDomain.toAlgebra sN rN sM rM I ≫ a))))
    (hv : ∀ k, z.app _ k ∈ (bilinearFunctors.{w} sN rN sM rM tB tW I b a).obj (op ⦋0⦌)) :
    Subcomplex.range z ≤ bilinearFunctors.{w} sN rN sM rM tB tW I b a :=
  le_inf (range_le_fibre _ _ _ h)
    (range_le_fullSubcomplex z fun k => (vertex_mem_fullSubcomplex_iff _).1 (hv k).2)

end AnyTarget

/-! ### The two-sided bar construction -/

section Bar

open FurtherNotions FurtherNotions.bilinearDomain

variable {sN rN sM rM sT rT} {q : V ⟶ NFin.{u}} (hN : IsCommutativeModule q sN rN)
  (hM : IsCommutativeModule q sM rM)

/-- **The two-sided bar construction.**  Over the intervals the bilinear domain is the fibre product
of the first module, acted on from the right, and the second, acted on from the left, over the
monoidal infinity-category underlying `q`. -/
theorem isPullback_intervals :
    IsPullback (pullback.fst _ _ : bilinearDomain sN rN sM rM ⟶ _) (pullback.snd _ _)
      (rightRestrictionToMonoidal q sN rN hN.comp_eq)
      (commutativeModuleRestrictionToMonoidal q sM rM hM.comp_eq) := by
  let m : associativeMonoidalTotal q ⟶ V ⊗ NDelta.{u} 1 :=
    lift (pullback.fst _ _) (pullback.snd _ _)
  have hm : Mono m := ⟨fun f g h => pullback.hom_ext
    (by simpa [m] using h =≫ fst _ _) (by simpa [m] using h =≫ snd _ _)⟩
  have h₁ : rightRestrictionToMonoidal q sN rN hN.comp_eq ≫ m = overIndex sN rN NMarked.cutFirst :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, overIndex_fst]; exact pullback.lift_fst _ _ _)
      (by rw [Category.assoc, lift_snd, overIndex_snd]; exact pullback.lift_snd _ _ _)
  have h₂ : commutativeModuleRestrictionToMonoidal q sM rM hM.comp_eq ≫ m =
      overIndex sM rM NMarked.cut :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, overIndex_fst]; exact pullback.lift_fst _ _ _)
      (by rw [Category.assoc, lift_snd, overIndex_snd]; exact pullback.lift_snd _ _ _)
  refine IsPullback.mk' ((cancel_mono m).1 ?_) (fun T φ ψ e₁ e₂ => pullback.hom_ext e₁ e₂)
    fun T f g h => ⟨pullback.lift f g ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, Category.assoc, h₁, h₂, pullback.condition]
  · rw [← h₁, ← h₂, reassoc_of% h]

/-- **The pairs restrict to the two-sided bar construction.**  An interval gives a set with two
marked points, its steps with the left and the right end.  Along this map the pairs give the fibre
product of the first module, acted on from the right, and the second, acted on from the left, over
the monoidal infinity-category underlying `q`. -/
theorem isPullback_bar :
    IsPullback (ofBar q sN rN sM rM hN.comp_eq hM.comp_eq)
      (barToBase (associativeMonoidal q) (rightRestrictionToMonoidal q sN rN hN.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sM rM hM.comp_eq))
      (InfinityCat.bilinearDomain.toBase sN rN sM rM) NMarked.cutBetween :=
  isPullback_ofBar q sN rN sM rM hN.comp_eq hM.comp_eq

/-- **The source's bilinear functors.**  Over the intervals and with values in an infinity-category
over a point they are the functors on the two-sided bar construction, over the monoidal
infinity-category underlying `q`, that are balanced and preserve small colimits in each variable. -/
theorem isBilinearFunctor_intervals_iff {E : SSet.{u}} [Quasicategory E]
    (F : bilinearDomain sN rN sM rM ⟶ E) :
    IsBilinearFunctor.{w} sN rN sM rM (toPoint E) (toPoint E) .intervals (toPoint _) (toPoint _) F ↔
      IsBalancedCocontinuous.{w} (associativeMonoidal q)
        (rightRestrictionToMonoidal q sN rN hN.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sM rM hM.comp_eq)
        ((isPullback_intervals hN hM).isoPullback.inv ≫ F) := by
  rw [isBilinearFunctor_toPoint_iff]
  let J := (isPullback_intervals hN hM).isoPullback
  have hr : rightRestrictionToMonoidal q sN rN hN.comp_eq ≫ associativeMonoidal q =
      overIndex sN rN NMarked.cutFirst ≫ snd _ _ :=
    (pullback.lift_snd _ _ _).trans (overIndex_snd sN rN _).symm
  have hl : commutativeModuleRestrictionToMonoidal q sM rM hM.comp_eq ≫ associativeMonoidal q =
      overIndex sM rM NMarked.cut ≫ snd _ _ :=
    (pullback.lift_snd _ _ _).trans (overIndex_snd sM rM _).symm
  refine ⟨fun h => IsBalancedCocontinuous.iso_comp h J.symm (IsPullback.isoPullback_inv_fst _)
    (IsPullback.isoPullback_inv_snd _) hr hl, fun h => ?_⟩
  have := h.iso_comp J (IsPullback.isoPullback_hom_fst _) (IsPullback.isoPullback_hom_snd _) hr.symm
    hl.symm
  rwa [Iso.hom_inv_id_assoc] at this

end Bar

/-- **The source's infinity-category of bilinear functors.**  Over the intervals and with values in
an infinity-category over a point it is the full subcategory of the functors on the two-sided bar
construction on the balanced ones that preserve small colimits in each variable. -/
theorem bilinearFunctors_intervals (E : SSet.{u}) [Quasicategory E] :
    bilinearFunctors.{w} sN rN sM rM (toPoint E) (toPoint E) .intervals (toPoint _) (toPoint _) =
      balancedFunctors.{w} (snd V (NDelta.{u} 1)) (overIndex sN rN NMarked.cutFirst)
        (overIndex sM rM NMarked.cut) E :=
  bilinearFunctors_toPoint sN rN sM rM E

/-- For two modules that are points over the sets the two-sided bar construction consists of the
intervals. -/
theorem isIso_barToBase :
    IsIso (barToBase (snd NFin.{u} (NDelta.{u} 1))
      (overIndex (𝟙 (NMarked.{u} Unit)) NMarked.collapse NMarked.cutFirst)
      (overIndex (𝟙 (NMarked.{u} Unit)) NMarked.collapse NMarked.cut)) := by
  have h : NMarked.cutFirst.{u} ≫ NMarked.collapse = NMarked.cut ≫ NMarked.collapse :=
    NMarked.cutFirst_comp_collapse.trans NMarked.cut_collapse.symm
  refine ⟨pullback.lift (pullback.lift NMarked.cutFirst (𝟙 _) (by simp))
    (pullback.lift NMarked.cut (𝟙 _) (by simp)) ?_, ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, overIndex_fst]
      exact (pullback.lift_fst_assoc _ _ _ _).trans
        (h.trans (pullback.lift_fst_assoc _ _ _ _).symm)
    · simp only [Category.assoc, overIndex_snd]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  · have hs : pullback.fst (overIndex (𝟙 (NMarked.{u} Unit)) NMarked.collapse NMarked.cutFirst)
        (overIndex (𝟙 (NMarked.{u} Unit)) NMarked.collapse NMarked.cut) ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ pullback.snd _ _ := by
      simpa using congrArg (· ≫ snd _ _) (pullback.condition (f := overIndex (𝟙 (NMarked.{u} Unit))
        NMarked.collapse NMarked.cutFirst) (g := overIndex (𝟙 _) NMarked.collapse NMarked.cut))
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
    · have := pullback.condition (f := 𝟙 (NMarked.{u} Unit)) (g := NMarked.cutFirst)
      rw [Category.comp_id] at this
      simp only [Category.assoc, pullback.lift_fst, Category.id_comp, barToBase, overIndex_snd]
      exact congrArg (_ ≫ ·) this.symm
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp,
        Category.comp_id, barToBase, overIndex_snd]
    · have := pullback.condition (f := 𝟙 (NMarked.{u} Unit)) (g := NMarked.cut)
      rw [Category.comp_id] at this
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp, barToBase,
        overIndex_snd, reassoc_of% hs]
      exact congrArg (_ ≫ ·) this.symm
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp, Category.comp_id, barToBase,
        overIndex_snd, hs]
  · exact (pullback.lift_fst_assoc _ _ _ _).trans
      ((congrArg (_ ≫ ·) (overIndex_snd _ _ _)).trans (pullback.lift_snd _ _ _))

/-- **Bilinear functors invert the actions.**  For two modules that are points over the sets, the
functor that takes an interval to the set of its steps is not bilinear: over `[0]` its value is the
initial set, but it does not invert the maps of intervals. -/
theorem steps_not_bilinear :
    ¬ IsBilinearFunctor.{w} (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _) NMarked.collapse
      (toPoint _) (toPoint _) .intervals (toPoint _) (toPoint _)
      (pullback.fst _ _ ≫ pullback.snd _ _ ≫ NDelta.cut 1) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  rw [isBilinearFunctor_toPoint_iff]
  intro h
  have := isIso_barToBase.{u}
  let b := barToBase (snd NFin.{u} (NDelta.{u} 1))
    (overIndex (𝟙 (NMarked.{u} Unit)) NMarked.collapse NMarked.cutFirst)
    (overIndex (𝟙 (NMarked.{u} Unit)) NMarked.collapse NMarked.cut)
  have h₁ := h.1 ((inv b).app _ (endOfStep 0)) (isCoCartesianEdge_of_isIso b _)
  have hF : (pullback.fst _ _ ≫ pullback.snd _ _ ≫ NDelta.cut 1 : _ ⟶ NFin.{u}).app _
      ((inv b).app _ (endOfStep 0)) = (NDelta.cut 1).app _ (endOfStep.{u} 0) := by
    refine (congrArg (fun f => (f ≫ NDelta.cut 1 : _ ⟶ NFin.{u}).app _
      ((inv b).app _ (endOfStep 0))) (congrArg (pullback.fst _ _ ≫ ·)
        (overIndex_snd (𝟙 _) NMarked.collapse NMarked.cutFirst)).symm).trans ?_
    exact congrArg ((NDelta.cut 1).app _) (app_app_inv b _)
  rw [hF] at h₁
  let f : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌ :=
    fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have hf : (NDelta.cut 1).app _ (endOfStep.{u} 0) =
      ComposableArrows.mk₁ ((DeltaN.cut 1).map f.op) := nerveMap_app_mk₁ (DeltaN.cut 1) f.op
  rw [hf] at h₁
  obtain ⟨I⟩ := h₁.nonempty_invStruct
  have := isIso_of_isInvertibleEdge_nerve_mk₁ ((DeltaN.cut 1).map f.op) ⟨I.ofEq rfl⟩
  have h₀ : (DeltaN.cut 1).map f.op (0 : Fin 1) = none :=
    Option.eq_none_iff_forall_ne_some.2 fun j => (j : Fin 0).elim0
  have e : (none : Option (Fin 1)) = some 0 := (congrArg (Option.bind · _) h₀).symm.trans
    (congrFun (IsIso.hom_inv_id ((DeltaN.cut 1).map f.op)) (0 : Fin 1))
  cases e

section Value

variable {sN rN sM rM sT q} {hN : rN ≫ q = sN ≫ NMarked.collapse}
  {hM : rM ≫ q = sM ≫ NMarked.collapse} {P : modulePairs sN rN sM rM ⟶ T}
  {Q Q' : pullback (rightRestrictionToMonoidal q sM rM hM)
    (commutativeModuleRestrictionToMonoidal q sN rN hN) ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})}

/-- The pair of an object of the bar construction is determined by its two objects and its set. -/
theorem isBalancedValue_iff :
    modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q ↔
      FurtherNotions.bilinearDomain.IsBalancedValue hM hN
        (FurtherNotions.bilinearDomain.swap sM rM sN rN ≫ P) Q := by
  refine ⟨?_, FurtherNotions.bilinearDomain.IsBalancedValue.of_swap⟩
  rintro ⟨j, G, ⟨h₁, h₂, h₃⟩, hG, hG₀, hG₁, hc⟩
  refine ⟨G, hG, ?_, hG₁, hc⟩
  rw [hG₀, ← Category.assoc]
  congr 1
  refine bilinearDomain.hom_ext ?_ ?_ ?_
  · rw [h₂, Category.assoc, FurtherNotions.bilinearDomain.swap_fstVar]
    exact bilinearDomain.pair_sndVar.symm
  · rw [h₁, Category.assoc, FurtherNotions.bilinearDomain.swap_sndVar]
    exact bilinearDomain.pair_fstVar.symm
  · rw [h₃, Category.assoc, FurtherNotions.bilinearDomain.swap_toBase, ← Category.assoc,
      ← Category.assoc, ← (FurtherNotions.bilinearDomain.isPullback_ofBar q sM rM sN rN hM hN).w]

/-- **The balanced value exists and is unique** up to natural equivalence. -/
theorem existsUnique_isBalancedValue (hT : IsCoCartesianFibration sT)
    (hP : P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth) :
    (∃ Q, modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q) ∧
      (modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q →
        modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q' → AreNaturallyEquivalent Q Q') := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hT.1
  obtain ⟨Q₀, hQ₀⟩ := FurtherNotions.bilinearDomain.exists_isBalancedValue hM hN hT
    (P := FurtherNotions.bilinearDomain.swap sM rM sN rN ≫ P) (by
      rw [Category.assoc, hP, FurtherNotions.bilinearDomain.swap_toBase_assoc,
        FurtherNotions.NMarked.relabel_otherPoint_keepBoth])
  exact ⟨⟨Q₀, hQ₀.of_swap⟩, fun h h' => (isBalancedValue_iff.1 h).areNaturallyEquivalent hT
    (isBalancedValue_iff.1 h') (AreNaturallyEquivalentOver.refl sT _)⟩

/-- **Bilinear functors are balanced.**  A linear functor of pairs preserves small colimits in each
variable exactly when its balanced value is balanced and does so. -/
theorem isBilinearFunctor_iff_isBalancedCocontinuous {rT : T ⟶ V}
    (hN' : IsCommutativeModule q sN rN) (hM' : IsCommutativeModule q sM rM)
    (hT : IsCoCartesianFibration sT) (hr : P ≫ rT = bilinearDomain.toAlgebra sN rN sM rM)
    (hs : P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    (hc : ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
      IsCoCartesianEdge sT (P.app _ e))
    (hQ : modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q) :
    modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P ↔
      IsBalancedCocontinuous.{w} (associativeMonoidal q) (rightRestrictionToMonoidal q sM rM hM)
        (commutativeModuleRestrictionToMonoidal q sN rN hN) Q := by
  have hQ' := isBalancedValue_iff.1 hQ
  refine ⟨fun h => hQ'.isBalancedCocontinuous hM' hN' hT
    (FurtherNotions.isBilinearFunctor_swap hN' hM' h), fun ⟨_, H, hH, hHQ⟩ =>
      modulePairs.isBilinearFunctor_iff.2 ⟨hr, hs, hc, ?_⟩⟩
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration sT := hT.1
  have : Quasicategory T := quasicategory_of_innerFibration sT
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨e, a, b, he, -, -, hab⟩ := FurtherNotions.bilinearDomain.exists_ends_ofBar q sM rM sN rN hM hN
  let D := fibre (bilinearDomain.toBase sN rN sM rM) (NMarked.pt.{u} (ι := Fin 2) 0)
  let j : (D : SSet.{u}) ⟶ fibre (bilinearDomain.toBase sM rM sN rN) (NMarked.pt 0) :=
    fibreMapOver (NMarked.relabel NMarked.otherPoint) _
      (FurtherNotions.bilinearDomain.swap_toBase sN rN sM rM) _
  have hj : j ≫ (fibre _ _).ι = D.ι ≫ FurtherNotions.bilinearDomain.swap sN rN sM rM :=
    Subcomplex.lift_ι _ _
  have hje := FurtherNotions.bilinearDomain.comp_ends_of_swap hj
  refine ⟨(β_ _ _).hom ≫ (a.inv ⊗ₘ b.inv) ≫ H, ?_, ?_⟩
  · exact FurtherTheory.RightTensored.preservesColimitsInEachVariable_braiding
      (by simpa using hH.conj a.symm b.symm (Iso.refl _))
  · have hs' : (FurtherNotions.bilinearDomain.swap sM rM sN rN ≫ P) ≫ sT =
        bilinearDomain.toBase sM rM sN rN ≫ NMarked.relabel NMarked.keepBoth := by
      rw [Category.assoc, hs, FurtherNotions.bilinearDomain.swap_toBase_assoc,
        FurtherNotions.NMarked.relabel_otherPoint_keepBoth]
    have h₁ := hQ'.comp_left (fibre (FurtherNotions.bilinearDomain.bar.toDelta q sM rM sN rN hM hN)
      (NDelta.pt fun _ => ⦋0⦌)).ι
    have hι : (fibre (bilinearDomain.toBase sM rM sN rN) (NMarked.pt 0)).ι ≫
        FurtherNotions.bilinearDomain.swap sM rM sN rN ≫ P =
          fibreMapOver (NMarked.relabel NMarked.keepBoth) _ hs' (NMarked.pt 0) ≫ (fibre _ _).ι :=
      (Subcomplex.lift_ι _ _).symm
    rw [← comp_whiskerRight_assoc, fibre_ι_comp, FurtherNotions.NMarked.const_absorbSteps,
      ← reassoc_of% he, hι, ← Category.assoc] at h₁
    have h₂ := ((h₁.areNaturallyEquivalent_of_const hT.1).trans hHQ).comp_left (j ≫ e.inv)
    have e₁ : (j ≫ e.inv) ≫ e.hom ≫ fibreMapOver (NMarked.relabel NMarked.keepBoth) _ hs'
        (NMarked.pt 0) = fibreMapOver (NMarked.relabel NMarked.keepBoth) P hs (NMarked.pt 0) := by
      rw [Category.assoc, e.inv_hom_id_assoc, ← cancel_mono (fibre sT _).ι, Category.assoc, ← hι,
        reassoc_of% hj, FurtherNotions.bilinearDomain.swap_swap_assoc]
      exact (Subcomplex.lift_ι _ _).symm
    have e₂ : (j ≫ e.inv) ≫ barEnds (associativeMonoidal q) _ _ ≫ H =
        bilinearDomain.ends sN rN sM rM ≫ (β_ _ _).hom ≫ (a.inv ⊗ₘ b.inv) ≫ H := by
      have h : barEnds (associativeMonoidal q) _ _ = e.hom ≫ bilinearDomain.ends sM rM sN rN ≫
          (a.inv ⊗ₘ b.inv) := by
        rw [← reassoc_of% hab]
        simp
      rw [← reassoc_of% hje, h]
      simp
    exact e₁ ▸ e₂ ▸ h₂

/-- **The two kinds of targets.**  A linear functor of pairs with values in a module preserves small
colimits in each variable exactly when its balanced value, with values in the underlying
infinity-category, is a bilinear functor. -/
theorem isBilinearFunctor_iff_intervals {rT : T ⟶ V} (hN' : IsCommutativeModule q sN rN)
    (hM' : IsCommutativeModule q sM rM) (hT : IsCoCartesianFibration sT)
    (hr : P ≫ rT = bilinearDomain.toAlgebra sN rN sM rM)
    (hs : P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    (hc : ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
      IsCoCartesianEdge sT (P.app _ e))
    (hQ : modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q) :
    modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P ↔
      IsBilinearFunctor.{w} sM rM sN rN (toPoint _) (toPoint _) .intervals (toPoint _) (toPoint _)
        ((isPullback_intervals hM' hN').isoPullback.hom ≫ Q) := by
  have : InnerFibration sT := hT.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  rw [isBilinearFunctor_intervals_iff hM' hN', Iso.inv_hom_id_assoc]
  exact isBilinearFunctor_iff_isBalancedCocontinuous hN' hM' hT hr hs hc hQ

/-- In short: a linear functor of pairs is bilinear exactly when its balanced value is. -/
theorem isBilinearFunctor_iff_of_isLinear {rT : T ⟶ V} (hN' : IsCommutativeModule q sN rN)
    (hM' : IsCommutativeModule q sM rM) (hT : IsCoCartesianFibration sT)
    (hP : IsLinear sN rN sM rM sT rT P)
    (hQ : modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q) :
    modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P ↔
      IsBilinearFunctor.{w} sM rM sN rN (toPoint _) (toPoint _) .intervals (toPoint _) (toPoint _)
        ((isPullback_intervals hM' hN').isoPullback.hom ≫ Q) :=
  isBilinearFunctor_iff_intervals hN' hM' hT hP.1 hP.2.1 hP.2.2 hQ

end Value

/-! ### The product of subsets -/

section Products

open FurtherNotions
open scoped Pointwise

variable {R : Type} [CommRing R]

/-- **The product of subsets is bilinear.**  The subsets of a commutative ring are a module over
themselves, and their product `A * B` is bilinear as a functor of two variables. -/
theorem product_bilinear :
    let P := product (bilinearDomain.fstVar (OrderedMonoidModule.toBase (Set R))
        (OrderedMonoidModule.toAlgebra (Set R)) (OrderedMonoidModule.toBase (Set R))
        (OrderedMonoidModule.toAlgebra (Set R)))
      (bilinearDomain.sndVar _ _ _ _) (bilinearDomain.toBase _ _ _ _) (φ := NMarked.keepFst)
      (ψ := NMarked.keepSnd) (χ := NMarked.keepBoth) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (bilinearDomain.fstVar_comp _ _ _ _) (bilinearDomain.sndVar_comp _ _ _ _)
      (bilinearDomain.sndVar_comp_algebra _ _ _ _).symm
    modulePairs.IsBilinearFunctor.{w} (OrderedMonoidModule.toBase (Set R))
        (OrderedMonoidModule.toAlgebra (Set R)) (OrderedMonoidModule.toBase (Set R))
        (OrderedMonoidModule.toAlgebra (Set R))
        (OrderedMonoidModule.toBase (Set R)) (OrderedMonoidModule.toAlgebra (Set R)) P ∧
      ∀ (z) (A B : Set R), (bilinearDomain.fstVar _ _ _ _).app (op ⦋0⦌) z =
          nerveEquiv.symm ⟨MarkedFin.of 0, fun _ => A⟩ →
        (bilinearDomain.sndVar _ _ _ _).app _ z = nerveEquiv.symm ⟨MarkedFin.of 0, fun _ => B⟩ →
          P.app _ z = nerveEquiv.symm ⟨MarkedFin.of 0, fun _ => A * B⟩ := by
  have hG := OrderedMonoidModule.isCommutativeModule (Set R)
  obtain ⟨H, hH, hHe⟩ := exists_fibreMapOver_product.{w} (isLUB_image_mul (R := R))
  refine ⟨modulePairs.isBilinearFunctor_iff.2
    ⟨product_toAlgebra, product_toBase, fun e he => ?_, H, hH, ?_⟩, fun z A B hA hB => ?_⟩
  · obtain ⟨h₁, h₂⟩ := (bilinearDomain.isCoCartesianEdge_toBase_iff hG.comp_eq
      hG.isCoCartesianFibration hG.isCoCartesianEdge_map hG e).1 he
    exact isCoCartesianEdge_product h₁ h₂
  · exact hHe ▸ areNaturallyEquivalent_refl _
  · refine (product_app z).trans ((congrArg₂ (fun x y => nerveEquiv.symm (mulMarked x y))
      (congrArg nerveEquiv hA) (congrArg nerveEquiv hB)).trans ?_)
    refine congrArg (fun v => nerveEquiv.symm (OrderedElements.mk (MarkedFin.of 0) v))
      (funext fun i => ?_)
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact mulLast_last (n := 0) _ _

/-- The pairs of subsets of a commutative ring, as pairs of objects of the module of subsets. -/
noncomputable abbrev subsetPairs (R : Type) [CommRing R] : SSet.{0} :=
  modulePairs (OrderedMonoidModule.toBase (Set R)) (OrderedMonoidModule.toAlgebra (Set R))
    (OrderedMonoidModule.toBase (Set R)) (OrderedMonoidModule.toAlgebra (Set R))

/-- The product of two subsets, as a functor of pairs. -/
noncomputable abbrev subsetProduct (R : Type) [CommRing R] :
    subsetPairs R ⟶ nerve (OrderedElements (OrderedMonoidModule.actionFunctor (Set R))) :=
  product (bilinearDomain.fstVar (OrderedMonoidModule.toBase (Set R))
      (OrderedMonoidModule.toAlgebra (Set R)) (OrderedMonoidModule.toBase (Set R))
      (OrderedMonoidModule.toAlgebra (Set R)))
    (bilinearDomain.sndVar _ _ _ _) (bilinearDomain.toBase _ _ _ _) (φ := NMarked.keepFst)
    (ψ := NMarked.keepSnd) (χ := NMarked.keepBoth) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (bilinearDomain.fstVar_comp _ _ _ _) (bilinearDomain.sndVar_comp _ _ _ _)
    (bilinearDomain.sndVar_comp_algebra _ _ _ _).symm

/-- In short: the product of subsets is bilinear. -/
theorem isBilinearFunctor_subsetProduct :
    modulePairs.IsBilinearFunctor.{w} (OrderedMonoidModule.toBase (Set R))
      (OrderedMonoidModule.toAlgebra (Set R)) (OrderedMonoidModule.toBase (Set R))
      (OrderedMonoidModule.toAlgebra (Set R)) (OrderedMonoidModule.toBase (Set R))
      (OrderedMonoidModule.toAlgebra (Set R)) (subsetProduct R) :=
  product_bilinear.1

/-- On a pair of subsets `A` and `B` its value is `A * B`. -/
theorem subsetProduct_app {z : (subsetPairs R) _⦋0⦌} {A B : Set R}
    (hA : (bilinearDomain.fstVar _ _ _ _).app _ z = nerveEquiv.symm ⟨MarkedFin.of 0, fun _ => A⟩)
    (hB : (bilinearDomain.sndVar _ _ _ _).app _ z = nerveEquiv.symm ⟨MarkedFin.of 0, fun _ => B⟩) :
    (subsetProduct R).app _ z = nerveEquiv.symm ⟨MarkedFin.of 0, fun _ => A * B⟩ :=
  (product_bilinear.{0}).2 z A B hA hB

/-- **Bilinearity is a condition.**  The functor `(A * B) ∩ I` of two subsets and an ideal `I`
commutes with the structure maps and preserves unions in each variable, but is not bilinear, as
`A * (B ∩ I)` can be smaller than `(A * B) ∩ I`. -/
theorem ideal_product_not_mem {I : Ideal R} (hI : I ≠ ⊤) :
    homVertexEquiv _ _ (product (bilinearDomain.fstVar (OrderedMonoidModule.toBase (Set R))
          (OrderedMonoidModule.toAlgebra (Set R)) (OrderedMonoidModule.toBase (Set R))
          (OrderedMonoidModule.toAlgebra (Set R)))
        (bilinearDomain.sndVar _ _ _ _) (bilinearDomain.toBase _ _ _ _) (φ := NMarked.keepFst)
        (ψ := NMarked.keepSnd) (χ := NMarked.keepBoth) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (bilinearDomain.fstVar_comp _ _ _ _) (bilinearDomain.sndVar_comp _ _ _ _)
        (bilinearDomain.sndVar_comp_algebra _ _ _ _).symm ≫ idealFunctor I) ∉
      (modulePairs.bilinearFunctors.{w} (OrderedMonoidModule.toBase (Set R))
        (OrderedMonoidModule.toAlgebra (Set R)) (OrderedMonoidModule.toBase (Set R))
        (OrderedMonoidModule.toAlgebra (Set R))
        (OrderedMonoidModule.toBase (Set R)) (OrderedMonoidModule.toAlgebra (Set R))).obj
          (op ⦋0⦌) := by
  intro h
  have hG := OrderedMonoidModule.isCommutativeModule (Set R)
  have hb := (mem_bilinearFunctors_iff _ _ _ _ _ _ _ _ _ _).1 h
  rw [Equiv.symm_apply_apply] at hb
  obtain ⟨-, -, hc, -⟩ := hb
  let v : Fin 2 → Set R := ![I, {1}]
  obtain ⟨x, h₁, h₂, h₃⟩ := bilinearDomain.exists_app (sN := OrderedMonoidModule.toBase (Set R))
    (rN := OrderedMonoidModule.toAlgebra (Set R)) (sM := OrderedMonoidModule.toBase (Set R))
    (rM := OrderedMonoidModule.toAlgebra (Set R)) (n := 0)
    (nerveEquiv.symm ⟨MarkedFin.of 1, v⟩) (nerveEquiv.symm ⟨MarkedFin.of 1, v⟩)
    (NMarked.pt.{0} (ι := Fin 2) 1) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) rfl
  obtain ⟨e, rfl, he, he₁, he₂⟩ := bilinearDomain.exists_edge_lift_variables hG.comp_eq
    hG.isCoCartesianFibration hG.isCoCartesianEdge_map hG x (ComposableArrows.mk₁
      (fun _ => MarkedPos.marked 1 : MarkedFin.of.{0} (ι := Fin 2) 1 ⟶ MarkedFin.of 0))
    (h₃ ▸ ComposableArrows.ext₀ rfl)
  have he' := hc e (bilinearDomain.isCoCartesianEdge_of_variables hG.comp_eq hG he₁ he₂)
  refine not_isCoCartesianEdge_laxFunctor (mul_idealPart_le I)
    (v := mulLast v v) ?_ (isCoCartesianEdge_product he₁ he₂) ?_ ?_ he'
  · have e₀ : mulLast v v 0 = (I : Set R) := mulLast_castSucc v v 0
    have e₁ : mulLast v v 1 = {1} := (mulLast_last v v).trans (by simp [v])
    rw [e₀, e₁]
    exact mul_idealPart_ne I hI
  · refine (δ_naturality_apply _ 1 e).symm.trans ((product_app _).trans ?_)
    exact congrArg nerveEquiv.symm (congrArg₂ mulMarked (congrArg nerveEquiv h₁)
      (congrArg nerveEquiv h₂))
  · exact (congrArg (fun F : _ ⟶ NMarked.{0} Unit => F.app (op ⦋1⦌) e) product_toBase).trans
      ((congrArg ((NMarked.relabel NMarked.keepBoth).app _) he).trans (nerveMap_app_mk₁ _ _))

end Products

/-! ### Other properties of bilinear functors -/

/-- For two modules that are points over the sets, the bilinear domain is the sets with two
marked points. -/
theorem isIso_toBase :
    IsIso (bilinearDomain.toBase (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
      NMarked.collapse) := by
  suffices h : ∀ Δ, Function.Bijective ((bilinearDomain.toBase (𝟙 (NMarked.{u} Unit))
      NMarked.collapse (𝟙 _) NMarked.collapse).app Δ) by
    have := fun Δ => (isIso_iff_bijective _).2 (h Δ)
    exact NatIso.isIso_of_isIso_app _
  intro Δ
  have hc : ∀ c : (NMarked.{u} (Fin 2)).obj Δ,
      NMarked.collapse.app Δ ((NMarked.relabel NMarked.keepFst).app Δ c) =
        NMarked.collapse.app Δ ((NMarked.relabel NMarked.keepSnd).app Δ c) := fun c =>
    (congrArg (fun F => F.app Δ c) (NMarked.relabel_comp_collapse NMarked.keepFst)).trans
      (congrArg (fun F => F.app Δ c) (NMarked.relabel_comp_collapse NMarked.keepSnd)).symm
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · obtain ⟨z, -, huniq⟩ := existsUnique_simplex (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
      NMarked.collapse Δ _ _ _ rfl rfl (hc ((bilinearDomain.toBase _ _ _ _).app Δ a))
    refine (huniq a ⟨?_, ?_, rfl⟩).trans (huniq b ⟨?_, ?_, hab.symm⟩).symm
    · exact congrArg (fun F => F.app Δ a) (bilinearDomain.fstVar_comp _ _ _ _)
    · exact congrArg (fun F => F.app Δ a) (bilinearDomain.sndVar_comp _ _ _ _)
    · exact (congrArg (fun F => F.app Δ b) (bilinearDomain.fstVar_comp _ _ _ _)).trans
        (congrArg ((NMarked.relabel _).app Δ) hab.symm)
    · exact (congrArg (fun F => F.app Δ b) (bilinearDomain.sndVar_comp _ _ _ _)).trans
        (congrArg ((NMarked.relabel _).app Δ) hab.symm)
  · obtain ⟨z, ⟨-, -, hz⟩, -⟩ := existsUnique_simplex (𝟙 (NMarked.{u} Unit)) NMarked.collapse
      (𝟙 _) NMarked.collapse Δ _ _ c rfl rfl (hc c)
    exact ⟨z, hz⟩

/-- A section that moves a coCartesian edge is not bilinear, though over the empty set it is a
functor of two points that preserves colimits in each variable. -/
theorem section_not_bilinear :
    ¬ modulePairs.IsBilinearFunctor.{w} (𝟙 (NMarked.{0} Unit)) NMarked.collapse (𝟙 _)
        NMarked.collapse (pullback.snd (JoinFam.proj Prop) NMarked.collapse)
        (pullback.snd _ _ ≫ NMarked.collapse)
        (bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth ≫ TruthSection.map) := by
  rintro ⟨-, -, hco, -⟩
  obtain ⟨e, he, hne⟩ := TruthSection.exists_not_isCoCartesianEdge
  have := isIso_toBase
  let c : (NMarked.{0} (Fin 2)) _⦋1⦌ :=
    ComposableArrows.mk₁ (fun i => i.elim0 : MarkedFin.of.{0} (ι := Fin 2) 0 ⟶ MarkedFin.of 1)
  let b := (inv (bilinearDomain.toBase (𝟙 (NMarked.{0} Unit)) NMarked.collapse (𝟙 _)
    NMarked.collapse)).app _ c
  refine hne ?_
  have hb : (bilinearDomain.toBase (𝟙 (NMarked.{0} Unit)) NMarked.collapse (𝟙 _)
      NMarked.collapse).app _ b = c :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg
      (fun F : NMarked.{0} (Fin 2) ⟶ NMarked.{0} (Fin 2) => F.app (op ⦋1⦌) c)
      (IsIso.inv_hom_id _))
  have hc : (NMarked.relabel NMarked.keepBoth).app _ c = e :=
    (nerveMap_app_mk₁ _ _).trans ((congrArg ComposableArrows.mk₁
      (funext fun i => i.elim0)).trans he.symm)
  have := hco b (isCoCartesianEdge_of_isIso _ b)
  simp only [NatTrans.comp_app_apply] at this
  rwa [hb, hc] at this

/-- A functor of two variables that does not commute with the maps to the algebra is not
bilinear. -/
theorem not_over_algebra_bilinear :
    ¬ modulePairs.IsBilinearFunctor.{w} (𝟙 (NMarked.{0} Unit))
        (SSet.const (nerveEquiv.symm True) : _ ⟶ nerve Prop) (𝟙 _)
        (SSet.const (nerveEquiv.symm True) : _ ⟶ nerve Prop)
        (𝟙 _) (SSet.const (nerveEquiv.symm False))
        (bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth) := fun h => by
  obtain ⟨z, -, -⟩ := existsUnique_simplex (𝟙 (NMarked.{0} Unit))
    (SSet.const (nerveEquiv.symm True) : _ ⟶ nerve Prop) (𝟙 _)
    (SSet.const (nerveEquiv.symm True) : _ ⟶ nerve Prop) (op ⦋0⦌) _ _
    (NMarked.pt.{0} (ι := Fin 2) 0) rfl rfl rfl
  have := congrArg (fun φ => nerveEquiv (φ.app (op ⦋0⦌) z)) h.1
  exact cast this.symm trivial

/-! ### Tensor products -/

variable (q : V ⟶ NFin.{u})

section Universal

variable {q sN rN sM rM sT rT} {hN : rN ≫ q = sN ≫ NMarked.collapse}
  {hM : rM ≫ q = sM ≫ NMarked.collapse} {P : modulePairs sN rN sM rM ⟶ T}
  {Q : pullback (rightRestrictionToMonoidal q sM rM hM)
    (commutativeModuleRestrictionToMonoidal q sN rN hN) ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})}
  (hP : IsModuleTensorProduct.{w} q sN rN sM rM sT rT P)
  (hQ : modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q)

include hP hQ

/-- **The universal property.**  Each balanced functor to an infinity-category with small colimits
factors through the tensor product by a functor that preserves small colimits, which is unique up to
natural equivalence. -/
theorem exists_unique_factor {E : SSet.{u}} [Quasicategory E] (hE : HasSmallColimits.{w} E)
    {G : pullback (rightRestrictionToMonoidal q sM rM hM)
      (commutativeModuleRestrictionToMonoidal q sN rN hN) ⟶ E}
    (hG : IsBalancedCocontinuous.{w} (associativeMonoidal q) _ _ G) :
    ∃ φ : (fibre sT (NMarked.pt 0) : SSet.{u}) ⟶ E, SSet.PreservesSmallColimits.{w} φ ∧
      AreNaturallyEquivalent (Q ≫ φ) G ∧ ∀ ψ, SSet.PreservesSmallColimits.{w} ψ →
        AreNaturallyEquivalent (Q ≫ ψ) G → AreNaturallyEquivalent φ ψ := by
  obtain ⟨-, _, _, hT, ⟨-, hPs, -⟩, Q₀, hQ₀, -, hu⟩ := hP
  obtain ⟨R, hR, hRe⟩ := hu E inferInstance hE
  have e := (existsUnique_isBalancedValue hT.1.isCoCartesianFibration hPs).2 hQ hQ₀
  obtain ⟨φ, hφ, hφG⟩ := CocontinuousRestriction.exists_factor hR hRe (G := G)
    ((vertex_mem_fullSubcomplex_iff _).2
      (show IsBalancedCocontinuous.{w} _ _ _ _ by rwa [Equiv.symm_apply_apply]))
  exact ⟨φ, hφ, (e.comp_right φ).trans hφG, fun ψ hψ hψG =>
    CocontinuousRestriction.areNaturallyEquivalent hR hRe hφ hψ
      (hφG.trans (hψG.symm.trans (e.comp_right ψ)))⟩

/-- The balanced value of a tensor product is balanced and preserves small colimits in each
variable. -/
theorem isBalancedCocontinuous :
    IsBalancedCocontinuous.{w} (associativeMonoidal q) (rightRestrictionToMonoidal q sM rM hM)
      (commutativeModuleRestrictionToMonoidal q sN rN hN) Q := by
  obtain ⟨-, _, _, hT, ⟨-, hPs, -⟩, Q₀, hQ₀, hb, -⟩ := hP
  have := hT.1.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  exact hb.of_areNaturallyEquivalent
    ((existsUnique_isBalancedValue hT.1.isCoCartesianFibration hPs).2 hQ₀ hQ)

/-- **Tensor products are unique** up to an equivalence under the bar construction. -/
theorem exists_equivalence_of_tensors {T' : SSet.{u}} {sT' : T' ⟶ NMarked.{u} Unit} {rT' : T' ⟶ V}
    {P' : modulePairs sN rN sM rM ⟶ T'} (hP' : IsModuleTensorProduct.{w} q sN rN sM rM sT' rT' P')
    {Q' : pullback (rightRestrictionToMonoidal q sM rM hM)
      (commutativeModuleRestrictionToMonoidal q sN rN hN) ⟶ (fibre sT' (NMarked.pt 0) : SSet.{u})}
    (hQ' : modulePairs.IsBalancedValue q sN rN sM rM sT' hN hM P' Q') :
    ∃ φ : (fibre sT (NMarked.pt 0) : SSet.{u}) ⟶ fibre sT' (NMarked.pt 0),
      IsEquivalence φ ∧ AreNaturallyEquivalent (Q ≫ φ) Q' := by
  have hT := hP.2.2.2.1
  have hT' := hP'.2.2.2.1
  have := hT.1.isCoCartesianFibration.1
  have := hT'.1.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre sT' (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have hc : HasSmallColimits.{w} (fibre sT (NMarked.pt 0) : SSet.{u}) :=
    FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK => hT.hasColimitsOfShape_fibre hK
  have hc' : HasSmallColimits.{w} (fibre sT' (NMarked.pt 0) : SSet.{u}) :=
    FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK => hT'.hasColimitsOfShape_fibre hK
  have hb := isBalancedCocontinuous hP hQ
  have hb' := isBalancedCocontinuous hP' hQ'
  obtain ⟨φ, hφ, e, -⟩ := exists_unique_factor hP hQ hc' hb'
  obtain ⟨ψ, hψ, e', -⟩ := exists_unique_factor hP' hQ' hc hb
  obtain ⟨χ, -, -, h⟩ := exists_unique_factor hP hQ hc hb
  obtain ⟨χ', -, -, h'⟩ := exists_unique_factor hP' hQ' hc' hb'
  have e₁ := (e.comp_right ψ).trans e'
  have e₂ := (e'.comp_right φ).trans e
  rw [Category.assoc] at e₁ e₂
  refine ⟨φ, ⟨inferInstance, inferInstance, ψ, ?_, ?_⟩, e⟩
  · exact (h (𝟙 _) (PresentableObj.preservesSmallColimits_id _)
      (by rw [Category.comp_id]; exact areNaturallyEquivalent_refl _)).symm.trans
        (h _ (PresentableObj.preservesSmallColimits_comp hφ hψ) e₁)
  · exact (h' _ (PresentableObj.preservesSmallColimits_comp hψ hφ) e₂).symm.trans
      (h' (𝟙 _) (PresentableObj.preservesSmallColimits_id _)
        (by rw [Category.comp_id]; exact areNaturallyEquivalent_refl _))

end Universal

section Properties

variable {q sN rN sM rM sT rT} {P : modulePairs sN rN sM rM ⟶ T}
  (hP : IsModuleTensorProduct.{w} q sN rN sM rM sT rT P)

include hP

/-- Tensor products are those of modules with small colimits. -/
theorem hasSmallColimits :
    HasSmallColimits.{w} (fibre sN (NMarked.pt 0) : SSet.{u}) ∧
      HasSmallColimits.{w} (fibre sM (NMarked.pt 0) : SSet.{u}) ∧
        HasSmallColimits.{w} (fibre sT (NMarked.pt 0) : SSet.{u}) := by
  have h {K : SSet.{u}} {s : K ⟶ NMarked.{u} Unit} {r : K ⟶ V}
      (h : IsPresentableCommutativeModule.{w} q s r) :
      HasSmallColimits.{w} (fibre s (NMarked.pt 0) : SSet.{u}) := by
    have := h.1.isCoCartesianFibration.1
    have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
    have : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
    exact FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK =>
      h.hasColimitsOfShape_fibre hK
  exact ⟨h hP.2.1, h hP.2.2.1, h hP.2.2.2.1⟩

/-- The functor of pairs of a tensor product is bilinear. -/
theorem isBilinearFunctor : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P := by
  obtain ⟨-, hN, hM, hT, ⟨hr, hs, hc⟩, Q, hQ, hb, -⟩ := hP
  exact (isBilinearFunctor_iff_isBalancedCocontinuous hN.1 hM.1 hT.1.isCoCartesianFibration hr hs hc
    hQ).2 hb

/-- **Linear functors out of a tensor product are determined by their values on pairs.** -/
theorem areNaturallyEquivalent_of_comp {E : SSet.{u}} {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}
    (hE : IsPresentableCommutativeModule.{w} q sE rE) {F G : T ⟶ E}
    (hF : IsCocontinuousModuleFunctor.{w} sT rT sE rE F)
    (hG : IsCocontinuousModuleFunctor.{w} sT rT sE rE G) (h : P ≫ F = P ≫ G) :
    AreNaturallyEquivalent (fibreMap F hF.2.1 (NMarked.pt 0))
      (fibreMap G hG.2.1 (NMarked.pt 0)) := by
  obtain ⟨Q, hQ, -⟩ := hP.2.2.2.2.2
  have hEs := hE.1.isCoCartesianFibration
  have := hEs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sE (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have hc : HasSmallColimits.{w} (fibre sE (NMarked.pt 0) : SSet.{u}) :=
    FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK => hE.hasColimitsOfShape_fibre hK
  have e := ((isBalancedValue_iff.1 hQ).comp F hF.2.1 hF.2.2.1).areNaturallyEquivalent hEs
    ((isBalancedValue_iff.1 hQ).comp G hG.2.1 hG.2.2.1)
    (by
      rw [Category.assoc, Category.assoc, h]
      exact AreNaturallyEquivalentOver.refl sE _)
  obtain ⟨χ, -, -, hχ⟩ := exists_unique_factor hP hQ hc
    ((isBalancedCocontinuous hP hQ).comp hG.2.2.2)
  exact (hχ _ hF.2.2.2 e).symm.trans (hχ _ hG.2.2.2 (areNaturallyEquivalent_refl _))

end Properties

/-- **The relative tensor product.**  Let the monoidal infinity-category underlying `q` act
cocontinuously on both modules.  A linear functor of pairs exhibits a module as the tensor product
exactly when its balanced value exhibits the underlying infinity-category as the tensor product
among infinity-categories with small colimits. -/
theorem isModuleTensorProduct_iff_isRelativeTensor {V N M T : SSet.{w + 1}}
    {q : V ⟶ NFin.{w + 1}} {sN : N ⟶ NMarked.{w + 1} Unit} {rN : N ⟶ V}
    {sM : M ⟶ NMarked.{w + 1} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{w + 1} Unit} {rT : T ⟶ V}
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM)
    (hT : IsPresentableCommutativeModule.{w} q sT rT)
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal (associativeMonoidal q))
      (rightRestrictionToMonoidal q sM rM hM.1.comp_eq))
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq))
    {P : modulePairs sN rN sM rM ⟶ T} (hP : P ≫ rT = bilinearDomain.toAlgebra sN rN sM rM ∧
      P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth ∧
      ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
        IsCoCartesianEdge sT (P.app _ e))
    {Q : pullback (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) ⟶
        (fibre sT (NMarked.pt 0) : SSet.{w + 1})}
    (hQ : modulePairs.IsBalancedValue q sN rN sM rM sT hN.1.comp_eq hM.1.comp_eq P Q) :
    IsModuleTensorProduct.{w} q sN rN sM rM sT rT P ↔
      FurtherTheory.IsRelativeTensor.{w} (associativeMonoidal q)
        (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) Q := by
  have := hT.1.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{w + 1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{w + 1}) := quasicategory_fibre _ _
  refine ⟨fun h => ?_, fun h =>
    ⟨hq, hN, hM, hT, hP, Q, hQ, h.isBalancedCocontinuous, h.universal⟩⟩
  obtain ⟨Q₀, hQ₀, hb, hu⟩ := h.2.2.2.2.2
  have hc : HasSmallColimits.{w} (fibre sT (NMarked.pt 0) : SSet.{w + 1}) :=
    FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK => hT.hasColimitsOfShape_fibre hK
  exact FurtherTheory.IsRelativeTensor.of_areNaturallyEquivalent
    ⟨hr, hl, inferInstance, hc, hb, hu⟩
    ((existsUnique_isBalancedValue hT.1.isCoCartesianFibration hP.2.1).2 hQ₀ hQ)


/-- In short: a linear functor of pairs exhibits a tensor product of modules exactly when its balanced
value exhibits a relative tensor product. -/
theorem isModuleTensorProduct_iff_of_isLinear {V N M T : SSet.{w + 1}}
    {q : V ⟶ NFin.{w + 1}} {sN : N ⟶ NMarked.{w + 1} Unit} {rN : N ⟶ V}
    {sM : M ⟶ NMarked.{w + 1} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{w + 1} Unit} {rT : T ⟶ V}
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM)
    (hT : IsPresentableCommutativeModule.{w} q sT rT)
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal (associativeMonoidal q))
      (rightRestrictionToMonoidal q sM rM hM.1.comp_eq))
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq))
    {P : modulePairs sN rN sM rM ⟶ T} (hP : IsLinear sN rN sM rM sT rT P)
    {Q : pullback (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) ⟶
        (fibre sT (NMarked.pt 0) : SSet.{w + 1})}
    (hQ : modulePairs.IsBalancedValue q sN rN sM rM sT hN.1.comp_eq hM.1.comp_eq P Q) :
    IsModuleTensorProduct.{w} q sN rN sM rM sT rT P ↔
      FurtherTheory.IsRelativeTensor.{w} (associativeMonoidal q)
        (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) Q :=
  isModuleTensorProduct_iff_isRelativeTensor hq hN hM hT hr hl hP hQ

/-- The first projection exhibits no tensor product. -/
theorem projection_not_tensor :
    ¬ IsModuleTensorProduct.{w} (𝟙 NFin.{0}) (snd (nerve Prop) (NMarked.{0} Unit))
      (snd _ _ ≫ NMarked.collapse) (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
      (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
      (pairing (fst (nerve Prop) (nerve Prop))) :=
  fun h => conjunction_bilinear_projection_not.2.2 (isBilinearFunctor h)

/-! ### The unit and zero -/

section Unit

open FurtherNotions FoundationalLemmas.TensorPresentable

variable {C : SymmetricMonoidalInfinityCategory.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ C.total}

/-- **The algebra is a unit.**  The action of a presentably symmetric monoidal infinity-category on
a presentable module exhibits the module as the tensor product of both. -/
theorem exists_action_isModuleTensorProduct (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hM : IsPresentableCommutativeModule.{w} C.proj s r) :
    ∃ act : modulePairs (selfModule.toBase C.proj) (selfModule.toAlgebra C.proj) s r ⟶ M,
      IsSelfAction hM.1 act ∧
        IsModuleTensorProduct.{w} C.proj (selfModule.toBase C.proj) (selfModule.toAlgebra C.proj)
          s r s r act := by
  obtain ⟨act, ha⟩ := IsSelfAction.exists_action hM.1
  exact ⟨act, ha, ha.isModuleTensorProduct
    ((FurtherNotions.isPresentableCommutativeModule_selfModule_iff C).2 hC) hM⟩

/-- Over the rational vector spaces these are the tensor product of themselves with themselves. -/
theorem exists_vect_tensor_vect :
    ∃ P, IsModuleTensorProduct.{0} RatVect.proj (selfModule.toBase RatVect.proj)
      (selfModule.toAlgebra RatVect.proj) (selfModule.toBase RatVect.proj)
      (selfModule.toAlgebra RatVect.proj) (selfModule.toBase RatVect.proj)
      (selfModule.toAlgebra RatVect.proj) P := by
  have h := PresentablyMonoidalSanity.isPresentablySymmetricMonoidal_vectTensor.1
  obtain ⟨P, -, hP⟩ := exists_action_isModuleTensorProduct h
    ((FurtherNotions.isPresentableCommutativeModule_selfModule_iff _).2 h)
  exact ⟨P, hP⟩

/-- **The module structure of a tensor product is determined.**  Every tensor product of the algebra
and a module `M` is equivalent to `M` by a linear functor, over all sets and not only over the empty
one. -/
theorem exists_linear_equivalence_of_unit (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hM : IsPresentableCommutativeModule.{w} C.proj s r) {sT : T ⟶ NMarked.{u} Unit}
    {rT : T ⟶ C.total}
    {P : modulePairs (selfModule.toBase C.proj) (selfModule.toAlgebra C.proj) s r ⟶ T}
    (hP : IsModuleTensorProduct.{w} C.proj (selfModule.toBase C.proj) (selfModule.toAlgebra C.proj)
      s r sT rT P) :
    ∃ F : M ⟶ T, IsCocontinuousModuleFunctor.{w} s r sT rT F ∧ IsEquivalence F := by
  obtain ⟨act, ha, hact⟩ := exists_action_isModuleTensorProduct hC hM
  obtain ⟨F, hF, h⟩ := (ha.isUniversalBilinear
    ((FurtherNotions.isPresentableCommutativeModule_selfModule_iff C).2 hC) hM).exists_factor hP.2.2.2.1
      (isBilinearFunctor hP)
  have hT := hP.2.2.2.1.1
  have := hT.isCoCartesianFibration.1
  have := hM.1.isCoCartesianFibration.1
  have := hT.innerFibration_lift
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨Q, hQ, -⟩ := hact.2.2.2.2.2
  obtain ⟨Q', hQ', -⟩ := hP.2.2.2.2.2
  obtain ⟨φ, hφ, e⟩ := exists_equivalence_of_tensors hact hQ hP hQ'
  have hPF : AreNaturallyEquivalentOver sT (act ≫ F) P := by
    have hs : lift sT rT ≫ fst _ _ = sT := lift_fst _ _
    have : InnerFibration (lift sT rT ≫ fst _ _) := by rwa [hs]
    have h' := (AreEquivalentSections.areNaturallyEquivalentOver
      (by rw [comp_lift, Category.assoc, Category.assoc, hF.1, hF.2.choose, ha.comp_algebra,
        ha.comp_base]) h).comp_base (b := fst _ _)
    rwa [hs] at h'
  have e' := ((isBalancedValue_iff.1 hQ).comp F hF.2.1 hF.2.2.1).areNaturallyEquivalent
    hT.isCoCartesianFibration (isBalancedValue_iff.1 hQ') (by
      simpa only [Category.assoc] using CatTransfer.areNaturallyEquivalentOver_comp_left _
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ hPF))
  obtain ⟨χ, -, -, hχ⟩ := exists_unique_factor hact hQ
    (FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK =>
      hP.2.2.2.1.hasColimitsOfShape_fibre hK) (isBalancedCocontinuous hP hQ')
  exact ⟨F, hF, hM.1.isEquivalence_of_underlying hT hF.1 hF.2.1 hF.2.2.1
    (hφ.of_areNaturallyEquivalent
      ((hχ φ hφ.preservesSmallColimits e).symm.trans (hχ _ hF.2.2.2 e')))⟩

end Unit

section Zero

variable {q sN rN sM rM sT rT}

/-- **The tensor product with zero is zero.**  If all objects of `N` and of `T` are initial, every
linear functor of pairs exhibits `T` as the tensor product of `M` and `N`. -/
theorem isModuleTensorProduct_of_zero
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM)
    (hT : IsPresentableCommutativeModule.{w} q sT rT)
    (hN₀ : ∀ z, IsHomInitial (fibre sN (NMarked.pt 0) : SSet.{u}) z)
    (hT₀ : ∀ z, IsHomInitial (fibre sT (NMarked.pt 0) : SSet.{u}) z)
    {P : modulePairs sN rN sM rM ⟶ T} (hr : P ≫ rT = bilinearDomain.toAlgebra sN rN sM rM)
    (hs : P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    (hc : ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
      IsCoCartesianEdge sT (P.app _ e)) :
    IsModuleTensorProduct.{w} q sN rN sM rM sT rT P := by
  have hTs := hT.1.isCoCartesianFibration
  have := hTs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨-, t, -⟩ := hT.exists_isHomInitial
  obtain ⟨Q, hQ⟩ := (existsUnique_isBalancedValue (Q := SSet.const t) (Q' := SSet.const t)
    (hN := hN.1.comp_eq) (hM := hM.1.comp_eq) hTs hs).1
  have hi : ∀ {x y : (fibre sT (NMarked.pt 0) : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e := fun e =>
    (isStronglyInitial_of_isHomInitial (hT₀ _)).isInvertibleEdge
      (isStronglyInitial_of_isHomInitial (hT₀ _)) e
  have hb : IsBalancedCocontinuous.{w} (associativeMonoidal q)
      (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) Q := by
    refine ⟨fun e _ => hi _, SSet.const t, ⟨fun y => ?_, fun x => ?_⟩, ?_⟩
    · rw [comp_const]
      exact preservesSmallColimits_const_of_isHomInitial (hT₀ t)
    · rw [comp_const]
      exact preservesSmallColimits_const_of_isHomInitial (hT₀ t)
    · obtain ⟨H, h₀, h₁⟩ := exists_transformation_of_isHomInitial
        ((fibre (barToBase (associativeMonoidal q) _ _) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ Q)
        (barEnds _ _ _ ≫ SSet.const t) fun _ => hT₀ _
      exact ⟨H, h₀, h₁, fun _ => hi _⟩
  refine ⟨hq, hN, hM, hT, ⟨hr, hs, hc⟩, Q, hQ, hb, fun E _ hE => ?_⟩
  obtain ⟨z, hz⟩ := FurtherTheory.exists_isHomInitial_of_hasSmallColimits hE
  let x : (cocontinuousFunctors.{w} (fibre sT (NMarked.pt 0)) E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv _ E (SSet.const z), (mem_cocontinuousFunctors_iff _).2 (by
      rw [Equiv.symm_apply_apply]
      exact preservesSmallColimits_const_of_isHomInitial hz)⟩
  refine ⟨balancedRestriction hb E, balancedRestriction_ι hb E, isEquivalence_of_initialValued
    ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ ⟨((balancedRestriction hb E).app _ x).1,
      (vertex_mem_fullSubcomplex_iff _).1 ((balancedRestriction hb E).app _ x).2⟩
    (fun F hF a => ?_) (fun F hF b => ?_) _⟩
  · exact isHomInitial_app_of_preservesSmallColimits
      ((mem_cocontinuousFunctors_iff F).1 ((vertex_mem_fullSubcomplex_iff _).2 hF)) (hT₀ a)
  · refine FurtherTheory.isHomInitial_app_of_zero_right (FurtherNotions.isLeftTensored_right hM.1)
      hN.2.1 (fun z => ?_) hF b
    obtain ⟨-, -, b, -⟩ := FurtherNotions.bilinearDomain.exists_ends_ofBar q sM rM sN rN hM.1.comp_eq
      hN.1.comp_eq
    have := isHomInitial_app_of_preservesSmallColimits.{w} (F := b.inv)
      (fun K _ p c hc => mapsToColimit_of_isIso _ hc) (hN₀ (b.hom.app _ z))
    rwa [← NatTrans.comp_app_apply, b.hom_inv_id] at this

end Zero

/-- For two points the map to the algebra is that of the merged point. -/
theorem toAlgebra_point :
    bilinearDomain.toAlgebra (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _) NMarked.collapse =
      (bilinearDomain.toBase (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _) NMarked.collapse ≫
        NMarked.relabel NMarked.keepBoth) ≫ NMarked.collapse := by
  rw [bilinearDomain.toAlgebra, ← Category.comp_id (bilinearDomain.fstVar _ _ _ _),
    bilinearDomain.fstVar_comp, Category.assoc, Category.assoc, NMarked.relabel_comp_collapse,
    NMarked.relabel_comp_collapse]

/-- Over the trivial symmetric monoidal infinity-category the point is the tensor product of two
points. -/
theorem point_tensor_point :
    IsModuleTensorProduct.{w} (𝟙 NFin.{u}) (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _)
      NMarked.collapse (𝟙 (NMarked.{u} Unit)) NMarked.collapse
      (bilinearDomain.toBase (𝟙 (NMarked.{u} Unit)) NMarked.collapse (𝟙 _) NMarked.collapse ≫
        NMarked.relabel NMarked.keepBoth) :=
  have h := PointModule.isPresentable.{w, u}
  isModuleTensorProduct_of_zero
    ⟨_, PresentablyMonoidalSanity.isPresentablySymmetricMonoidal_id⟩ h h h
    (PointModule.isHomInitial_fibre _ _)
    (PointModule.isHomInitial_fibre _ _) toAlgebra_point.symm (Category.comp_id _)
    fun _ _ => isCoCartesianEdge_id _

/-- **The algebra has to be presentable**: over the truth values with disjunction, which does not
preserve the empty colimit in each variable, no modules have a tensor product. -/
theorem not_isModuleTensorProduct_disjunction {rN : N ⟶ nerve PropFam.{u}}
    {rM : M ⟶ nerve PropFam} {P : modulePairs sN rN sM rM ⟶ T} {sT rT} :
    ¬ IsModuleTensorProduct.{w} PropFam.proj.{u} sN rN sM rM sT rT P := fun h =>
  PresentablyMonoidalSanity.not_isPresentablySymmetricMonoidal_truthValues h.1.choose_spec

/-! ### The zero pairing of the truth values -/

/-- For the truth values as modules over themselves the first variable of a coCartesian edge of
the bilinear domain is coCartesian. -/
theorem isCoCartesianEdge_fstVar
    (e : (modulePairs TruthZero.base TruthZero.alg TruthZero.base TruthZero.alg) _⦋1⦌)
    (he : IsCoCartesianEdge (bilinearDomain.toBase _ _ _ _) e) :
    IsCoCartesianEdge TruthZero.base ((bilinearDomain.fstVar _ _ _ _).app _ e) := by
  let D := modulePairs TruthZero.base TruthZero.alg TruthZero.base TruthZero.alg
  let F := OrderedMonoidModule.actionFunctor TruthZero.Truth
  let c := (bilinearDomain.toBase TruthZero.base TruthZero.alg TruthZero.base TruthZero.alg).app _ e
  let fx := bilinearDomain.fstVar TruthZero.base TruthZero.alg TruthZero.base TruthZero.alg
  let fy := bilinearDomain.sndVar TruthZero.base TruthZero.alg TruthZero.base TruthZero.alg
  obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective (fx.app (op ⦋1⦌) e)
  obtain ⟨a', b', f', hf'⟩ := ComposableArrows.mk₁_surjective (fy.app (op ⦋1⦌) e)
  change IsCoCartesianEdge TruthZero.base (fx.app (op ⦋1⦌) e)
  rw [hf]
  refine (OrderedElements.isCoCartesianEdge_iff _ f).2 (le_antisymm f.2 ?_)
  let g : a ⟶ (⟨b.base, F.map f.1 a.val⟩ : OrderedElements F) := ⟨f.1, le_rfl⟩
  let g' : a' ⟶ (⟨b'.base, F.map f'.1 a'.val⟩ : OrderedElements F) := ⟨f'.1, le_rfl⟩
  have hx : TruthZero.base.app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      (NMarked.relabel NMarked.keepFst).app _ c := by
    refine (nerveMap_app_mk₁ _ g).trans ((nerveMap_app_mk₁ _ f).symm.trans ?_)
    exact (congrArg (TruthZero.base.app (op ⦋1⦌)) hf).symm.trans
      (congrArg (fun φ => φ.app (op ⦋1⦌) e) (bilinearDomain.fstVar_comp _ _ _ _))
  have hy : TruthZero.base.app (op ⦋1⦌) (ComposableArrows.mk₁ g') =
      (NMarked.relabel NMarked.keepSnd).app _ c := by
    refine (nerveMap_app_mk₁ _ g').trans ((nerveMap_app_mk₁ _ f').symm.trans ?_)
    exact (congrArg (TruthZero.base.app (op ⦋1⦌)) hf').symm.trans
      (congrArg (fun φ => φ.app (op ⦋1⦌) e) (bilinearDomain.sndVar_comp _ _ _ _))
  have hr : TruthZero.alg.app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      TruthZero.alg.app (op ⦋1⦌) (ComposableArrows.mk₁ g') := by
    let A := OrderedElementsModule.toOrdered (OrderedMonoidModule.forgetMap TruthZero.Truth)
    have halg : (ComposableArrows.mk₁ (A.map f) :
        ComposableArrows (OrderedElements (OrderedMonoidModule.monoidFunctor TruthZero.Truth)) 1) =
        ComposableArrows.mk₁ (A.map f') := by
      refine (nerveMap_app_mk₁ A f).symm.trans (Eq.trans ?_ (nerveMap_app_mk₁ A f'))
      refine (congrArg (TruthZero.alg.app (op ⦋1⦌)) hf).symm.trans
        (Eq.trans ?_ (congrArg (TruthZero.alg.app (op ⦋1⦌)) hf'))
      exact (congrArg (fun φ => φ.app (op ⦋1⦌) e)
        (bilinearDomain.sndVar_comp_algebra _ _ _ _)).symm
    refine (nerveMap_app_mk₁ A g).trans (Eq.trans ?_ (nerveMap_app_mk₁ A g').symm)
    obtain ⟨ab, av⟩ := a
    obtain ⟨bb, bv⟩ := b
    obtain ⟨ab', av'⟩ := a'
    obtain ⟨bb', bv'⟩ := b'
    obtain rfl : ab = ab' := congrArg ULift.up
      (congrArg (fun σ => (σ.obj 0).base.card) halg :)
    obtain rfl : bb = bb' := congrArg ULift.up
      (congrArg (fun σ => (σ.obj 1).base.card) halg :)
    have hav := OrderedElements.val_injective _
      (congrArg (fun σ => σ.obj 0) halg :)
    have hbase : MarkedFin.collapse.map f.1 = MarkedFin.collapse.map f'.1 := by
      have := congrArg (fun σ => σ ⋙ OrderedElements.π _) halg
      exact eq_of_heq (congr_arg_heq (fun σ : ComposableArrows FinPtd.{0} 1 => σ.hom) this)
    have hval : (A.obj ⟨bb, F.map f.1 av⟩) = A.obj ⟨bb, F.map f'.1 av'⟩ := by
      refine congrArg (OrderedElements.mk _) ?_
      refine (ConcreteCategory.congr_hom
        ((OrderedMonoidModule.forgetMap TruthZero.Truth).naturality f.1) av).trans
          (Eq.trans ?_ (ConcreteCategory.congr_hom
            ((OrderedMonoidModule.forgetMap TruthZero.Truth).naturality f'.1) av').symm)
      exact (congrArg (fun φ => (OrderedMonoidModule.monoidFunctor TruthZero.Truth).map φ
        ((OrderedMonoidModule.forgetMap TruthZero.Truth).app ab av)) hbase).trans
          (congrArg _ hav)
    refine OrderedElements.functor_ext _
      ((nerveMap_app_mk₁ (OrderedElements.π (OrderedMonoidModule.monoidFunctor TruthZero.Truth))
          (A.map g)).trans ((congrArg ComposableArrows.mk₁ hbase).trans
            (nerveMap_app_mk₁ (OrderedElements.π
              (OrderedMonoidModule.monoidFunctor TruthZero.Truth)) (A.map g')).symm))
      fun i => ?_
    fin_cases i
    · exact congrArg (OrderedElements.mk _) hav
    · exact hval
  let eg : (nerve (OrderedElements F)) _⦋1⦌ := ComposableArrows.mk₁ g
  let eg' : (nerve (OrderedElements F)) _⦋1⦌ := ComposableArrows.mk₁ g'
  obtain ⟨h, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_simplex TruthZero.base TruthZero.alg
    TruthZero.base TruthZero.alg (op ⦋1⦌) eg eg' c hx hy hr
  have hs : D.δ 1 h = D.δ 1 e := by
    obtain ⟨z, -, huniq⟩ := existsUnique_simplex TruthZero.base TruthZero.alg TruthZero.base
      TruthZero.alg (op ⦋0⦌) ((nerve (OrderedElements F)).δ 1 eg)
      ((nerve (OrderedElements F)).δ 1 eg') ((NMarked.{0} (Fin 2)).δ 1 c)
      ((δ_naturality_apply _ 1 eg).trans ((congrArg _ hx).trans (δ_naturality_apply _ 1 c).symm))
      ((δ_naturality_apply _ 1 eg').trans ((congrArg _ hy).trans (δ_naturality_apply _ 1 c).symm))
      ((δ_naturality_apply _ 1 eg).trans ((congrArg _ hr).trans (δ_naturality_apply _ 1 eg').symm))
    refine (huniq _ ⟨?_, ?_, ?_⟩).trans (huniq _ ⟨?_, ?_, ?_⟩).symm
    · exact (δ_naturality_apply _ 1 h).trans (congrArg _ h₁)
    · exact (δ_naturality_apply _ 1 h).trans (congrArg _ h₂)
    · exact (δ_naturality_apply _ 1 h).trans (congrArg _ h₃)
    · exact (δ_naturality_apply fx 1 e).trans ((congrArg _ hf).trans (ComposableArrows.ext₀ rfl))
    · exact (δ_naturality_apply fy 1 e).trans ((congrArg _ hf').trans (ComposableArrows.ext₀ rfl))
    · exact δ_naturality_apply _ 1 e
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex h hs ((NMarked.{0} (Fin 2)).σ 1 c)
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans h₃.symm)
  obtain ⟨x, y, k, hk⟩ := ComposableArrows.mk₁_surjective (fx.app (op ⦋1⦌) (D.δ 0 σ))
  have hb : (nerve (OrderedElements F)).δ 1 (fx.app _ (D.δ 0 σ)) = ComposableArrows.mk₀ b := by
    refine (δ_naturality_apply fx 1 (D.δ 0 σ)).symm.trans ((congrArg (fx.app _)
      ((δ_comp_δ_apply (S := D) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).symm.trans
        (congrArg (D.δ 0) hσ₂))).trans ?_)
    exact (δ_naturality_apply fx 0 e).trans ((congrArg _ hf).trans (ComposableArrows.ext₀ rfl))
  have hd : (nerve (OrderedElements F)).δ 0 (fx.app _ (D.δ 0 σ)) =
      ComposableArrows.mk₀ (⟨b.base, F.map f.1 a.val⟩ : OrderedElements F) := by
    refine (δ_naturality_apply fx 0 (D.δ 0 σ)).symm.trans ((congrArg (fx.app _)
      ((δ_comp_δ_apply (S := D) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ).symm.trans
        (congrArg (D.δ 0) hσ₁))).trans ?_)
    exact (δ_naturality_apply fx 0 h).trans ((congrArg _ h₁).trans (ComposableArrows.ext₀ rfl))
  obtain rfl : x = b := by
    have := congrArg (fun σ : ComposableArrows (OrderedElements F) 0 => σ.obj 0)
      (((congrArg ((nerve (OrderedElements F)).δ 1) hk).symm.trans hb))
    exact this
  obtain rfl : y = ⟨x.base, F.map f.1 a.val⟩ := by
    have := congrArg (fun σ : ComposableArrows (OrderedElements F) 0 => σ.obj 0)
      (((congrArg ((nerve (OrderedElements F)).δ 0) hk).symm.trans hd))
    exact this
  have hk1 : k.1 = 𝟙 x.base := by
    have h₀ : TruthZero.base.app (op ⦋1⦌) (fx.app _ (D.δ 0 σ)) =
        ComposableArrows.mk₁ (𝟙 x.base) := by
      refine (congrArg (fun φ => φ.app (op ⦋1⦌) (D.δ 0 σ))
        (bilinearDomain.fstVar_comp _ _ _ _)).trans ?_
      refine (congrArg ((NMarked.relabel NMarked.keepFst).app (op ⦋1⦌))
        ((δ_naturality_apply _ 0 σ).trans ((congrArg _ hσ).trans
          (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl c)))).trans ?_
      refine (σ_naturality_apply _ 0 _).trans ((congrArg ((NMarked.{0} Unit).σ 0)
        ((δ_naturality_apply _ 0 c).trans (congrArg ((NMarked.{0} Unit).δ 0) hx.symm))).trans ?_)
      refine (congrArg ((nerve (MarkedFin.{0} Unit)).σ 0) ?_).trans (nerve.σ₀_mk₀_eq x.base)
      exact ComposableArrows.ext₀ rfl
    replace h₀ := (congrArg (TruthZero.base.app (op ⦋1⦌)) hk).symm.trans h₀
    replace h₀ := (nerveMap_app_mk₁ _ k).symm.trans h₀
    exact eq_of_heq (congr_arg_heq (fun s : ComposableArrows (MarkedFin.{0} Unit) 1 => s.hom) h₀)
  have := k.2
  rw [hk1, F.map_id] at this
  exact this

/-- The zero pairing of the truth values with conjunction, as modules over themselves, is
bilinear, and is no tensor product. -/
theorem zero_bilinear_not_tensor :
    ∃ h : bilinearDomain.toAlgebra TruthZero.base TruthZero.alg TruthZero.base TruthZero.alg ≫
        TruthZero.algProj = (bilinearDomain.toBase _ _ _ _ ≫
          NMarked.relabel NMarked.keepBoth) ≫ NMarked.collapse,
      modulePairs.IsBilinearFunctor.{w} TruthZero.base TruthZero.alg TruthZero.base TruthZero.alg
          TruthZero.base TruthZero.alg (pullback.lift _ _ h ≫ TruthZero.map) ∧
        ¬ IsModuleTensorProduct.{w} TruthZero.algProj TruthZero.base TruthZero.alg TruthZero.base
          TruthZero.alg TruthZero.base TruthZero.alg (pullback.lift _ _ h ≫ TruthZero.map) := by
  have hM := TruthZero.isPresentable.{w}
  obtain ⟨hC, -⟩ := hM
  have h : bilinearDomain.toAlgebra TruthZero.base TruthZero.alg TruthZero.base TruthZero.alg ≫
      TruthZero.algProj = (bilinearDomain.toBase _ _ _ _ ≫
        NMarked.relabel NMarked.keepBoth) ≫ NMarked.collapse := by
    rw [Category.assoc, NMarked.relabel_comp_collapse, bilinearDomain.toAlgebra, Category.assoc,
      hC.comp_eq, ← Category.assoc, bilinearDomain.fstVar_comp, Category.assoc,
      NMarked.relabel_comp_collapse]
  let one : OrderedElements (OrderedMonoidModule.actionFunctor TruthZero.Truth) :=
    ⟨MarkedFin.of 0, fun _ => 1⟩
  let zero : OrderedElements (OrderedMonoidModule.actionFunctor TruthZero.Truth) :=
    ⟨MarkedFin.of 0, fun _ => 0⟩
  let e := OrderedMonoidModule.pointIso TruthZero.Truth
    (OrderedMonoidModule.actionFunctor TruthZero.Truth) (MarkedFin.of.{0} (ι := Unit) 0)
    (OrderIso.funUnique (Fin 1) TruthZero.Truth).symm
  let z : (nerve TruthZero.Truth) _⦋0⦌ := nerveEquiv.symm 0
  have hzero : ∀ v : (pullback TruthZero.algProj (NMarked.collapse.{0} (ι := Unit))) _⦋0⦌,
      (pullback.snd TruthZero.algProj NMarked.collapse).app _ v = NMarked.pt 0 →
      TruthZero.map.app _ v = ((e.hom ≫ Subcomplex.ι _).app _ z) := by
    intro v hv
    obtain ⟨s, hs⟩ := ComposableArrows.mk₀_surjective (TruthZero.familiesIso.inv.app (op ⦋0⦌) v)
    refine (congrArg ((nerveMap TruthZero.zeroFunctor).app (op ⦋0⦌)) hs).trans ?_
    refine Eq.trans ?_ (congrArg Subtype.val (OrderedMonoidModule.pointIso_app _ _ _ _ _)).symm
    rw [OrderedAction.fibrePt_val]
    refine ComposableArrows.ext₀ ?_
    have hs' := congrArg (fun φ => φ.app (op ⦋0⦌) v)
      ((OrderedElements.isPullback_nerveMap_precomp (MarkedFin.collapse.{0} (ι := Unit))
        (OrderedMonoidModule.monoidFunctor TruthZero.Truth)).isoPullback_inv_snd)
    replace hs' := (congrArg (fun σ => (nerveMap (OrderedElements.π _)).app (op ⦋0⦌) σ)
      hs).symm.trans (hs'.trans hv)
    obtain ⟨b, v'⟩ := s
    obtain rfl : b = MarkedFin.of 0 :=
      congrArg (fun σ : ComposableArrows (MarkedFin.{0} Unit) 0 => σ.obj 0) hs'
    refine congrArg (OrderedElements.mk _) (funext fun i => ?_)
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact Fin.snoc_last (α := fun _ => TruthZero.Truth) _ _
  have hz : SSet.PreservesSmallColimits.{w} (SSet.const z : nerve TruthZero.Truth ⟶ _) :=
    fun K _ p c hc => by
      rw [mapsToColimit_nerve_iff_isLUB]
      refine ⟨?_, fun d _ => bot_le⟩
      rintro _ ⟨k, rfl⟩
      exact le_rfl
  have hfst : ∀ {X : SSet.{0}} (a : X ⟶ _) (b : X ⟶ _)
      (w : a ≫ TruthZero.algProj = b ≫ NMarked.collapse.{0} (ι := Unit)) (n) (x : X.obj n),
      (pullback.fst TruthZero.algProj NMarked.collapse).app n ((pullback.lift a b w).app n x) =
        a.app n x :=
    fun {X} a b w n x => congrArg (fun φ : X ⟶ _ => φ.app n x) (pullback.lift_fst a b w)
  have hsnd : ∀ {X : SSet.{0}} (a : X ⟶ _) (b : X ⟶ _)
      (w : a ≫ TruthZero.algProj = b ≫ NMarked.collapse.{0} (ι := Unit)) (n) (x : X.obj n),
      (pullback.snd TruthZero.algProj NMarked.collapse).app n ((pullback.lift a b w).app n x) =
        b.app n x :=
    fun {X} a b w n x => congrArg (fun φ : X ⟶ _ => φ.app n x) (pullback.lift_snd a b w)
  -- the zero endomorphism
  let E : nerve (OrderedElements (OrderedMonoidModule.actionFunctor TruthZero.Truth)) ⟶
      nerve (OrderedElements (OrderedMonoidModule.actionFunctor TruthZero.Truth)) :=
    pullback.lift TruthZero.alg TruthZero.base hC.comp_eq ≫ TruthZero.map
  have hEs : E ≫ TruthZero.base = TruthZero.base := by
    rw [Category.assoc, TruthZero.map_toBase, pullback.lift_snd]
  have hEr : E ≫ TruthZero.alg = TruthZero.alg := by
    rw [Category.assoc, TruthZero.map_toAlgebra, pullback.lift_fst]
  have hE : IsCocontinuousModuleFunctor.{w} TruthZero.base TruthZero.alg TruthZero.base
      TruthZero.alg E := by
    refine ⟨hEr, hEs, fun x hx => TruthZero.isCoCartesianEdge_map _ ?_, ?_⟩
    · exact (congrArg (IsCoCartesianEdge TruthZero.algProj) (hfst _ _ _ _ x)).mpr
        (hC.isCoCartesianEdge_map x hx)
    · have : fibreMap E hEs (NMarked.pt 0) = e.inv ≫ SSet.const z ≫ e.hom := by
        refine (cancel_mono e.inv).1 (nerve_hom_ext_of_isThin fun v => ?_)
        refine congrArg (e.inv.app (op ⦋0⦌)) (Subtype.ext ?_)
        refine (hzero _ ?_).trans rfl
        exact (hsnd _ _ _ _ v.1).trans ((vertex_mem_fibre_iff _ _ _).1 v.2)
      rw [this]
      exact (OrderedAction.preservesSmallColimits_conj_iff e e _).2 hz
  let P := pullback.lift _ _ h ≫ TruthZero.map
  have hP : modulePairs.IsBilinearFunctor.{w} TruthZero.base TruthZero.alg TruthZero.base
      TruthZero.alg TruthZero.base TruthZero.alg P := by
    have hPs : P ≫ TruthZero.base =
        bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth := by
      rw [Category.assoc, TruthZero.map_toBase, pullback.lift_snd]
    refine modulePairs.isBilinearFunctor_iff.2
      ⟨by rw [Category.assoc, TruthZero.map_toAlgebra, pullback.lift_fst], hPs,
      fun x hx => TruthZero.isCoCartesianEdge_map _ ?_, (e.inv ⊗ₘ e.inv) ≫ SSet.const z ≫ e.hom,
      PreservesColimitsInEachVariable.conj ⟨fun y => ?_, fun y => ?_⟩ e.symm e.symm e, ?_⟩
    · exact (congrArg (IsCoCartesianEdge TruthZero.algProj) (hfst _ _ _ _ x)).mpr
        (hC.isCoCartesianEdge_map _ (isCoCartesianEdge_fstVar x hx))
    · erw [comp_const]
      exact hz
    · erw [comp_const]
      exact hz
    · have : fibreMapOver (NMarked.relabel NMarked.keepBoth) P hPs
          (NMarked.pt.{0} (ι := Fin 2) 0) = bilinearDomain.ends TruthZero.base TruthZero.alg
            TruthZero.base TruthZero.alg ≫ (e.inv ⊗ₘ e.inv) ≫ SSet.const z ≫ e.hom := by
        refine (cancel_mono e.inv).1 (nerve_hom_ext_of_isThin fun v => ?_)
        refine congrArg (e.inv.app (op ⦋0⦌)) (Subtype.ext ?_)
        refine (hzero _ ?_).trans rfl
        exact ((hsnd _ _ _ _ v.1).trans
          (congrArg ((NMarked.relabel NMarked.keepBoth).app (op ⦋0⦌))
            ((vertex_mem_fibre_iff _ _ _).1 v.2))).trans (ComposableArrows.ext₀ rfl)
      exact (congrArg (fun F => AreNaturallyEquivalent F _) this).mpr
        (areNaturallyEquivalent_refl _)
  refine ⟨h, hP, fun hT => ?_⟩
  have hpre : P ≫ 𝟙 _ = P ≫ E := by
    simp only [P, E, Category.assoc, Category.comp_id]
    congr 1
    have : TruthZero.map ≫ pullback.lift TruthZero.alg TruthZero.base hC.comp_eq = 𝟙 _ := by
      refine pullback.hom_ext ?_ ?_
      · erw [Category.assoc, pullback.lift_fst, TruthZero.map_toAlgebra, Category.id_comp]
      · erw [Category.assoc, pullback.lift_snd, TruthZero.map_toBase, Category.id_comp]
    rw [reassoc_of% this]
  let x₀ : (fibre TruthZero.base (NMarked.pt 0) : SSet.{0}) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ one, (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩
  obtain ⟨d, -⟩ := (areNaturallyEquivalent_of_comp hT TruthZero.isPresentable
    (isCocontinuousModuleFunctor_id.{w} _ _) hE hpre).exists_edge x₀
  have h₂ : E.app _ x₀.1 = ComposableArrows.mk₀ zero := by
    refine (hzero _ ?_).trans ?_
    · exact (hsnd _ _ _ _ x₀.1).trans (ComposableArrows.ext₀ rfl)
    · exact (congrArg Subtype.val (OrderedMonoidModule.pointIso_app _ _ _ _ _)).trans
        ((OrderedAction.fibrePt_val _).trans (ComposableArrows.ext₀ rfl))
  let k : one ⟶ zero := nerve.homEquiv (d.map (fibre TruthZero.base (NMarked.pt 0)).ι) ≫
    eqToHom (congrArg nerveEquiv h₂)
  have hk := k.2
  have hid : k.1 = 𝟙 (MarkedFin.of.{0} (ι := Unit) 0) := funext fun i => i.elim0
  rw [hid, CategoryTheory.Functor.map_id] at hk
  exact absurd (hk (0 : Fin 1)) (by decide)

/-- Linear functors are full among the functors over the structure maps. -/
theorem range_le_cocontinuousModuleFunctors {Y : SSet.{u}} (z : Y ⟶ (ihom N).obj T)
    (h : z ≫ (ihom N).map (lift sT rT) = SSet.const (homVertexEquiv N _ (lift sN rN)))
    (hv : ∀ k, z.app _ k ∈ (cocontinuousModuleFunctors.{w} sN rN sT rT).obj (op ⦋0⦌)) :
    Subcomplex.range z ≤ cocontinuousModuleFunctors.{w} sN rN sT rT :=
  le_inf (range_le_fibre _ _ _ h)
    (range_le_fullSubcomplex z fun k => (vertex_mem_fullSubcomplex_iff _).1 (hv k).2)

/-! ### Both infinity-categories keep the transformations that are not invertible -/

/-- A family of functors to the truth values that goes from falsity to truth at some object is an
edge that is not invertible. -/
theorem exists_not_isInvertibleEdge {K B : SSet.{0}}
    {S : ((ihom K).obj (nerve Prop ⊗ B)).Subcomplex} (H : K ⊗ Δ[1] ⟶ nerve Prop ⊗ B)
    (hS : Subcomplex.range (MonoidalClosed.curry H) ≤ S) (k : K _⦋0⦌)
    (h₀ : ¬ nerveEquiv ((ι₀ ≫ H ≫ fst _ _).app _ k))
    (h₁ : nerveEquiv ((ι₁ ≫ H ≫ fst _ _).app _ k)) :
    ∃ (x y : (S : SSet.{0}) _⦋0⦌) (e : Edge x y), ¬ IsInvertibleEdge e := by
  let z := Subcomplex.lift (MonoidalClosed.curry H) hS
  let e₁ : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 _)) (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  refine ⟨_, _, e₁.map z, fun hi => ?_⟩
  obtain ⟨g, -⟩ := hi
  let Z : SSet.{0} := nerve Prop ⊗ B
  let ev : ((ihom K).obj Z : SSet.{0}) ⟶ nerve Prop :=
    lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app Z ≫ fst _ _
  have hev : ∀ v, (S.ι ≫ ev).app _ (z.app _ v) = (H ≫ fst _ _).app _ (k, v) := fun v => by
    refine Eq.trans ?_ (congrArg (fun φ : K ⊗ Δ[1] ⟶ Z => (φ ≫ fst _ _).app (op ⦋0⦌) (k, v))
      (MonoidalClosed.whiskerLeft_curry_ihom_ev_app K Z H))
    have hp : (lift (SSet.const k) (𝟙 _) : ((ihom K).obj Z : SSet.{0}) ⟶ K ⊗ (ihom K).obj Z).app
        (op ⦋0⦌) ((MonoidalClosed.curry H).app _ v) = (k, (MonoidalClosed.curry H).app _ v) :=
      Prod.ext (SSet.const_app_vertex k ((MonoidalClosed.curry H).app _ v)) rfl
    exact congrArg (((ihom.ev K).app Z ≫ fst _ _).app (op ⦋0⦌)) hp
  have hι₀ : (ι₀ ≫ H ≫ fst _ _).app _ k =
      (H ≫ fst _ _).app _ (k, stdSimplex.obj₀Equiv.symm 0) :=
    congrArg ((H ≫ fst _ _).app (op ⦋0⦌))
      (Prod.ext rfl (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm 0 :
        (Δ[1] : SSet.{0}) _⦋0⦌) k))
  have hι₁ : (ι₁ ≫ H ≫ fst _ _).app _ k =
      (H ≫ fst _ _).app _ (k, stdSimplex.obj₀Equiv.symm 1) :=
    congrArg ((H ≫ fst _ _).app (op ⦋0⦌))
      (Prod.ext rfl (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm 1 :
        (Δ[1] : SSet.{0}) _⦋0⦌) k))
  have hle := le_of_edge (g.map (S.ι ≫ ev)).edge
  rw [(g.map (S.ι ≫ ev)).src_eq, (g.map (S.ι ≫ ev)).tgt_eq, hev, hev, ← hι₀, ← hι₁] at hle
  exact h₀ (hle h₁)

/-- Falsity is initial among the truth values. -/
theorem isHomInitial_false : IsHomInitial (nerve Prop) (nerveEquiv.symm False) :=
  (isHomInitial_nerve_iff_isInitial (D := Prop) False).2
    ⟨IsInitial.ofUniqueHom (fun _ => homOfLE bot_le) fun _ _ => Subsingleton.elim _ _⟩

/-- The zero functor of the truth values goes to the identity by an edge of linear functors that
is not invertible. -/
theorem linearFunctors_not_groupoid :
    ∃ (x y : (cocontinuousModuleFunctors.{w} (snd (nerve Prop) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse) :
          SSet.{0}) _⦋0⦌) (e : Edge x y), ¬ IsInvertibleEdge e := by
  obtain ⟨h, h₀, h₁⟩ := exists_transformation_of_isHomInitial
    (SSet.const (nerveEquiv.symm False) : nerve Prop ⟶ nerve Prop) (𝟙 _) fun v =>
      (congrArg (IsHomInitial (nerve Prop)) (SSet.const_app_vertex _ v)).mpr isHomInitial_false
  let H : (nerve Prop ⊗ NMarked.{0} Unit) ⊗ Δ[1] ⟶ nerve Prop ⊗ NMarked.{0} Unit :=
    lift (fst _ _ ▷ _ ≫ h) (fst _ _ ≫ snd _ _)
  have hι₀ : ι₀ ≫ H = alongMap (SSet.const (nerveEquiv.symm False)) := by
    simp [H, alongMap, ι₀_comp_assoc, h₀]
  have hι₁ : ι₁ ≫ H = alongMap (𝟙 (nerve Prop)) := by
    simp [H, alongMap, ι₁_comp_assoc, h₁]
  refine exists_not_isInvertibleEdge H (range_le_cocontinuousModuleFunctors _ _ _ _ _ ?_
    fun v => ?_) (nerveEquiv.symm True, NMarked.pt 0) ?_ ?_
  · rw [← MonoidalClosed.curry_natural_right, show H ≫ lift (snd _ _) (snd _ _ ≫
      NMarked.collapse.{0}) = fst _ _ ≫ lift (snd _ _) (snd _ _ ≫ NMarked.collapse) by simp [H]]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  · rw [mem_cocontinuousModuleFunctors_iff, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · refine (congrArg (IsCocontinuousModuleFunctor.{w} _ _ _ _) hι₀).mpr ?_
      exact (isCocontinuousModuleFunctor_alongMap_iff _).2
        (preservesSmallColimits_const_of_isHomInitial isHomInitial_false)
    · refine (congrArg (IsCocontinuousModuleFunctor.{w} _ _ _ _) hι₁).mpr ?_
      exact (isCocontinuousModuleFunctor_alongMap_iff _).2 (TruthPair.preservesSmallColimits_id _)
  · rw [reassoc_of% hι₀, lift_fst]
    intro hF
    exact (cast ((congrArg nerveEquiv (SSet.const_app_vertex _ _)).trans
      (Equiv.apply_symm_apply nerveEquiv False)) hF : False)
  · rw [reassoc_of% hι₁, lift_fst, Category.comp_id]
    exact (Equiv.apply_symm_apply nerveEquiv True).symm ▸ trivial

/-- The zero pairing of truth values goes to conjunction by an edge of bilinear functors that is
not invertible. -/
theorem bilinearFunctors_not_groupoid :
    ∃ (x y : (modulePairs.bilinearFunctors.{w} (snd (nerve Prop) (NMarked.{0} Unit))
        (snd _ _ ≫ NMarked.collapse) (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
        (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse) : SSet.{0}) _⦋0⦌) (e : Edge x y),
      ¬ IsInvertibleEdge e := by
  let zero : nerve Prop ⊗ nerve Prop ⟶ nerve Prop := SSet.const (nerveEquiv.symm False)
  obtain ⟨h, h₀, h₁⟩ := exists_transformation_of_isHomInitial zero TruthPair.andMap fun v =>
    (congrArg (IsHomInitial (nerve Prop)) (SSet.const_app_vertex _ v)).mpr isHomInitial_false
  let s := snd (nerve Prop) (NMarked.{0} Unit)
  let D := modulePairs s (s ≫ NMarked.collapse) s (s ≫ NMarked.collapse)
  let a : D ⟶ nerve Prop ⊗ nerve Prop :=
    lift (bilinearDomain.fstVar _ _ _ _ ≫ fst _ _) (bilinearDomain.sndVar _ _ _ _ ≫ fst _ _)
  let H : D ⊗ Δ[1] ⟶ nerve Prop ⊗ NMarked.{0} Unit := lift (a ▷ _ ≫ h)
    (fst _ _ ≫ bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth)
  have hι₀ : ι₀ ≫ H = pairing zero := by
    simp [H, D, s, a, pairing, ι₀_comp_assoc, h₀]
  have hι₁ : ι₁ ≫ H = pairing TruthPair.andMap := by
    simp [H, D, s, a, pairing, ι₁_comp_assoc, h₁]
  obtain ⟨k, ⟨hk₁, hk₂, -⟩, -⟩ := existsUnique_simplex s (s ≫ NMarked.collapse) s
    (s ≫ NMarked.collapse) (op ⦋0⦌) (nerveEquiv.symm True, NMarked.pt 0)
    (nerveEquiv.symm True, NMarked.pt 0) (NMarked.pt.{0} (ι := Fin 2) 0) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl) rfl
  refine exists_not_isInvertibleEdge H
    (range_le_bilinearFunctors _ _ _ _ _ _ _ _ _ _ ?_ fun v => ?_) k ?_ ?_
  · rw [← MonoidalClosed.curry_natural_right, Category.comp_id]
    let b := lift (bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra s (s ≫ NMarked.collapse) s (s ≫ NMarked.collapse))
    have hH : H ≫ lift s (s ≫ NMarked.collapse) = fst _ _ ≫ b := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [H, D, b, s]) ?_
      simp [H, D, b, s, bilinearDomain.toAlgebra, reassoc_of% bilinearDomain.fstVar_comp,
        NMarked.relabel_comp_collapse]
    rw [hH]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  · rw [mem_bilinearFunctors_iff, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · refine (congrArg (modulePairs.IsBilinearFunctor.{w} _ _ _ _ _ _) hι₀).mpr
        ((isBilinearFunctor_pairing_iff _).2 ⟨fun y => ?_, fun y => ?_⟩)
      · erw [comp_const]
        exact preservesSmallColimits_const_of_isHomInitial isHomInitial_false
      · erw [comp_const]
        exact preservesSmallColimits_const_of_isHomInitial isHomInitial_false
    · exact (congrArg (modulePairs.IsBilinearFunctor.{w} _ _ _ _ _ _) hι₁).mpr
        ((isBilinearFunctor_pairing_iff _).2 TruthPair.preservesColimitsInEachVariable_andMap)
  · rw [reassoc_of% hι₀, lift_fst]
    intro hF
    exact (cast ((congrArg nerveEquiv (SSet.const_app_vertex _ _)).trans
      (Equiv.apply_symm_apply nerveEquiv False)) hF : False)
  · rw [reassoc_of% hι₁, lift_fst]
    have hv : a.app _ k = (nerveEquiv.symm True, nerveEquiv.symm True) :=
      Prod.ext (congrArg (fun v : (nerve Prop ⊗ NMarked.{0} Unit) _⦋0⦌ => v.1) hk₁)
        (congrArg (fun v : (nerve Prop ⊗ NMarked.{0} Unit) _⦋0⦌ => v.1) hk₂)
    exact cast (congrArg (fun v => nerveEquiv (TruthPair.andMap.app _ v)) hv).symm
      ⟨trivial, trivial⟩

/-- The infinity-category of bilinear functors of two truth values with trivial action. -/
noncomputable abbrev truthPairings : SSet.{0} :=
  modulePairs.bilinearFunctors.{w} (snd (nerve Prop) (NMarked.{0} Unit))
    (snd _ _ ≫ NMarked.collapse) (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)
    (snd (nerve Prop) _) (snd _ _ ≫ NMarked.collapse)

/-- In short: some edge of bilinear functors is not invertible. -/
theorem truthPairings_not_groupoid :
    ∃ (x y : truthPairings.{w} _⦋0⦌) (e : Edge x y), ¬ IsInvertibleEdge e :=
  bilinearFunctors_not_groupoid

/-- The truth values are a module over the point, which acts trivially. -/
theorem isCommutativeModule_truthValues :
    IsCommutativeModule (𝟙 NFin.{0}) (snd (nerve Prop) (NMarked.{0} Unit))
      (snd _ _ ≫ NMarked.collapse) := by
  have h := PointModule.isPresentable.{0, 0}.1.prodRight (nerve Prop)
  have : Quasicategory (NMarked.{0} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_tensorObj (nerve Prop) (NMarked.{0} Unit)
  have := quasicategory_tensorObj (NMarked.{0} Unit) (nerve Prop)
  let E := (β_ (nerve Prop) (NMarked.{0} Unit)).hom
  have hi := ((SSet.isIsofibration_iff_infinityCat E).1 (SSet.isIsofibration_of_isIso E)).trans
    h.isIsofibration
  have := FurtherNotions.isCommutativeModule_of_isEquivalence (isEquivalence_of_isIso E)
    (he := by simp) ((congrArg _ (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans (by rw [Category.assoc, pullback.lift_fst]))
      ((pullback.lift_snd _ _ _).trans (by rw [Category.assoc, pullback.lift_snd])))).mpr hi) h
  simpa [E] using this

/-- The bilinear functors of pairs of truth values form no groupoid: the zero pairing goes to
conjunction. -/
theorem exists_edge_bilinearFunctors :
    ∃ (N : SSet.{0}) (s : N ⟶ NMarked Unit) (r : N ⟶ NFin), IsCommutativeModule (𝟙 NFin) s r ∧
      ∃ (x y : (bilinearFunctors.{w} s r s r s r .twoPoints (NMarked.relabel NMarked.keepBoth)
        (𝟙 NFin) : SSet.{0}) _⦋0⦌) (e : Edge x y), ¬ IsInvertibleEdge e :=
  ⟨_, _, _, isCommutativeModule_truthValues, bilinearFunctors_not_groupoid⟩

end InfinityCat.ModuleTensorProductSanity
