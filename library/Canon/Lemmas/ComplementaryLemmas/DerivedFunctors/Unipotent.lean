import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Basic
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorExact
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Retract

/-!
# Unipotent functors of rank two

A cocycle `c` on a small category `W` with values in a field gives an extension of the constant
functor of rank one by itself. If a functor `q : W ⥤ Y` takes an object to an initial one and `c`
is not a coboundary, then the extension is not a retract of an object pulled back along `q`, in the
derived category.
-/

open CategoryTheory Limits Pretriangulated

universe w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable {k : Type w} [Field k] {W Y : Cat.{w, w}}

section Retract

variable [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]

/-- Let `q` take `x` to an initial object. If a functor, placed in degree zero, is a retract of an
object pulled back along `q`, then its elements at `x` extend to compatible families. -/
theorem exists_family_of_retract (q : W ⥤ Y) {x : W} (hx : IsInitial (q.obj x))
    {F : W ⥤ ModuleCat.{w} k} {N : Sheaves k Y}
    (h : Retract ((DerivedCategory.singleFunctor _ 0).obj F) ((restrict k q).obj N)) (a : F.obj x) :
    ∃ s : ∀ y, F.obj y, (∀ ⦃y z⦄ (f : y ⟶ z), (F.map f).hom (s y) = s z) ∧ s x = a := by
  let N₀ : Y ⥤ ModuleCat.{w} k := (DerivedCategory.homologyFunctor _ 0).obj N
  let h' : Retract F (q ⋙ N₀) :=
    ((Retract.ofIso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app F).symm).trans
      (h.map (DerivedCategory.homologyFunctor _ 0))).trans (Retract.ofIso
        ((ComparisonTheorems.GeometricCanonicalBasis.mapDerivedCategoryHomologyIso _ 0).app N))
  refine ⟨fun y => (h'.r.app y).hom ((N₀.map (hx.to (q.obj y))).hom ((h'.i.app x).hom a)), ?_, ?_⟩
  · intro y z f
    let b := (h'.i.app x).hom a
    calc (F.map f).hom ((h'.r.app y).hom ((N₀.map (hx.to (q.obj y))).hom b))
        = (h'.r.app z).hom ((N₀.map (hx.to (q.obj y)) ≫ N₀.map (q.map f)).hom b) :=
          (congrArg (fun g => g.hom ((N₀.map (hx.to (q.obj y))).hom b)) (h'.r.naturality f)).symm
      _ = _ := by rw [← N₀.map_comp, hx.hom_ext (hx.to (q.obj y) ≫ q.map f) (hx.to (q.obj z))]
  · have h₁ : N₀.map (hx.to (q.obj x)) = 𝟙 _ := by
      rw [hx.hom_ext (hx.to _) (𝟙 _), N₀.map_id]
    beta_reduce
    rw [h₁]
    exact congrArg (fun g => (g.app x).hom a) h'.retract

end Retract

variable (c : ∀ {x y : W}, (x ⟶ y) → k) (hid : ∀ x : W, c (𝟙 x) = 0)
  (hcomp : ∀ {x y z : W} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f + c g)

/-- The unipotent functor of rank two given by a cocycle. -/
def unipotent : W ⥤ ModuleCat.{w} k where
  obj _ := ModuleCat.of k (k × k)
  map f := ModuleCat.ofHom
    { toFun v := (v.1 + c f * v.2, v.2)
      map_add' v v' := Prod.ext (by simp; ring) rfl
      map_smul' a v := Prod.ext (by simp; ring) rfl }
  map_id x := ModuleCat.hom_ext (LinearMap.ext fun v => Prod.ext (by simp [hid]) rfl)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun v => Prod.ext (by simp [hcomp]; ring) rfl)

/-- The unipotent functor is an extension of the constant functor of rank one by itself. -/
def unipotentSequence : ShortComplex (W ⥤ ModuleCat.{w} k) where
  X₁ := (Functor.const W).obj (ModuleCat.of k k)
  X₂ := unipotent c hid hcomp
  X₃ := (Functor.const W).obj (ModuleCat.of k k)
  f :=
    { app _ := ModuleCat.ofHom (LinearMap.inl k k k)
      naturality x y f := ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
        Prod.ext (show v = v + c f * 0 by rw [mul_zero, add_zero]) rfl) }
  g := { app _ := ModuleCat.ofHom (LinearMap.snd k k k) }
  zero := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The unipotent functor is an extension of the constant functor of rank one by itself. -/
lemma shortExact_unipotentSequence : (unipotentSequence c hid hcomp).ShortExact where
  exact := WebsterWilliamson.exact_of_evaluation fun _ => (ShortComplex.moduleCat_exact_iff _).2
    fun v hv => ⟨v.1, Prod.ext rfl (Eq.symm hv)⟩
  mono_f := have (x : W) : Mono ((unipotentSequence c hid hcomp).f.app x) :=
      (ModuleCat.mono_iff_injective _).2 fun _ _ h => congrArg Prod.fst h
    NatTrans.mono_of_mono_app _
  epi_g := have (x : W) : Epi ((unipotentSequence c hid hcomp).g.app x) :=
      (ModuleCat.epi_iff_surjective _).2 fun v => ⟨(0, v), rfl⟩
    NatTrans.epi_of_epi_app _

variable [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]

/-- The constant functor of rank one, in the derived category. -/
def constantSheaf (k : Type w) [Field k]
    [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)] (W : Cat.{w, w}) :
    Sheaves k W :=
  (DerivedCategory.singleFunctor _ 0).obj ((Functor.const W).obj (ModuleCat.of k k))

/-- The constant functor is pulled back from the constant functor. -/
def restrictConstant (q : W ⥤ Y) : (restrict k q).obj (constantSheaf k Y) ≅ constantSheaf k W :=
  (((Functor.whiskeringLeft W Y (ModuleCat.{w} k)).obj q).mapDerivedCategorySingleFunctor 0).app _

/-- The unipotent functor, in the derived category, lies in a triangle whose other terms are the
constant functor of rank one. -/
lemma exists_triangle_unipotent : ∃ (f : constantSheaf k W ⟶ (DerivedCategory.singleFunctor _ 0).obj
    (unipotent c hid hcomp)) (g : _ ⟶ constantSheaf k W) (h : _ ⟶ (constantSheaf k W)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (Sheaves k W) :=
  ⟨_, _, _, (shortExact_unipotentSequence c hid hcomp).singleTriangle_distinguished⟩

/-- If `q` takes `x` to an initial object and the cocycle is not a coboundary, the unipotent functor
is not a retract of an object pulled back along `q`. -/
theorem isEmpty_retract_unipotent (q : W ⥤ Y) {x : W} (hx : IsInitial (q.obj x))
    (hc : ∀ u v : W → k, (∀ ⦃y z⦄ (f : y ⟶ z), u z = u y + c f * v y ∧ v z = v y) → v x = 0)
    (N : Sheaves k Y) : IsEmpty (Retract
      ((DerivedCategory.singleFunctor _ 0).obj (unipotent c hid hcomp)) ((restrict k q).obj N)) :=
  ⟨fun h => by
    obtain ⟨s, hs, hs'⟩ := exists_family_of_retract q hx h ((0, 1) : k × k)
    refine one_ne_zero (α := k) ((congrArg Prod.snd hs').symm.trans
      (hc (fun y => (s y).1) (fun y => (s y).2) fun y z f => ?_))
    exact ⟨(congrArg Prod.fst (hs f)).symm, (congrArg Prod.snd (hs f)).symm⟩⟩

end ComplementaryLemmas.DerivedFunctors
