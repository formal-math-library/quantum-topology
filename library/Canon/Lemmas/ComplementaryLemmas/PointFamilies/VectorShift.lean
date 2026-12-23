import Canon.Lemmas.ComplementaryLemmas.PointFamilies.DenseObjects
import Canon.Lemmas.ComplementaryLemmas.PointFamilies.SplitTriangle
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.DiscreteSupport
import Canon.Lemmas.CategoryTheory.CommShiftOfOne

/-!
# Triangulated categories equivalent to complexes of families of vector spaces

Complexes of families of rational vector spaces are sums of shifted vector spaces at single indices.
So an equivalence of a triangulated category with their derived category is triangulated as soon as
it commutes with the shift on isomorphism classes of objects.

## Main results

* `ComplementaryLemmas.VectorFamily.exists_corepresenting`: cohomology at an index is corepresentable.
* `ComplementaryLemmas.VectorFamily.exists_isTriangulated`
-/

universe w u

open CategoryTheory Limits DerivedCategory Pretriangulated

noncomputable section

namespace ComplementaryLemmas.VectorFamily

open PointFamilies

variable {X : Type u} [HasDerivedCategory.{w} (VectorFamily X)]

/-- Cohomology at an index is corepresentable. -/
theorem exists_corepresenting (x : X) (n : ℤ) :
    ∃ (δ : DerivedCategory (VectorFamily X)) (g : (homologyAt x n).obj δ),
      ∀ V, Function.Bijective fun a : δ ⟶ V => (homologyAt x n).map a g := by
  have := isEquivalence_gradedHomologyFunctor (VectorFamily X)
  let H := gradedHomologyFunctor (VectorFamily X)
  let D : GradedObject ℤ (VectorFamily X) := fun m => Discrete.functor fun y =>
    ModuleCat.of ℚ (ULift.{u} (PLift (m = n ∧ y = x)) →₀ ℚ)
  let e : H.obj (H.objPreimage D) ≅ D := H.objObjPreimageIso D
  let d : (D n).obj ⟨x⟩ := Finsupp.single ⟨⟨rfl, rfl⟩⟩ (1 : ℚ)
  have hD (M : GradedObject ℤ (VectorFamily X)) :
      Function.Bijective fun f : D ⟶ M => (f n).app ⟨x⟩ d := by
    refine ⟨fun f g h => ?_, fun v => ?_⟩
    · funext m
      refine NatTrans.ext (funext fun y => ModuleCat.hom_ext (Finsupp.lhom_ext' fun s => ?_))
      obtain ⟨⟨rfl, rfl⟩⟩ := s
      exact LinearMap.ext_ring h
    · have hv (m : ℤ) (y : X) (h : m = n ∧ y = x) : ∃ w : (M m).obj ⟨y⟩, w ≍ v := by
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v, HEq.rfl⟩
      choose w hw using hv
      refine ⟨fun m => Discrete.natTrans fun y => ModuleCat.ofHom
        (Finsupp.linearCombination ℚ fun s => w m y.as s.down.down), ?_⟩
      refine (Finsupp.linearCombination_single ℚ (1 : ℚ) _).trans ((one_smul _ _).trans ?_)
      exact eq_of_heq (hw n x ⟨rfl, rfl⟩)
  refine ⟨H.objPreimage D, (e.inv n).app ⟨x⟩ d, fun V => ?_⟩
  have h : Function.Bijective fun b : H.obj (H.objPreimage D) ⟶ H.obj V => e.inv ≫ b :=
    ⟨fun _ _ h => (cancel_epi _).1 h, fun c => ⟨e.hom ≫ c, e.inv_hom_id_assoc c⟩⟩
  exact (hD (H.obj V)).comp (h.comp ⟨H.map_injective, H.map_surjective⟩)

/-- Complexes of families of vector spaces that correspond to the cohomology at the indices are
dense. -/
theorem exists_dense : ∃ δ : X × ℤ → DerivedCategory (VectorFamily X),
    (∀ {V V' : DerivedCategory (VectorFamily X)} {f g : V ⟶ V'},
      (∀ i (a : δ i ⟶ V), a ≫ f = a ≫ g) → f = g) ∧
    ∀ {V V' : DerivedCategory (VectorFamily X)} (α : ∀ i, (δ i ⟶ V) →+ (δ i ⟶ V')),
      ∃ f, ∀ i a, α i a = a ≫ f := by
  choose δ g hg using exists_corepresenting.{w} (X := X)
  have := isEquivalence_gradedHomologyFunctor (VectorFamily X)
  let H := gradedHomologyFunctor (VectorFamily X)
  let φ (x : X) (n : ℤ) (V) : (δ x n ⟶ V) →+ (homologyAt x n).obj V :=
    { toFun a := (homologyAt x n).map a (g x n)
      map_zero' := by rw [Functor.map_zero]; rfl
      map_add' a b := by rw [Functor.map_add]; rfl }
  let E (x : X) (n : ℤ) (V) : (δ x n ⟶ V) ≃+ (homologyAt x n).obj V :=
    AddEquiv.ofBijective (φ x n V) (hg x n V)
  have hE {x n V V'} (a : δ x n ⟶ V) (f : V ⟶ V') :
      E x n V' (a ≫ f) = (homologyAt x n).map f (E x n V a) := by
    change (homologyAt x n).map (a ≫ f) (g x n) = _
    rw [Functor.map_comp]
    rfl
  refine ⟨fun i => δ i.1 i.2, fun {V V' f f'} h => H.map_injective (funext fun n =>
    NatTrans.ext (funext fun x => ModuleCat.hom_ext (LinearMap.ext fun v => ?_))),
    fun {V V'} α => ?_⟩
  · obtain ⟨a, rfl⟩ := (E x.as n V).surjective v
    exact (hE a f).symm.trans ((congrArg _ (h (x.as, n) a)).trans (hE a f'))
  · let L (x n) : (homologyAt x n).obj V →+ (homologyAt x n).obj V' :=
      (E x n V').toAddMonoidHom.comp ((α (x, n)).comp (E x n V).symm.toAddMonoidHom)
    let f : H.obj V ⟶ H.obj V' := fun n => Discrete.natTrans fun x =>
      ModuleCat.ofHom (L x.as n).toRatLinearMap
    refine ⟨H.preimage f, fun ⟨x, n⟩ a => (E x n V').injective ((hE a _).trans ?_).symm⟩
    refine (congrArg (fun f : H.obj V ⟶ H.obj V' => (f n).app ⟨x⟩ (E x n V a))
      (H.map_preimage f)).trans ?_
    exact congrArg (fun b => E x n V' (α (x, n) b)) ((E x n V).symm_apply_apply a)

/-- Every map of complexes of families of vector spaces has a pseudo-inverse. -/
theorem exists_comp_comp_eq {V V' : DerivedCategory (VectorFamily X)} (f : V ⟶ V') :
    ∃ r, f ≫ r ≫ f = f := by
  have := isEquivalence_gradedHomologyFunctor (VectorFamily X)
  let H := gradedHomologyFunctor (VectorFamily X)
  have h {M N : VectorFamily X} (f : M ⟶ N) : ∃ r, f ≫ r ≫ f = f := by
    obtain ⟨I, e, m, _, _, rfl⟩ : ∃ (I : _) (e : M ⟶ I) (m : I ⟶ N), IsSplitEpi e ∧
        IsSplitMono m ∧ e ≫ m = f :=
      ⟨_, factorThruImage f, image.ι f, isSplitEpi_of_epi_of_splitMonoCategory _,
        isSplitMono_of_mono _, image.fac f⟩
    exact ⟨retraction m ≫ section_ e, by simp⟩
  choose r hr using fun n => h (H.map f n)
  refine ⟨H.preimage r, H.map_injective ?_⟩
  rw [H.map_comp, H.map_comp, H.map_preimage]
  exact funext hr

/-- **An equivalence with the complexes of families of vector spaces is triangulated** as soon as it
commutes with the shift on isomorphism classes of objects. -/
theorem exists_isTriangulated {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    (E : T ⥤ DerivedCategory (VectorFamily X)) [E.IsEquivalence]
    (hE : ∀ Y, Nonempty (E.obj (Y⟦(1 : ℤ)⟧) ≅ (E.obj Y)⟦(1 : ℤ)⟧)) :
    ∃ _ : E.CommShift ℤ, E.IsTriangulated := by
  obtain ⟨δ, hinj, hsurj⟩ := exists_dense.{w} (X := X)
  have : E.Additive := E.additive_of_preserves_binary_products
  obtain ⟨e⟩ := nonempty_iso_of_dense δ hinj hsurj (shiftFunctor T (1 : ℤ) ⋙ E)
    (E ⋙ shiftFunctor _ (1 : ℤ)) fun i =>
      let W := E.objPreimage ((δ i)⟦(-1 : ℤ)⟧)
      let a : (E.obj W)⟦(1 : ℤ)⟧ ≅ δ i :=
        (shiftFunctor _ (1 : ℤ)).mapIso (E.objObjPreimageIso _) ≪≫ shiftNegShift _ (1 : ℤ)
      ⟨W, ⟨(hE W).some ≪≫ a⟩, ⟨a⟩⟩
  let := Functor.CommShift.ofOne e
  exact ⟨this, isTriangulated_of_isEquivalence exists_comp_comp_eq E⟩

end ComplementaryLemmas.VectorFamily
