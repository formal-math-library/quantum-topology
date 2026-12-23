import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Duals
import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

universe u

namespace CategoryTheory.GammaObject
open FinPointed

/-- A Γ-space `A` is reduced: `A⟨0⟩ = ∗`, a single simplex in each degree (the
Bousfield–Friedlander convention; the source's Γ-spaces are unreduced).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def IsReduced : ObjectProperty (GammaObject SSet.{0}) :=
  fun A => ∀ k, Nonempty (Unique ((A.obj (of 0)).obj k))

/-- Reduced Γ-spaces, a full subcategory of `Γ-sSet`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
abbrev Reduced : Type 1 := IsReduced.FullSubcategory

/-- `A⟨0⟩ → A⟨n⟩` along the unique map `⟨0⟩ → ⟨n⟩`, natural in `⟨n⟩`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 5.0.3, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def zeroInclusion (A : GammaObject SSet.{0}) :
    (Functor.const FinPointed).obj (A.obj (of 0)) ⟶ A where
  app n := A.map (ofPartial (n := n) Fin.elim0)
  naturality n m f := by
    have ext0 : ∀ {n : FinPointed} (f g : of 0 ⟶ n), f = g := fun f g =>
      InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
        rcases x with _ | i
        · exact f.hom.map_point.trans g.hom.map_point.symm
        · exact i.elim0))
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, ← A.map_comp]
    exact congrArg A.map (ext0 _ _)

/-- The reduction `A ↦ A/A⟨0⟩`: the pushout of `∗ ← A⟨0⟩ → A` (levelwise in `Γ`), reduced
since `A⟨0⟩ → A⟨0⟩` is the identity.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 5.0.3, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def reduction : GammaObject SSet.{0} ⥤ Reduced :=
  ObjectProperty.lift _
    { obj A :=
        pushout (zeroInclusion A) ((Functor.const FinPointed).map (toUnit (A.obj (of 0))))
      map {A B} f :=
        pushout.map _ _ _ _ f (𝟙 _) ((Functor.const FinPointed).map (f.app (of 0)))
        (NatTrans.ext (funext fun n =>
          f.naturality (ofPartial (n := n) Fin.elim0)))
        (NatTrans.ext (funext fun _ => toUnit_unique _ _))
      map_id A := by
        apply pushout.hom_ext <;>
          simp only [NatTrans.id_app, Functor.map_id, pushout.map_id, Category.comp_id]
      map_comp f g := by rw [pushout.map_comp]; rfl }
    fun A k => by
      have h0 : IsIso ((zeroInclusion A).app (of 0)) := by
        have : ofPartial (m := 0) (n := 0) Fin.elim0 = 𝟙 (of 0) :=
          InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
            rcases x with _ | i
            · rfl
            · exact i.elim0))
        change IsIso (A.map _)
        rw [this, A.map_id]
        infer_instance
      let e := pushoutObjIso (zeroInclusion A)
        ((Functor.const FinPointed).map (toUnit (A.obj (of 0)))) (of 0) ≪≫
          (asIso (pushout.inr _ _)).symm
      have : Unique ((((Functor.const FinPointed).obj (𝟙_ SSet.{0})).obj (of 0)).obj k) :=
        inferInstanceAs (Unique PUnit)
      exact ⟨((e.app k).toEquiv).unique⟩

end CategoryTheory.GammaObject

namespace SSet.SymmetricSpectrum
open GammaObject

/-- Weak equivalences of `Sp≥0`: `πₖ f` is an isomorphism for `k ≥ 0`, i.e. level `0` of some
Ω-spectrum replacement `f' : X' → Y'` is a weak equivalence (`πₖ X = πₖ X'₀`, `k ≥ 0`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 5.0.1, p. 55.
Catalogue: qt-def-connective-spectra-model-category. -/
def connectiveEquivalences : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  fun X Y f => ∃ (X' Y' : SSet.SymmetricSpectrum.{u}) (i : X ⟶ X') (j : Y ⟶ Y')
    (f' : X' ⟶ Y'), IsStableEquivalence i ∧ IsStableEquivalence j ∧ IsOmegaSpectrum X' ∧
      IsOmegaSpectrum Y' ∧ f ≫ j = i ≫ f' ∧ IsWeakEquivalence (Hom.app f' 0)

/-- Cofibrations of `Sp≥0`: left lifting against the fibrations of `Sp` (the injective stable
fibrations) that are `π≥0`-isos.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 5.0.1, p. 55.
Catalogue: qt-def-connective-spectra-model-category. -/
def connectiveCofibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  (injectiveStableFibrations ⊓ connectiveEquivalences).llp

/-- The level functor `X ↦ Xₙ`, `Sp → sSet`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def levelFunctor (n : ℕ) : SSet.SymmetricSpectrum.{u} ⥤ SSet.{u} where
  obj X := X.X n
  map f := Hom.app f n
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `S_Cart` on `PSh_Δ(Cart)`: the Čech nerve augmentations `c_U → Y_V`, `U` a good open cover of
`V ∈ Cart`; the localisers of the Čech-local structures on presheaves on `Cart`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def cartCechLocalizers : MorphismProperty (CartesianSpaceᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.ofHoms
    fun p : Σ V : CartesianSpace, {S // S ∈ CartesianSpace.goodOpenCover.coverings V} =>
      Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2

/-- Weak equivalences of `PSh(Cart, Sp≥0)`, Čech-local: `f` has objectwise Ω-spectrum
replacements `f' : X' → Y'` (stable equivalences `X → X'`, `Y → Y'` in each `U ∈ Cart`, as in
`connectiveEquivalences`) whose level `0`, a map of simplicial presheaves on `Cart`, is a
Čech-local weak equivalence (local for `cartCechLocalizers`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def connectiveCechEquivalences :
    MorphismProperty (CartesianSpaceᵒᵖ ⥤ SSet.SymmetricSpectrum.{0}) :=
  fun X Y f => ∃ (X' Y' : CartesianSpaceᵒᵖ ⥤ SSet.SymmetricSpectrum.{0}) (i : X ⟶ X')
    (j : Y ⟶ Y') (f' : X' ⟶ Y'), (∀ U, IsStableEquivalence (i.app U)) ∧
      (∀ U, IsStableEquivalence (j.app U)) ∧ (∀ U, IsOmegaSpectrum (X'.obj U)) ∧
      (∀ U, IsOmegaSpectrum (Y'.obj U)) ∧ f ≫ j = i ≫ f' ∧
      SimplicialPresheaf.localWeakEquivalences cartCechLocalizers
        (Functor.whiskerRight f' (levelFunctor 0))

/-- `Sⁿ = Δ[1]ⁿ/∂` as a simplicial pointed set, `k ↦ (Sⁿₖ, ∗)`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def pointedSphere (n : ℕ) : SimplexCategoryᵒᵖ ⥤ Pointed.{0} where
  obj k := ⟨(sphereLevel.{0} n).obj k, none⟩
  map θ := ⟨(sphereLevel.{0} n).map θ, rfl⟩
  map_id _ := Pointed.Hom.ext (funext fun x => Functor.map_id_apply (sphereLevel.{0} n) _ x)
  map_comp θ θ' :=
    Pointed.Hom.ext (funext fun x => Functor.map_comp_apply (sphereLevel.{0} n) θ θ' x)

/-- `A ↦ A(Sⁿ)`: the Γ-space `A` prolonged to pointed sets (left Kan extension along
`Γᵒᵖ ⊂ Pointed`), evaluated on `Sⁿ` and diagonalised, `k ↦ A(Sⁿₖ)ₖ`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def gammaSphereEval (n : ℕ) : GammaObject SSet.{0} ⥤ SSet.{0} :=
  (inducedFunctor _).lan ⋙ (Functor.whiskeringLeft _ _ _).obj (pointedSphere n) ⋙
    (Functor.uncurry : (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type) ⥤ _) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

/-- `K ↦ (k ↦ Ã(Kₖ)ₖ)`, the Γ-space `A` prolonged to simplicial pointed sets (left Kan
extension `Ã` along `Γᵒᵖ ⊂ Pointed`, then the diagonal); `gammaSphereEval n` at `K = Sⁿ`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def prolong (A : GammaObject SSet.{0}) : (SimplexCategoryᵒᵖ ⥤ Pointed.{0}) ⥤ SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj ((inducedFunctor _).lan.obj A) ⋙
    (Functor.uncurry : (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type) ⥤ _) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

/-- `γ ∈ Σn` permuting the coordinates of `Sⁿ`, `v ↦ v ∘ γ⁻¹`, a map of simplicial
pointed sets.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def pointedSpherePerm (n : ℕ) (γ : Equiv.Perm (Fin n)) : pointedSphere n ⟶ pointedSphere n where
  app k := ⟨OpenCube.lift fun v i => v (γ.symm i), rfl⟩
  naturality k k' θ := Pointed.Hom.ext (funext fun x =>
    NatTrans.naturality_apply (sphereLevelPerm.{0} n γ) θ x)

/-- The `Σn`-action on `Sⁿ` by automorphisms of simplicial pointed sets.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def pointedSphereAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (pointedSphere n) :=
  have hc (γ δ : Equiv.Perm (Fin n)) :
      pointedSpherePerm n δ ≫ pointedSpherePerm n γ = pointedSpherePerm n (γ * δ) :=
    NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x =>
      congrArg (fun e : Aut (sphereLevel.{0} n) => e.hom.app k x)
        ((sphereLevelAction.{0} n).map_mul γ δ).symm))
  have h1 : pointedSpherePerm n 1 = 𝟙 _ :=
    NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x =>
      congrArg (fun e : Aut (sphereLevel.{0} n) => e.hom.app k x)
        (sphereLevelAction.{0} n).map_one))
  { toFun γ := { hom := pointedSpherePerm n γ, inv := pointedSpherePerm n γ⁻¹
                 hom_inv_id := by rw [hc, inv_mul_cancel, h1]
                 inv_hom_id := by rw [hc, mul_inv_cancel, h1] }
    map_one' := Iso.ext h1
    map_mul' γ δ := Iso.ext (hc γ δ).symm }

/-- The pointed map `Sⁿₖ → Sⁿ⁺¹ₖ`, `v ↦ (v, t)`, appending the circle coordinate `t`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def sphereSnoc (n : ℕ) (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj k) :
    (pointedSphere n).obj k ⟶ (pointedSphere (n + 1)).obj k :=
  ⟨OpenCube.lift fun v => Fin.snoc (α := fun _ => _) v t, rfl⟩

/-- The base point `∗ → A⟨0⟩` of a reduced Γ-space.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def reducedBase (A : Reduced) : 𝟙_ SSet.{0} ⟶ A.obj.obj (FinPointed.of 0) where
  app k := TypeCat.ofHom fun _ => (A.property k).some.default
  naturality k k' _ := by
    ext
    exact Subsingleton.elim (h := (A.property k').some.instSubsingleton) _ _

/-- The base point `∗ → Ã(K)`, the image of `A⟨0⟩ = ∗` under `⟨0⟩ → K`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def prolongBase (A : Reduced) (K : Pointed.{0}) :
    𝟙_ SSet.{0} ⟶ ((inducedFunctor _).lan.obj A.obj).obj K :=
  reducedBase A ≫ ((inducedFunctor _).lanUnit.app A.obj).app (FinPointed.of 0) ≫
    ((inducedFunctor _).lan.obj A.obj).map ⟨fun _ => K.point, rfl⟩

/-- `σₙ : A(Sⁿ) ∧ S¹ → A(Sⁿ⁺¹)`, `(x, t) ↦ Ã(v ↦ (v, t))(x)` on `k`-simplices.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def bousfieldFriedlanderσ (A : GammaObject SSet.{0}) (n : ℕ) :
    (prolong A).obj (pointedSphere n) ⊗ Δ[1] ⟶ (prolong A).obj (pointedSphere (n + 1)) where
  app k := TypeCat.ofHom fun xt =>
    (((inducedFunctor _).lan.obj A).map (sphereSnoc n k xt.2)).app k xt.1
  naturality k k' θ := by
    let P := (inducedFunctor _).lan.obj A
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
    change (P.map (sphereSnoc n k' ((Δ[1] : SSet.{0}).map θ t))).app k'
        ((P.obj ((pointedSphere n).obj k')).map θ ((P.map ((pointedSphere n).map θ)).app k x)) =
      (P.obj ((pointedSphere (n + 1)).obj k')).map θ
        ((P.map ((pointedSphere (n + 1)).map θ)).app k ((P.map (sphereSnoc n k t)).app k x))
    rw [NatTrans.naturality_apply]
    have h : (pointedSphere n).map θ ≫ sphereSnoc n k' ((Δ[1] : SSet.{0}).map θ t) =
        sphereSnoc n k t ≫ (pointedSphere (n + 1)).map θ :=
      Pointed.Hom.ext (funext fun y => by
        have := NatTrans.naturality_apply (sphereLevelσ.{0} n) θ
        exact this ((y, t) : (sphereLevel.{0} n).obj k × (Δ[1] : SSet.{0}).obj k))
    have := congrArg (fun g => (P.map g).app k x) h
    simp only [Functor.map_comp, NatTrans.comp_app] at this
    exact congrArg _ this

/-- The Bousfield–Friedlander spectrum of a reduced Γ-space `A`: level `n` is `A(Sⁿ)` (`A`
prolonged to pointed sets, evaluated on `Sⁿ = Δ[1]ⁿ/∂`, diagonalised), based at `A⟨0⟩ = ∗`,
`σₙ` appending the circle coordinate and `Σn` permuting the coordinates of `Sⁿ`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def bousfieldFriedlanderObj (A : Reduced) : SSet.SymmetricSpectrum.{0} :=
  let P := (inducedFunctor _).lan.obj A.obj
  have sub : ∀ k, Subsingleton ((P.obj ((inducedFunctor _).obj (FinPointed.of 0))).obj k) :=
    fun k => by
      exact @Equiv.subsingleton _ _ ((asIso (((inducedFunctor _).lanUnit.app A.obj).app
        (FinPointed.of 0))).app k).toEquiv.symm (A.property k).some.instSubsingleton
  have base_map : ∀ {K L : Pointed.{0}} (g : K ⟶ L) k u,
      (P.map g).app k ((prolongBase A K).app k u) = (prolongBase A L).app k u := by
    intro K L g k u
    have h : (Pointed.Hom.mk (fun _ => K.point) rfl :
        (inducedFunctor fun n : ℕ => Pointed.of (none : Option (Fin n))).obj (FinPointed.of 0) ⟶
          K) ≫ g = Pointed.Hom.mk (fun _ => L.point) rfl :=
      Pointed.Hom.ext (funext fun _ => g.map_point)
    have e : prolongBase A K ≫ ((inducedFunctor _).lan.obj A.obj).map g = prolongBase A L := by
      simp only [prolongBase, Category.assoc, ← Functor.map_comp, h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e k) u
  have base_const : ∀ {K L : Pointed.{0}} (g : K ⟶ L), (∀ x, g.toFun x = L.point) →
      ∀ k y u, (P.map g).app k y = (prolongBase A L).app k u := by
    intro K L g hg k y u
    have h : (Pointed.Hom.mk (fun _ => none) rfl : K ⟶ Pointed.of (none : Option (Fin 0))) ≫
        Pointed.Hom.mk (fun _ => L.point) rfl = g := Pointed.Hom.ext (funext fun x => (hg x).symm)
    rw [← h, Functor.map_comp]
    exact congrArg ((P.map _).app k) (Subsingleton.elim (h := sub k) _ _)
  have unit_sub : ∀ k, Subsingleton ((𝟙_ SSet.{0}).obj k) := fun _ =>
    inferInstanceAs (Subsingleton PUnit)
  { X n := (prolong A.obj).obj (pointedSphere n)
    base n :=
      { app k := TypeCat.ofHom fun u => (prolongBase A ((pointedSphere n).obj k)).app k u
        naturality k k' θ := by
          refine ConcreteCategory.hom_ext _ _ fun u => ?_
          change (prolongBase A _).app k' ((𝟙_ SSet.{0}).map θ u) =
            (P.obj _).map θ ((P.map ((pointedSphere n).map θ)).app k
              ((prolongBase A ((pointedSphere n).obj k)).app k u))
          refine Eq.trans ?_ (congrArg ((P.obj _).map θ) (base_map _ k u)).symm
          exact NatTrans.naturality_apply (prolongBase A _) θ u }
    act n := ((prolong A.obj).mapAut (pointedSphere n)).comp (pointedSphereAction n)
    act_base n γ := by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun u => ?_)
      exact base_map _ k u
    σ := bousfieldFriedlanderσ A.obj
    σ_base n := by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨u, t⟩ => ?_)
      refine (base_map _ k u).trans ?_
      exact congrArg _ (Subsingleton.elim (h := unit_sub k) _ _)
    σ_boundary n := by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
      refine base_const _ (fun y => ?_) k x _
      have := ConcreteCategory.congr_hom
        (NatTrans.congr_app (SymmetricSpectrum.sphereSpectrum.{0}.σ_boundary n) k)
        ((y, t) : (sphereLevel.{0} n).obj k × (∂Δ[1] : SSet.{0}).obj k)
      exact this
    equivariant n m γ τ k x v := by
      have point : ∀ m (v : Fin m → (Δ[1] : SSet.{0}).obj k),
          iterStructureMap (X := sphereLevel.{0}) sphereLevelσ n k m none v = none := by
        intro m
        induction m with
        | zero => intro v; rfl
        | succ m ih =>
          intro v
          exact congrArg (OpenCube.lift fun w => Fin.snoc (α := fun _ => _) w (v (Fin.last m)))
            (ih (Fin.init v))
      have iter : ∀ m x (v : Fin m → (Δ[1] : SSet.{0}).obj k),
          iterStructureMap (bousfieldFriedlanderσ A.obj) n k m x v =
            (P.map ⟨fun y => iterStructureMap (X := sphereLevel.{0}) sphereLevelσ n k m y v,
              point m v⟩).app k x := by
        intro m
        induction m with
        | zero =>
          intro x v
          change x = (P.map (𝟙 _)).app k x
          rw [P.map_id]; rfl
        | succ m ih =>
          intro x v
          change (P.map (sphereSnoc (n + m) k (v (Fin.last m)))).app k
            (iterStructureMap (X := fun n => (prolong A.obj).obj (pointedSphere n))
              (bousfieldFriedlanderσ A.obj) n k m x (Fin.init v)) = _
          rw [ih]
          change ((P.map _) ≫ (P.map _)).app k x = _
          rw [← P.map_comp]
          rfl
      rw [iter, iter]
      change ((P.map _) ≫ (P.map _)).app k x = ((P.map _) ≫ (P.map _)).app k x
      rw [← P.map_comp, ← P.map_comp]
      refine congrArg (fun g => (P.map g).app k x) (Pointed.Hom.ext (funext fun y => ?_))
      have h := SymmetricSpectrum.sphereSpectrum.{0}.equivariant n m γ τ k y v
      exact h }

/-- The Bousfield–Friedlander functor `Γ-sSet_* → Sp`, `A ↦ (A(Sⁿ))ₙ`, on reduced Γ-spaces.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Proposition 5.0.2, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def bousfieldFriedlander : Reduced ⥤ SSet.SymmetricSpectrum.{0} where
  obj := bousfieldFriedlanderObj
  map {A B} f :=
    { app n := (gammaSphereEval n).map f.hom
      base n := by
        refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun u => ?_)
        let K := (pointedSphere n).obj k
        let c : (inducedFunctor fun n : ℕ => Pointed.of (none : Option (Fin n))).obj
            (FinPointed.of 0) ⟶ K := Pointed.Hom.mk (fun _ => K.point) rfl
        have subB : Subsingleton ((((inducedFunctor _).lan.obj B.obj).obj
            ((inducedFunctor fun n : ℕ => Pointed.of (none : Option (Fin n))).obj
              (FinPointed.of 0))).obj k) :=
          @Equiv.subsingleton _ _ ((asIso (((inducedFunctor _).lanUnit.app B.obj).app
            (FinPointed.of 0))).app k).toEquiv.symm (B.property k).some.instSubsingleton
        refine (ConcreteCategory.congr_hom
          (congr_app (((inducedFunctor _).lan.map f.hom).naturality c) k) _).trans ?_
        exact congrArg ((((inducedFunctor _).lan.obj B.obj).map c).app k)
          (Subsingleton.elim (h := subB) _ _)
      act n γ := NatTrans.ext (funext fun k => congr_app
        (((inducedFunctor _).lan.map f.hom).naturality ((pointedSpherePerm n γ).app k)) k)
      σ n := by
        refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
        exact ConcreteCategory.congr_hom (congr_app
          (((inducedFunctor _).lan.map f.hom).naturality (sphereSnoc n k t)) k) x }
  map_id A := Hom.ext (funext fun n => (gammaSphereEval n).map_id _)
  map_comp f g := Hom.ext (funext fun n => (gammaSphereEval n).map_comp _ _)

end SSet.SymmetricSpectrum

namespace CategoryTheory.SmoothMultisimplicialPresheaf
open SSet.SymmetricSpectrum
variable (d : ℕ)
/-- `PSh_Δ(Cart × Γ × Δ^{×d}) → PSh_Δ(Cart × Γ)`, the colimit in the `Δ^{×d}`
directions.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 5.0.3, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def multisimplexColimit :
    SmoothMultisimplicialPresheaf (Fin d) ⥤ (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj colim

variable {d}

/-- `K : C∞Cat⊗,×_{∞,d} → PSh(Cart, Sp≥0)`: the `Δ^{×d}`-colimit, then objectwise on `Cart`
the reduction `A ↦ A/A⟨0⟩` and the Bousfield–Friedlander functor.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 5.0.3, p. 55.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def stabilization :
    SmoothMultisimplicialPresheaf (Fin d) ⥤ (CartesianSpaceᵒᵖ ⥤ SSet.SymmetricSpectrum.{0}) :=
  multisimplexColimit d ⋙ Functor.curry ⋙
    (Functor.whiskeringRight _ _ _).obj (GammaObject.reduction ⋙ bousfieldFriedlander)

variable {D : Type*} [Category D] (L : SmoothMultisimplicialPresheaf (Fin d) ⥤ D)
  [L.IsLocalization (upleWeakEquivalences (Fin d))]
  [(stabilization (d := d) ⋙ connectiveCechEquivalences.Q).HasLeftDerivedFunctor
    (upleWeakEquivalences (Fin d))]

/-- `LK`: the total left derived functor of `K` along a localisation `L` of the uple structure
`C∞Cat⊗,uple_{∞,d}` (`C∞Cat⊗,×_{∞,d}` is a left Bousfield localisation of it with the same
cofibrations, so the derived values agree; this is not proved here), valued in
`Ho PSh(Cart, Sp≥0)`, the localisation of `PSh(Cart, Sp)` at the Čech-local `π≥0`-isomorphisms
`connectiveCechEquivalences`.
This differs from the printed definition in the source.
Catalogue: qt-def-the-functor-k-and-its-left-derived-functor-lk. -/
def leftDerivedStabilization : D ⥤ connectiveCechEquivalences.Localization :=
  (stabilization ⋙ connectiveCechEquivalences.Q).totalLeftDerived L (upleWeakEquivalences (Fin d))

end CategoryTheory.SmoothMultisimplicialPresheaf

namespace StructuredManifoldSite
open SmoothMultisimplicialPresheaf SSet.SymmetricSpectrum
variable {S : StructuredManifoldSite} {d : ℕ}
section MadsenTillmann

variable {j₀ : S.CartesianEmbedding} (Bord : S.SmoothBordismCategory d j₀)
  {D : Type*} [Category D] (L : SmoothMultisimplicialPresheaf (Fin d) ⥤ D)
  [L.IsLocalization (upleWeakEquivalences (Fin d))]
  [(stabilization (d := d) ⋙ connectiveCechEquivalences.Q).HasLeftDerivedFunctor
    (upleWeakEquivalences (Fin d))]

/-- The geometric Madsen–Tillmann spectrum `MT = LK ∘ Bord_d^{(−)}`, `S ↦ LK(Bord_d^S)`, for the
smooth bordism category `Bord` (axioms A1–A3), `L` a localisation at the uple weak equivalences,
valued in `Ho PSh(Cart, Sp≥0)` (Čech-local).
This differs from the printed definition: here `MT` is defined as the composite
`Bord.toFunctor ⋙ L ⋙ leftDerivedStabilization L`.
Catalogue: qt-def-madsen-tillmann-spectrum-2. -/
def madsenTillmann : S.GeometricStructure d ⥤ connectiveCechEquivalences.Localization :=
  Bord.toFunctor ⋙ L ⋙ leftDerivedStabilization L

end MadsenTillmann

variable (S d) in
/-- Objects of `Emb_d`: the objects `M → U` of `FEmb_d` over a point (`dim U = 0`). As in `FEmb_d`
the reduction of `U` is diffeomorphic to some `ℝ^n`, so here it is one point. In a site other than
that of the manifolds `U` itself may be more than its reduction.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Theorem 4.1.24, statement, p. 30.
Catalogue: qt-def-the-presheaf-of-gamma-spaces-c-cross-d-on-emb-d-topological. -/
def embObj : ObjectProperty (S.FEmb d) := fun X => (S.reduction.obj X.arrow.right).dim = 0

variable (S d) in
/-- `Emb_d`: `d`-manifolds and open embeddings, inside `FEmb_d`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Theorem 4.1.24, statement, p. 30.
Catalogue: qt-def-the-presheaf-of-gamma-spaces-c-cross-d-on-emb-d-topological. -/
abbrev Emb : Type := (embObj S d).FullSubcategory

variable [NeZero d]
  (R : GlobularFibrantReplacement CartesianSpace.goodOpenCover d) {B : Type} [EnrichedCategory Cat.{0, 0} B]
  {A : FreeAdjunction B} {D : FreeDualsGammaCategory}

/-- `C×_d : Emb_dᵒᵖ → Γ-sSet`, `V ↦ Fun⊗(Bord_d^V, C)×`: `dualsCorePresheaf` on `Emb_d`,
its `Cart` direction evaluated at the point `ℝ⁰` (`ExtendedSimplex.cartesianSpace 0`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Theorem 4.1.24, statement, p. 30.
Catalogue: qt-def-the-presheaf-of-gamma-spaces-c-cross-d-on-emb-d-topological. -/
def embCorePresheaf {j₀ : S.CartesianEmbedding}
    (Bord : S.SmoothBordismCategory d j₀) (C : SmoothDualsCategory A D d) :
    (S.Emb d)ᵒᵖ ⥤ FinPointed ⥤ SSet.{0} :=
  (ObjectProperty.ι (embObj S d)).op ⋙ dualsCorePresheaf R Bord C ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (Prod.sectR (op (ExtendedSimplex.cartesianSpace 0)) FinPointed)

end StructuredManifoldSite
