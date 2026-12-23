import Canon.Bordism.Higher.BordFrGamma
import Canon.HigherCat.Extension
import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Counting points in a category of framed points

A category of framed bordisms of dimension zero is, at every level, weakly equivalent to the
tuples of framed points, so every map from these to a `Γ`-object with discrete levels factors
uniquely through it. Counting points therefore gives a symmetric monoidal functor from it to the
natural numbers, with value `1` at the point.

## Main results

* `HigherCat.exists_factor_of_bijective_mapπ₀`: factoring through a bijection on components.
* `HigherBord.exists_countPoints`: counting the points of a category of framed points.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace HigherCat

/-- A natural transformation to a diagram of discrete simplicial sets factors through every
natural transformation that is bijective on components at every object. -/
theorem exists_factor_of_bijective_mapπ₀ {D : Type*} [Category D] {X Y : D ⥤ SSet.{u}}
    {G : D ⥤ Type u} (k : X ⟶ Y) (hk : ∀ d, Function.Bijective (SSet.mapπ₀ (k.app d)))
    (c : X ⟶ G ⋙ discrete) : ∃ c' : Y ⟶ G ⋙ discrete, k ≫ c' = c := by
  have hex : ∀ d, ∃ h : Y.obj d ⟶ discrete.obj (G.obj d), k.app d ≫ h = c.app d := fun d => by
    refine ⟨discreteHomEquiv.symm
      (discreteHomEquiv (c.app d) ∘ (Equiv.ofBijective _ (hk d)).symm), ?_⟩
    apply discreteHomEquiv.injective
    funext x
    rw [discreteHomEquiv_comp, Equiv.apply_symm_apply]
    exact congrArg (discreteHomEquiv (c.app d)) ((Equiv.ofBijective _ (hk d)).symm_apply_apply x)

  choose h hh using hex
  refine ⟨{ app := h, naturality := fun d d' g => ?_ }, ?_⟩
  · apply discreteHomEquiv.injective
    refine (Function.Surjective.injective_comp_right (hk d).2) ?_
    dsimp only
    rw [← discreteHomEquiv_comp, ← discreteHomEquiv_comp]
    congr 1
    rw [← Category.assoc, ← k.naturality, Category.assoc, hh, c.naturality, ← Category.assoc, hh]
  · ext d : 2
    exact hh d

end HigherCat

namespace HigherBord

/-- A category of framed points has at every level the components of the tuples of framed
points. -/
theorem bijective_mapπ₀_framedPoints {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
    {k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) (m : SegalGamma) (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    Function.Bijective (SSet.mapπ₀ ((k.app m).app K)) := by
  obtain ⟨P, j, i, hji, hj, hi⟩ := hk
  obtain rfl : K = op (zeroIndex 0) := Opposite.unop_injective (funext fun t => t.elim0)
  have h1 := bijective_mapπ₀_of_bijective_precomp fun S => hj m (op (zeroIndex 0)) (discrete.obj S)
  obtain ⟨-, -, hdk⟩ := hi m
  have h2 := bijective_mapπ₀_of_bijective_precomp fun S => hdk (discrete.obj S)
  rw [← hji, NatTrans.comp_app, NatTrans.comp_app]
  refine Eq.mpr (congrArg Function.Bijective (funext fun x => SSet.mapπ₀_comp_apply _ _ x))
    (h2.comp h1)

/-- A map from the framed points to a `Γ`-object of tuples factors through every category of
framed points. -/
theorem exists_factor_framedPoints {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
    {k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) (A : AddCommMonCat.{0})
    (c : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶
      (gammaConst 0).obj A) :
    ∃ c' : B ⟶ (gammaConst 0).obj A, k ≫ c' = c := by
  let ev := (evaluation (Fin 0 → SimplexCategory)ᵒᵖ SSet.{0}).obj (op (zeroIndex 0))
  obtain ⟨f, hf⟩ := exists_factor_of_bijective_mapπ₀ (G := gammaSet.obj A)
    (Functor.whiskerRight k ev) (fun m => bijective_mapπ₀_framedPoints hk m _)
    { app := fun m => (c.app m).app (op (zeroIndex 0))
      naturality := fun m m' g => congrArg (fun t => t.app (op (zeroIndex 0))) (c.naturality g) }
  have hs : ∀ {K K' : (Fin 0 → SimplexCategory)ᵒᵖ} (u v : K ⟶ K'), u = v := fun u v =>
    Quiver.Hom.unop_inj (funext fun t => t.elim0)
  let e : ∀ K : (Fin 0 → SimplexCategory)ᵒᵖ, K ⟶ op (zeroIndex 0) := fun K =>
    Quiver.Hom.op fun t => t.elim0
  refine ⟨
    { app := fun m =>
        { app := fun K => (B.obj m).map (e K) ≫ f.app m
          naturality := fun K K' g => ?_ }
      naturality := fun m m' g => ?_ }, ?_⟩
  · ext L x
    change (f.app m).app L (((B.obj m).map (e K')).app L (((B.obj m).map g).app L x)) =
      (f.app m).app L (((B.obj m).map (e K)).app L x)
    refine congrArg ((f.app m).app L) ?_
    rw [hs (e K) (g ≫ e K'), Functor.map_comp]
    rfl
  · ext K L x
    change (f.app m').app L (((B.obj m').map (e K)).app L (((B.map g).app K).app L x)) =
      ((gammaSet.obj A).map g) ((f.app m).app L (((B.obj m).map (e K)).app L x))
    refine (congrArg ((f.app m').app L)
      (congrArg (fun t => t.app L x) ((B.map g).naturality (e K))).symm).trans ?_
    exact congrArg (fun t => t.app L (((B.obj m).map (e K)).app L x)) (f.naturality g)
  · ext m K : 4
    obtain rfl : K = op (zeroIndex 0) := Opposite.unop_injective (funext fun t => t.elim0)
    change (k.app m).app _ ≫ (B.obj m).map (e _) ≫ f.app m = _
    rw [hs (e (op (zeroIndex 0))) (𝟙 _), CategoryTheory.Functor.map_id, Category.id_comp]
    exact congrArg (fun t => t.app m) hf

/-- Counting points: a category of framed points has a map to the natural numbers, constant in a
new direction, under which the point has the value `1`. -/
theorem exists_countPoints {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
    {k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) :
    ∃ Z : B ⋙ NUpleSimplicialSpace.extensionFunctor 0 ⟶
        (gammaConst 1).obj (AddCommMonCat.of (ULift.{0} ℕ)),
      gammaConst.toElement (k := op (zeroIndex 1)) ((Z.app (1 : ℕ)).app (op (zeroIndex 1)) |>.app
        (op ⦋0⦌) ((k.app (1 : ℕ)).app (op (zeroIndex 0)) |>.app (op ⦋0⦌)
          (ULift.up (PBordFrGamma.point 0)))) = ULift.up 1 := by
  let c₀ := PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (ULift.up 1 : ULift.{0} ℕ)
  let lift : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶
      PBordFrGamma 0 0 :=
    Functor.whiskerLeft (PBordFrGamma 0 0) ((Functor.whiskeringRight _ _ _).map
      ({ app := fun X => { app := fun _ => ↾ULift.down } } : SSet.uliftFunctor.{0, 0} ⟶ 𝟭 SSet.{0}))
      ≫ (Functor.rightUnitor _).hom
  obtain ⟨c', hc'⟩ := exists_factor_framedPoints hk (AddCommMonCat.of (ULift.{0} ℕ)) (lift ≫ c₀)
  refine ⟨
    { app := fun m =>
        { app := fun K => (c'.app m).app ((initFunctor 0).op.obj K)
          naturality := fun _ _ g => (c'.app m).naturality ((initFunctor 0).op.map g) }
      naturality := fun m m' g => by
        ext K : 2
        exact congrArg (fun t => t.app ((initFunctor 0).op.obj K)) (c'.naturality g) }, ?_⟩
  have h := congrArg (fun t => ((t.app (1 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌)
    (ULift.up (PBordFrGamma.point 0))) hc'
  exact Eq.trans (congrFun h 0)
    (PBordStrGamma.countTrans_framed_point (ULift.up 1 : ULift.{0} ℕ))

end HigherBord
