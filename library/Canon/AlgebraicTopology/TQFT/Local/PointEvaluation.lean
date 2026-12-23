import Canon.AlgebraicTopology.TQFT.Local
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple.Representable
import Canon.Geometry.Manifold.StructuredManifold.EnrichedFamilySite
import Canon.Lemmas.SimplicialPresheaf.SmoothGammaDay

/-!
# Evaluation of field theories at the point

The coordinate hyperplanes of `ℝ^d` cut `ℝ^d × U` into a `U`-family of points among the bordisms
embedded in `ℝ^d × U → U`. By Yoneda it is a map out of `j(U, ⟨1⟩, 0)`. Restricting along it,
evaluating at `0 ∈ Δ^{×d}` and identifying the internal hom out of `j(U, ⟨1⟩)` with the powering by
`U` give the evaluation of field theories at the point.

## Main definitions

* `StructuredManifoldSite.canonicalPointMap`: the map of the canonical family of points.
* `StructuredManifoldSite.bordismPointEvaluation`: the evaluation functor.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial Set SmoothMultisimplicialPresheaf
open scoped Manifold ContDiff

noncomputable section

namespace CategoryTheory

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

namespace FinPointed

/-- `⟨1⟩ ∧ ⟨ℓ⟩ = ⟨ℓ⟩`, natural in `⟨ℓ⟩`. -/
def smashOneLeft : Prod.sectR (of 1) FinPointed ⋙ smash ≅ 𝟭 FinPointed :=
  NatIso.ofComponents
    (fun l =>
      { hom := ofPartial (m := Nat.mul 1 l) (n := l) fun i => some (finProdFinEquiv.symm i).2
        inv := ofPartial (m := l) (n := Nat.mul 1 l) fun i => some (finProdFinEquiv ((0 : Fin 1), i))
        hom_inv_id := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
          rcases o with _ | i
          · rfl
          · refine congrArg some (Eq.trans ?_
              ((finProdFinEquiv (m := 1) (n := l)).apply_symm_apply i))
            exact congrArg (finProdFinEquiv (m := 1) (n := l))
              (Prod.ext (Subsingleton.elim _ _) rfl)))
        inv_hom_id := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
          rcases o with _ | i
          · rfl
          · exact congrArg some (congrArg (fun p : Fin 1 × Fin l => p.2)
            ((finProdFinEquiv (m := 1) (n := l)).symm_apply_apply (0, i))))) })
    fun {l l'} f => InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
      rcases o with _ | i
      · exact (f.hom.map_point).symm
      · change Option.bind (Option.bind (some (finProdFinEquiv.symm i).1)
          fun a => (f.hom.toFun (some (finProdFinEquiv.symm i).2)).map fun b => finProdFinEquiv (a, b))
          _ = f.hom.toFun (some (finProdFinEquiv.symm i).2)
        rcases f.hom.toFun (some (finProdFinEquiv.symm i).2) with _ | b
        · rfl
        · exact congrArg some (congrArg (fun p : Fin 1 × Fin l' => p.2)
            ((finProdFinEquiv (m := 1) (n := l')).symm_apply_apply (_, b)))))

end FinPointed

namespace SimplicialPresheaf

variable {J J' : Type} [SmallCategory J] [SmallCategory J']

/-- Conjugates of compatible components are compatible. -/
theorem restriction_condition {P a a₂ a' a₂' x x₂ x' x₂' : SSet.{0}}
    {p : P ⟶ EnrichedCategory.Hom (V := SSet.{0}) a x}
    {p₂ : P ⟶ EnrichedCategory.Hom (V := SSet.{0}) a₂ x₂} {af : a ⟶ a₂} {xf : x ⟶ x₂}
    {a'f : a' ⟶ a₂'} {x'f : x' ⟶ x₂'} {ψ : a' ⟶ a} {ψ₂ : a₂' ⟶ a₂} {φ : x ⟶ x'} {φ₂ : x₂ ⟶ x₂'}
    (hc : p ≫ eHomWhiskerLeft SSet.{0} a xf = p₂ ≫ eHomWhiskerRight SSet.{0} af x₂)
    (hψ : a'f ≫ ψ₂ = ψ ≫ af) (hφ : φ ≫ x'f = xf ≫ φ₂) :
    (p ≫ eHomWhiskerRight SSet.{0} ψ x ≫ eHomWhiskerLeft SSet.{0} a' φ) ≫
        eHomWhiskerLeft SSet.{0} a' x'f =
      (p₂ ≫ eHomWhiskerRight SSet.{0} ψ₂ x₂ ≫ eHomWhiskerLeft SSet.{0} a₂' φ₂) ≫
        eHomWhiskerRight SSet.{0} a'f x₂' := by
  simp only [Category.assoc]
  rw [← eHomWhiskerLeft_comp, hφ, eHomWhiskerLeft_comp, ← eHom_whisker_exchange_assoc,
    reassoc_of% hc, eHom_whisker_exchange, ← eHomWhiskerRight_comp_assoc,
    ← eHomWhiskerRight_comp_assoc, hψ]

/-- `Map(A, X) ⟶ Map(A', X')`: restriction along `F`, then composition with `ψ` and `φ`. -/
def mappingSpacePullback (F : J' ⥤ J) {A X : J ⥤ SSet.{0}} {A' X' : J' ⥤ SSet.{0}}
    (ψ : A' ⟶ F ⋙ A) (φ : F ⋙ X ⟶ X') : mappingSpace A X ⟶ mappingSpace A' X' :=
  end_.lift (fun j => Enriched.FunctorCategory.enrichedHomπ SSet.{0} A X (F.obj j) ≫
      eHomWhiskerRight SSet.{0} (ψ.app j) (X.obj (F.obj j)) ≫
        eHomWhiskerLeft SSet.{0} (A'.obj j) (φ.app j))
    fun _ _ f => restriction_condition
      (Enriched.FunctorCategory.enrichedHom_condition SSet.{0} A X (F.map f))
      (ψ.naturality f) (φ.naturality f).symm

/-- The components of a restriction map. -/
theorem mappingSpacePullback_π (F : J' ⥤ J) {A X : J ⥤ SSet.{0}} {A' X' : J' ⥤ SSet.{0}}
    (ψ : A' ⟶ F ⋙ A) (φ : F ⋙ X ⟶ X') (j : J') :
    mappingSpacePullback F ψ φ ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{0} A' X' j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} A X (F.obj j) ≫
        eHomWhiskerRight SSet.{0} (ψ.app j) (X.obj (F.obj j)) ≫
          eHomWhiskerLeft SSet.{0} (A'.obj j) (φ.app j) :=
  end_.lift_π _ _ _

/-- The action of a pair of maps on a space of maps, componentwise. -/
theorem eHom_map_π {A A₂ X X₂ : J ⥤ SSet.{0}} (a : A₂ ⟶ A) (b : X ⟶ X₂) (j : J) :
    (eHomWhiskerRight SSet.{0} a X ≫ eHomWhiskerLeft SSet.{0} A₂ b) ≫
        Enriched.FunctorCategory.enrichedHomπ SSet.{0} A₂ X₂ j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} A X j ≫
        eHomWhiskerRight SSet.{0} (a.app j) (X.obj j) ≫
          eHomWhiskerLeft SSet.{0} (A₂.obj j) (b.app j) := by
  rw [Category.assoc, SmoothGammaPresheaf.whiskerLeft_π]
  erw [reassoc_of% SmoothGammaPresheaf.whiskerRight_π]

/-- The restriction maps are natural. -/
theorem mappingSpacePullback_naturality (F : J' ⥤ J) {A A₂ X X₂ : J ⥤ SSet.{0}}
    {A' A₂' X' X₂' : J' ⥤ SSet.{0}} {ψ : A' ⟶ F ⋙ A} {φ : F ⋙ X ⟶ X'} {ψ₂ : A₂' ⟶ F ⋙ A₂}
    {φ₂ : F ⋙ X₂ ⟶ X₂'} (a : A₂ ⟶ A) (b : X ⟶ X₂) (a' : A₂' ⟶ A') (b' : X' ⟶ X₂')
    (ha : ψ₂ ≫ Functor.whiskerLeft F a = a' ≫ ψ)
    (hb : Functor.whiskerLeft F b ≫ φ₂ = φ ≫ b') :
    (eHomWhiskerRight SSet.{0} a X ≫ eHomWhiskerLeft SSet.{0} A₂ b) ≫
        mappingSpacePullback F ψ₂ φ₂ =
      mappingSpacePullback F ψ φ ≫
        eHomWhiskerRight SSet.{0} a' X' ≫ eHomWhiskerLeft SSet.{0} A₂' b' := by
  refine end_.hom_ext fun j => ?_
  have ha' : ψ₂.app j ≫ a.app (F.obj j) = a'.app j ≫ ψ.app j := NatTrans.congr_app ha j
  have hb' : b.app (F.obj j) ≫ φ₂.app j = φ.app j ≫ b'.app j := NatTrans.congr_app hb j
  have h1 := mappingSpacePullback_π F ψ₂ φ₂ j
  have h2 := eHom_map_π a' b' j
  change ((_ ≫ _) ≫ mappingSpacePullback F ψ₂ φ₂) ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} A₂' X₂' j =
    (mappingSpacePullback F ψ φ ≫ _ ≫ _) ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} A₂' X₂' j
  rw [Category.assoc, h1, ← Category.assoc, eHom_map_π, Category.assoc (mappingSpacePullback F ψ φ),
    h2, ← Category.assoc (mappingSpacePullback F ψ φ), mappingSpacePullback_π]
  simp only [Category.assoc]
  congr 1
  rw [eHom_whisker_exchange_assoc, eHom_whisker_exchange_assoc, ← eHomWhiskerLeft_comp,
    ← eHomWhiskerLeft_comp]
  simp only [← Category.assoc, ← eHomWhiskerRight_comp]
  rw [ha', hb']

end SimplicialPresheaf

/-- The powering `Map(X, Y)(V, ⟨ℓ⟩) = Map(j V × X, Y(−, ⟨ℓ⟩))` of presheaves on `Cart × Γ` over
presheaves on `Cart`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.9
Convention: the case `L = Cart`, `R = Cart × Γ` of the definition, written out by the Yoneda lemma; presheaves are covariant functors on `Cartᵒᵖ × Γᵒᵖ`. -/
def cartPowering (X : CartesianSpaceᵒᵖ ⥤ SSet.{0}) :
    (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) ⥤ CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} :=
  Functor.curry.obj (Functor.prod'
    (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙
      (discreteCoreprFunctor CartesianSpaceᵒᵖ ⋙ tensorRight X).rightOp)
    (Functor.prod' (Prod.fst _ _) (Prod.snd _ _ ⋙ Prod.snd _ _) ⋙
      Functor.uncurry.obj ((Functor.whiskeringLeft _ _ _).obj (Prod.swap _ _) ⋙ Functor.curry)) ⋙
    Functor.uncurry.obj (eHomFunctor SSet.{0} (CartesianSpaceᵒᵖ ⥤ SSet.{0})))

/-- The internal hom `Fun⊗(X, Y)` of the Day convolution on `Cart × Γ` of the cartesian product
and the smash product: at `(V, ⟨ℓ⟩)`, `Map(X × j V, Y(−, − ∧ ⟨ℓ⟩))`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.9
Convention: Definition 2.2.3 without the directions of `Δ^{×d}`, the case `X, Y` on `Cart × Γ` of Definition 2.2.5, written out by the Yoneda lemma; presheaves are covariant functors on `Cartᵒᵖ × Γᵒᵖ`. -/
def cartGammaInternalHom (X : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) :
    (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) ⥤ CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} :=
  Functor.curry.obj (Functor.prod'
    (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ (discreteCoreprFunctor CartesianSpaceᵒᵖ ⋙
      (Functor.whiskeringLeft _ _ _).obj (Prod.fst _ FinPointed) ⋙ tensorLeft X).rightOp)
    (Functor.prod' (Prod.fst _ _) (Prod.snd _ _ ⋙ Prod.snd _ _) ⋙
      Functor.uncurry.obj (GammaObject.cartSmashShift SSet.{0})) ⋙
    Functor.uncurry.obj (eHomFunctor SSet.{0} (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})))

namespace SmoothMultisimplicialPresheaf

variable {d : ℕ}

/-- `(W, ⟨i⟩) ↦ (W, ⟨i⟩, 0)`. -/
abbrev zeroSlice (d : ℕ) : CartesianSpaceᵒᵖ × FinPointed ⥤ SmoothMultisimplicialIndex (Fin d) :=
  Prod.sectL _ (op fun _ => ⦋0⦌)

/-- A functor `F` acts on the representable at `c`. -/
abbrev coreprRestrict {K K' : Type} [SmallCategory K] [SmallCategory K'] (F : K ⥤ K') (c : K) :
    discreteCorepr c ⟶ F ⋙ discreteCorepr (F.obj c) :=
  Functor.whiskerRight (G := coyoneda.obj (op c)) (H := F ⋙ coyoneda.obj (op (F.obj c)))
    { app := fun z => ↾fun f : c ⟶ z => F.map f
      naturality := fun _ _ g => ConcreteCategory.hom_ext _ _ fun f => F.map_comp f g }
    (Functor.const SimplexCategoryᵒᵖ)

/-- A map of `Cart` as a map out of `(V, ⟨0⟩, 0)`. -/
abbrev sliceParameter (d : ℕ) (V : CartesianSpaceᵒᵖ) :
    Prod.fst CartesianSpaceᵒᵖ FinPointed ⋙ discreteCorepr V ⟶ zeroSlice d ⋙
      discreteCorepr (((V, FinPointed.of 0), op fun _ => ⦋0⦌) : SmoothMultisimplicialIndex (Fin d)) :=
  Functor.whiskerRight (G := Prod.fst CartesianSpaceᵒᵖ FinPointed ⋙ coyoneda.obj (op V))
    (H := zeroSlice d ⋙ coyoneda.obj
      (op (((V, FinPointed.of 0), op fun _ => ⦋0⦌) : SmoothMultisimplicialIndex (Fin d))))
    { app := fun z => ↾fun g : V ⟶ z.1 =>
        Prod.mkHom (Prod.mkHom g (FinPointed.ofPartial fun a => a.elim0)) (𝟙 _)
      naturality := fun z z' g => ConcreteCategory.hom_ext _ _ fun f => by
        refine Prod.hom_ext (Prod.hom_ext rfl ?_) (Category.comp_id _).symm
        exact Subsingleton.elim (α := FinPointed.of 0 ⟶ z'.2) _ _ }
    (Functor.const SimplexCategoryᵒᵖ)

/-- `⟨1⟩ ∧ ⟨ℓ⟩ ≅ ⟨ℓ⟩` on the slice over `Cart`. -/
abbrev sliceUnit (l : FinPointed) :
    Prod.sectL CartesianSpaceᵒᵖ (FinPointed.smash.obj (FinPointed.of 1, l)) ⟶
      Prod.sectL CartesianSpaceᵒᵖ l where
  app W := Prod.mkHom (𝟙 W) (FinPointed.smashOneLeft.hom.app l)
  naturality _ _ g := Prod.hom_ext ((Category.comp_id g).trans (Category.id_comp g).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The evaluation at `0 ∈ Δ^{×d}` of maps out of `j(U, ⟨1⟩, 0)`:
`Fun⊗(j(U, ⟨1⟩, 0), C)(−, 0) → Fun⊗_{Cart×Γ}(j(U, ⟨1⟩), C(−, 0))`. -/
def coreComparison (U : CartesianSpace) (C : SmoothMultisimplicialPresheaf (Fin d)) :
    zeroSlice d ⋙ ((internalHom (Fin d)).obj (op (discreteCorepr (((op U, FinPointed.of 1),
        op fun _ => ⦋0⦌) : SmoothMultisimplicialIndex (Fin d))))).obj C ⟶
      (cartGammaInternalHom (discreteCorepr ((op U, FinPointed.of 1) :
        CartesianSpaceᵒᵖ × FinPointed))).obj (zeroSlice d ⋙ C) where
  app y := SimplicialPresheaf.mappingSpacePullback (zeroSlice d)
    (coreprRestrict (zeroSlice d) (op U, FinPointed.of 1) ⊗ₘ sliceParameter d y.1) (𝟙 _)
  naturality y y' g :=
    SimplicialPresheaf.mappingSpacePullback_naturality _ _ _ _ _
      (NatTrans.ext (funext fun z => NatTrans.ext (funext fun n =>
        ConcreteCategory.hom_ext _ _ fun w => by
          refine Prod.ext rfl ?_
          refine Prod.hom_ext (Prod.hom_ext rfl ?_) ?_
          · exact Subsingleton.elim (h := (inferInstance : Subsingleton (FinPointed.of 0 ⟶ z.2))) _ _
          · exact (Category.id_comp _))))
      (by
        refine NatTrans.ext (funext fun z => ?_)
        exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `Fun⊗_{Cart×Γ}(j(U, ⟨1⟩), Y) → Map(U, Y)`, restriction to `⟨1⟩`. -/
def pointIdentification (U : CartesianSpace) (Y : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) :
    (cartGammaInternalHom (discreteCorepr ((op U, FinPointed.of 1) :
        CartesianSpaceᵒᵖ × FinPointed))).obj Y ⟶
      (cartPowering (discreteCorepr (op U))).obj Y where
  app y := SimplicialPresheaf.mappingSpacePullback (Prod.sectL _ (FinPointed.of 1))
    ((β_ (discreteCorepr y.1) (discreteCorepr (op U))).hom ≫
      (coreprRestrict (Prod.sectL _ (FinPointed.of 1)) (op U) ⊗ₘ 𝟙 (discreteCorepr y.1)))
    { app := fun W => Y.map ((sliceUnit y.2).app W)
      naturality := fun W W' g => by
        refine (Y.map_comp _ _).symm.trans ((congrArg Y.map ?_).trans (Y.map_comp _ _))
        refine Prod.hom_ext ((Category.comp_id g).trans (Category.id_comp g).symm) ?_
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact (congrArg (· ≫ FinPointed.smashOneLeft.hom.app y.2)
          (FinPointed.smash.map_id (FinPointed.of 1, y.2))).trans (Category.id_comp _) }
  naturality y y' g :=
    SimplicialPresheaf.mappingSpacePullback_naturality _ _ _ _ _
      (by
        refine NatTrans.ext (funext fun z => NatTrans.ext (funext fun n => ?_))
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        exact Prod.ext rfl rfl)
      (by
        refine NatTrans.ext (funext fun W => ?_)
        refine (Y.map_comp _ _).symm.trans ((congrArg Y.map ?_).trans (Y.map_comp _ _))
        refine Prod.hom_ext rfl ?_
        exact (FinPointed.smashOneLeft.hom.naturality g.2))

end SmoothMultisimplicialPresheaf

end CategoryTheory

namespace StructuredManifoldSite

open SmallSmoothManifoldCat.Sanity Manifold StructuredSite EmbeddedBordism

/-- `Cart` inside the site of manifolds. -/
abbrev cartEmbedding : ofMan.CartesianEmbedding :=
  { CartesianSpace.toManifolds with
    realise := CartesianSpace.toManifolds
    iso := Iso.refl _
    diffeo := CartesianSpace.toManifoldDiffeo
    diffeo_map := fun {_ L'} a x =>
      L'.toManifoldDiffeo.apply_symm_apply (a (CartesianSpace.toManifoldDiffeo _ x)) }

variable (d : ℕ) (U : CartesianSpace)

/-- The product family `ℝ^d × U → U`. -/
abbrev euclideanProduct : ofMan.toStructuredSite.FEmb d :=
  StructuredSite.FEmb.trivial _ (ExtendedSimplex.cartesianSpace d).toManifold rfl
    (cartEmbedding.toStCart.obj U)

/-- `ℝ^d × U → U` as an object of `FEmb_d`. -/
def euclideanFamily : ofMan.FEmb d :=
  ⟨⟨Arrow.mk (euclideanProduct d U).proj,
    (isSubmersion_iff_toStructuredSite _).2 (euclideanProduct d U).isSubmersion,
    (euclideanProduct d U).cartesian_base⟩⟩

/-- The coordinates of a point of `ℝ^d × U` along `ℝ^d`. -/
def fibreCoord (x : ((ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold :
    SmallSmoothManifoldCat)) : EuclideanSpace ℝ (Fin d) :=
  ((ExtendedSimplex.cartesianSpace d).toManifoldDiffeo
    ((prod.fst : (ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold ⟶ _) x)).1

/-- The coordinates along `ℝ^d` are smooth. -/
theorem contMDiff_fibreCoord :
    ContMDiff (𝓡 ((ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold :
      SmallSmoothManifoldCat).dim) (𝓡 d) ∞ (fibreCoord d U) :=
  contMDiff_subtype_val.comp ((ExtendedSimplex.cartesianSpace d).toManifoldDiffeo.contMDiff.comp
    (ContMDiffMap.contMDiff _))

/-- The section through a point of `ℝ^d × U` over its point of `U`. -/
def fibreSection (u : U.toManifold) (y : EuclideanSpace ℝ (Fin d)) :
    ((ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold : SmallSmoothManifoldCat) :=
  (prod.lift (𝟙 (ExtendedSimplex.cartesianSpace d).toManifold) (isTerminalPoint.from _ ≫ pt u))
    ((ExtendedSimplex.cartesianSpace d).toManifoldDiffeo.symm ⟨y, trivial⟩)

/-- The section is smooth. -/
theorem contMDiff_fibreSection (u : U.toManifold) :
    ContMDiff (𝓡 d) (𝓡 ((ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold :
      SmallSmoothManifoldCat).dim) ∞ (fibreSection d U u) :=
  (ContMDiffMap.contMDiff _).comp
    ((ExtendedSimplex.cartesianSpace d).toManifoldDiffeo.symm.contMDiff.comp
      ((ContMDiff.subtypeVal_comp_iff (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) _).1
        contMDiff_id))

/-- The section stays over its point of `U`. -/
theorem snd_fibreSection (u : U.toManifold) (y : EuclideanSpace ℝ (Fin d)) :
    (prod.snd : (ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold ⟶ _)
      (fibreSection d U u y) = u :=
  congrArg (fun h : (ExtendedSimplex.cartesianSpace d).toManifold ⟶ U.toManifold => h _)
    (prod.lift_snd (𝟙 (ExtendedSimplex.cartesianSpace d).toManifold) (isTerminalPoint.from _ ≫ pt u))

/-- The section has the given coordinates. -/
theorem fibreCoord_fibreSection (u : U.toManifold) (y : EuclideanSpace ℝ (Fin d)) :
    fibreCoord d U (fibreSection d U u y) = y := by
  refine congrArg Subtype.val ((congrArg (ExtendedSimplex.cartesianSpace d).toManifoldDiffeo ?_).trans
    ((ExtendedSimplex.cartesianSpace d).toManifoldDiffeo.apply_symm_apply ⟨y, trivial⟩))
  exact congrArg
    (fun h : (ExtendedSimplex.cartesianSpace d).toManifold ⟶
      (ExtendedSimplex.cartesianSpace d).toManifold => h _)
    (prod.lift_fst (𝟙 (ExtendedSimplex.cartesianSpace d).toManifold) (isTerminalPoint.from _ ≫ pt u))

/-- A point is given by its coordinates and its point of `U`. -/
theorem fibreSection_fibreCoord
    (x : ((ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold : SmallSmoothManifoldCat)) :
    fibreSection d U ((prod.snd : _ ⟶ U.toManifold) x) (fibreCoord d U x) = x := by
  let E := (ExtendedSimplex.cartesianSpace d).toManifold
  let σ : E ⟶ E ⨯ U.toManifold :=
    prod.lift (𝟙 E) (isTerminalPoint.from E ≫ pt ((prod.snd : _ ⟶ U.toManifold) x))
  have h : pt x ≫ prod.fst ≫ σ = pt x := by
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.lift_fst]
      exact congrArg (pt x ≫ ·) (Category.comp_id _)
    · simp only [σ, Category.assoc, prod.lift_snd]
      rfl
  refine Eq.trans (congrArg σ ?_) (congrArg (fun k : point ⟶ E ⨯ U.toManifold => k default) h)
  exact (ExtendedSimplex.cartesianSpace d).toManifoldDiffeo.symm_apply_apply _

/-- Vertical vectors at a point of `ℝ^d × U` reach every vector of `ℝ^d`. -/
theorem exists_vertical
    (x : ((ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold : SmallSmoothManifoldCat))
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ v : TangentSpace (𝓡 ((ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold :
        SmallSmoothManifoldCat).dim) x,
      mfderiv (𝓡 ((ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold :
          SmallSmoothManifoldCat).dim) (𝓡 U.toManifold.dim)
        (prod.snd : (ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold ⟶ _) x v = 0 ∧
      mfderiv (𝓡 ((ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold :
          SmallSmoothManifoldCat).dim) (𝓡 d) (fibreCoord d U) x v = w := by
  obtain ⟨u, y, rfl⟩ : ∃ u y, fibreSection d U u y = x := ⟨_, _, fibreSection_fibreCoord d U x⟩
  have hs := ((contMDiff_fibreSection d U u).mdifferentiableAt (x := y) smoothness_ne_zero).hasMFDerivAt
  refine ⟨mfderiv (𝓡 d) _ (fibreSection d U u) y w, ?_, ?_⟩
  · have h := (((ContMDiffMap.contMDiff (prod.snd :
        (ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold ⟶ _)).mdifferentiableAt
      (x := fibreSection d U u y) smoothness_ne_zero).hasMFDerivAt.comp y hs).mfderiv
    rw [show (⇑(prod.snd : (ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold ⟶ _) ∘
      fibreSection d U u) = fun _ => u from funext (snd_fibreSection d U u), mfderiv_const] at h
    exact (DFunLike.congr_fun h w).symm
  · have h := (((contMDiff_fibreCoord d U).mdifferentiableAt (x := fibreSection d U u y)
      smoothness_ne_zero).hasMFDerivAt.comp y hs).mfderiv
    rw [show fibreCoord d U ∘ fibreSection d U u = id from funext (fibreCoord_fibreSection d U u),
      mfderiv_id] at h
    exact (DFunLike.congr_fun h w).symm

/-- The manifold `ℝ^d × U`. -/
abbrev euclideanTotal : SmallSmoothManifoldCat :=
  (ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold

/-- The derivative of a linear image of the coordinates. -/
theorem mfderiv_comp_fibreCoord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin d) →L[ℝ] E) (x : euclideanTotal d U)
    (v : TangentSpace (𝓡 (euclideanTotal d U).dim) x) :
    mfderiv (𝓡 (euclideanTotal d U).dim) 𝓘(ℝ, E) (fun x => f (fibreCoord d U x)) x v =
      f (mfderiv (𝓡 (euclideanTotal d U).dim) (𝓡 d) (fibreCoord d U) x v) := by
  have h := (f.hasFDerivAt (x := fibreCoord d U x)).hasMFDerivAt.comp x
    ((contMDiff_fibreCoord d U).mdifferentiableAt (x := x) smoothness_ne_zero).hasMFDerivAt
  exact DFunLike.congr_fun h.mfderiv v

/-- A linear image of the coordinates of `ℝ^d` has `0` as a regular value on every fibre. -/
theorem isRegular_fibreCoord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin d) →L[ℝ] E) (hf : Function.Surjective f)
    (u : (euclideanProduct d U).Bas) :
    (euclideanProduct d U).IsFiberwiseRegularValueAt (fun x => f (fibreCoord d U x)) 0 u := by
  intro x _ _ w
  obtain ⟨w', rfl⟩ := hf w
  obtain ⟨v, hv, hv'⟩ := exists_vertical d U x w'
  exact ⟨v, hv, (mfderiv_comp_fibreCoord d U f x v).trans (congrArg f hv')⟩

/-- Each coordinate has `0` as a regular value on every fibre. -/
theorem isRegular_fibreCoord_apply (k : Fin d) (u : (euclideanProduct d U).Bas) :
    (euclideanProduct d U).IsFiberwiseRegularValueAt (fun x => fibreCoord d U x k) 0 u :=
  isRegular_fibreCoord d U (EuclideanSpace.proj (𝕜 := ℝ) k)
    (fun w => ⟨EuclideanSpace.single k w, by simp⟩) u

/-- The cut `C_k`: the hyperplanes `x_k = 0` of the fibres and their two half spaces. -/
def coordinateCut (k : Fin d) : (euclideanProduct d U).Cut where
  lt := {x | fibreCoord d U x k < 0}
  eq := {x | fibreCoord d U x k = 0}
  gt := {x | 0 < fibreCoord d U x k}
  exists_height := by
    obtain ⟨h, hh, hl, he, hg⟩ := (euclideanProduct d U).exists_isHeightFunction
      (h := fun x => fibreCoord d U x k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contMDiff.comp (contMDiff_fibreCoord d U))
      (isRegular_fibreCoord_apply d U k)
    exact ⟨h, hh, hl, he, hg⟩

/-- The cuts `C_1, …, C_d`, one in each direction. -/
def coordinateGrid : (euclideanProduct d U).CutGrid fun _ => ⦋0⦌ where
  tuple k := OrderHom.const _ (coordinateCut d U k)
  transversal s j := by
    let f : EuclideanSpace ℝ (Fin d) →L[ℝ] (↥s → ℝ) :=
      ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) i.1
    obtain ⟨h, hh, hi⟩ := (euclideanProduct d U).exists_isJointHeightFunction
      (h := fun x => f (fibreCoord d U x)) (f.contMDiff.comp (contMDiff_fibreCoord d U))
      (isRegular_fibreCoord d U f fun w => ⟨WithLp.toLp 2 fun k =>
        if hk : k ∈ s then w ⟨k, hk⟩ else 0, funext fun _ => by simp [f]⟩)
      fun i => isRegular_fibreCoord_apply d U i.1
    exact ⟨h, hh, hi⟩

/-- A grid with one cut in each direction is globular. -/
theorem isGlobular_coordinateGrid : (coordinateGrid d U).IsGlobular := fun _ _ =>
  ⟨univ, isOpen_univ, subset_univ _, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- The region of the coordinate grid is the zero section. -/
theorem fibreCoord_eq_zero {j j' : Fin d → Fin ((⦋0⦌ : SimplexCategory).len + 1)}
    {x : (euclideanProduct d U).Tot} (hx : x ∈ (coordinateGrid d U).region j j') :
    fibreCoord d U x = 0 := by
  ext k
  obtain ⟨hg, hl⟩ := mem_iInter.1 hx k
  rcases hg with hg | hg
  · rcases hl with hl | hl
    · exact absurd (lt_trans (show (0 : ℝ) < _ from hg) (show _ < (0 : ℝ) from hl)) (lt_irrefl _)
    · exact hl
  · exact hg

/-- The zero section is proper over `U`. -/
theorem isCompact_coordinateGrid : (coordinateGrid d U).IsCompact := fun j j' _ => by
  let e : ↥((coordinateGrid d U).region j j') ≃ₜ ↥U.toManifold :=
    { toFun := fun x => (euclideanProduct d U).redProj x
      invFun := fun u => ⟨fibreSection d U u 0, mem_iInter.2 fun k =>
        ⟨Or.inr (congrArg (fun y : EuclideanSpace ℝ (Fin d) => y k)
            (fibreCoord_fibreSection d U u 0)),
          Or.inr (congrArg (fun y : EuclideanSpace ℝ (Fin d) => y k)
            (fibreCoord_fibreSection d U u 0))⟩⟩
      left_inv := fun x => Subtype.ext <| by
        have h := fibreSection_fibreCoord d U x.1
        rw [fibreCoord_eq_zero d U x.2] at h
        exact h
      right_inv := fun u => snd_fibreSection d U u 0
      continuous_toFun := (ContMDiffMap.contMDiff
        (ofMan.reduction.map (euclideanProduct d U).proj)).continuous.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        let σ : U.toManifold ⟶ (ExtendedSimplex.cartesianSpace d).toManifold ⨯ U.toManifold :=
          prod.lift (isTerminalPoint.from _ ≫
            pt ((ExtendedSimplex.cartesianSpace d).toManifoldDiffeo.symm ⟨0, trivial⟩)) (𝟙 _)
        have hσ : ∀ u, σ u = fibreSection d U u 0 := fun u => by
          have h := fibreSection_fibreCoord d U (σ u)
          rw [show fibreCoord d U (σ u) = 0 from ?_, show
            (prod.snd : _ ⟶ U.toManifold) (σ u) = u from
              congrArg (fun k : U.toManifold ⟶ U.toManifold => k u) (prod.lift_snd _ _)] at h
          · exact h.symm
          · refine congrArg Subtype.val
              ((congrArg (ExtendedSimplex.cartesianSpace d).toManifoldDiffeo ?_).trans
                (Diffeomorph.apply_symm_apply _ ⟨0, trivial⟩))
            exact congrArg (fun k : U.toManifold ⟶ _ => k u) (prod.lift_fst _ _)
        exact (ContMDiffMap.contMDiff σ).continuous.congr hσ }
  exact e.isProperMap

/-- The canonical `U`-family of points `(ℝ^d × U, (C_k), 1)`, identically embedded. -/
def canonicalPointRep :
    Rep (euclideanFamily d U) (cartEmbedding.toStCart.obj U) 1 (fun _ => ⦋0⦌) where
  bordism :=
    { bordism :=
        { manifold := (ExtendedSimplex.cartesianSpace d).toManifold
          dim_eq := rfl
          grid := coordinateGrid d U
          partition := fun _ => some 0
          isLocallyConstant := IsLocallyConstant.const _
          isProperMap_core := fun j j' hj => Bordism.isProperMap_core_of_isCompact
            (isCompact_coordinateGrid d U) (IsLocallyConstant.const (some 0)) j j' hj }
      isCompact := isCompact_coordinateGrid d U }
  isGlobular := isGlobular_coordinateGrid d U
  hom := 𝟙 (euclideanProduct d U)

/-- The canonical `U`-family of points `(ℝ^d × U, (C_k), 1)` of `Bord_d^{ℝ^d × U → U}` at
`(U, ⟨1⟩, 0)`: `ℝ^d × U` cut in direction `k` by the hyperplanes `x_k = 0`, with the half spaces
where the `k`-th coordinate is negative below and positive above, labelled `1` everywhere and
embedded identically.

See more: grady-pavlov-geometric-cobordism-hypothesis p.24
Convention: the bordisms are embedded bordisms over manifolds, `Cart` included in them; the cuts are numbered from `0`. -/
def canonicalPoint :
    EmbeddedBordism (euclideanFamily d U) (cartEmbedding.toStCart.obj U) 1 (fun _ => ⦋0⦌) :=
  EmbeddedBordism.mk (canonicalPointRep d U)

/-- `j(U, ⟨1⟩, 0) → Bord_d^{ℝ^d × U → U}`, the map that sends the identity to the canonical
`U`-family of points.

See more: grady-pavlov-geometric-cobordism-hypothesis p.24
Convention: the bordism category is the presheaf of embedded bordisms over manifolds, `Cart` included in them; the cuts are numbered from `0`. -/
def canonicalPointMap :
    discreteCorepr (((op U, FinPointed.of 1), op fun _ => ⦋0⦌) :
      SmoothMultisimplicialIndex (Fin d)) ⟶
      (cartEmbedding.embeddedBordisms d).obj (euclideanFamily d U) :=
  Functor.whiskerRight
    ((coyonedaEquiv (F := cartEmbedding.bordismIndex d ⋙
        (embeddedBordismPresheaf ofMan d).obj (euclideanFamily d U))
      (X := ((op U, FinPointed.of 1), op fun _ => ⦋0⦌))).symm
        (canonicalPoint d U))
    (Functor.const SimplexCategoryᵒᵖ)


/-- The precomposition with the canonical family of points on the cores, that is at `0 ∈ Δ^{×d}`. -/
def pointRestriction (C : SmoothMultisimplicialPresheaf (Fin d)) :
    zeroSlice d ⋙ ((internalHom (Fin d)).obj
        (op ((cartEmbedding.embeddedBordisms d).obj (euclideanFamily d U)))).obj C ⟶
      zeroSlice d ⋙ ((internalHom (Fin d)).obj (op (discreteCorepr (((op U, FinPointed.of 1),
        op fun _ => ⦋0⦌) : SmoothMultisimplicialIndex (Fin d))))).obj C :=
  Functor.whiskerLeft _ (((internalHom (Fin d)).map (canonicalPointMap d U).op).app C)

/-- The evaluation functor at the point
`ev : Fun⊗(Bord_d^{ℝ^d×U→U}, C)× → Map(U, C×)` for a fibrant `C`: the composite of the core of
precomposition with the canonical `U`-family of points `j(U, ⟨1⟩, 0) → Bord_d^{ℝ^d×U→U}`, the
comparison `Fun⊗(j(U, ⟨1⟩, 0), C)× → Fun⊗_{Cart×Γ}(j(U, ⟨1⟩), C×)` by evaluation at
`0 ∈ Δ^{×d}`, and the identification with `Map(U, C×)` by restriction to `⟨1⟩`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.24
See more: grady-pavlov-geometric-cobordism-hypothesis p.24
Convention: `Fun⊗` is the strict Day internal hom and a core is the value at `0 ∈ Δ^{×d}`, as the source does for fibrant `C` (Remark 2.2.4, Example 4.1.1); `Bord_d^{ℝ^d×U→U}` is the presheaf of embedded bordisms over manifolds, `Cart` included in them; the cuts are numbered from `0`. -/
@[nolint unusedArguments]
def bordismPointEvaluation (C : SmoothMultisimplicialPresheaf (Fin d))
    (_ : globularFibrations d (terminal.from C)) :
    zeroSlice d ⋙ ((internalHom (Fin d)).obj
        (op ((cartEmbedding.embeddedBordisms d).obj (euclideanFamily d U)))).obj C ⟶
      (cartPowering (discreteCorepr (op U))).obj (zeroSlice d ⋙ C) :=
  pointRestriction d U C ≫ coreComparison U C ≫ pointIdentification U (zeroSlice d ⋙ C)

end StructuredManifoldSite

end
