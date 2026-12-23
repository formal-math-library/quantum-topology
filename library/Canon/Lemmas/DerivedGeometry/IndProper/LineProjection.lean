import Canon.DerivedGeometry.IndProperMap
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme

/-!
# Projections of de Rham prestacks of products

A cartesian square of functors of points gives one of de Rham prestacks, which are discrete, so
the base change of a universally left adjointable map of de Rham prestacks along a map of
functors is one.  The functor of points keeps cartesian squares of schemes; so the projection
from a product with a scheme `Q` is universally left adjointable on de Rham prestacks when the
map from `Q` to the point is, which is how the projective line enters proper morphisms.

## Main results

* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.functorDeRham_of_isPullback`;
* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.schemeDeRham_productProjection`;
* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_schemeDeRham_homMk`: the point;
* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_of_isProper_algSpec`: proper schemes over
  algebras of finite type, from closed immersions and the line.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- The functor of points keeps cartesian squares of schemes. -/
theorem Scheme.isPullback_schemePoints {P X Y Z : Over (Spec (CommRingCat.of k))} {a : P ⟶ X}
    {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback a b f g) :
    IsPullback ((Scheme.schemePoints (CommRingCat.of k)).map a)
      ((Scheme.schemePoints (CommRingCat.of k)).map b)
      ((Scheme.schemePoints (CommRingCat.of k)).map f)
      ((Scheme.schemePoints (CommRingCat.of k)).map g) :=
  IsPullback.of_forall_isPullback_app fun R =>
    sq.map (coyoneda.obj (op ((algSpec (CommRingCat.of k)).obj (op R))))

/-- The product with a scheme is a cartesian square over the final scheme. -/
theorem isPullback_productProjection (X : Over (Spec (CommRingCat.of k))) {Q : Scheme.{u}}
    (t : Q ⟶ Spec (CommRingCat.of k)) :
    IsPullback (Over.homMk (pullback.snd X.hom t) pullback.condition.symm :
        Over.mk (pullback.fst X.hom t ≫ X.hom) ⟶ Over.mk t)
      (productProjection X t)
      (Over.homMk t : Over.mk t ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))
      (Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) :=
  IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext pullback.condition.symm)
    (IsPullback.of_hasPullback X.hom t).flip

end AlgebraicGeometry

namespace DerivedGeometry.Prestack

open InfinityCat ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- **Base change of de Rham prestacks of functors.**  In a cartesian square of functors the map
opposite to a universally left adjointable one is universally left adjointable. -/
theorem IsUniversallyLeftAdjointable.functorDeRham_of_isPullback
    {P G H K : CommAlgCat.{u} k ⥤ Type u} {a : P ⟶ G} {b : P ⟶ H} {f : G ⟶ K} {g : H ⟶ K}
    (hf : IsUniversallyLeftAdjointable ((functorDeRham k).map f)) (sq : IsPullback a b f g) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map b) :=
  (hf.baseChange ((functorDeRham k).map g)).of_square
    (isPointwiseEquivalence_functorDeRham_lift sq) (isPointwiseEquivalence_id _)
    ((fibreProduct.lift_snd _ _ _).trans (Category.comp_id _).symm)

/-- **Projections from products**: the projection from the product with a scheme `Q` is universally
left adjointable on de Rham prestacks when the map from `Q` to the point is. -/
theorem IsUniversallyLeftAdjointable.schemeDeRham_productProjection
    {Q : Scheme.{u}} {t : Q ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)}
    (ht : IsUniversallyLeftAdjointable ((schemeDeRham k).map
      (Over.homMk t : Over.mk t ⟶ Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))))
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    IsUniversallyLeftAdjointable ((schemeDeRham k).map (productProjection X t)) :=
  ht.functorDeRham_of_isPullback
    (Scheme.isPullback_schemePoints (isPullback_productProjection X t))

omit [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- The points of the de Rham prestack of the final scheme are those of the point. -/
theorem isIso_proj_schemeDeRham_final :
    IsIso ((schemeDeRham k).obj (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))).proj := by
  let G := (Scheme.schemePoints (CommRingCat.of k)).obj
    (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))
  let H := (reducedAlgebras k).ι ⋙ G
  have hH : ∀ (B : RedAlg k), Subsingleton (H.obj B) := fun B =>
    ⟨fun a b => Over.mkIdTerminal.hom_ext a b⟩
  have : IsIso (nerveMap (CategoryOfElements.π H) :
      (nerve H.Elements : SSet.{u + 1}) ⟶ nerve (RedAlg k)) := by
    have : ∀ Δ, IsIso ((nerveMap (CategoryOfElements.π H) :
        (nerve H.Elements : SSet.{u + 1}) ⟶ nerve (RedAlg k)).app Δ) := fun Δ => by
      rw [isIso_iff_bijective]
      refine ⟨fun s t h => ?_, fun c => ?_⟩
      · change ComposableArrows H.Elements Δ.unop.len at s t
        change s ⋙ CategoryOfElements.π H = t ⋙ CategoryOfElements.π H at h
        refine elementsChain_ext s t h ?_
        have h₀ : (s.obj 0).1 = (t.obj 0).1 :=
          congrArg (fun c : ComposableArrows (RedAlg k) Δ.unop.len => c.obj 0) h
        generalize s.obj 0 = x, t.obj 0 = y at h₀
        obtain ⟨B, x⟩ := x
        obtain ⟨B', y⟩ := y
        obtain rfl : B = B' := h₀
        exact congrArg (Sigma.mk B) ((hH B).elim x y)
      · change ComposableArrows (RedAlg k) Δ.unop.len at c
        obtain ⟨z, hz, -⟩ := exists_elementsChain (G := H) c (Over.mkIdTerminal.from _)
        exact ⟨z, hz⟩
    exact NatIso.isIso_of_isIso_app _
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _)
    (isPullback_functorDeRhamToReduced G) (MorphismProperty.isomorphisms.infer_property _)

omit [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- The de Rham prestack of the final scheme is the point. -/
theorem isPointwiseEquivalence_toPoint_schemeDeRham_final :
    IsPointwiseEquivalence (toPoint ((schemeDeRham k).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))))) :=
  isPointwiseEquivalence_of_rlp
    (have := isIso_proj_schemeDeRham_final (k := k)
    MorphismProperty.rlp_of_isIso _ ((schemeDeRham k).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))).proj)

/-- A scheme gives a universally left adjointable map to the de Rham prestack of the final scheme
when its de Rham prestack does so to the point. -/
theorem isUniversallyLeftAdjointable_schemeDeRham_homMk
    {Q : Scheme.{u}} {t : Q ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)}
    (h : IsUniversallyLeftAdjointable (toPoint ((schemeDeRham k).obj (Over.mk t)))) :
    IsUniversallyLeftAdjointable ((schemeDeRham k).map
      (Over.homMk t : Over.mk t ⟶ Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))) :=
  h.of_square (isPointwiseEquivalence_id _) isPointwiseEquivalence_toPoint_schemeDeRham_final
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.id_comp _).trans
      ((Hom.points_proj ((schemeDeRham k).map (Over.homMk t :
        Over.mk t ⟶ Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))))).symm))))

variable [∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]

/-- **Proper schemes over reduced algebras of finite type** have universally left adjointable
maps of de Rham prestacks, from closed immersions, the projective line, left adjointability at
every map and detection of zero sheaves along surjective families. -/
theorem isUniversallyLeftAdjointable_of_isProper_algSpec [IsNoetherianRing k]
    (hclosed : ∀ {X Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (f : X ⟶ Y),
      IsSeparatedFiniteType Y → IsClosedImmersion f.left →
        IsUniversallyLeftAdjointable ((schemeDeRham k).map f))
    (hP : IsUniversallyLeftAdjointable ((schemeDeRham k).map
      (Over.homMk (projectiveLine k).hom (Category.comp_id _) :
        Over.mk (projectiveLine k).hom ⟶
        Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))))
    (hat : ∀ {X V U : Prestack k} (f : X ⟶ V), IsUniversallyLeftAdjointable f →
      ∀ g : U ⟶ V, IsLeftAdjointableAt f g)
    (hsurj : ∀ {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}, IsSeparatedFiniteType X →
      ∀ {ι : Type u} [Finite ι] (Z : ι → Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
        (g : ∀ i, Z i ⟶ X), (∀ x : X.left, ∃ i z, (g i).left z = x) →
        ∀ {V : Prestack k} (m : (schemeDeRham k).obj X ⟶ V) (A : (animatedAlgebras k) _⦋0⦌)
          (t : Spec A ⟶ V) (M : qcohHo.obj (op (fibreProduct m t))),
          (∀ i, IsZero ((sheafPullback (fibreProduct.mapLeft
            (f := (schemeDeRham k).map (g i) ≫ m) ((schemeDeRham k).map (g i)) rfl)).obj M)) →
            IsZero M)
    (R : (reducedFiniteType k).FullSubcategory)
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (q : X ⟶ (algSpec (CommRingCat.of k)).obj (op R.obj)) (hq : IsProper q.left) :
    IsUniversallyLeftAdjointable
      ((functorDeRham k).map ((Scheme.schemePoints (CommRingCat.of k)).map q)) := by
  have : LocallyOfFiniteType ((algSpec (CommRingCat.of k)).obj (op R.obj)).hom := by
    change LocallyOfFiniteType (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap k R.obj)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 R.property.1
  exact isUniversallyLeftAdjointable_of_isProper hclosed
    (fun X _ => hP.schemeDeRham_productProjection X) hat hsurj q
    ⟨inferInstanceAs (IsSeparated (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap k R.obj)))), this,
      inferInstanceAs (QuasiCompact (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap k R.obj))))⟩

end DerivedGeometry.Prestack

end
