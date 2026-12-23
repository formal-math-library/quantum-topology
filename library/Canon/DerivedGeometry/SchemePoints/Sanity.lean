import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Canon.Lemmas.ClassicalLanglands.IndScheme.Sheaf

/-!
Tests for the functor of points on commutative algebras: on an affine scheme the points are the
algebra maps, the base has exactly one point in every algebra, the empty scheme has none over a
nontrivial algebra, and both functorialities are composition.

Schemes over `k` become a full subcategory of the spaces over `k`: the functor is fully faithful,
and the points of a scheme descend along faithfully flat maps and turn finite products of algebras
into products. It preserves finite limits of schemes.
-/

namespace AlgebraicGeometry.Scheme.SchemePointsSanity

universe u

open CategoryTheory Opposite Limits TensorProduct

variable (k : CommRingCat.{u}) (A R R' : CommAlgCat.{u} k)

/-- `Spec` is fully faithful on algebras. -/
noncomputable def fullyFaithfulAlgSpec : (algSpec k).FullyFaithful :=
  ((commAlgCatEquivUnder k).op.fullyFaithfulFunctor.comp
    (Over.opEquivOpUnder k).fullyFaithfulInverse).comp
      (Functor.FullyFaithful.over _ Scheme.Spec Spec.fullyFaithful)

/-- Value: the `R`-points of `Spec A` are the algebra maps `A ⟶ R`. -/
noncomputable def pointsSpecEquiv :
    (A ⟶ R) ≃ ((schemePoints k).obj ((algSpec k).obj (op A))).obj R where
  toFun φ := (algSpec k).map φ.op
  invFun a := ((fullyFaithfulAlgSpec k).preimage a).unop
  left_inv φ := congrArg Quiver.Hom.unop ((fullyFaithfulAlgSpec k).preimage_map φ.op)
  right_inv a := (fullyFaithfulAlgSpec k).map_preimage a

/-- An algebra map acts on the points of `Spec A` by composition. -/
theorem pointsSpecEquiv_natural (φ : A ⟶ R) (g : R ⟶ R') :
    ((schemePoints k).obj ((algSpec k).obj (op A))).map g (pointsSpecEquiv k A R φ) =
      pointsSpecEquiv k A R' (φ ≫ g) :=
  ((algSpec k).map_comp g.op φ.op).symm

/-- A morphism of schemes acts on points by composition. -/
theorem map_app_apply {X Y : Over (Spec k)} (f : X ⟶ Y) (a : (algSpec k).obj (op R) ⟶ X) :
    ((schemePoints k).map f).app R a = a ≫ f :=
  rfl

/-- Value: the base has exactly one point with values in every algebra. -/
theorem subsingleton_points_base (a b : ((schemePoints k).obj (Over.mk (𝟙 (Spec k)))).obj R) :
    a = b :=
  Over.mkIdTerminal.hom_ext _ _

/-- Non-example: the empty scheme has no point with values in a nontrivial algebra. -/
theorem isEmpty_points_empty [Nontrivial R] :
    IsEmpty (((schemePoints k).obj (Over.mk (initial.to (Spec k) : ⊥_ Scheme ⟶ Spec k))).obj R) :=
  ⟨fun a => by
    let p : (algSpec k).obj (op R) ⟶ Over.mk (initial.to (Spec k)) := a
    have : IsEmpty ((algSpec k).obj (op R)).left :=
      Function.isEmpty (β := (⊥_ Scheme.{u} : Scheme.{u})) p.left
    exact this.false (Classical.arbitrary (PrimeSpectrum R))⟩

/-- Schemes over `k` are a full subcategory of the functors on `k`-algebras: a morphism `X ⟶ Y` is
the same as a natural map from the points of `X` to those of `Y`. -/
theorem map_bijective (X Y : Over (Spec k)) :
    Function.Bijective fun f : X ⟶ Y => (schemePoints k).map f :=
  ⟨fun _ _ h => schemePoints_hom_ext fun R s =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h R) s, exists_hom_schemePoints⟩

/-- Descent: for `S` faithfully flat over `R` the points in `R` are the points in `S` whose two
images in `S ⊗ S` agree. -/
theorem existsUnique_of_faithfullyFlat (X : Over (Spec k)) (S : Type u) [CommRing S] [Algebra R S]
    [Algebra k S] [IsScalarTower k R S] [Module.FaithfullyFlat R S]
    (a : ((schemePoints k).obj X).obj (.of k S))
    (ha : ((schemePoints k).obj X).map (CommAlgCat.ofHom
        ((Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).restrictScalars k)) a =
      ((schemePoints k).obj X).map (CommAlgCat.ofHom
        ((Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).restrictScalars k)) a) :
    ∃! b : ((schemePoints k).obj X).obj R, ((schemePoints k).obj X).map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S)) b = a := by
  let φ : R ⟶ .of k S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S)
  have key := existsUnique_schemePoint (ι := PUnit) X (fun _ => φ)
    (fun _ => (RingHom.flat_algebraMap_iff (R := R) (S := S)).2 inferInstance)
    (fun p => ⟨⟨⟩, PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) p⟩) (fun _ => a)
    fun _ _ W b c h => by
      let : Algebra R W := ((φ ≫ b).hom : R →ₐ[k] W).toAlgebra
      have : IsScalarTower k R W :=
        .of_algebraMap_eq fun r => ((φ ≫ b).hom.commutes r).symm
      let d : S ⊗[R] S →ₐ[R] W := Algebra.TensorProduct.lift
        { (b.hom : S →ₐ[k] W) with commutes' := fun r => rfl }
        { (c.hom : S →ₐ[k] W) with
          commutes' := fun r => (ConcreteCategory.congr_hom h r).symm } fun _ _ => Commute.all _ _
      have hb : CommAlgCat.ofHom ((Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S)
          |>.restrictScalars k) ≫ CommAlgCat.ofHom (d.restrictScalars k) = b :=
        CommAlgCat.hom_ext (AlgHom.ext fun s => by simp [d])
      have hc : CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S)
          |>.restrictScalars k) ≫ CommAlgCat.ofHom (d.restrictScalars k) = c :=
        CommAlgCat.hom_ext (AlgHom.ext fun s => by simp [d])
      rw [← hb, ← hc]
      simp only [Functor.map_comp_apply, ha]
  simpa using key

/-- A map out of the spectrum of a product of rings is a pair of maps. -/
theorem existsUnique_spec_prod (B C : Type u) [CommRing B] [CommRing C] {Z : Scheme.{u}}
    (a : Spec (.of B) ⟶ Z) (b : Spec (.of C) ⟶ Z) :
    ∃! c : Spec (.of (B × C)) ⟶ Z, Spec.map (CommRingCat.ofHom (RingHom.fst B C)) ≫ c = a ∧
      Spec.map (CommRingCat.ofHom (RingHom.snd B C)) ≫ c = b := by
  simp only [← coprodSpec_inl, ← coprodSpec_inr, Category.assoc]
  refine ⟨inv (coprodSpec B C) ≫ coprod.desc a b, ?_, fun c ⟨ha, hb⟩ => ?_⟩
  · simp only [IsIso.hom_inv_id_assoc]
    exact ⟨coprod.inl_desc _ _, coprod.inr_desc _ _⟩
  · rw [IsIso.eq_inv_comp]
    exact coprod.hom_ext (ha.trans (coprod.inl_desc _ _).symm) (hb.trans (coprod.inr_desc _ _).symm)

/-- The points in a product of two algebras are the pairs of points in the factors. -/
theorem bijective_prod (X : Over (Spec k)) :
    Function.Bijective fun a : ((schemePoints k).obj X).obj (.of k (R × R')) =>
      (((schemePoints k).obj X).map (CommAlgCat.ofHom (AlgHom.fst k R R')) a,
        ((schemePoints k).obj X).map (CommAlgCat.ofHom (AlgHom.snd k R R')) a) := by
  refine ⟨fun a b h => Over.OverMorphism.ext <| (existsUnique_spec_prod R R' _ _).unique
    ⟨congrArg CommaMorphism.left (Prod.ext_iff.1 h).1,
      congrArg CommaMorphism.left (Prod.ext_iff.1 h).2⟩ ⟨rfl, rfl⟩, fun ⟨a, b⟩ => ?_⟩
  obtain ⟨c, ⟨ha, hb⟩, -⟩ := existsUnique_spec_prod R R' a.left b.left
  refine ⟨Over.homMk c <| (existsUnique_spec_prod R R' _ _).unique
    ⟨((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) ha)).trans (Over.w a),
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) hb)).trans (Over.w b)⟩
    ⟨Over.w ((algSpec k).map (CommAlgCat.ofHom (AlgHom.fst k R R')).op),
      Over.w ((algSpec k).map (CommAlgCat.ofHom (AlgHom.snd k R R')).op)⟩,
    Prod.ext (Over.OverMorphism.ext ha) (Over.OverMorphism.ext hb)⟩

/-- Fibre products and the base: points in an algebra turn finite limits of schemes over `k` into
limits of sets. -/
theorem preservesFiniteLimits : PreservesFiniteLimits (schemePoints k) :=
  preservesFiniteLimits_of_evaluation _ fun R =>
    inferInstanceAs (PreservesFiniteLimits (coyoneda.obj (op ((algSpec k).obj (op R)))))

end AlgebraicGeometry.Scheme.SchemePointsSanity
