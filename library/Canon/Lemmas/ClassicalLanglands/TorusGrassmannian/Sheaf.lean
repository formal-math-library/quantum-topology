/-
The cosets of loops in a split torus form an fppf sheaf.
-/
import Canon.ClassicalLanglands.LoopQuotientSheaf
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Cover
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.NormalLoop
import Canon.Lemmas.RingTheory.LaurentSeries.Descent

/-!
# The affine Grassmannian of a torus as a sheaf

For `T = Spec k[X]` the loops satisfy descent along finite flat covering families, and the
cosets, being a retract of the loops, form an fppf sheaf.  So the quotient sheaf `LT/L⁺T` has at
every algebra the cosets as its points, and at a reduced algebra the locally constant functions
on the spectrum with values in the cocharacters.

## Main definitions

* `AlgebraicGeometry.torusCosetPoint`: the point of a coset.
* `AlgebraicGeometry.torusQuotientEquiv`: the points at a reduced algebra.

## Main results

* `AlgebraicGeometry.isSheaf_torusCosets`: the cosets form a sheaf.
* `AlgebraicGeometry.bijective_torusCosetPoint`: sheafification adds nothing.
* `AlgebraicGeometry.torusQuotientEquiv_map`: naturality of the points at reduced algebras.
-/

noncomputable section

universe u w

open CategoryTheory Opposite HopfAlgebra TensorProduct

/-- A retract of a sheaf of types is a sheaf. -/
theorem CategoryTheory.Presieve.isSheaf_of_retract {C : Type*} [Category C]
    {J : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ Type w} (i : P ⟶ Q) (r : Q ⟶ P)
    (h : i ≫ r = 𝟙 P) (hQ : Presieve.IsSheaf J Q) : Presieve.IsSheaf J P := by
  intro T S hS x hx
  have hri : ∀ {V} (c : P.obj V), r.app V (i.app V c) = c := fun {V} c => by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h V) c
    simpa using this
  obtain ⟨a, ha, huniq⟩ := hQ S hS (x.map i) (hx.map i)
  refine ⟨r.app _ a, fun V f hf => ?_, fun b hb => ?_⟩
  · rw [← NatTrans.naturality_apply r f.op a, ha f hf]
    exact hri (x f hf)
  · rw [← huniq (i.app _ b) fun V f hf => by
      rw [← NatTrans.naturality_apply i f.op b, hb f hf]
      rfl, hri]

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {X : Type u} [AddCommGroup X]

section Family

variable {R : CommAlgCat.{u} k} {ι : Type u} [Finite ι] {Y : ι → CommAlgCat.{u} k}
  (φ : ∀ i, R ⟶ Y i) (hflat : ∀ i, (φ i).hom.toRingHom.Flat)
  (hsurj : ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p)

include hflat hsurj

/-- A loop in a split torus is determined by its images in a finite flat covering family. -/
theorem loop_ext_of_flat_family {a b : LoopGroup k (AddMonoidAlgebra k X) R}
    (h : ∀ i, ((loopGroupPresheaf k (AddMonoidAlgebra k X)).map (φ i)).hom a =
      ((loopGroupPresheaf k (AddMonoidAlgebra k X)).map (φ i)).hom b) : a = b := by
  let : ∀ i, Algebra R (Y i) := fun i => (φ i).hom.toRingHom.toAlgebra
  have : ∀ i, Module.Flat R (Y i) := fun i => RingHom.flat_algebraMap_iff.1 (hflat i)
  refine (charactersEval_bijective k X (LaurentSeries R)).1 (MonoidHom.ext fun x =>
    Units.ext (LaurentSeries.eq_of_forall_mapCoeff_eq hsurj fun i => ?_))
  have h' := DFunLike.congr_fun (congrArg (charactersEval k X (LaurentSeries (Y i))) (h i)) x
  change charactersEval k X _ (pointsMap k _ (LaurentSeries.mapCoeffAlgHom (φ i).hom) a) x =
    charactersEval k X _ (pointsMap k _ (LaurentSeries.mapCoeffAlgHom (φ i).hom) b) x at h'
  rw [charactersEval_pointsMap, charactersEval_pointsMap] at h'
  exact congrArg Units.val h'

/-- Loops in a split torus over a finite flat covering family that agree whenever mapped to a
common algebra descend. -/
theorem exists_loop_of_flat_family (g : ∀ i, LoopGroup k (AddMonoidAlgebra k X) (Y i))
    (hg : ∀ i j (W : CommAlgCat.{u} k) (a : Y i ⟶ W) (b : Y j ⟶ W), φ i ≫ a = φ j ≫ b →
      ((loopGroupPresheaf k (AddMonoidAlgebra k X)).map a).hom (g i) =
        ((loopGroupPresheaf k (AddMonoidAlgebra k X)).map b).hom (g j)) :
    ∃ a : LoopGroup k (AddMonoidAlgebra k X) R,
      ∀ i, ((loopGroupPresheaf k (AddMonoidAlgebra k X)).map (φ i)).hom a = g i := by
  let : ∀ i, Algebra R (Y i) := fun i => (φ i).hom.toRingHom.toAlgebra
  have : ∀ i, IsScalarTower k R (Y i) := fun i =>
    IsScalarTower.of_algebraMap_eq fun c => ((φ i).hom.commutes c).symm
  have : ∀ i, Module.Flat R (Y i) := fun i => RingHom.flat_algebraMap_iff.1 (hflat i)
  have key : ∀ x : Multiplicative X, ∃ u : (LaurentSeries R)ˣ, ∀ i,
      Units.map (LaurentSeries.mapCoeffAlgHom (Algebra.ofId R (Y i)) :
        LaurentSeries R →* LaurentSeries (Y i)) u =
        charactersEval k X (LaurentSeries (Y i)) (g i) x := by
    intro x
    refine LaurentSeries.exists_units_mapCoeff_eq hsurj _ fun i j => ?_
    have h := hg i j (CommAlgCat.of k ((Y i : Type u) ⊗[R] (Y j : Type u)))
      (CommAlgCat.ofHom ((Algebra.TensorProduct.includeLeft :
        (Y i : Type u) →ₐ[R] (Y i : Type u) ⊗[R] (Y j : Type u)).restrictScalars k))
      (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight :
        (Y j : Type u) →ₐ[R] (Y i : Type u) ⊗[R] (Y j : Type u)).restrictScalars k)) (by
      ext r
      exact ((Algebra.TensorProduct.includeLeft :
        (Y i : Type u) →ₐ[R] (Y i : Type u) ⊗[R] (Y j : Type u)).commutes r).trans
        ((Algebra.TensorProduct.includeRight :
          (Y j : Type u) →ₐ[R] (Y i : Type u) ⊗[R] (Y j : Type u)).commutes r).symm)
    have h' := DFunLike.congr_fun (congrArg (charactersEval k X _) h) x
    change charactersEval k X _ (pointsMap k _ (LaurentSeries.mapCoeffAlgHom _) (g i)) x =
      charactersEval k X _ (pointsMap k _ (LaurentSeries.mapCoeffAlgHom _) (g j)) x at h'
    rw [charactersEval_pointsMap, charactersEval_pointsMap] at h'
    exact Units.ext (congrArg Units.val h')
  choose u hu using key
  have hu' : ∀ i x, LaurentSeries.mapCoeffAlgHom (Algebra.ofId R (Y i)) (u x : LaurentSeries R) =
      (charactersEval k X (LaurentSeries (Y i)) (g i) x : LaurentSeries (Y i)) :=
    fun i x => congrArg Units.val (hu x i)
  obtain ⟨a, ha⟩ := (charactersEval_bijective k X (LaurentSeries R)).2 <|
    MonoidHom.mk' u fun x y => Units.ext <| LaurentSeries.eq_of_forall_mapCoeff_eq hsurj fun i => by
      rw [Units.val_mul, map_mul, hu', hu', hu', map_mul, Units.val_mul]
  refine ⟨a, fun i => (charactersEval_bijective k X (LaurentSeries (Y i))).1
    (MonoidHom.ext fun x => Units.ext ?_)⟩
  change (charactersEval k X _ (pointsMap k _ (LaurentSeries.mapCoeffAlgHom (φ i).hom) a) x :
    LaurentSeries (Y i)) = _
  rw [charactersEval_pointsMap, ha]
  exact hu' i x

end Family

variable (k X)

/-- The presheaf of loops in a split torus. -/
abbrev torusLoops : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1) :=
  unopUnop _ ⋙ loopGroupPresheaf k (AddMonoidAlgebra k X) ⋙ forget GrpCat ⋙ uliftFunctor.{u + 1}

/-- The presheaf of cosets of loops in a split torus. -/
abbrev torusCosets : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1) :=
  unopUnop _ ⋙ loopCosetFunctor k (AddMonoidAlgebra k X) ⋙ uliftFunctor.{u + 1}

/-- The loops in a split torus form an fppf sheaf. -/
theorem isSheaf_torusLoops :
    Presieve.IsSheaf (affineFppfTopology (CommRingCat.of k)) (torusLoops k X) := by
  intro T S hS x hx
  obtain ⟨ι, hι, Y, φ, hmem, hflat, hsurj⟩ := exists_finite_flat_family_of_mem hS
  obtain ⟨a, ha⟩ := exists_loop_of_flat_family φ hflat hsurj (fun i => (x _ (hmem i)).down)
    fun i j W p q hpq => congrArg ULift.down
      (hx p.op q.op (hmem i) (hmem j) (by rw [← op_comp, ← op_comp, hpq]))
  refine ⟨ULift.up a, fun V f hf => ULift.down_injective ?_,
    fun b hb => ULift.down_injective (loop_ext_of_flat_family φ hflat hsurj fun i =>
      (congrArg ULift.down (hb _ (hmem i))).trans (ha i).symm)⟩
  let : Algebra T.unop V.unop := f.unop.hom.toRingHom.toAlgebra
  let : ∀ i, Algebra T.unop (Y i) := fun i => (φ i).hom.toRingHom.toAlgebra
  have : IsScalarTower k T.unop V.unop :=
    IsScalarTower.of_algebraMap_eq fun c => (f.unop.hom.commutes c).symm
  have : ∀ i, IsScalarTower k T.unop (Y i) := fun i =>
    IsScalarTower.of_algebraMap_eq fun c => ((φ i).hom.commutes c).symm
  have : ∀ i, Module.Flat T.unop (Y i) := fun i => RingHom.flat_algebraMap_iff.1 (hflat i)
  refine loop_ext_of_flat_family
    (Y := fun i => CommAlgCat.of k ((V.unop : Type u) ⊗[T.unop] (Y i : Type u)))
    (fun i => CommAlgCat.ofHom ((IsScalarTower.toAlgHom V.unop V.unop
      ((V.unop : Type u) ⊗[T.unop] (Y i : Type u))).restrictScalars k))
    (fun i => RingHom.flat_algebraMap_iff.2
      (inferInstanceAs (Module.Flat V.unop ((V.unop : Type u) ⊗[T.unop] (Y i : Type u)))))
    (fun p => ?_) fun i => ?_
  · obtain ⟨i, q, hq⟩ := hsurj (PrimeSpectrum.comap (algebraMap T.unop V.unop) p)
    obtain ⟨z, hz, -⟩ := exists_prime_tensorProduct p q hq.symm
    exact ⟨i, z, hz⟩
  · let χ : V.unop ⟶ CommAlgCat.of k ((V.unop : Type u) ⊗[T.unop] (Y i : Type u)) :=
      CommAlgCat.ofHom ((IsScalarTower.toAlgHom V.unop V.unop _).restrictScalars k)
    let χ' : Y i ⟶ CommAlgCat.of k ((V.unop : Type u) ⊗[T.unop] (Y i : Type u)) :=
      CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight :
        (Y i : Type u) →ₐ[T.unop] (V.unop : Type u) ⊗[T.unop] (Y i : Type u)).restrictScalars k)
    have hcomm : f.unop ≫ χ = φ i ≫ χ' := by
      ext r
      exact ((Algebra.TensorProduct.includeLeft :
        (V.unop : Type u) →ₐ[T.unop] (V.unop : Type u) ⊗[T.unop] (Y i : Type u)).commutes r).trans
        ((Algebra.TensorProduct.includeRight :
          (Y i : Type u) →ₐ[T.unop] (V.unop : Type u) ⊗[T.unop] (Y i : Type u)).commutes r).symm
    have hxx := congrArg ULift.down (hx χ.op χ'.op hf (hmem i) (Quiver.Hom.unop_inj hcomm))
    change ((loopGroupPresheaf k _).map χ).hom (((loopGroupPresheaf k _).map f.unop).hom a) =
      ((loopGroupPresheaf k _).map χ).hom (x f hf).down
    refine Eq.trans ?_ hxx.symm
    change _ = ((loopGroupPresheaf k _).map χ').hom (x _ (hmem i)).down
    rw [← ha i]
    change (((loopGroupPresheaf k _).map f.unop) ≫ (loopGroupPresheaf k _).map χ).hom a =
      (((loopGroupPresheaf k _).map (φ i)) ≫ (loopGroupPresheaf k _).map χ').hom a
    rw [← Functor.map_comp, hcomm, Functor.map_comp]

/-- The normal loop of a coset. -/
def cosetsToLoops : torusCosets k X ⟶ torusLoops k X where
  app T := TypeCat.ofHom fun (c : ULift (AffineGrassmannian k (AddMonoidAlgebra k X)
      (T.unop.unop : CommAlgCat k))) => ULift.up (Quotient.liftOn' c.down (normalLoop k X _)
    fun g g' h => normalLoop_eq_of_inv_mul_mem k X (QuotientGroup.leftRel_apply.1 h))
  naturality _ _ f := by
    ext c
    obtain ⟨c⟩ := c
    induction c using Quotient.inductionOn' with
    | h g => exact congrArg ULift.up (normalLoop_map k X f.unop.unop g)

/-- The coset of a loop. -/
def loopsToCosets : torusLoops k X ⟶ torusCosets k X where
  app _ := TypeCat.ofHom fun g => ULift.up (AffineGrassmannian.ofLoop k _ _ g.down)
  naturality _ _ _ := by ext g; rfl

/-- The cosets are a retract of the loops. -/
theorem cosetsToLoops_loopsToCosets :
    cosetsToLoops k X ≫ loopsToCosets k X = 𝟙 (torusCosets k X) := by
  ext T c
  obtain ⟨c⟩ := c
  induction c using Quotient.inductionOn' with
  | h g => exact congrArg ULift.up (ofLoop_normalLoop k X g)

/-- The cosets of loops in a split torus form an fppf sheaf. -/
theorem isSheaf_torusCosets :
    Presieve.IsSheaf (affineFppfTopology (CommRingCat.of k)) (torusCosets k X) :=
  Presieve.isSheaf_of_retract (cosetsToLoops k X) (loopsToCosets k X)
    (cosetsToLoops_loopsToCosets k X) (isSheaf_torusLoops k X)

/-- Sheafification adds no points to the cosets of a split torus. -/
theorem bijective_toSheafify_torusCosets (R : CommAlgCat.{u} k) :
    Function.Bijective
      ((toSheafify (affineFppfTopology (CommRingCat.of k)) (torusCosets k X)).app (op (op R))) := by
  have := isIso_toSheafify (affineFppfTopology (CommRingCat.of k))
    ((isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_torusCosets k X))
  exact (isIso_iff_bijective _).1 inferInstance

/-- The point of `LT/L⁺T` of a coset. -/
def torusCosetPoint (R : CommAlgCat.{u} k) (c : AffineGrassmannian k (AddMonoidAlgebra k X) R) :
    (loopQuotient k (AddMonoidAlgebra k X)).obj R :=
  (toSheafify (affineFppfTopology (CommRingCat.of k)) (torusCosets k X)).app (op (op R))
    (ULift.up.{u + 1} c)

/-- The point of the coset of a loop is the class of the loop. -/
theorem torusCosetPoint_ofLoop (R : CommAlgCat.{u} k)
    (g : LoopGroup k (AddMonoidAlgebra k X) R) :
    torusCosetPoint k X R (AffineGrassmannian.ofLoop k _ R g) = loopQuotientPoint k _ R g :=
  rfl

/-- The cosets are the points of `LT/L⁺T`. -/
theorem bijective_torusCosetPoint (R : CommAlgCat.{u} k) :
    Function.Bijective (torusCosetPoint k X R) :=
  (bijective_toSheafify_torusCosets k X R).comp Equiv.ulift.{u + 1}.symm.bijective

/-- The point of a coset is natural in the algebra. -/
theorem torusCosetPoint_map {R R' : CommAlgCat.{u} k} (φ : R ⟶ R')
    (c : AffineGrassmannian k (AddMonoidAlgebra k X) R) :
    (loopQuotient k (AddMonoidAlgebra k X)).map φ (torusCosetPoint k X R c) =
      torusCosetPoint k X R' ((loopCosetFunctor k (AddMonoidAlgebra k X)).map φ c) :=
  (NatTrans.naturality_apply (toSheafify (affineFppfTopology (CommRingCat.of k))
    (torusCosets k X)) φ.op.op
      (ULift.up c : ULift.{u + 1} (AffineGrassmannian k (AddMonoidAlgebra k X) R))).symm

/-- Loops give the same point of `LT/L⁺T` exactly when they differ by an arc. -/
theorem loopQuotientPoint_torus_eq_iff (R : CommAlgCat.{u} k)
    {g g' : LoopGroup k (AddMonoidAlgebra k X) R} :
    loopQuotientPoint k _ R g = loopQuotientPoint k _ R g' ↔
      g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k (AddMonoidAlgebra k X) R).range := by
  rw [← torusCosetPoint_ofLoop, ← torusCosetPoint_ofLoop,
    (bijective_torusCosetPoint k X R).1.eq_iff]
  exact QuotientGroup.eq

/-- Every point of `LT/L⁺T` is the class of a loop. -/
theorem loopQuotientPoint_torus_surjective (R : CommAlgCat.{u} k) :
    Function.Surjective (loopQuotientPoint k (AddMonoidAlgebra k X) R) := by
  intro y
  obtain ⟨c, rfl⟩ := (bijective_torusCosetPoint k X R).2 y
  induction c using QuotientGroup.induction_on with
  | H g => exact ⟨g, rfl⟩

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The points of `LT/L⁺T` at a reduced algebra are the locally constant functions on its spectrum
with values in the cocharacters. -/
def torusQuotientEquiv (R : CommAlgCat.{u} k) [_root_.IsReduced R] :
    (loopQuotient k (AddMonoidAlgebra k X)).obj R ≃
      LocallyConstant (PrimeSpectrum R) (X →+ ℤ) :=
  (Equiv.ofBijective _ (bijective_torusCosetPoint k X R)).symm.trans (torusCosetEquiv k X R)

/-- The function of the point of a coset. -/
theorem torusQuotientEquiv_torusCosetPoint (R : CommAlgCat.{u} k) [_root_.IsReduced R]
    (c : AffineGrassmannian k (AddMonoidAlgebra k X) R) :
    torusQuotientEquiv k X R (torusCosetPoint k X R c) = torusCosetEquiv k X R c :=
  congrArg (torusCosetEquiv k X R)
    ((Equiv.ofBijective _ (bijective_torusCosetPoint k X R)).symm_apply_apply c)

/-- The function of the class of a loop gives the degrees of its values at the characters. -/
theorem torusQuotientEquiv_point (R : CommAlgCat.{u} k) [_root_.IsReduced R]
    (g : LoopGroup k (AddMonoidAlgebra k X) R) :
    torusQuotientEquiv k X R (loopQuotientPoint k _ R g) =
      torusCosetEquiv k X R (AffineGrassmannian.ofLoop k _ R g) :=
  torusQuotientEquiv_torusCosetPoint k X R _

/-- The points at reduced algebras are natural in the algebra. -/
theorem torusQuotientEquiv_map {R R' : CommAlgCat.{u} k} [_root_.IsReduced R]
    [_root_.IsReduced R'] (φ : R ⟶ R') (y : (loopQuotient k (AddMonoidAlgebra k X)).obj R) :
    torusQuotientEquiv k X R' ((loopQuotient k _).map φ y) =
      (torusQuotientEquiv k X R y).comap
        ⟨PrimeSpectrum.comap φ.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩ := by
  obtain ⟨c, rfl⟩ := (bijective_torusCosetPoint k X R).2 y
  rw [torusCosetPoint_map, torusQuotientEquiv_torusCosetPoint k X R c]
  refine (torusQuotientEquiv_torusCosetPoint k X R' _).trans ?_
  induction c using QuotientGroup.induction_on with
  | H g =>
    refine LocallyConstant.ext fun q => AddMonoidHom.ext fun x => ?_
    exact torusLoopDegree_map k X φ.hom g x q

end AlgebraicGeometry
