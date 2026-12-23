import Canon.ClassicalLanglands.LoopQuotientSheaf.Sanity
import Canon.LanglandsSatake.Torus.TwistedQuotient
import Canon.Lemmas.LanglandsSatake.Torus.TwistedDiscretePoints
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint

/-!
# Tests for the points of the convolution Grassmannian of a torus

* Pairs of a loop and a point have the same class exactly when an arc carries the one to the other;
  maps from the classes are the maps from pairs through which arcs pass.
* With the first projection and the convolution map the classes are the pairs of points of `Gr_T`.
* In every algebra the classes are the points of the fppf sheaf `LT ×^{L⁺T} Gr_T`, and nilpotents
  count.
* For a lattice the rational points are the points over every larger field and make up the reduced
  ind-scheme.
* For a lattice they are the pairs of cocharacters.
-/

noncomputable section

set_option maxSynthPendingDepth 4

universe u

open CategoryTheory HopfAlgebra AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.TwistedQuotientTests

open LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-! ### Tests -/

/-- A loop acts on `Gr_T` by multiplying representatives. -/
theorem translate_loopClass (g x : Loop k M) : translate g (loopClass x) = loopClass (g * x) :=
  rfl

/-- In every algebra two pairs have the same class exactly when their loops have the same class in
`Gr_T` and their points agree. -/
theorem class_eq_class_iff {R : Type u} [CommRing R] [Algebra k R]
    (g g' : LoopGroup k (AddMonoidAlgebra k M) R)
    (y y' : AffineGrassmannian k (AddMonoidAlgebra k M) R) :
    (Quotient.mk _ (g, y) : TwistedPoints k M R) = Quotient.mk _ (g', y') ↔
      AffineGrassmannian.ofLoop k _ R g = AffineGrassmannian.ofLoop k _ R g' ∧ y = y' := by
  constructor
  · intro e
    obtain ⟨h, hh, h₁, h₂⟩ := Quotient.exact e
    refine ⟨((congrArg _ h₁).trans (QuotientGroup.mk_mul_of_mem g hh)).symm, ?_⟩
    obtain ⟨a, rfl⟩ := hh
    exact (inv_smul_eq_iff.2 (torus_arc_smul a y).symm).symm.trans h₂.symm
  · rintro ⟨hg, rfl⟩
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 hg
    exact Quotient.sound (by exact ⟨_, ⟨a, rfl⟩, (eq_inv_mul_iff_mul_eq.1 ha).symm,
      (inv_smul_eq_iff.2 (torus_arc_smul a y).symm).symm⟩)

/-- Two pairs have the same class exactly when their loops have the same class in `Gr_T` and
their points agree. -/
theorem mk_eq_mk_iff (g g' : Loop k M) (y y' : TorusGrassmannianPoints k M) :
    TwistedPoints.mk g y = TwistedPoints.mk g' y' ↔ loopClass g = loopClass g' ∧ y = y' :=
  class_eq_class_iff g g' y.toMul y'.toMul

/-- An arc moves from the loop to the point. -/
theorem mk_mul_arc_eq (a : ArcGroup k (AddMonoidAlgebra k M) k) (g : Loop k M)
    (y : TorusGrassmannianPoints k M) :
    TwistedPoints.mk (g * ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k a) y =
      TwistedPoints.mk g (translate (ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k a) y) :=
  TwistedPoints.mk_mul_arc ⟨a, rfl⟩ g y

/-- Different points in the second place stay different. -/
theorem mk_ne_mk (g : Loop k M) {y y' : TorusGrassmannianPoints k M} (h : y ≠ y') :
    TwistedPoints.mk g y ≠ TwistedPoints.mk g y' := fun e => h ((mk_eq_mk_iff g g y y').1 e).2

/-- The universal property of the twisted product: a map of pairs through which arcs pass from the
loop to the point is a map of classes, in one way. -/
theorem existsUnique_lift {Z : Type*} (f : Loop k M → TorusGrassmannianPoints k M → Z)
    (hf : ∀ g y, ∀ h ∈ arcs k M, f (g * h) y = f g (translate h y)) :
    ∃! F : TwistedPoints k M → Z, ∀ g y, F (TwistedPoints.mk g y) = f g y := by
  refine ⟨TwistedPoints.Quotient.lift (fun p => f p.1 p.2) fun p q ⟨h, hh, h₁, h₂⟩ => ?_,
    fun _ _ => rfl, fun F hF => funext fun q => ?_⟩
  · rw [h₁, hf _ _ h hh, h₂, translate_translate, mul_inv_cancel, translate_of_mem (one_mem _)]
  · induction q using TwistedPoints.induction with
    | h g y => exact hF g y

/-- The first projection and the convolution map, `(g, y) ↦ (g, g y)`, identify the convolution
Grassmannian with the square of `Gr_T`. -/
theorem exists_equiv_prod :
    ∃ e : TwistedPoints k M ≃ TorusGrassmannianPoints k M × TorusGrassmannianPoints k M,
      ∀ g y, e (TwistedPoints.mk g y) = (loopClass g, translate g y) := by
  let f : TwistedPoints k M → TorusGrassmannianPoints k M × TorusGrassmannianPoints k M :=
    TwistedPoints.Quotient.lift (fun p => (loopClass p.1, translate p.1 p.2))
      fun p q ⟨h, hh, h₁, h₂⟩ => by
        rw [h₁, h₂, loopClass_mul_of_mem hh, translate_translate, mul_inv_cancel_right]
  refine ⟨Equiv.ofBijective f ⟨fun q q' => ?_, fun p => ?_⟩, fun _ _ => rfl⟩
  · induction q using TwistedPoints.induction with
    | h g y =>
      induction q' using TwistedPoints.induction with
      | h g' y' =>
        intro e
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
        exact (mk_eq_mk_iff g g' y y').2 ⟨h₁, add_left_cancel (a := loopClass g)
          (((translate_eq_add g y).symm.trans h₂).trans ((translate_eq_add g' y').trans
            (congrArg (· + y') h₁.symm)))⟩
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul p.1)
    exact ⟨TwistedPoints.mk g (translate g⁻¹ p.2), Prod.ext (congrArg Additive.ofMul hg)
      (by
        change translate g (translate g⁻¹ p.2) = p.2
        rw [translate_translate, mul_inv_cancel, translate_of_mem (one_mem _)])⟩

/-- **In every algebra the classes of pairs are the points of the fppf sheaf `LT ×^{L⁺T} Gr_T`.** -/
theorem exists_equiv_points (R : Type u) [CommRing R] [Algebra k R] :
    ∃ e : TwistedPoints k M R ≃ (twistedSquare k (AddMonoidAlgebra k M)).obj (CommAlgCat.of k R),
      ∀ g x : LoopGroup k (AddMonoidAlgebra k M) R,
        e (Quotient.mk _ (g, AffineGrassmannian.ofLoop k _ R x)) =
          twistedSquarePoint k (AddMonoidAlgebra k M) (CommAlgCat.of k R) g x := by
  let f : TwistedPoints k M R → AffineGrassmannian k (AddMonoidAlgebra k M) R ×
      AffineGrassmannian k (AddMonoidAlgebra k M) R :=
    Quotient.lift (fun p => (AffineGrassmannian.ofLoop k _ R p.1, p.2)) fun p q e =>
      Prod.ext_iff.2 ((class_eq_class_iff p.1 q.1 p.2 q.2).1 (Quotient.sound e))
  have hf : Function.Bijective f := by
    refine ⟨fun q q' => ?_, fun p => ?_⟩
    · obtain ⟨⟨g, y⟩, rfl⟩ := Quotient.exists_rep q
      obtain ⟨⟨g', y'⟩, rfl⟩ := Quotient.exists_rep q'
      exact fun e => (class_eq_class_iff g g' y y').2 (Prod.ext_iff.1 e)
    · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.1
      exact ⟨Quotient.mk _ (g, p.2), Prod.ext hg rfl⟩
  exact ⟨(Equiv.ofBijective f hf).trans (twistedSquareEquiv k M (CommAlgCat.of k R)).symm,
    fun g x => (twistedSquareEquiv k M (CommAlgCat.of k R)).symm_apply_eq.2
      (twistedSquareEquiv_point k M (CommAlgCat.of k R) g x).symm⟩

/-- The classes of pairs are the rational points of the fppf sheaf `LT ×^{L⁺T} Gr_T`. -/
theorem exists_equiv_sheaf_points :
    ∃ e : TwistedPoints k M ≃ (twistedSquare k (AddMonoidAlgebra k M)).obj (CommAlgCat.of k k),
      ∀ g x : Loop k M, e (TwistedPoints.mk g (loopClass x)) =
        twistedSquarePoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) g x :=
  exists_equiv_points k

open scoped DualNumber in
/-- **Nilpotents count**: over the dual numbers the class of the loop `1 + ε t⁻¹` and the base point
is not that of the trivial loop. -/
theorem exists_nilpotent_point (F : Type) [Field F] : ∃ u : (LaurentSeries F[ε])ˣ,
    (u : LaurentSeries F[ε]) = 1 + HahnSeries.single (-1) ε ∧
      (Quotient.mk _ (gmPointOfUnit F (LaurentSeries F[ε]) u, AffineGrassmannian.ofLoop F _ _ 1) :
        TwistedPoints F ℤ F[ε]) ≠ Quotient.mk _ (1, AffineGrassmannian.ofLoop F _ _ 1) := by
  obtain ⟨u, hu, hne⟩ := LoopQuotientSheafTests.gm_exists_nilpotent_point F
  exact ⟨u, hu, fun h => hne ((loopQuotientPoint_torus_eq_iff F ℤ (CommAlgCat.of F F[ε])).2
    (QuotientGroup.eq.1 ((class_eq_class_iff _ _ _ _).1 h).1))⟩

/-- **The classes of pairs make up the reduced ind-scheme of `LT ×^{L⁺T} Gr_T`**: over every field
its points in a reduced algebra are, naturally in the algebra, the locally constant maps to them,
and the class of two loops over the field is the constant map. -/
theorem exists_iso_reduced_points [Module.Free ℤ M] [Module.Finite ℤ M] :
    ∃ i : (reducedAlgebras k).ι ⋙ twistedSquare k (AddMonoidAlgebra k M) ≅
        (reducedAlgebras k).ι ⋙ discretePointsFunctor k (TwistedPoints k M),
      ∀ (R : (reducedAlgebras k).FullSubcategory) (g x : Loop k M),
        i.hom.app R ((twistedSquare k (AddMonoidAlgebra k M)).map
            (CommAlgCat.ofHom (Algebra.ofId k R.obj))
            (twistedSquarePoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) g x)) =
          ULift.up (LocallyConstant.const _ (TwistedPoints.mk g (loopClass x))) :=
  exists_reducedTwistedPointsIso k M

/-- **A larger field gives no new points**: over every field `K` containing `k` the points of
`LT ×^{L⁺T} Gr_T` are the classes over `k`. -/
theorem exists_equiv_points_of_field [Module.Free ℤ M] [Module.Finite ℤ M] (K : Type u) [Field K]
    [Algebra k K] :
    ∃ e : TwistedPoints k M ≃ (twistedSquare k (AddMonoidAlgebra k M)).obj (CommAlgCat.of k K),
      ∀ g x : Loop k M, e (TwistedPoints.mk g (loopClass x)) =
        (twistedSquare k (AddMonoidAlgebra k M)).map (CommAlgCat.ofHom (Algebra.ofId k K))
          (twistedSquarePoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) g x) := by
  obtain ⟨i, hi⟩ := exists_iso_reduced_points (k := k) (M := M)
  let R : (reducedAlgebras k).FullSubcategory :=
    ⟨CommAlgCat.of k K, (inferInstance : _root_.IsReduced K)⟩
  let c : TwistedPoints k M ≃
      ULift.{u + 1} (LocallyConstant (PrimeSpectrum K) (TwistedPoints k M)) :=
    { toFun q := ULift.up (LocallyConstant.const _ q)
      invFun l := l.down default
      left_inv _ := rfl
      right_inv l := ULift.down_injective (LocallyConstant.ext fun p =>
        congrArg l.down (Subsingleton.elim _ _)) }
  exact ⟨c.trans (i.app R).toEquiv.symm, fun g x =>
    (i.app R).toEquiv.symm_apply_eq.2 (hi R g x).symm⟩

/-- **The classes are the pairs of cocharacters**: each is that of the loop `t^λ` and the point
`t^μ` for exactly one pair `(λ, μ)`. -/
theorem bijective_mk_tPow [Module.Free ℤ M] [Module.Finite ℤ M] :
    Function.Bijective fun p : (M →+ ℤ) × (M →+ ℤ) =>
      (TwistedPoints.mk (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
        (AddMonoidAlgebra.mapDomainBialgHom k p.1)) (cocharacterPoint k p.2) :
          TwistedPoints k M) := by
  refine ⟨fun p q e => ?_, fun q => ?_⟩
  · obtain ⟨h₁, h₂⟩ := (mk_eq_mk_iff _ _ _ _).1 e
    exact Prod.ext ((cocharacterPoint_bijective k).1 h₁) ((cocharacterPoint_bijective k).1 h₂)
  · induction q using TwistedPoints.induction with
    | h g y =>
      obtain ⟨lam, h₁⟩ := (cocharacterPoint_bijective k).2 (loopClass g)
      obtain ⟨mu, h₂⟩ := (cocharacterPoint_bijective k).2 y
      exact ⟨(lam, mu), (mk_eq_mk_iff _ _ _ _).2 ⟨h₁, h₂⟩⟩

/-- Loops `t^λ` and `t^μ` of different cocharacters give different classes. -/
theorem mk_tPow_ne [Module.Free ℤ M] [Module.Finite ℤ M] {lam mu : M →+ ℤ} (h : lam ≠ mu)
    (y y' : TorusGrassmannianPoints k M) :
    TwistedPoints.mk (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
        (AddMonoidAlgebra.mapDomainBialgHom k lam)) y ≠
      TwistedPoints.mk (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
        (AddMonoidAlgebra.mapDomainBialgHom k mu)) y' := fun e =>
  h ((cocharacterPoint_bijective k).1 ((mk_eq_mk_iff _ _ y y').1 e).1)

end LanglandsSatake.TwistedQuotientTests

end
