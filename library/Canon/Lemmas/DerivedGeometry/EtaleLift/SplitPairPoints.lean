import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.SplitPair

/-!
# The algebras of the pair of a split square-zero extension

Let `q : E ⟶ B` be a map of commutative dg algebras with a section `i` whose kernel squares to
zero.  The pair of the extension restricts along the zero modules to the points of `B` and along
the differentials to the points of `E`, naturally on polynomial algebras; the two natural maps
between these restrictions become `q` and `i`.

## Main definitions

* `DerivedGeometry.cyclePointsMap f`: the map of functors of points of a map of algebras.
* `DerivedGeometry.splitPairZeroIso`, `DerivedGeometry.splitPairDifferentialsIso`: the comparisons.

## Main results

* `DerivedGeometry.splitPair_zeroSection`, `DerivedGeometry.splitPair_projection`: the two maps.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B E : CommDGAlgCat.{u} k}

/-- The map of functors of points given by a map of dg algebras. -/
noncomputable def cyclePointsMap {R S : CommDGAlgCat.{u} k} (f : R ⟶ S) :
    cyclePoints R ⟶ cyclePoints S where
  app a := ObjectProperty.homMk
    { app := fun l => ↾fun (g : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l) =>
        (((cycleAlgebraMap f).app l).hom.comp g : a.unop.Ring →ₐ[k] (cycleAlgebra S).obj l)
      naturality := fun l l' θ => by
        apply ConcreteCategory.hom_ext
        intro (g : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l)
        exact AlgHom.ext fun p => cycleAlgebraMap_naturality f θ (g p) }
  naturality _ _ _ := rfl

variable {i : B ⟶ E} {q : E ⟶ B}

namespace SplitKernel

variable {l : SimplexCategoryᵒᵖ}

noncomputable instance : Module ((cycleAlgebra B).obj l)ᵐᵒᵖ (SplitKernel i q l) :=
  Module.compHom _ (RingHom.fromOpposite (RingHom.id ((cycleAlgebra B).obj l)) mul_comm)

instance : IsCentralScalar ((cycleAlgebra B).obj l) (SplitKernel i q l) :=
  ⟨fun _ _ => rfl⟩

variable (hiq : i ≫ q = 𝟙 B)
  (hsq : ∀ x y, q.hom.toAlgHom x = 0 → q.hom.toAlgHom y = 0 → x * y = 0)

include hiq in
theorem map_section (a : (cycleAlgebra B).obj l) :
    ((cycleAlgebraMap q).app l).hom (((cycleAlgebraMap i).app l).hom a) = a :=
  CommDGAlgCat.zeroCyclesMap_section hiq _ a

include hiq hsq in
theorem val_mul_val (x y : SplitKernel i q l) : val i q l x * val i q l y = 0 :=
  CommDGAlgCat.zeroCyclesMap_mul_eq_zero hiq hsq _ (map_val x) (map_val y)

/-- An element of the kernel. -/
def mk (e : (cycleAlgebra E).obj l) (he : ((cycleAlgebraMap q).app l).hom e = 0) :
    SplitKernel i q l :=
  ⟨e, he⟩

omit hiq hsq in
theorem val_mk (e : (cycleAlgebra E).obj l) (he : ((cycleAlgebraMap q).app l).hom e = 0) :
    val i q l (mk e he) = e :=
  rfl

/-- The cycles of the extension, from the pair. -/
noncomputable def toCycles :
    TrivSqZeroExt ((cycleAlgebra B).obj l) (SplitKernel i q l) →ₐ[k] (cycleAlgebra E).obj l :=
  TrivSqZeroExt.lift ((cycleAlgebraMap i).app l).hom (val i q l)
    (val_mul_val hiq hsq)
    (fun a x => val_smul a x) fun a x => (congrArg (val i q l) (op_smul_eq_smul a x)).trans
      ((val_smul a x).trans (mul_comm _ _))

theorem toCycles_inl_add_inr (a : (cycleAlgebra B).obj l) (x : SplitKernel i q l) :
    toCycles hiq hsq (TrivSqZeroExt.inl a + TrivSqZeroExt.inr x) =
      ((cycleAlgebraMap i).app l).hom a + val i q l x := by
  rw [map_add, toCycles, TrivSqZeroExt.lift_apply_inl, TrivSqZeroExt.lift_apply_inr]

theorem bijective_toCycles : Function.Bijective (toCycles (l := l) hiq hsq) := by
  constructor
  · intro x y h
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, ← TrivSqZeroExt.inl_fst_add_inr_snd_eq y,
      toCycles_inl_add_inr, toCycles_inl_add_inr] at h
    have h₁ := congrArg ((cycleAlgebraMap q).app l).hom h
    rw [map_add, map_add, map_val, map_val, add_zero, add_zero, map_section hiq,
      map_section hiq] at h₁
    rw [h₁] at h
    exact TrivSqZeroExt.ext h₁ (val_injective (add_left_cancel h))
  · intro e
    have he : ((cycleAlgebraMap q).app l).hom
        (e - ((cycleAlgebraMap i).app l).hom (((cycleAlgebraMap q).app l).hom e)) = 0 := by
      rw [map_sub, map_section hiq, sub_self]
    refine ⟨TrivSqZeroExt.inl (((cycleAlgebraMap q).app l).hom e) +
      TrivSqZeroExt.inr (mk _ he), ?_⟩
    rw [toCycles_inl_add_inr, val_mk]
    exact add_sub_cancel _ _

/-- The cycles of the extension as the pair. -/
noncomputable def cyclesEquiv :
    TrivSqZeroExt ((cycleAlgebra B).obj l) (SplitKernel i q l) ≃ₐ[k] (cycleAlgebra E).obj l :=
  AlgEquiv.ofBijective (toCycles hiq hsq) (bijective_toCycles hiq hsq)

theorem cyclesEquiv_inl_add_inr (a : (cycleAlgebra B).obj l) (x : SplitKernel i q l) :
    cyclesEquiv hiq hsq (TrivSqZeroExt.inl a + TrivSqZeroExt.inr x) =
      ((cycleAlgebraMap i).app l).hom a + val i q l x :=
  toCycles_inl_add_inr hiq hsq a x

end SplitKernel

open PolynomialModuleCat

/-- The point of a square-zero extension commutes with maps of polynomial algebras. -/
theorem squareZeroPoint_comp {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
    [Module A M] [IsScalarTower k A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    {R S : PolynomialAlgebraCat k} (f : S.Ring →ₐ[k] R.Ring) (φ : R.Ring →ₐ[k] A)
    (μ : Fin R.arity → M) :
    (squareZeroPoint (φ.comp f) (fun j => ∑ l, φ (jacobian f j l) • μ l) :
        S.Ring →ₐ[k] TrivSqZeroExt A M) = (squareZeroPoint φ μ).comp f := by
  refine MvPolynomial.algHom_ext fun j => TrivSqZeroExt.ext ?_ ?_
  · exact (fst_squareZeroPoint (φ.comp f) _ (X j)).trans
      (fst_squareZeroPoint φ μ (f (X j))).symm
  · refine Eq.trans ?_ (snd_squareZeroPoint φ μ (f (X j))).symm
    simp [squareZeroPoint, jacobian]

variable (i q) in
/-- Along the zero modules the pair gives the points of the base. -/
noncomputable def splitPairZeroIso : (zeroModule k).op ⋙ splitPairPoints i q ≅ cyclePoints B :=
  NatIso.ofComponents (fun a => ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun l => (zeroModulePointsIso (A := (cycleAlgebra B).obj l) (M := SplitKernel i q l)).app a)
    fun _ => rfl)) fun _ => rfl

variable (hiq : i ≫ q = 𝟙 B)
  (hsq : ∀ x y, q.hom.toAlgHom x = 0 → q.hom.toAlgHom y = 0 → x * y = 0)

/-- The points of the pair at a polynomial algebra and its differentials are those of the
extension. -/
noncomputable def splitPairDifferentialsEquiv (a : (PolynomialAlgebraCat k)ᵒᵖ)
    (l : SimplexCategoryᵒᵖ) :
    ((splitPairDiagram i q).obj l).obj ((differentials k).op.obj a) ≅
      (cyclePoints E).obj a |>.obj.obj l :=
  (differentialsPointsIso (A := (cycleAlgebra B).obj l) (M := SplitKernel i q l)).app a ≪≫
    Equiv.toIso
      { toFun := fun (g : a.unop.Ring →ₐ[k]
            TrivSqZeroExt ((cycleAlgebra B).obj l) (SplitKernel i q l)) =>
          (SplitKernel.cyclesEquiv hiq hsq).toAlgHom.comp g
        invFun := fun (g : a.unop.Ring →ₐ[k] (cycleAlgebra E).obj l) =>
          (SplitKernel.cyclesEquiv hiq hsq).symm.toAlgHom.comp g
        left_inv := fun _ => AlgHom.ext fun _ => (SplitKernel.cyclesEquiv hiq hsq).symm_apply_apply _
        right_inv := fun _ => AlgHom.ext fun _ =>
          (SplitKernel.cyclesEquiv hiq hsq).apply_symm_apply _ }

theorem splitPairDifferentialsEquiv_X {a : (PolynomialAlgebraCat k)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (x : (a.unop.Ring →ₐ[k] (cycleAlgebra B).obj l) × (Fin a.unop.arity → SplitKernel i q l))
    (j : Fin a.unop.arity) :
    (show a.unop.Ring →ₐ[k] (cycleAlgebra E).obj l from
        (splitPairDifferentialsEquiv hiq hsq a l).hom x) (X j) =
      ((cycleAlgebraMap i).app l).hom (x.1 (X j)) + SplitKernel.val i q l (x.2 j) := by
  show SplitKernel.cyclesEquiv hiq hsq (squareZeroPoint x.1 x.2 (X j)) = _
  rw [squareZeroPoint, aeval_X]
  exact SplitKernel.cyclesEquiv_inl_add_inr hiq hsq _ _

/-- The comparison of points commutes with the simplicial structure. -/
theorem splitPairDifferentialsEquiv_naturality (a : (PolynomialAlgebraCat k)ᵒᵖ)
    {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l')
    (x : (a.unop.Ring →ₐ[k] (cycleAlgebra B).obj l) × (Fin a.unop.arity → SplitKernel i q l)) :
    (show a.unop.Ring →ₐ[k] (cycleAlgebra E).obj l' from
        (splitPairDifferentialsEquiv hiq hsq a l').hom
          (((cycleAlgebra B).map θ).hom.comp x.1, fun j => SplitKernel.map i q θ (x.2 j))) =
      ((cycleAlgebra E).map θ).hom.comp (show a.unop.Ring →ₐ[k] (cycleAlgebra E).obj l from
        (splitPairDifferentialsEquiv hiq hsq a l).hom x) := by
  refine MvPolynomial.algHom_ext fun j => ?_
  refine (splitPairDifferentialsEquiv_X hiq hsq
    (((cycleAlgebra B).map θ).hom.comp x.1, fun j => SplitKernel.map i q θ (x.2 j)) j).trans ?_
  refine Eq.trans ?_ (congrArg ((cycleAlgebra E).map θ).hom
    (splitPairDifferentialsEquiv_X hiq hsq x j)).symm
  rw [map_add, AlgHom.comp_apply, cycleAlgebraMap_naturality, SplitKernel.val_map]

/-- The comparison of points commutes with the maps of polynomial algebras. -/
theorem splitPairDifferentialsEquiv_map {a b : (PolynomialAlgebraCat k)ᵒᵖ} (f : a ⟶ b)
    (l : SimplexCategoryᵒᵖ)
    (x : (a.unop.Ring →ₐ[k] (cycleAlgebra B).obj l) × (Fin a.unop.arity → SplitKernel i q l)) :
    (show b.unop.Ring →ₐ[k] (cycleAlgebra E).obj l from
        (splitPairDifferentialsEquiv hiq hsq b l).hom
          (x.1.comp f.unop, fun j => ∑ m, x.1 (jacobian f.unop j m) • x.2 m)) =
      (show a.unop.Ring →ₐ[k] (cycleAlgebra E).obj l from
        (splitPairDifferentialsEquiv hiq hsq a l).hom x).comp f.unop := by
  show (SplitKernel.cyclesEquiv hiq hsq).toAlgHom.comp
      (squareZeroPoint (x.1.comp f.unop) fun j => ∑ m, x.1 (jacobian f.unop j m) • x.2 m) =
    ((SplitKernel.cyclesEquiv hiq hsq).toAlgHom.comp (squareZeroPoint x.1 x.2)).comp f.unop
  rw [squareZeroPoint_comp f.unop x.1 x.2]
  rfl

/-- The spaces of the pair along the differentials are those of points of the extension. -/
noncomputable def splitPairSpaceIso (a : (PolynomialAlgebraCat k)ᵒᵖ) :
    ((differentials k).op ⋙ splitPairPoints i q).obj a ≅ (cyclePoints E).obj a :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun l => splitPairDifferentialsEquiv hiq hsq a l)
    fun θ => ConcreteCategory.hom_ext _ _
      (splitPairDifferentialsEquiv_naturality hiq hsq a θ))

/-- Along the differentials the pair gives the points of the extension. -/
noncomputable def splitPairDifferentialsIso :
    (differentials k).op ⋙ splitPairPoints i q ≅ cyclePoints E :=
  NatIso.ofComponents (splitPairSpaceIso hiq hsq) fun f =>
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _
      (splitPairDifferentialsEquiv_map hiq hsq f l)))

/-- The zero section of the pair is the section of the extension. -/
theorem splitPair_zeroSection :
    Functor.whiskerRight (NatTrans.op (ofDifferentials k)) (splitPairPoints i q) ≫
        (splitPairDifferentialsIso hiq hsq).hom =
      (splitPairZeroIso i q).hom ≫ cyclePointsMap i := by
  refine NatTrans.ext (funext fun a => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l => ?_)))
  apply ConcreteCategory.hom_ext
  intro (x : (a.unop.Ring →ₐ[k] (cycleAlgebra B).obj l) × (Fin 0 → SplitKernel i q l))
  refine MvPolynomial.algHom_ext fun j => ?_
  refine (splitPairDifferentialsEquiv_X hiq hsq _ j).trans ?_
  refine (congrArg₂ (· + ·) rfl ?_).trans (add_zero _)
  exact (congrArg (SplitKernel.val i q l) (Finset.sum_eq_zero fun (e : Fin 0) _ => e.elim0)).trans
    (map_zero _)

/-- The projection of the pair is the projection of the extension. -/
theorem splitPair_projection :
    Functor.whiskerRight (NatTrans.op (toDifferentials k)) (splitPairPoints i q) ≫
        (splitPairZeroIso i q).hom =
      (splitPairDifferentialsIso hiq hsq).hom ≫ cyclePointsMap q := by
  refine NatTrans.ext (funext fun a => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l => ?_)))
  apply ConcreteCategory.hom_ext
  intro (x : (a.unop.Ring →ₐ[k] (cycleAlgebra B).obj l) ×
    (Fin a.unop.arity → SplitKernel i q l))
  refine MvPolynomial.algHom_ext fun j => ?_
  refine Eq.trans ?_ (congrArg ((cycleAlgebraMap q).app l).hom
    (splitPairDifferentialsEquiv_X hiq hsq x j)).symm
  rw [map_add, SplitKernel.map_section hiq, SplitKernel.map_val, add_zero]
  rfl

end DerivedGeometry
