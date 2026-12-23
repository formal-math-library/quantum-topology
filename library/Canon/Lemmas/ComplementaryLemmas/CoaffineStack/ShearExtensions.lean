import Canon.AlgebraicGeometry.Prestack.CoaffineStack
import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.SquareZeroUnderlying

/-!
# Maps from shears to trivial square-zero extensions

Let `A` be a commutative algebra with nonnegative weights and `T` a complex.  A map of algebras from
`A` to `k ⊕ T` that takes weights to degrees and elements to cycles gives a map of commutative
algebra objects from the shear of `A` to `k ⊕ T`.

## Main results

* `ComplementaryLemmas.CoaffineStack.shearEdge`: the map of commutative algebra objects.
* `ComplementaryLemmas.CoaffineStack.map_forget_shearEdge`: the map of complexes beneath it.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace ComplementaryLemmas.CoaffineStack

variable {k : Type u} [Field k] {A : WeightedAlgebra k} {T : SemifreeModule (groundAlgebra k).obj}
  (f : A.carrier →ₐ[k] TrivSqZeroExt k (T.basis →₀ k)) {p q : ℕ}

/-- The map of algebras takes weights to degrees and elements to cycles. -/
structure IsCycleMap : Prop where
  /-- Weights go to degrees. -/
  mem : ∀ {n : ℕ} {x : A.carrier}, x ∈ A.weight n →
    ofRing T (f x) ∈ (extension T).toDGModule.deg (WeightedAlgebra.degree n)
  /-- Elements go to cycles. -/
  d : ∀ x, (extension T).toDGModule.d (ofRing T (f x)) = 0

variable {f}

/-- The multilinear map that multiplies the inputs and applies the map of algebras. -/
noncomputable def shearMap (hf : IsCycleMap f) (S : Finset (Fin p)) :
    MultilinearMap (𝟙 (groundAlgebra k).obj) (fun _ : Fin p => A.complex.toDGModule) S
      (extension T).toDGModule where
  toFun x := ofRing T (f (WeightedAlgebra.inputProduct S x))
  mem' x := by
    rcases WeightedAlgebra.inputProduct_eq_zero_or_mem S x with h | ⟨n, hn, h⟩
    · rw [h, map_zero, map_zero]
      exact zero_mem _
    · rw [hn]
      exact hf.mem h
  congr' h := congrArg (fun t => ofRing T (f t)) (Finset.prod_congr rfl fun a ha => by rw [h a ha])
  map_add' {a} ha x n u v hu hv := by
    simp only [WeightedAlgebra.inputProduct_slot ha, map_add, add_mul]
  map_smul' {a} ha x e r hr := by
    have h : ofRing T (f (WeightedAlgebra.inputProduct S (DGModule.slot x a ((x a).smul r hr)))) =
        ofRing T ((show k from r) • f (WeightedAlgebra.inputProduct S x)) := by
      rw [WeightedAlgebra.inputProduct_slot ha, WeightedAlgebra.ofCoords_smul, smul_mul_assoc,
        map_smul, WeightedAlgebra.inputProduct, WeightedAlgebra.inputProduct,
        Finset.mul_prod_erase _ (fun b => A.ofCoords (x b).val) ha]
    rcases eq_or_ne e 0 with rfl | he
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, h]
      exact ofRing_smul _ _
    · obtain rfl : r = 0 := eq_zero_of_mem_groundDeg k he hr
      refine h.trans ((congrArg (ofRing T) (zero_smul k _)).trans ((map_zero _).trans ?_))
      refine ((smul_zero _).symm.trans (congrArg (_ • ·) ?_))
      exact (zero_smul k (show Option T.basis →₀ k from
        ofRing T (f (WeightedAlgebra.inputProduct S x)))).symm
  d_apply' x := by
    rw [hf.d]
    refine (Finset.sum_eq_zero fun a ha => ?_).symm
    rw [WeightedAlgebra.inputProduct_slot ha, DGModule.Homog.boundary_val,
      WeightedAlgebra.complex_d]
    simp

/-- Products in the shear, followed by the map of algebras. -/
theorem productMap_comp_shearMap (hf : IsCycleMap f) {α : Fin p → Option (Fin q)}
    {U : Finset (Fin q)} {S : Finset (Fin p)} (hS : IsPreimage α U S)
    (x : Fin p → A.complex.toDGModule.Homog) :
    (MultilinearMap.comp (fun j => WeightedAlgebra.productMap (𝟙 A) (fibre α j)) (shearMap hf U)
      hS).toFun x = ofRing T (f (WeightedAlgebra.inputProduct S x)) := by
  change ((crossing α S fun a => (x a).degree).negOnePow : ℤ) •
    ofRing T (f (∏ j ∈ U, A.ofCoords (A.toCoords (WeightedAlgebra.inputProduct (fibre α j) x)))) = _
  have hprod : ∏ j ∈ U, A.ofCoords (A.toCoords (WeightedAlgebra.inputProduct (fibre α j) x)) =
      WeightedAlgebra.inputProduct S x := by
    simp only [WeightedAlgebra.ofCoords_toCoords, WeightedAlgebra.inputProduct]
    exact prod_prod_fibre hS _
  rw [hprod, ← map_zsmul, ← map_zsmul, WeightedAlgebra.crossing_smul_inputProduct]

/-- The map of algebras, followed by products in the extension. -/
theorem shearMap_comp_productMap (hf : IsCycleMap f) {α : Fin p → Option (Fin q)}
    {U : Finset (Fin q)} {S : Finset (Fin p)} (hS : IsPreimage α U S)
    (x : Fin p → A.complex.toDGModule.Homog) :
    (MultilinearMap.comp (fun j => shearMap hf (fibre α j)) (productMap (𝟙 T.toDGModule) U)
      hS).toFun x = ofRing T (f (WeightedAlgebra.inputProduct S x)) := by
  change ((crossing α S fun a => (x a).degree).negOnePow : ℤ) • ofRing T (ringMap (𝟙 _)
    (∏ j ∈ U, toRing T (ofRing T (f (WeightedAlgebra.inputProduct (fibre α j) x))))) = _
  have hprod : ∏ j ∈ U, toRing T (ofRing T (f (WeightedAlgebra.inputProduct (fibre α j) x))) =
      f (WeightedAlgebra.inputProduct S x) := by
    simp only [toRing_ofRing, WeightedAlgebra.inputProduct, map_prod]
    exact prod_prod_fibre hS _
  rw [hprod, ringMap_id, ← map_zsmul, ← map_zsmul, WeightedAlgebra.crossing_smul_inputProduct]

/-- The map of algebras on the tuples at the positions of a pointed finite set. -/
noncomputable def shearComponent (hf : IsCycleMap f) (s : FinPtd.{u + 1}) :
    (A.tuple s : SemifreeOperators (groundAlgebra k)) ⟶ extensionTuple T s :=
  ⟨{ algHom := 𝟙 _
     indexHom := 𝟙 (FinPtd.of.{u} s.card)
     maps := fun j => shearMap hf (fibre (𝟙 (FinPtd.of.{u} s.card) : _ ⟶ FinPtd.of.{u} s.card) j) },
    rfl⟩

/-- The map of algebras on all tuples. -/
noncomputable def shearTransformation (hf : IsCycleMap f) :
    Prod.sectR A FinPtd.{u + 1} ⋙ WeightedAlgebra.operators k ⟶
      Prod.sectR (C := SemifreeModuleCat (groundAlgebra k).obj) T FinPtd.{u + 1} ⋙ operators k where
  app s := shearComponent hf s
  naturality s t α := Subtype.ext <| ModuleTuple.Hom.ext rfl
    ((Category.comp_id _).trans (Category.id_comp _).symm) fun j x => by
      let β : FinPtd.of.{u} s.card ⟶ FinPtd.of t.card := α
      refine (productMap_comp_shearMap hf (isPreimage_fibre β (𝟙 (FinPtd.of.{u} t.card)) j) x).trans
        (Eq.trans ?_ (shearMap_comp_productMap hf
          (isPreimage_fibre (𝟙 (FinPtd.of.{u} s.card)) β j) x).symm)
      rw [Category.comp_id, Category.id_comp]

/-- The map of algebras, as a functor of the interval. -/
noncomputable abbrev shearFunctor (hf : IsCycleMap f) :
    Fin 2 × FinPtd.{u + 1} ⥤ SemifreeOperators (groundAlgebra k) :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (shearTransformation hf))

/-- The map of algebras lies over the pointed finite set. -/
theorem shearFunctor_comp_toFinPtd (hf : IsCycleMap f) :
    shearFunctor hf ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) =
      CategoryTheory.Prod.snd (Fin 2) FinPtd.{u + 1} := by
  refine CategoryTheory.Functor.hext (fun x => ?_) fun x y a => ?_
  · obtain ⟨i, s⟩ := x
    fin_cases i <;> rfl
  · obtain ⟨i, s⟩ := x
    obtain ⟨j, t⟩ := y
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact absurd (leOfHom a.1) (show ¬(1 : Fin 2) ≤ 0 by decide)
    · rfl

/-- The map of algebras, as a homotopy between the tuples of complexes. -/
noncomputable def shearHomotopy (hf : IsCycleMap f) :
    NFin.{u + 1} ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (Vect k : SSet.{u + 1}) :=
  { app := fun d => ↾fun (y : ComposableArrows FinPtd.{u + 1} d.unop.len ×
        (Δ[1] : SSet.{u + 1}).obj d) =>
      (Functor.prod' (SSet.stdSimplex.asOrderHom y.2).monotone.functor y.1 ⋙ shearFunctor hf :
          ComposableArrows (SemifreeOperators (groundAlgebra k)) d.unop.len)
    naturality := fun _ _ _ => rfl } ≫ constantForms (groundSemifree k)

/-- The homotopy lies over the pointed finite set. -/
theorem shearHomotopy_comp_proj (hf : IsCycleMap f) :
    shearHomotopy hf ≫ vectProj k = fst _ _ := by
  rw [shearHomotopy, Category.assoc, constantForms_comp_toNFin]
  ext d y
  exact congrArg (Functor.prod' (SSet.stdSimplex.asOrderHom y.2).monotone.functor y.1 ⋙ ·)
    (shearFunctor_comp_toFinPtd hf)

/-- The start of the homotopy is the shear. -/
theorem lift_const_zero_shearHomotopy (hf : IsCycleMap f) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ shearHomotopy hf =
      lift (𝟙 _) (SSet.const (nerveEquiv.symm A)) ≫ WeightedAlgebra.family k := by
  rw [shearHomotopy, WeightedAlgebra.family, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ constantForms _) ?_
  ext d σ
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun a b g => heq_of_eq (Category.id_comp _)

/-- The end of the homotopy is the extension. -/
theorem lift_const_one_shearHomotopy (hf : IsCycleMap f) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ shearHomotopy hf =
      lift (𝟙 _) (SSet.const ((nerveEquiv (C := SemifreeModuleCat (groundAlgebra k).obj)).symm T)) ≫
        diagram k := by
  rw [shearHomotopy, diagram, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ constantForms _) ?_
  ext d σ
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun a b g => heq_of_eq (Category.id_comp _)

variable [CharZero k] [Algebra ℚ k]

/-- The ends of the transpose of the homotopy. -/
theorem curry_shearHomotopy_app (hf : IsCycleMap f) :
    (curry (shearHomotopy hf)).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
        ((WeightedAlgebra.shear k).app (op ⦋0⦌) (nerveEquiv.symm A)).1 ∧
      (curry (shearHomotopy hf)).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) =
        ((toAlgebras k).app (op ⦋0⦌)
          ((nerveEquiv (C := SemifreeModuleCat (groundAlgebra k).obj)).symm T)).1 := by
  constructor <;> refine (homVertexEquiv NFin.{u + 1} (Vect k : SSet.{u + 1})).symm.injective ?_
  · refine (Monadicity.homVertexEquiv_symm_curry_app (shearHomotopy hf) _).trans
      ((lift_const_zero_shearHomotopy hf).trans ?_)
    exact (Monadicity.homVertexEquiv_symm_curry_app _ _).symm
  · refine (Monadicity.homVertexEquiv_symm_curry_app (shearHomotopy hf) _).trans
      ((lift_const_one_shearHomotopy hf).trans ?_)
    exact (Monadicity.homVertexEquiv_symm_curry_app _ _).symm

/-- The homotopy consists of commutative algebra objects. -/
theorem range_shearHomotopy_le (hf : IsCycleMap f) :
    SSet.Subcomplex.range (curry (shearHomotopy hf)) ≤
      operadAlgebras (𝟙 NFin.{u + 1}) (vectProj k) := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun v => ?_)
  · rw [← curry_natural_right, shearHomotopy_comp_proj]
    exact (congrArg curry (Category.comp_id _).symm).trans
      (Monadicity.curry_fst_eq_const (𝟙 NFin.{u + 1}))
  · obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    obtain ⟨h₀, h₁⟩ := curry_shearHomotopy_app hf
    have key : ∀ x : (commutativeAlgebras (vectProj k) : SSet.{u + 1}) _⦋0⦌,
        IsOperadMap (𝟙 NFin.{u + 1}) (vectProj k) ((homVertexEquiv _ _).symm x.1) :=
      fun x => (sectionsWith_vertex x).2
    fin_cases i
    · exact (congrArg (fun x => IsOperadMap (𝟙 NFin.{u + 1}) (vectProj k)
        ((homVertexEquiv _ _).symm x)) h₀).mpr (key _)
    · exact (congrArg (fun x => IsOperadMap (𝟙 NFin.{u + 1}) (vectProj k)
        ((homVertexEquiv _ _).symm x)) h₁).mpr (key _)

/-- **The map of commutative algebra objects** from the shear of `A` to `k ⊕ T`. -/
noncomputable def shearEdge (hf : IsCycleMap f) :
    SSet.Edge ((WeightedAlgebra.shear k).app (op ⦋0⦌) (nerveEquiv.symm A))
      ((toAlgebras k).app (op ⦋0⦌)
        ((nerveEquiv (C := SemifreeModuleCat (groundAlgebra k).obj)).symm T)) :=
  (edgeOfHom (SSet.Subcomplex.lift (curry (shearHomotopy hf)) (range_shearHomotopy_le hf))).ofEq
    (Subtype.ext (curry_shearHomotopy_app hf).1) (Subtype.ext (curry_shearHomotopy_app hf).2)

/-- The map of complexes underlying the map of algebras. -/
noncomputable def shearHom (hf : IsCycleMap f) :
    A.complex.toDGModule ⟶ (extension T).toDGModule :=
  let F : A.complex.toDGModule.carrier →+ (extension T).toDGModule.carrier :=
    (ofRing T).comp (f.toLinearMap.toAddMonoidHom.comp A.ofCoords)
  homOfAdd F
    (fun r x => (congrArg (fun t => ofRing T (f t)) (map_smul A.basis.repr.symm (show k from r)
      (show (Σ n, Module.Free.ChooseBasisIndex k (A.weight n)) →₀ k from x))).trans
        ((congrArg (ofRing T) (map_smul f (show k from r) _)).trans (ofRing_smul _ _)))
    (fun {n x} hx => by
      rcases A.eq_zero_or_mem ⟨n, x, hx⟩ with h | ⟨m, hm, h⟩
      · rw [show x = 0 from h, map_zero]
        exact zero_mem _
      · rw [show n = WeightedAlgebra.degree m from hm]
        exact hf.mem h)
    fun x => (congrArg F (A.complex_d x)).trans ((map_zero F).trans (hf.d _).symm)

/-- The map of complexes underlying the map of algebras, as a map of semifree modules. -/
noncomputable abbrev shearArrow (hf : IsCycleMap f) :
    (show SemifreeModuleCat (groundAlgebra k).obj from A.complex) ⟶ extension T :=
  InducedCategory.homMk (shearHom hf)

omit [CharZero k] [Algebra ℚ k] in
/-- The map on tuples with one position. -/
theorem shearComponent_one (hf : IsCycleMap f) : shearComponent hf (FinPtd.of 1) =
    (SatakeTheory.semifreeSingle (groundAlgebra k)).map (shearArrow hf) := by
  refine Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun a x => ?_)
  refine congrArg (fun t => ofRing T (f t)) ?_
  change ∏ b ∈ fibre (𝟙 (FinPtd.of.{u} 1) : _ ⟶ FinPtd.of.{u} 1) a, A.ofCoords (x b).val = _
  rw [ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) a]
  exact Finset.prod_singleton _ _

/-- The edge of complexes underlying the map of commutative algebra objects. -/
theorem map_forget_shearEdge (hf : IsCycleMap f) :
    ((shearEdge hf).map (commutativeAlgebraForget (vectProj k))).edge =
      ((nerve.edgeMk (shearArrow hf)).map (SatakeTheory.semifreeModule (groundSemifree k))).edge := by
  have h : curry (shearHomotopy hf) ≫ evalVertex (Vect k : SSet.{u + 1}) (NFin.pt 1) =
      lift (SSet.const (NFin.pt 1)) (𝟙 _) ≫ shearHomotopy hf := by
    rw [evalVertex, comp_lift_assoc, SSet.comp_const,
      Category.comp_id, ← Category.id_comp (curry (shearHomotopy hf)), ← lift_whiskerLeft_assoc,
      whiskerLeft_curry_ihom_ev_app]
  have h₁ : ((commutativeAlgebraForget (vectProj k)).app _ (shearEdge hf).edge).1 =
      (evalVertex (Vect k : SSet.{u + 1}) (NFin.pt 1)).app _
        (SSet.yonedaEquiv (curry (shearHomotopy hf))) := rfl
  refine (SSet.Edge.map_edge _ _).trans (Eq.trans (Subtype.ext ?_)
    (SSet.Edge.map_edge (nerve.edgeMk (shearArrow hf))
      (SatakeTheory.semifreeModule (groundSemifree k))).symm)
  rw [h₁, ← SSet.yonedaEquiv_comp, h, shearHomotopy, ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg ((constantForms (groundSemifree k)).app (op ⦋1⦌)) ?_
  let G := Prod.sectR (C := SemifreeModuleCat (groundAlgebra k).obj) T FinPtd.{u + 1} ⋙ operators k
  refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_ ((Category.id_comp _).trans
    (Category.comp_id _)).symm)
  refine Eq.trans ?_ (shearComponent_one hf)
  exact (congrArg (shearComponent hf (FinPtd.of 1) ≫ ·) (G.map_id (FinPtd.of 1))).trans
    (Category.comp_id _)

end ComplementaryLemmas.CoaffineStack
