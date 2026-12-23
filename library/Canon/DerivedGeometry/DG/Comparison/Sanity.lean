import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsTensorContraction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.Presentation.KoszulResolution
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Tests of the animated algebra of a commutative dg algebra

* Over a `ℚ`-algebra `toAnimated k` is an equivalence from connective commutative dg algebras to
  animated algebras.  The components of the animated algebra of `R` are `H₀(R)` and its homotopy
  groups are the modules `Hₙ(R)`; a map of algebras acts on components through its map of cycles.
* Over every ground ring the value at a polynomial algebra is the space of maps from it in the
  simplicial category of semifree algebras: at `n` variables the `n`-tuples of degree-zero cycles
  of `R ⊗ Ω(Δ^•)`.
* A boundary `de` of `R` is joined to zero by the edge `de ⊗ t - e ⊗ dt`.  So in the algebra on
  `x` and `e` with `de = x` the different points `0` and `x` are joined, while an algebra without
  differential over a `ℚ`-algebra has no edge between different points, and in the animated
  algebra of the ground ring zero and one are not joined.
-/

namespace DerivedGeometry.ComparisonSanity

open CategoryTheory Opposite Simplicial MvPolynomial CommDGAlgCat
open scoped TensorProduct

variable {k : Type} [CommRing k] {R : CommDGAlgCat.{0} k}

/-- Over a ring containing the rationals the construction is an equivalence of
infinity-categories: connective commutative dg algebras are animated algebras. -/
theorem isEquivalence_toAnimated (k : Type) [CommRing k] [Algebra ℚ k] :
    InfinityCat.IsEquivalence (toAnimated k) :=
  SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k

set_option synthInstance.maxHeartbeats 100000 in
/-- The components of the animated algebra of `R` are `H₀(R)`, the class of a cycle being the
component of that cycle, and its homotopy groups are the modules `Hₙ(R)` over these. -/
theorem exists_homotopyGroups_equiv [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{0} k // IsSemifree R}) :
    ∃ e : R.1.homologyZero ≃+*
        (animatedAlgebras.piZeroChain ((toAnimated k).app _ (algebraVertex R))).obj (0 : Fin 1),
      (∀ a, e (zeroCycleClass R.1 a) = piZeroClass (algebraVertex R) 0 a) ∧
        ∀ n : ℕ, ∃ f : R.1.homologyModule (n : ℤ) ≃+
            animatedAlgebras.homotopyGroup n ((toAnimated k).app _ (algebraVertex R)) 0,
          ∀ r h, f (r • h) = e r • f h :=
  ⟨piZeroEquiv (algebraVertex R) 0, piZeroEquiv_zeroCycleClass (algebraVertex R) 0, fun n =>
    ⟨homotopyGroupEquiv (algebraVertex R) 0 n, homotopyGroupEquiv_smul (algebraVertex R) 0 n⟩⟩

/-- The animated algebra of a semifree algebra takes a polynomial algebra to the maps from it to
the cycles of the forms with coefficients in that algebra. -/
theorem spaceAt_toAnimated (v : (DGAlgebra k) _⦋0⦌) (a : PolynomialAlgebraCat k) :
    spaceAt (SSet.homOfVertex ((toAnimated k).app _ v).1) a =
      pointsSpace ((v : EnrichedFunctor SSet.{0}
        (SimplicialThickening (ULift.{0} (Fin 1))) (SemifreeObj k)).obj ⟨⟨0⟩⟩).1 a := by
  show spaceAt (SSet.homOfVertex ((toPresheaves k).app _ v)) a = _
  rw [toPresheaves_vertex]
  rfl

/-- Over every ground ring the value of the animated algebra of `S` at a polynomial algebra is the
space of maps from that polynomial algebra to `S` in the simplicial category of semifree
algebras. -/
theorem nonempty_spaceAt_iso_maps (S : {R : CommDGAlgCat.{0} k // IsSemifree R})
    (a : PolynomialAlgebraCat k) :
    Nonempty (spaceAt (SSet.homOfVertex ((toAnimated k).app _ (algebraVertex S)).1) a ≅
      SimplicialCategory.sHom ((polynomialInclusion k).obj a) (S : SemifreeObj k)) := by
  rw [spaceAt_toAnimated]
  refine ⟨NatIso.ofComponents (fun d => (Equiv.ofBijective _
    (bijective_simplexOfPoint (S := S) a d)).toIso) fun {d d'} θ => ?_⟩
  ext g
  exact (map_simplexOfPoint θ g).symm

/-- The edge of a map `F` of semifree algebras acts on the animated algebras by `F`: on components
of points in one variable it takes the class of a cycle `a` to the class of `F a`. -/
theorem piZeroChain_toAnimated_algebraEdge {R S : {R : CommDGAlgCat.{0} k // IsSemifree R}}
    (F : R.1 ⟶ S.1) (a : zeroCycles R.1) :
    ((animatedAlgebras.piZeroChain ((toAnimated k).app _ (algebraEdge F).edge)).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom
        (piZeroClass (algebraEdge F).edge (0 : Fin 2) a) =
      piZeroClass (algebraEdge F).edge (1 : Fin 2) (zeroCyclesMap F a) := by
  have h := piZeroChain_map_piZeroClass (algebraEdge F).edge (i := (0 : Fin 2)) (j := 1)
    (Fin.zero_le 1) a
  rw [simplexMap_algebraEdge] at h
  exact h

/-- At `n` variables the simplices are the `n`-tuples of degree-zero cycles. -/
theorem nonempty_simplices_equiv (n : ℕ) (l : SimplexCategoryᵒᵖ) :
    Nonempty ((pointsSpace R (⟨n⟩ : PolynomialAlgebraCat k)).obj l ≃
      (Fin n → zeroCycles (CommDGAlgCat.tensor R ((polynomialForms k).obj l)))) :=
  ⟨{ toFun := fun g i => (show MvPolynomial (Fin n) k →ₐ[k] (cycleAlgebra R).obj l from g) (X i)
     invFun := fun z => (aeval z : MvPolynomial (Fin n) k →ₐ[k] (cycleAlgebra R).obj l)
     left_inv := fun g => algHom_ext fun i => by simp
     right_inv := fun z => funext fun i => aeval_X z i }⟩

/-- The cycle `a ⊗ 1` of a degree-zero cycle `a`. -/
noncomputable def const (l : SimplexCategoryᵒᵖ) (a : zeroCycles R) : (cycleAlgebra R).obj l :=
  zeroCyclesMap ((constIncl R).app l) a

theorem val_const (l : SimplexCategoryᵒᵖ) (a : zeroCycles R) :
    (const l a).1 = tm (B := (polynomialForms k).obj l) a.1 1 :=
  rfl

theorem val_map {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (z : (cycleAlgebra R).obj l) :
    (((cycleAlgebra R).map f).hom z).1 =
      tensorMapLinear (𝟙 R) ((polynomialForms k).map f) z.1 :=
  rfl

/-- A boundary in degree zero is joined to zero by an edge. -/
theorem exists_edge_of_boundary {e : R.obj.carrier} (he : e ∈ R.obj.deg 1) :
    ∃ z : (cycleAlgebra R).obj (op ⦋1⦌),
      ((cycleAlgebra R).map (SimplexCategory.δ (1 : Fin 2)).op).hom z = 0 ∧
        ((cycleAlgebra R).map (SimplexCategory.δ (0 : Fin 2)).op).hom z =
          const (op ⦋0⦌) ⟨R.obj.d e, by simpa using R.obj.d_mem he, R.obj.d_d e⟩ := by
  let t : PolynomialForm k 1 := algebraMap (MvPolynomial (Fin 1) k) _ (X 0)
  have ht : t ∈ PolynomialForm.deg k 1 0 := by
    rw [show (0 : ℤ) = -((0 : ℕ) : ℤ) by simp, PolynomialForm.deg_neg, PolynomialForm.form,
      Submodule.restrictScalars_mem]
    exact Submodule.algebraMap_mem _
  have hdt : PolynomialForm.dt 0 ∈ PolynomialForm.deg k 1 (-1) := by
    simpa [PolynomialForm.dt_eq_d, t] using PolynomialForm.d_mem_deg ht
  have hx : R.obj.d e ∈ R.obj.deg 0 := by simpa using R.obj.d_mem he
  refine ⟨⟨tm (B := (polynomialForms k).obj (op ⦋1⦌)) (R.obj.d e) t -
      tm (B := (polynomialForms k).obj (op ⦋1⦌)) e (PolynomialForm.dt 0), ?_, ?_⟩, ?_, ?_⟩
  · have h₁ := tm_mem (B := (polynomialForms k).obj (op ⦋1⦌)) hx ht
    have h₂ := tm_mem (B := (polynomialForms k).obj (op ⦋1⦌)) he hdt
    rw [add_zero] at h₁
    rw [add_neg_cancel] at h₂
    exact (tensorDeg R ((polynomialForms k).obj (op ⦋1⦌)) 0).sub_mem h₁ h₂
  · show tensorD R _ (_ - _) = 0
    erw [map_sub, tensorD_tm _ hx, tensorD_tm _ he, R.obj.d_d]
    show tm (B := (polynomialForms k).obj (op ⦋1⦌)) (0 : R.obj.carrier) t +
        ((0 : ℤ).negOnePow : ℤ) • tm (R.obj.d e) (PolynomialForm.d t) -
      (tm (R.obj.d e) (PolynomialForm.dt 0) +
        ((1 : ℤ).negOnePow : ℤ) • tm e (PolynomialForm.d (PolynomialForm.dt 0))) = 0
    rw [PolynomialForm.d_dt, ← PolynomialForm.dt_eq_d]
    erw [zero_tm, tm_zero]
    simp
  all_goals
    apply Subtype.ext
    refine (val_map _ _).trans ?_
    erw [map_sub, tensorMapLinear_tm, tensorMapLinear_tm]
  · show tm (B := (polynomialForms k).obj (op ⦋0⦌)) (R.obj.d e)
          (PolynomialForm.pullback (k := k) (SimplexCategory.δ (1 : Fin 2)).toOrderHom t) -
        tm (B := (polynomialForms k).obj (op ⦋0⦌)) e
          (PolynomialForm.pullback (k := k) (SimplexCategory.δ (1 : Fin 2)).toOrderHom
          (PolynomialForm.dt 0)) = 0
    rw [PolynomialForm.pullback_dt, PolynomialForm.pullback_algebraMap,
      show PolynomialForm.coordinateMap (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        (X 0 : MvPolynomial (Fin 1) k) = 0 by
        rw [PolynomialForm.coordinateMap, aeval_X]
        refine Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.1 hj).2 ?_
        fin_cases j; decide]
    simp only [map_zero]
    erw [tm_zero, tm_zero]
    exact sub_zero _
  · rw [val_const]
    show tm (B := (polynomialForms k).obj (op ⦋0⦌)) (R.obj.d e)
          (PolynomialForm.pullback (k := k) (SimplexCategory.δ (0 : Fin 2)).toOrderHom t) -
        tm (B := (polynomialForms k).obj (op ⦋0⦌)) e
          (PolynomialForm.pullback (k := k) (SimplexCategory.δ (0 : Fin 2)).toOrderHom
          (PolynomialForm.dt 0)) = _
    rw [PolynomialForm.pullback_dt, PolynomialForm.pullback_algebraMap,
      show PolynomialForm.coordinateMap (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        (X 0 : MvPolynomial (Fin 1) k) = 1 by
        rw [PolynomialForm.coordinateMap, aeval_X,
          Finset.filter_true_of_mem (fun j _ => by fin_cases j; decide)]
        exact PolynomialForm.sum_vertexCoordinate]
    erw [PolynomialForm.d_algebraMap, PolynomialForm.gradient_one, map_zero, tm_zero, sub_zero,
      map_one]
    rfl

theorem d_point (x : PolynomialForm k 0) : PolynomialForm.d x = 0 := by
  induction x using PolynomialForm.induction' with
  | hmap p => rw [PolynomialForm.d_algebraMap, Subsingleton.elim (PolynomialForm.gradient p) 0,
      map_zero]
  | hdt i => exact i.elim0
  | hmul a b ha hb => rw [PolynomialForm.d_mul, ha, hb, zero_mul, mul_zero, add_zero]
  | hadd a b ha hb => rw [map_add, ha, hb, add_zero]

/-- An algebra without differential has, over a ring containing the rationals, no edge between
different points. -/
theorem faces_eq_of_d_eq_zero [Algebra ℚ k] (hR : R.obj.d = 0)
    (z : (cycleAlgebra R).obj (op ⦋1⦌)) :
    ((cycleAlgebra R).map (SimplexCategory.δ (1 : Fin 2)).op).hom z =
      ((cycleAlgebra R).map (SimplexCategory.δ (0 : Fin 2)).op).hom z := by
  let B := (polynomialForms k).obj (op ⦋1⦌)
  let σ := GradedTensorProduct.of k R.obj.deg B.obj.deg
  have hz : PolynomialForm.tensorD (degreeSign R) R.obj.d (σ.symm z.1) = 0 :=
    σ.injective ((show _ = tensorD R B z.1 from rfl).trans (z.2.2.trans (map_zero σ).symm))
  have hp : ∀ a, degreeSign R (degreeSign R a) = a := fun a => by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | @homogeneous i a =>
      rw [degreeSign_apply a.2, map_zsmul, degreeSign_apply a.2, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul]
  obtain ⟨a, y, -, h⟩ := PolynomialForm.exists_cycle_add_boundary hp
    (fun a => by simp [hR]) (fun a => by simp [hR]) hz
  have h' : z.1 = tm (B := B) a 1 + tensorD R B (σ y) := by
    refine (σ.apply_symm_apply z.1).symm.trans ((congrArg σ h).trans ?_)
    erw [map_add]
    exact congrArg₂ (· + ·) rfl ((congrArg (tensorD R B) rfl).symm.trans (congrArg σ
      (congrArg (PolynomialForm.tensorD (degreeSign R) R.obj.d) (σ.symm_apply_apply y)))).symm
  have key : ∀ f : op ⦋1⦌ ⟶ op ⦋0⦌, tensorMapLinear (𝟙 R) ((polynomialForms k).map f) z.1 =
      tm (B := (polynomialForms k).obj (op ⦋0⦌)) a 1 := fun f => by
    rw [h', map_add, tensorMapLinear_tm, tensorMapLinear_d, map_one]
    refine add_eq_left.2 ?_
    generalize tensorMapLinear (𝟙 R) ((polynomialForms k).map f) (σ y) = w
    induction w using tensor_induction with
    | h0 => rw [map_zero]
    | hadd x y hx hy => rw [map_add, hx, hy, add_zero]
    | h i j a b ha hb =>
      rw [tensorD_tm b ha, hR,
        show ((polynomialForms k).obj (op ⦋0⦌)).obj.d b = 0 from d_point b]
      simp [zero_tm, tm_zero]
  exact Subtype.ext (by rw [val_map, val_map, key, key])

/-- The value of a form with coefficients at the point. -/
noncomputable def value :
    TensorCarrier R ((polynomialForms k).obj (op ⦋0⦌)) →ₗ[k] R.obj.carrier :=
  (TensorProduct.rid k R.obj.carrier).toLinearMap ∘ₗ
    LinearMap.lTensor R.obj.carrier (PolynomialForm.vertexValue (m := 0) 0).toLinearMap ∘ₗ
      (GradedTensorProduct.of k R.obj.deg
        ((polynomialForms k).obj (op ⦋0⦌)).obj.deg).symm.toLinearMap

theorem value_tm_one (a : R.obj.carrier) :
    value (tm (B := (polynomialForms k).obj (op ⦋0⦌)) a 1) = a :=
  (congrArg (· • a) (map_one (PolynomialForm.vertexValue (k := k) (m := 0) 0))).trans (one_smul k a)

/-- Different cycles of `R` are different points. -/
theorem const_injective : Function.Injective (const (R := R) (op ⦋0⦌)) := fun a b h =>
  Subtype.ext (((value_tm_one a.1).symm.trans
    (congrArg (fun x : (cycleAlgebra R).obj (op ⦋0⦌) => value x.1) h)).trans (value_tm_one b.1))

/-- The forms on the point: the ground ring. -/
noncomputable def point (k : Type) [CommRing k] : CommDGAlgCat.{0} k :=
  (polynomialForms k).obj (op ⦋0⦌)

/-- The ground ring is semifree, on no generators. -/
theorem isSemifree_point : IsSemifree (point k) := by
  classical
  let ι := Fin 0
  have : Subsingleton {e : ι →₀ ℕ // ∀ i, Odd ((fun _ : ι => 0) i) → e i ≤ 1} := inferInstance
  let f : PolynomialForm k 0 →ₐ[k] k := PolynomialForm.vertexValue 0
  have hb : ∀ x : PolynomialForm k 0, algebraMap k _ (f x) = x := fun x => by
    induction x using PolynomialForm.induction' with
    | hmap p =>
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) p
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
      rfl
    | hdt i => exact i.elim0
    | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  let φ : PolynomialForm k 0 ≃ₗ[k] k :=
    { f.toLinearMap with
      invFun := algebraMap k _
      left_inv := hb
      right_inv := fun c => f.commutes c }
  let : Unique {e : ι →₀ ℕ // ∀ i, Odd ((fun _ : ι => 0) i) → e i ≤ 1} :=
    uniqueOfSubsingleton ⟨0, fun i => i.elim0⟩
  refine ⟨ι, inferInstance, fun i => i.elim0, fun _ => 0, fun i => i.elim0, fun i => i.elim0,
    (Module.Basis.singleton _ k).map φ.symm, fun e => ?_⟩
  erw [Module.Basis.map_apply]
  rw [Module.Basis.singleton_apply, Subsingleton.elim e default]
  show algebraMap k (PolynomialForm k 0) 1 = _
  rw [map_one, orderedMonomial, Subsingleton.elim (default : {e : ι →₀ ℕ // _}).1 0]
  simp
  rfl

/-- In the animated algebra of the ground ring no edge joins zero to one. -/
theorem no_edge_zero_one (k : Type) [CommRing k] [Algebra ℚ k] [Nontrivial k]
    (z : (cycleAlgebra ((polynomialForms k).obj (op ⦋0⦌))).obj (op ⦋1⦌))
    (h₀ : ((cycleAlgebra ((polynomialForms k).obj (op ⦋0⦌))).map
      (SimplexCategory.δ (1 : Fin 2)).op).hom z = 0) :
    ((cycleAlgebra ((polynomialForms k).obj (op ⦋0⦌))).map
      (SimplexCategory.δ (0 : Fin 2)).op).hom z ≠ 1 := fun h₁ => by
  have hd : (point k).obj.d = 0 := LinearMap.ext fun x => d_point x
  have h := congrArg (fun x : (cycleAlgebra (point k)).obj (op ⦋0⦌) => value x.1)
    (h₀.symm.trans ((faces_eq_of_d_eq_zero hd z).trans h₁))
  have h' : (0 : PolynomialForm k 0) = 1 :=
    (map_zero (value (R := point k))).symm.trans (h.trans (value_tm_one (R := point k) 1))
  exact zero_ne_one (α := k) ((map_zero _).symm.trans
    ((congrArg (PolynomialForm.vertexValue (k := k) (m := 0) 0) h').trans (map_one _)))

/-- The ground ring is a vertex of `DGAlgebra k`, and over a nontrivial `ℚ`-algebra its animated
algebra has two points in one variable, the maps to zero and to one, that no edge joins. -/
theorem exists_points_not_joined (k : Type) [CommRing k] [Algebra ℚ k] [Nontrivial k] :
    ∃ v : (DGAlgebra k) _⦋0⦌,
      ∃ a b : (spaceAt (SSet.homOfVertex ((toAnimated k).app _ v).1)
          (⟨1⟩ : PolynomialAlgebraCat k)) _⦋0⦌,
        ∀ e : (spaceAt (SSet.homOfVertex ((toAnimated k).app _ v).1)
            (⟨1⟩ : PolynomialAlgebraCat k)) _⦋1⦌,
          (spaceAt (SSet.homOfVertex ((toAnimated k).app _ v).1)
              (⟨1⟩ : PolynomialAlgebraCat k)).map (SimplexCategory.δ (1 : Fin 2)).op e = a →
            (spaceAt (SSet.homOfVertex ((toAnimated k).app _ v).1)
              (⟨1⟩ : PolynomialAlgebraCat k)).map (SimplexCategory.δ (0 : Fin 2)).op e ≠ b := by
  let x : SemifreeObj k := ⟨point k, isSemifree_point⟩
  let v : (DGAlgebra k) _⦋0⦌ :=
    (CoherentNerve.ofNerve (SemifreeObj k)).app (op ⦋0⦌) (ComposableArrows.mk₀ x)
  refine ⟨v, ?_⟩
  rw [spaceAt_toAnimated v]
  refine ⟨(aeval (fun _ => 0) : MvPolynomial (Fin 1) k →ₐ[k]
      (cycleAlgebra (point k)).obj (op ⦋0⦌)),
    (aeval (fun _ => 1) : MvPolynomial (Fin 1) k →ₐ[k]
      (cycleAlgebra (point k)).obj (op ⦋0⦌)), fun e h₀ h₁ => ?_⟩
  have ev : ∀ f g : MvPolynomial (Fin 1) k →ₐ[k] (cycleAlgebra (point k)).obj (op ⦋0⦌),
      f = g → f (X 0) = g (X 0) := fun f g h => by rw [h]
  exact no_edge_zero_one k
    ((show MvPolynomial (Fin 1) k →ₐ[k] (cycleAlgebra (point k)).obj (op ⦋1⦌) from e) (X 0))
    ((ev _ _ h₀).trans (aeval_X _ 0)) ((ev _ _ h₁).trans (aeval_X _ 0))

/-- A free generator is not zero. -/
theorem gen_ne_zero [Nontrivial k] (G : FreeGenerators R) (i : G.Index) : G.gen i ≠ 0 := by
  let _ := G.order
  have hb := G.basis_eq ⟨Finsupp.single i 1, fun j _ => by
    rw [Finsupp.single_apply]; split_ifs <;> simp⟩
  rw [orderedMonomial, Finsupp.support_single _ one_ne_zero] at hb
  exact fun h => G.basis.ne_zero _ (hb.trans (by simpa using h))

/-- In the algebra on generators `x` of degree zero and `e` of degree one with `de = x` the points
`0` and `x` differ and an edge joins them. -/
theorem exists_points_joined (k : Type) [CommRing k] [Algebra ℚ k] [Nontrivial k] :
    ∃ v : (DGAlgebra k) _⦋0⦌,
      ∃ e : (spaceAt (SSet.homOfVertex ((toAnimated k).app _ v).1)
          (⟨1⟩ : PolynomialAlgebraCat k)) _⦋1⦌,
        (spaceAt (SSet.homOfVertex ((toAnimated k).app _ v).1)
            (⟨1⟩ : PolynomialAlgebraCat k)).map (SimplexCategory.δ (1 : Fin 2)).op e ≠
          (spaceAt (SSet.homOfVertex ((toAnimated k).app _ v).1)
            (⟨1⟩ : PolynomialAlgebraCat k)).map (SimplexCategory.δ (0 : Fin 2)).op e := by
  let l : List (MvPolynomial (Fin 1) k) := [X 0]
  let S : {R : CommDGAlgCat.{0} k // IsSemifree R} := ⟨koszul l, isSemifree_koszul l⟩
  refine ⟨algebraVertex S, ?_⟩
  rw [spaceAt_toAnimated (algebraVertex S)]
  obtain ⟨z, h₀, h₁⟩ := exists_edge_of_boundary (R := koszul l)
    ((koszulCells l).gen_mem ⟨Sum.inr (0 : Fin 1)⟩)
  refine ⟨(aeval fun _ => z : MvPolynomial (Fin 1) k →ₐ[k] (cycleAlgebra (koszul l)).obj (op ⦋1⦌)),
    fun h => ?_⟩
  have h' := AlgHom.congr_fun (show ((cycleAlgebra (koszul l)).map _).hom.comp (aeval fun _ => z) =
    ((cycleAlgebra (koszul l)).map _).hom.comp (aeval fun _ => z) from h) (X 0)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, h₀, h₁] at h'
  have hx := const_injective ((map_zero (zeroCyclesMap ((constIncl (koszul l)).app _))).trans h')
  have hx' : (koszulPoint l (X 0)).1 = 0 :=
    (d_koszulGen l (0 : Fin 1)).symm.trans (congrArg Subtype.val hx).symm
  rw [koszulPoint_X] at hx'
  exact gen_ne_zero (koszulGenerators l) ⟨Sum.inl 0⟩ hx'

end DerivedGeometry.ComparisonSanity
