import Canon.AlgebraicTopology.Chromatic.UniversallyFlat
import Canon.AlgebraicTopology.GeneralizedCohomology.Basic.Sanity
import Canon.AlgebraicTopology.GeneralizedCohomology.EilenbergSteenrod.Sanity
import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.EuclideanSpheres

/-!
# Tests for universally flat maps of spaces

* The degree is determined, unless `A⁰(Y)` is zero (`rank_unique`).
* The projection of `d` copies of a space to the space is universally flat of degree `d`
  (`isUniversallyFlatOfDegree_fold`); for infinitely many copies it is not finite flat.
* The inclusion of a point in the line is universally flat of degree `1`: the fibres are the
  homotopy fibres (`isUniversallyFlatOfDegree_zero_real`).
* In integral singular cohomology the map of the circle to the point is not finite flat.

The examples use a criterion of the kind of Leray and Hirsch: `f` is universally flat if some
classes of `A⁰(X)` are a basis of `A*(X)` over `A*(Y)` and restrict to such a basis on every homotopy
fibre (`isUniversallyFlatOfDegree_of_basis`).
-/

namespace ComplementaryLemmas.UniversalFlatness

universe u

open CategoryTheory Opposite TensorProduct unitInterval

open TopPair (incl)

noncomputable section

/-! ### The criterion -/

/-- A square of rings `R ⟶ S`, `R' ⟶ S'` is a pushout if a basis of `S` over `R` goes to a basis of
`S'` over `R'`. -/
theorem isPushout_of_basis {R S R' S' ι : Type*} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S'] [Algebra R S']
    [IsScalarTower R S S'] [IsScalarTower R R' S'] (B : Module.Basis ι R S)
    (C : Module.Basis ι R' S') (h : ∀ i, algebraMap S S' (B i) = C i) :
    Algebra.IsPushout R S R' S' := by
  refine (Algebra.IsPushout.comm R R' S S').1 ⟨?_⟩
  refine IsBaseChange.of_equiv ((B.baseChange R').equiv C (Equiv.refl ι)) fun x => ?_
  have e : (((B.baseChange R').equiv C (Equiv.refl ι)).toLinearMap.restrictScalars R) ∘ₗ
      (TensorProduct.mk R R' S 1) = (IsScalarTower.toAlgHom R S S').toLinearMap :=
    B.ext fun i => by
      change (B.baseChange R').equiv C (Equiv.refl ι) (1 ⊗ₜ B i) = _
      rw [← Module.Basis.baseChange_apply, Module.Basis.equiv_apply]
      exact (h i).symm
  exact congrArg (fun q => q x) e

variable (A : MultiplicativeCohomologyTheory.{u}) {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The map `f* : Aⁿ(Y) ⟶ Aⁿ(X)`. -/
abbrev res (n : ℤ) : A.H n Y →+ A.H n X := ((incl.op ⋙ A.A n).map f.op).hom

/-- The comparison map on a pure tensor. -/
theorem comparison_tmul (n : ℤ) (a : A.H 0 X) (y : A.H n Y) :
    letI := (A.pullback f).toAlgebra
    letI := degreeModule A n Y
    comparison A f n (a ⊗ₜ y) = A.mul X (zero_add n) a (res A f n y) :=
  rfl

/-- The degree is determined: a map is not finite flat of two different ranks, unless `A⁰(Y)` is
zero. -/
theorem rank_unique [Nontrivial (A.H 0 Y)] {d e : ℕ} (hd : IsFiniteFlatOfRank A f d)
    (he : IsFiniteFlatOfRank A f e) : d = e := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum (A.H 0 Y)))
  exact_mod_cast (hd.2 p).symm.trans (he.2 p)

/-- If every class of `A⁰(X)` is a sum `∑ bᵢ · f*(yᵢ)` in one way, then the `bᵢ` are a basis of
`A⁰(X)` over `A⁰(Y)`. -/
theorem exists_basis {ι : Type*} [Fintype ι] (b : ι → A.H 0 X)
    (h : Function.Bijective fun y : ι → A.H 0 Y =>
      ∑ i, A.mul X (zero_add 0) (b i) (res A f 0 (y i))) :
    letI := (A.pullback f).toAlgebra
    ∃ B : Module.Basis ι (A.H 0 Y) (A.H 0 X), ⇑B = b := by
  let _ := (A.pullback f).toAlgebra
  have hb : Function.Bijective (Fintype.linearCombination (A.H 0 Y) b) := by
    convert h using 1
    funext y
    rw [Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, _root_.mul_comm]
    rfl
  refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ hb).symm, funext fun i => ?_⟩
  classical
  rw [Module.Basis.coe_ofEquivFun]
  simp [Fintype.linearCombination_apply, Pi.single_apply]

/-- If every class of `A*(X)` is a sum `∑ bᵢ · f*(yᵢ)` in one way, for classes `b₁, …, b_d` of
degree `0`, then `f` is finite flat of rank `d`. -/
theorem isFiniteFlatOfRank_of_basis {ι : Type*} [Fintype ι] (b : ι → A.H 0 X)
    (h : ∀ n : ℤ, Function.Bijective fun y : ι → A.H n Y =>
      ∑ i, A.mul X (zero_add n) (b i) (res A f n (y i))) :
    IsFiniteFlatOfRank A f (Fintype.card ι) := by
  let _ := (A.pullback f).toAlgebra
  obtain ⟨B, rfl⟩ := exists_basis A f b (h 0)
  have : Module.Free (A.H 0 Y) (A.H 0 X) := Module.Free.of_basis B
  have : Module.Finite (A.H 0 Y) (A.H 0 X) := Module.Finite.of_basis B
  refine ⟨⟨inferInstance, inferInstance, fun n => ?_⟩, fun p => ?_⟩
  · let _ := degreeModule A n Y
    classical
    let E := (TensorProduct.equivFinsuppOfBasisLeft (N := A.H n Y) B).trans
      (Finsupp.linearEquivFunOnFinite (A.H 0 Y) (A.H n Y) ι)
    refine (E.symm.bijective.of_comp_iff _).1 ?_
    convert h n using 1
    funext y
    change comparison A f n ((TensorProduct.equivFinsuppOfBasisLeft B).symm
      ((Finsupp.linearEquivFunOnFinite (A.H 0 Y) (A.H n Y) ι).symm y)) = _
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype _ _ (by simp),
      map_sum]
    rfl
  · have := p.nontrivial
    rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_eq_card_basis B]
    rfl

/-- Homotopic maps induce the same map in cohomology. -/
theorem res_congr {f g : X ⟶ Y} (H : ContinuousMap.Homotopy f.hom g.hom) (n : ℤ) :
    res A f n = res A g n :=
  congrArg AddCommGrpCat.Hom.hom (A.homotopy n (g₀ := incl.map f) (g₁ := incl.map g)
    ⟨{ fst := H, snd := ContinuousMap.Homotopy.refl _, w := by ext q; exact PEmpty.elim q.1 }⟩)

/-- The homotopy fibre over `y` is mapped to `Y` by a map homotopic to the constant one. -/
def fiberHomotopy (y : Y) : ContinuousMap.Homotopy
    (toPoint (TopCat.of (f.hom.HomotopyFiberOver y)) ≫ ofPoint y).hom (fiberMap f y ≫ f).hom where
  toFun p := p.2.1.1 p.1
  map_zero_left p := p.2.1
  map_one_left p := p.2.2

/-- Functoriality. -/
theorem res_comp {Z : TopCat.{u}} (g : Y ⟶ Z) (n : ℤ) (z : A.H n Z) :
    res A (f ≫ g) n z = res A f n (res A g n z) :=
  congrArg (fun q => q.hom z) ((incl.op ⋙ A.A n).map_comp g.op f.op)

/-- Functoriality: the identity. -/
theorem res_id (n : ℤ) (x : A.H n X) : res A (𝟙 X) n x = x :=
  congrArg (fun q => q.hom x) ((incl.op ⋙ A.A n).map_id (op X))

/-- The square of the homotopy fibre commutes in cohomology. -/
theorem res_fiberMap (y : Y) (n : ℤ) (a : A.H n Y) :
    res A (fiberMap f y) n (res A f n a) =
      res A (toPoint _) n (res A (ofPoint y) n a) := by
  rw [← res_comp, ← res_comp, res_congr A (fiberHomotopy f y)]

/-- If classes `b₁, …, b_d` of `A⁰(X)` are a basis of `A*(X)` over `A*(Y)` and restrict to a basis
of `A*(X_y)` over `A*(y)` for every homotopy fibre `X_y`, then `f` is universally flat of degree
`d`. -/
theorem isUniversallyFlatOfDegree_of_basis {ι : Type*} [Fintype ι] (b : ι → A.H 0 X)
    (h : ∀ n : ℤ, Function.Bijective fun y : ι → A.H n Y =>
      ∑ i, A.mul X (zero_add n) (b i) (res A f n (y i)))
    (h' : ∀ (y : Y) (n : ℤ), Function.Bijective fun c : ι → A.H n (TopCat.of PUnit) =>
      ∑ i, A.mul _ (zero_add n) (res A (fiberMap f y) 0 (b i)) (res A (toPoint _) n (c i))) :
    IsUniversallyFlatOfDegree A f (Fintype.card ι) := by
  have hf := isFiniteFlatOfRank_of_basis A f b h
  refine ⟨⟨hf.1, fun y => ⟨?_, (isFiniteFlatOfRank_of_basis A (toPoint _) _ (h' y)).1⟩⟩, hf⟩
  let _ := (A.pullback f).toAlgebra
  let _ := (A.pullback (ofPoint y)).toAlgebra
  let _ := (A.pullback (fiberMap f y)).toAlgebra
  let _ := (A.pullback (toPoint (TopCat.of (f.hom.HomotopyFiberOver y)))).toAlgebra
  let _ := ((A.pullback (fiberMap f y)).comp (A.pullback f)).toAlgebra
  have : IsScalarTower (A.H 0 Y) (A.H 0 X) (A.H 0 (TopCat.of (f.hom.HomotopyFiberOver y))) :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower (A.H 0 Y) (A.H 0 (TopCat.of PUnit))
      (A.H 0 (TopCat.of (f.hom.HomotopyFiberOver y))) :=
    .of_algebraMap_eq' (RingHom.ext (res_fiberMap A f y 0))
  refine CommRingCat.isPushout_iff_isPushout.2 ?_
  obtain ⟨B, hB⟩ := exists_basis A f b (h 0)
  obtain ⟨C, hC⟩ := exists_basis A (toPoint _) _ (h' y 0)
  exact isPushout_of_basis B C fun i => by rw [hB, hC]; rfl

/-! ### Disjoint unions -/

/-- The cohomology of a disjoint union is the product. -/
theorem bijective_res_sigma (n : ℤ) {ι : Type u} (S : ι → TopCat.{u}) :
    Function.Bijective fun a : A.H n (TopCat.of (Σ i, S i)) =>
      fun i => res A (TopCat.sigmaι.{u, u} S i) n a :=
  A.additive n ι S

/-- The map `f*` respects the action of `A⁰`. -/
theorem res_mul (n : ℤ) (a : A.H 0 Y) (y : A.H n Y) :
    res A f n (A.mul Y (zero_add n) a y) = A.mul X (zero_add n) (res A f 0 a) (res A f n y) :=
  A.map_mul f (zero_add n) a y

/-- There is a class in `A⁰` that is `1` on the `i`-th summand and `0` on the others. -/
theorem exists_indicator {ι : Type u} [DecidableEq ι] (S : ι → TopCat.{u}) (i : ι) :
    ∃ e : A.H 0 (TopCat.of (Σ i, S i)), ∀ j, res A (TopCat.sigmaι.{u, u} S j) 0 e =
      if j = i then A.one (S j) else 0 := by
  obtain ⟨e, he⟩ := (bijective_res_sigma A 0 S).2 fun j => if j = i then A.one (S j) else 0
  exact ⟨e, congrFun he⟩

/-- A homotopy equivalence induces bijections. -/
theorem bijective_res {P Q : TopCat.{u}} (k : P ⟶ Q) (r : Q ⟶ P)
    (h : ContinuousMap.Homotopy (k ≫ r).hom (𝟙 P : P ⟶ P).hom)
    (h' : ContinuousMap.Homotopy (r ≫ k).hom (𝟙 Q : Q ⟶ Q).hom) (n : ℤ) :
    Function.Bijective (res A k n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨res A r n, fun x => ?_, fun x => ?_⟩
  · rw [← res_comp, res_congr A h', res_id]
  · rw [← res_comp, res_congr A h, res_id]

/-- If every summand maps to `Y` by a map that induces bijections, the classes `eᵢ` that are `1` on
the `i`-th summand and `0` on the others are a basis of the cohomology of the disjoint union. -/
theorem bijective_of_sigma {ι : Type u} [Fintype ι] [DecidableEq ι] (S : ι → TopCat.{u})
    (g : TopCat.of (Σ i, S i) ⟶ Y)
    (hg : ∀ i n, Function.Bijective (res A (TopCat.sigmaι.{u, u} S i ≫ g) n))
    (e : ι → A.H 0 (TopCat.of (Σ i, S i)))
    (he : ∀ i j, res A (TopCat.sigmaι.{u, u} S j) 0 (e i) = if j = i then A.one (S j) else 0)
    (n : ℤ) :
    Function.Bijective fun y : ι → A.H n Y =>
      ∑ i, A.mul _ (zero_add n) (e i) (res A g n (y i)) := by
  refine ((bijective_res_sigma A n S).of_comp_iff' _).1 ?_
  have hpi : Function.Bijective fun (y : ι → A.H n Y) (i : ι) =>
      res A (TopCat.sigmaι.{u, u} S i ≫ g) n (y i) :=
    Function.Bijective.piMap fun i => hg i n
  convert hpi using 1
  funext y j
  change res A (TopCat.sigmaι.{u, u} S j) n
    (∑ i, A.mul _ (zero_add n) (e i) (res A g n (y i))) = _
  rw [map_sum, Finset.sum_eq_single j]
  · rw [res_mul, he, if_pos rfl, res_comp]
    exact A.one_mul _ _ _
  · intro i _ hij
    rw [res_mul, he, if_neg hij.symm, map_zero]
    rfl
  · exact fun h => absurd (Finset.mem_univ j) h

section Copies

variable (Y) (ι : Type u)

/-- The projection to `Y` of copies of `Y`, one for each element of `ι`. -/
abbrev fold : TopCat.of (Σ _ : ι, Y) ⟶ Y :=
  TopCat.ofHom ⟨fun p => p.2, continuous_sigma fun _ => continuous_id⟩

/-- The constant paths in the homotopy fibre of the projection, one for each copy. -/
abbrev constFiber (y : Y) : TopCat.of (Σ _ : ι, TopCat.of PUnit.{u + 1}) ⟶
    TopCat.of ((fold Y ι).hom.HomotopyFiberOver y) :=
  TopCat.ofHom ⟨fun p => ⟨(ContinuousMap.const I y, ⟨p.1, y⟩), rfl, rfl⟩,
    continuous_of_discreteTopology⟩

/-- The copy in which a path ends. -/
abbrev sheet (y : Y) : TopCat.of ((fold Y ι).hom.HomotopyFiberOver y) ⟶
    TopCat.of (Σ _ : ι, TopCat.of PUnit.{u + 1}) :=
  TopCat.ofHom (ContinuousMap.comp ⟨fun q : Σ _ : ι, Y => ⟨q.1, PUnit.unit⟩,
    continuous_sigma fun i => continuous_const (y := (⟨i, PUnit.unit⟩ : Σ _ : ι, PUnit))⟩
      ⟨fun p => p.1.2, by fun_prop⟩)

/-- A map to the copies of `Y` is continuous if the number of the copy and the point of `Y` depend
continuously on the argument. -/
theorem continuous_sigma_mk_prod {Z : Type*} [TopologicalSpace Z] {g : Z → Σ _ : ι, Y} {h : Z → Y}
    (hg : Continuous g) (hh : Continuous h) :
    Continuous fun z => (⟨(g z).1, h z⟩ : Σ _ : ι, Y) := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have h₁ : Continuous fun q : ι × Y => (⟨q.1, q.2⟩ : Σ _ : ι, Y) :=
    continuous_prod_of_discrete_left.2 fun i => by
      exact @continuous_sigmaMk ι (fun _ => Y) _ i
  have h₂ : Continuous fun q : Σ _ : ι, Y => q.1 := continuous_sigma fun i => continuous_const
  exact h₁.comp ((h₂.comp hg).prodMk hh)

/-- Every path in the homotopy fibre contracts to the constant path at its start. -/
def contractFiber (y : Y) : ContinuousMap.Homotopy (sheet Y ι y ≫ constFiber Y ι y).hom
    (𝟙 (TopCat.of ((fold Y ι).hom.HomotopyFiberOver y)) :).hom where
  toFun p := ⟨(p.2.1.1.comp ⟨fun t => p.1 * t, by fun_prop⟩, ⟨p.2.1.2.1, p.2.1.1 p.1⟩),
    (congrArg p.2.1.1 (mul_zero _)).trans p.2.2.1, congrArg p.2.1.1 (mul_one _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun q : (I × (fold Y ι).hom.HomotopyFiberOver y) × I =>
        q.1.2.1.1 (q.1.1 * q.2)
      fun_prop
    · refine continuous_sigma_mk_prod Y ι (g := fun p : I × (fold Y ι).hom.HomotopyFiberOver y =>
        p.2.1.2) (by fun_prop) (by fun_prop)
  map_zero_left p := by
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) ?_)
    · change p.1.1 (0 * t) = y
      rw [zero_mul, p.2.1]
    · change (⟨p.1.2.1, p.1.1 0⟩ : Σ _ : ι, Y) = ⟨p.1.2.1, y⟩
      rw [p.2.1]
  map_one_left p := by
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) ?_)
    · exact congrArg p.1.1 (one_mul t)
    · exact congrArg (Sigma.mk p.1.2.1) p.2.2

/-- The projection of `d` copies of `Y` to `Y` is universally flat of degree `d`. -/
theorem isUniversallyFlatOfDegree_fold [Fintype ι] :
    IsUniversallyFlatOfDegree A (fold Y ι) (Fintype.card ι) := by
  classical
  choose e he using exists_indicator A fun _ : ι => Y
  refine isUniversallyFlatOfDegree_of_basis A (fold Y ι) e (bijective_of_sigma A _ _
    (fun i n => ?_) e he) fun y n => ?_
  · rw [show TopCat.sigmaι.{u, u} (fun _ : ι => Y) i ≫ fold Y ι = 𝟙 Y from rfl]
    exact Function.bijective_iff_has_inverse.2 ⟨id, res_id A n, res_id A n⟩
  · have hk := bijective_res A (constFiber Y ι y) (sheet Y ι y) (ContinuousMap.Homotopy.refl _)
      (contractFiber Y ι y) n
    refine (hk.of_comp_iff' _).1 ?_
    have h := bijective_of_sigma A (fun _ : ι => TopCat.of PUnit.{u + 1})
      (constFiber Y ι y ≫ toPoint _) (fun i n => ?_)
      (fun i => res A (constFiber Y ι y ≫ fiberMap (fold Y ι) y) 0 (e i)) (fun i j => ?_) n
    · convert h using 1
      funext c
      change res A (constFiber Y ι y) n (∑ i, A.mul _ (zero_add n) _ _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [res_mul, res_comp, res_comp]
    · exact Function.bijective_iff_has_inverse.2 ⟨id, res_id A n, res_id A n⟩
    · rw [← res_comp, show TopCat.sigmaι.{u, u} (fun _ : ι => TopCat.of PUnit.{u + 1}) j ≫
        constFiber Y ι y ≫ fiberMap (fold Y ι) y = ofPoint y ≫ TopCat.sigmaι.{u, u} (fun _ => Y) j
        from rfl, res_comp, he]
      split_ifs
      · exact A.map_one _
      · exact map_zero _

end Copies

/-! ### Degree one, and maps that are not flat -/

/-- A map is universally flat of degree `1` if it and the maps of its homotopy fibres to the point
induce bijections. -/
theorem isUniversallyFlatOfDegree_one (h : ∀ n, Function.Bijective (res A f n))
    (h' : ∀ y n, Function.Bijective
      (res A (toPoint (TopCat.of (f.hom.HomotopyFiberOver y))) n)) :
    IsUniversallyFlatOfDegree A f 1 := by
  refine isUniversallyFlatOfDegree_of_basis A f (ι := Unit) (fun _ => A.one X) (fun n => ?_)
    fun y n => ?_
  · convert (h n).comp (Equiv.funUnique Unit (A.H n Y)).bijective using 1
    funext y
    rw [Fintype.sum_unique]
    exact A.one_mul X (zero_add n) _
  · convert (h' y n).comp (Equiv.funUnique Unit (A.H n (TopCat.of PUnit))).bijective using 1
    funext c
    rw [Fintype.sum_unique]
    exact (congrArg (fun e => A.mul _ (zero_add n) e _) (A.map_one _)).trans
      (A.one_mul _ (zero_add n) _)

/-- The straight path from `y` to `0`, a point of the homotopy fibre of `0` in the line. -/
abbrev straight (y : ℝ) : TopCat.of PUnit.{1} ⟶
    TopCat.of ((ofPoint (Y := TopCat.of ℝ) (0 : ℝ)).hom.HomotopyFiberOver y) :=
  TopCat.ofHom (ContinuousMap.const _ ⟨(⟨fun t => (1 - (t : ℝ)) * y, by fun_prop⟩, PUnit.unit),
    (congrArg (· * y) (sub_zero (1 : ℝ))).trans (one_mul y),
    (congrArg (· * y) (sub_self (1 : ℝ))).trans (zero_mul y)⟩)

/-- Every path to `0` contracts to the straight one. -/
def straighten (y : ℝ) : ContinuousMap.Homotopy (toPoint _ ≫ straight y).hom
    (𝟙 (TopCat.of ((ofPoint (Y := TopCat.of ℝ) (0 : ℝ)).hom.HomotopyFiberOver y)) :).hom where
  toFun p := ⟨(⟨fun t => (1 - (p.1 : ℝ)) * ((1 - (t : ℝ)) * y) + p.1 * p.2.1.1 t, by fun_prop⟩,
      PUnit.unit), by
    change (1 - (p.1 : ℝ)) * ((1 - 0) * y) + p.1 * p.2.1.1 0 = y
    rw [p.2.2.1]
    ring, by
    change (1 - (p.1 : ℝ)) * ((1 - 1) * y) + p.1 * p.2.1.1 1 = 0
    rw [p.2.2.2]
    change (1 - (p.1 : ℝ)) * ((1 - 1) * y) + p.1 * 0 = 0
    ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
    exact ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun q : (I × (ofPoint (Y := TopCat.of ℝ) (0 : ℝ)).hom.HomotopyFiberOver y) ×
        I => (1 - (q.1.1 : ℝ)) * ((1 - (q.2 : ℝ)) * y) + q.1.1 * q.1.2.1.1 q.2
      fun_prop)
  map_zero_left x := by
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) rfl)
    change (1 - (0 : ℝ)) * ((1 - (t : ℝ)) * y) + 0 * x.1.1 t = (1 - t) * y
    ring
  map_one_left x := by
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) rfl)
    change (1 - (1 : ℝ)) * ((1 - (t : ℝ)) * y) + 1 * x.1.1 t = x.1.1 t
    ring

/-- The inclusion of the point `0` in the line is universally flat of degree `1`: its homotopy
fibres are contractible, also over the points other than `0`. -/
theorem isUniversallyFlatOfDegree_zero_real (B : MultiplicativeCohomologyTheory.{0}) :
    IsUniversallyFlatOfDegree B (ofPoint (Y := TopCat.of ℝ) (0 : ℝ)) 1 :=
  isUniversallyFlatOfDegree_one B _
    (bijective_res B _ (toPoint (TopCat.of ℝ)) (ContinuousMap.Homotopy.refl _)
      { toFun := fun p => (p.1 : ℝ) * p.2
        map_zero_left := fun x => zero_mul (x : ℝ)
        map_one_left := fun x => one_mul (x : ℝ) })
    fun y => bijective_res B _ (straight y) (straighten y) (ContinuousMap.Homotopy.refl _)

/-- Integral singular cohomology with the cup product. -/
abbrev singularInt : MultiplicativeCohomologyTheory.{0} :=
  CohomologyTheorySanity.ofRelative (TopPair.MultiplicativeCohomologyTheory.singular.{0} ℤ)

/-- `H⁰(pt; ℤ)` is not zero. -/
instance : Nontrivial (singularInt.H 0 (TopCat.of PUnit)) :=
  (SingularCohomology.coeffEquiv ℤ (ModuleCat.of ℤ ℤ)).toEquiv.nontrivial

/-- There is a map that is universally flat of degree `1` and not finite flat of rank `2`: one copy
of the point, in integral singular cohomology. -/
theorem exists_rank_one_not_two : ∃ (B : MultiplicativeCohomologyTheory.{0}) (X Y : TopCat.{0})
    (f : X ⟶ Y), IsUniversallyFlatOfDegree B f 1 ∧ ¬ IsFiniteFlatOfRank B f 2 :=
  have h := isUniversallyFlatOfDegree_fold singularInt (TopCat.of PUnit) PUnit.{1}
  ⟨_, _, _, _, h, fun h' => absurd (rank_unique _ _ h.2 h') (by decide)⟩

/-- There is a theory with non-zero `A⁰(pt)` for which the inclusion of `0` in the line is
universally flat. -/
theorem exists_isUniversallyFlat_zero_real : ∃ B : MultiplicativeCohomologyTheory.{0},
    Nontrivial (B.H 0 (TopCat.of PUnit)) ∧
      IsUniversallyFlat B (ofPoint (Y := TopCat.of ℝ) (0 : ℝ)) :=
  ⟨singularInt, inferInstance, (isUniversallyFlatOfDegree_zero_real _).1⟩

/-- The projection of infinitely many copies of `Y` to `Y` is not finite flat. -/
theorem not_isFiniteFlat_fold (ι : Type u) [Infinite ι] [Nontrivial (A.H 0 Y)] :
    ¬ IsFiniteFlat A (fold Y ι) := by
  rintro ⟨-, hfin, -⟩
  let _ := (A.pullback (fold Y ι)).toAlgebra
  obtain ⟨d, hd⟩ := Module.Finite.exists_nat_not_surjective (A.H 0 Y)
    (A.H 0 (TopCat.of (Σ _ : ι, Y)))
  let e : Fin d ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  let q : A.H 0 (TopCat.of (Σ _ : ι, Y)) →ₗ[A.H 0 Y] (Fin d → A.H 0 Y) := LinearMap.pi fun j =>
    { toFun := res A (TopCat.sigmaι.{u, u} (fun _ => Y) (e j)) 0
      map_add' := map_add _
      map_smul' := fun r x => by
        rw [Algebra.smul_def]
        refine (res_mul A _ 0 _ _).trans ?_
        exact congrArg (fun a => A.mul Y (zero_add 0) a _)
          ((res_comp A _ _ 0 r).symm.trans (res_id A 0 r)) }
  refine hd q fun y => ?_
  obtain ⟨x, hx⟩ := (bijective_res_sigma A 0 fun _ : ι => Y).2 fun i =>
    Function.extend e y 0 i
  exact ⟨x, funext fun j => (congrFun hx (e j)).trans (e.injective.extend_apply y 0 j)⟩

/-- In integral singular cohomology the map of the circle to the point is not finite flat: the first
cohomology of the circle is not zero. -/
theorem not_isFiniteFlat_circle :
    ¬ IsFiniteFlat singularInt (toPoint (FoundationalLemmas.EilenbergSteenrodValues.sphere 1)) := by
  rintro ⟨-, -, h⟩
  let S := FoundationalLemmas.EilenbergSteenrodValues.sphere 1
  let _ := (singularInt.pullback (toPoint S)).toAlgebra
  let _ := degreeModule singularInt 1 (TopCat.of PUnit)
  have h₀ : Subsingleton (singularInt.H 1 (TopCat.of PUnit)) :=
    SingularCohomology.subsingleton_coeff ℤ (ModuleCat.of ℤ ℤ) 1 one_ne_zero
  have h₁ : Subsingleton
      (singularInt.H 0 S ⊗[singularInt.H 0 (TopCat.of PUnit)] singularInt.H 1 (TopCat.of PUnit)) :=
    inferInstance
  have h₂ : Subsingleton (singularInt.H 1 S) := (h 1).2.subsingleton
  obtain ⟨k⟩ := FoundationalLemmas.EilenbergSteenrodValues.nonempty_circle_equiv
    (TopPair.EilenbergSteenrodCohomology.singular ℤ (ModuleCat.of ℤ ℤ))
  have h₃ := @Equiv.subsingleton _ _ k.symm.toEquiv h₂
  exact not_subsingleton ℤ
    (@Equiv.subsingleton _ _ (SingularCohomology.coeffEquiv ℤ (ModuleCat.of ℤ ℤ)).symm.toEquiv h₃)

/-- Degree `0` alone does not decide: the map of the circle to the point induces a bijection there,
and is not finite flat. -/
theorem exists_bijective_not_isFiniteFlat : ∃ (B : MultiplicativeCohomologyTheory.{0})
    (X : TopCat.{0}), Function.Bijective (B.pullback (toPoint X)) ∧ ¬ IsFiniteFlat B (toPoint X) :=
  ⟨singularInt, _, FoundationalLemmas.EilenbergSteenrodValues.sphere_succ_zero_bijective
    (TopPair.EilenbergSteenrodCohomology.singular ℤ (ModuleCat.of ℤ ℤ)) 0, not_isFiniteFlat_circle⟩

end

end ComplementaryLemmas.UniversalFlatness
