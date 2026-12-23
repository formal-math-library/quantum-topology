/-
Tests for the spaces of strict maps and for ring spaces that represent a cohomology theory.
-/
import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Canon.AlgebraicTopology.GeneralizedCohomology.Basic.Sanity
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace.Widening.OfTopologicalRingReal
import Canon.HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.Free
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum.Boundary.Sanity
import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum.Witnesses.DiscreteCover
import Canon.Lemmas.ComplementaryLemmas.Spectral.CircleRing
import Canon.Lemmas.ComplementaryLemmas.Spectral.DiscreteAlgebra
import Canon.Lemmas.ComplementaryLemmas.Spectral.HomotopyMap
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitLocalization
import Canon.Lemmas.ComplementaryLemmas.SphereClass.GradedRing

/-!
# Tests for strict maps of ring spaces

The space of strict maps is not invariant: the real line is equivalent to the zero ring, but it
receives no strict map from the field with two elements (`isEmpty_mappingSpace_real`).

A ring space represents the ring `E⁰(X)`, but the products of other degrees are not free, as they
are linear for the connecting homomorphisms. On the circle the product of the class of degree one
with a class of the point is the suspension of that class. The circle is taken with four points, two
of them open.

Every multiplicative theory satisfies the law (`map_j_eq_mul`).

The ring of components and the higher homotopy groups as its modules are determined by the ring
space (`pi0RingEquiv`, `nonempty_linearEquiv_homotopyModule`).  A localization inverts the element
(`exists_invertsPi0`), and between discrete rings it is one of rings (`isLocalizationAway`).
-/

namespace AdditionalLemmas.ZariskiSpectrumSanity

universe u

open CategoryTheory Opposite TopPair Topology CohomologyTheorySanity EInfinityRingSpace

/-! ### Strict maps -/

section Maps

variable (P : Operad.EInfinityPair.{0})

/-- The map from the ring space of the real line to the zero ring. -/
def toZeroRing : Hom (ofTopologicalRing P ℝ) (ofTopologicalRing P PUnit) where
  toContinuousMap := ContinuousMap.const ℝ PUnit.unit
  isHom_add _ _ := rfl
  isHom_mul _ _ := rfl

/-- It is an equivalence, as the real line is contractible. -/
theorem isEquivalence_toZeroRing : (toZeroRing P).IsEquivalence :=
  ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace (ContinuousMap.const ℝ PUnit.unit)

/-- There are no strict maps from the field with two elements to the real line, but there is one to
the zero ring. So an equivalence in the second variable changes the space of strict maps. -/
theorem isEmpty_mappingSpace_real :
    IsEmpty (mappingSpace (ofCommRing P (ZMod 2)) (ofTopologicalRing P ℝ)) ∧
      Nonempty (mappingSpace (ofCommRing P (ZMod 2)) (ofTopologicalRing P PUnit)) := by
  refine ⟨⟨fun f => ?_⟩, ⟨⟨ContinuousMap.const _ PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩⟩⟩
  let g : ZMod 2 → ℝ := Hom.toContinuousMap f
  obtain ⟨c⟩ : Nonempty (P.add.ops 2) :=
    (P.isEInfinity_add.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  have h0 : g (∑ i : Fin 0, Fin.elim0 i) = ∑ i : Fin 0, g (Fin.elim0 i) :=
    Hom.isHom_add f (default : P.add.ops 0) Fin.elim0
  have h1 : g (∏ i : Fin 0, Fin.elim0 i) = ∏ i : Fin 0, g (Fin.elim0 i) :=
    Hom.isHom_mul f (default : P.mul.ops 0) Fin.elim0
  have h2 : g (∑ i : Fin 2, ![1, 1] i) = ∑ i : Fin 2, g (![1, 1] i) :=
    Hom.isHom_add f c ![(1 : ZMod 2), (1 : ZMod 2)]
  have e : ∑ i : Fin 2, ![(1 : ZMod 2), 1] i = 0 := rfl
  rw [e] at h2
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty] at h0 h1
  norm_num [h0, h1] at h2

end Maps

/-! ### Products on the circle -/

/-- The circle of four points: `a` and `b` are open, and every neighbourhood of `c` or of `d`
contains both. -/
inductive Circle4 : Type u
  | a | b | c | d

namespace Circle4

instance : TopologicalSpace Circle4.{u} where
  IsOpen V := c ∈ V ∨ d ∈ V → a ∈ V ∧ b ∈ V
  isOpen_univ _ := ⟨trivial, trivial⟩
  isOpen_inter V W hV hW h := by
    have h' : (c ∈ V ∨ d ∈ V) ∧ (c ∈ W ∨ d ∈ W) := h.elim
      (fun h => ⟨.inl h.1, .inl h.2⟩) fun h => ⟨.inr h.1, .inr h.2⟩
    exact ⟨⟨(hV h'.1).1, (hW h'.2).1⟩, (hV h'.1).2, (hW h'.2).2⟩
  isOpen_sUnion S hS h := by
    obtain ⟨V, hV, hc⟩ : ∃ V ∈ S, c ∈ V ∨ d ∈ V := h.elim
      (fun ⟨V, hV, h⟩ => ⟨V, hV, .inl h⟩) fun ⟨V, hV, h⟩ => ⟨V, hV, .inr h⟩
    exact ⟨⟨V, hV, (hS V hV hc).1⟩, V, hV, (hS V hV hc).2⟩

theorem isOpen_iff {V : Set Circle4.{u}} : IsOpen V ↔ (c ∈ V ∨ d ∈ V → a ∈ V ∧ b ∈ V) := Iff.rfl

end Circle4

/-- In a space with a point whose only neighbourhood is the whole space, the identity is homotopic
to the constant map at that point. -/
theorem homotopic_const {Y : Type*} [TopologicalSpace Y] (c : Y)
    (h : ∀ V : Set Y, IsOpen V → c ∈ V → V = Set.univ) :
    (ContinuousMap.id Y).Homotopic (ContinuousMap.const Y c) := by
  classical
  refine ⟨⟨⟨fun p => if p.1 = 1 then c else p.2, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · refine continuous_def.2 fun V hV => ?_
    by_cases hc : c ∈ V
    · rw [h V hV hc]
      exact isOpen_univ
    · have e : (fun p : unitInterval × Y => if p.1 = 1 then c else p.2) ⁻¹' V =
          {p | p.1 ≠ 1} ∩ Prod.snd ⁻¹' V := by
        ext p
        by_cases hp : p.1 = 1 <;> simp [hp, hc]
      rw [e]
      exact (isOpen_ne.preimage continuous_fst).inter (hV.preimage continuous_snd)
  · exact if_neg zero_ne_one
  · exact if_pos rfl

variable (E : _root_.MultiplicativeCohomologyTheory.{u})

/-- The map of absolute groups that `f` induces. -/
abbrev pull (n : ℤ) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (incl.op ⋙ E.A n).obj (op Y) →+ (incl.op ⋙ E.A n).obj (op X) :=
  ((incl.op ⋙ E.A n).map f.op).hom

theorem pull_comp (n : ℤ) {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : (incl.op ⋙ E.A n).obj (op Z)) : pull E n (f ≫ g) x = pull E n f (pull E n g x) :=
  congrArg (fun q => q.hom x) ((incl.op ⋙ E.A n).map_comp g.op f.op)

theorem pull_id (n : ℤ) {X : TopCat.{u}} (x : (incl.op ⋙ E.A n).obj (op X)) :
    pull E n (𝟙 X) x = x :=
  congrArg (fun q => q.hom x) ((incl.op ⋙ E.A n).map_id (op X))

theorem pull_eq_of_homotopic (n : ℤ) {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) : pull E n f = pull E n g := by
  obtain ⟨H⟩ := h
  refine congrArg AddCommGrpCat.Hom.hom (E.homotopy n (g₀ := incl.map f) (g₁ := incl.map g) ?_)
  exact ⟨{ fst := H, snd := ContinuousMap.Homotopy.refl _, w := by ext q; exact PEmpty.elim q.1 }⟩

/-- The point, and the map of a space to it. -/
abbrev pt : TopCat.{u} := TopCat.of PUnit.{u + 1}

abbrev toPt (X : TopCat.{u}) : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)

abbrev ofPt {X : TopCat.{u}} (x : X) : pt ⟶ X := TopCat.ofHom (ContinuousMap.const PUnit x)

/-- A class of a space that contracts to the point `c` is the pull-back of its value at `c`. -/
theorem pull_toPt_ofPt (n : ℤ) {X : TopCat.{u}} (c : X)
    (h : ∀ V : Set X, IsOpen V → c ∈ V → V = Set.univ) (x : (incl.op ⋙ E.A n).obj (op X)) :
    pull E n (toPt X) (pull E n (ofPt c) x) = x := by
  rw [← pull_comp, ← pull_eq_of_homotopic E n (f := 𝟙 X) (g := toPt X ≫ ofPt c)
    (homotopic_const c h), pull_id]

/-- Two points of a contractible space give the same value. -/
theorem pull_ofPt_eq (n : ℤ) {X : TopCat.{u}} (c : X)
    (h : ∀ V : Set X, IsOpen V → c ∈ V → V = Set.univ) (p : X)
    (x : (incl.op ⋙ E.A n).obj (op X)) : pull E n (ofPt p) x = pull E n (ofPt c) x := by
  conv_lhs => rw [← pull_toPt_ofPt E n c h x]
  rw [← pull_comp]
  exact pull_id E n _

/-- On a discrete space with two points there is a class that is `1` at the one and `0` at the other
point. -/
theorem exists_separating {X : TopCat.{u}} [DiscreteTopology X] (a b : X) (hab : a ≠ b) :
    ∃ x : (incl.op ⋙ E.A 0).obj (op X),
      pull E 0 (ofPt a) x = E.one pt ∧ pull E 0 (ofPt b) x = 0 := by
  classical
  obtain ⟨y, hy⟩ := (E.additive 0 (ULift.{u} Bool) fun _ => pt).2
    fun i => if i.down then E.one pt else 0
  let f : X ⟶ TopCat.of (Σ _ : ULift.{u} Bool, pt.{u}) :=
    TopCat.ofHom ⟨fun x => ⟨⟨decide (x = a)⟩, PUnit.unit⟩, continuous_of_discreteTopology⟩
  have key (x : X) : pull E 0 (ofPt x) (pull E 0 f y) = if x = a then E.one pt else 0 := by
    have e : ofPt x ≫ f =
        TopCat.sigmaι.{u, u} (fun _ : ULift.{u} Bool => pt) ⟨decide (x = a)⟩ := rfl
    rw [← pull_comp, e]
    refine (congrFun hy ⟨decide (x = a)⟩).trans ?_
    simp
  exact ⟨pull E 0 f y, (key a).trans (if_pos rfl), (key b).trans (if_neg hab.symm)⟩

/-- Every multiplicative theory satisfies the law of a connective cover. -/
theorem map_j_eq_mul {S P : TopPair.{u}} (f : S ⟶ P) {n m k : ℤ} (h : n + m = k)
    (h' : n + 1 + m = k + 1) (hf : Function.Injective ((E.A (k + 1)).map f.op).hom)
    (x : (incl.op ⋙ E.A n).obj (op S.snd)) (y : (incl.op ⋙ E.A m).obj (op P.fst))
    (z : (E.A (n + 1)).obj (op P)) (w : (E.A (k + 1)).obj (op P))
    (hz : ((E.A (n + 1)).map f.op).hom z = ((E.δ n).app (op S)).hom x)
    (hw : ((E.A (k + 1)).map f.op).hom w = ((E.δ k).app (op S)).hom
      (E.mul S.snd h x (((incl.op ⋙ E.A m).map (S.map ≫ Hom.fst f).op).hom y))) :
    ((E.A (k + 1)).map (j P).op).hom w =
      E.mul P.fst h' (((E.A (n + 1)).map (j P).op).hom z) y := by
  obtain ⟨w', hw', e⟩ := E.δ_mul f h h' x y z hz
  rw [hf (hw.trans hw'.symm), e]

/-! ### Classes of degree zero -/

section Singular

open SingularCohomology SingularExcision AlgebraicTopology Simplicial

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- A surjective map is onto on chains of degree zero. -/
theorem epi_chains_zero {X Y : TopCat.{u}} (f : Y ⟶ X) (hf : Function.Surjective f) :
    Epi (((TopCat.singularChainComplex R).map f).f 0) := by
  refine ⟨fun x y h => SSet.chainComplex_hom_ext fun σ => ?_⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, (TopCat.toSSet.map f).app (op ⦋0⦌) τ = σ := by
    obtain ⟨y, hy⟩ := hf (TopCat.toSSetObjEquiv _ _ σ (stdSimplex.vertex 0))
    refine ⟨(TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ y), ?_⟩
    refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun t => ?_)
    refine hy.trans ?_
    congr 1
    exact Subsingleton.elim _ _
  exact (SSet.ι_chainComplexMap_f_assoc _ _ _ _ _ _).symm.trans
    ((congrArg ((TopCat.toSSet.obj Y).ιChainComplex τ ≫ ·) h).trans
      (SSet.ι_chainComplexMap_f_assoc _ _ _ _ _ _))

/-- A class of degree zero is determined by its pull-back along a surjective map. -/
theorem injective_cohomology_zero {X Y : TopCat.{u}} (f : Y ⟶ X) (hf : Function.Surjective f) :
    Function.Injective ((cohomology R M 0).map (incl.map f).op).hom := by
  have := epi_chains_zero R f hf
  have : Epi (((chainFunctor R).map (incl.map f)).f 0) := by
    have : Epi ((absIsoX R Y 0).hom ≫ ((chainFunctor R).map (incl.map f)).f 0) := by
      rw [absIsoX_hom_naturality]
      infer_instance
    exact epi_of_epi (absIsoX R Y 0).hom _
  have hinj : Function.Injective (((cochainFunctor R M).map (incl.map f).op).f 0).hom :=
    fun x y h => (cancel_epi (((chainFunctor R).map (incl.map f)).f 0)).1 h
  have := (ModuleCat.mono_iff_injective _).2 hinj
  exact (ModuleCat.mono_iff_injective _).1
    (mono_homologyMap_zero R ((cochainFunctor R M).map (incl.map f).op))

end Singular

/-! ### Integral cohomology -/

section Integral

/-- Integral singular cohomology with the cup product. -/
noncomputable abbrev intCohomology : _root_.MultiplicativeCohomologyTheory.{0} :=
  ofRelative (TopPair.MultiplicativeCohomologyTheory.singular.{0} ℤ)

/-- A class of degree zero is determined by its values at the points. -/
theorem eq_of_pull_ofPt {X : TopCat.{0}} {x y : (incl.op ⋙ intCohomology.A 0).obj (op X)}
    (h : ∀ p : X, pull intCohomology 0 (ofPt p) x = pull intCohomology 0 (ofPt p) y) : x = y := by
  let f : TopCat.of (Σ _ : X, pt.{0}) ⟶ X :=
    TopCat.ofHom ⟨fun q => q.1, continuous_sigma fun _ => continuous_const⟩
  refine injective_cohomology_zero ℤ (ModuleCat.of ℤ ℤ) f (fun p => ⟨⟨p, PUnit.unit⟩, rfl⟩)
    ((intCohomology.additive 0 X fun _ => pt.{0}).1 (funext fun p => ?_))
  exact (pull_comp intCohomology 0 (TopCat.sigmaι (fun _ : X => pt.{0}) p) f x).symm.trans
    ((h p).trans (pull_comp intCohomology 0 (TopCat.sigmaι (fun _ : X => pt.{0}) p) f y))

/-- The classes of a point are the multiples of the unit. -/
theorem bijective_zsmul_one : Function.Bijective fun m : ℤ => m • intCohomology.one pt.{0} := by
  let c : (incl.op ⋙ intCohomology.A 0).obj (op pt.{0}) ≃+ ℤ :=
    SingularCohomology.coeffEquiv ℤ (ModuleCat.of ℤ ℤ)
  let g := c.symm 1
  have hg (x) : x = c x • g := c.injective (by simp [g])
  let k := c (intCohomology.mul pt (add_zero 0) g g)
  have hnk : c (intCohomology.one pt) * k = 1 := by
    have h := congrArg c (intCohomology.one_mul pt (add_zero 0) g)
    rw [hg (intCohomology.one pt), map_zsmul] at h
    simpa [g, k] using h
  refine ⟨fun m m' h => ?_, fun x => ⟨c x * k, c.injective ?_⟩⟩
  · have h' := congrArg c h
    simp only [map_zsmul, smul_eq_mul] at h'
    exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hnk) h'
  · simp only [map_zsmul, smul_eq_mul]
    rw [mul_assoc, mul_comm k, hnk, mul_one]

/-- On a space of the homotopy type of a CW complex every function that is constant along paths is
continuous. -/
theorem continuous_of_joined {X : TopCat.{u}} (hX : X.HasCWHomotopyType) {Z : Type*}
    [TopologicalSpace Z] (v : X → Z) (hv : ∀ p q, Joined p q → v p = v q) : Continuous v := by
  obtain ⟨Y, _, _, ⟨_⟩, ⟨e⟩⟩ := hX
  have hY : Continuous (v ∘ e.invFun) := by
    refine continuous_iff_isClosed.2 fun A _ => (CWComplex.closed Set.univ _ (Set.subset_univ _)).2
      fun n j => ?_
    obtain h | ⟨q, hq, hqj⟩ :=
      (v ∘ e.invFun ⁻¹' A ∩ RelCWComplex.closedCell n j).eq_empty_or_nonempty
    · rw [h]
      exact isClosed_empty
    · have hc : IsPathConnected (RelCWComplex.closedCell n j) :=
        ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
          ⟨0, Metric.mem_closedBall_self zero_le_one⟩).image' (RelCWComplex.continuousOn n j)
      rw [Set.inter_eq_right.2 fun q' hq' => ?_]
      · exact RelCWComplex.isClosed_closedCell
      · have := hv _ _ ((hc.joinedIn q hqj q' hq').joined.map e.invFun.continuous)
        exact (congrArg (· ∈ A) this).mp hq
  obtain ⟨H⟩ := e.left_inv
  have hve : v = (v ∘ e.invFun) ∘ e.toFun :=
    funext fun p => (hv _ _ ⟨H.evalAt p⟩).symm
  rw [hve]
  exact hY.comp e.toFun.continuous

/-- The value of a class of degree zero at a point. -/
noncomputable def value {X : TopCat.{0}} (x : (incl.op ⋙ intCohomology.A 0).obj (op X)) (p : X) :
    ℤ :=
  (Equiv.ofBijective _ bijective_zsmul_one).symm (pull intCohomology 0 (ofPt p) x)

/-- A class restricts to the multiple of the unit by its value. -/
theorem pull_ofPt_value {X : TopCat.{0}} (x : (incl.op ⋙ intCohomology.A 0).obj (op X)) (p : X) :
    pull intCohomology 0 (ofPt p) x = value x p • intCohomology.one pt :=
  ((Equiv.ofBijective _ bijective_zsmul_one).apply_symm_apply _).symm

/-- The value is the only such integer. -/
theorem value_eq_iff {X : TopCat.{0}} (x : (incl.op ⋙ intCohomology.A 0).obj (op X)) (p : X)
    (m : ℤ) : value x p = m ↔ pull intCohomology 0 (ofPt p) x = m • intCohomology.one pt := by
  rw [pull_ofPt_value]
  exact bijective_zsmul_one.1.eq_iff.symm

/-- Points joined by a path give the same value. -/
theorem value_eq_of_joined {X : TopCat.{0}} (x : (incl.op ⋙ intCohomology.A 0).obj (op X))
    {p q : X} (h : Joined p q) : value x p = value x q := by
  obtain ⟨γ⟩ := h
  refine congrArg (Equiv.ofBijective _ bijective_zsmul_one).symm
    (DFunLike.congr_fun (pull_eq_of_homotopic intCohomology 0 ?_) x)
  exact ⟨⟨⟨fun t => γ t.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩

/-- Every continuous function to the integers gives the values of a class of degree zero. -/
theorem exists_class {X : TopCat.{0}} (φ : C(X, ℤ)) :
    ∃ x : (incl.op ⋙ intCohomology.A 0).obj (op X), value x = φ := by
  obtain ⟨y, hy⟩ := (intCohomology.additive 0 ℤ fun _ => pt.{0}).2
    fun m => m • intCohomology.one pt
  let f : X ⟶ TopCat.of (Σ _ : ℤ, pt.{0}) := TopCat.ofHom
    ⟨fun p => ⟨φ p, PUnit.unit⟩,
      (continuous_of_discreteTopology (f := fun m : ℤ => (⟨m, PUnit.unit⟩ : Σ _ : ℤ, pt.{0}))).comp
        φ.continuous⟩
  refine ⟨pull intCohomology 0 f y, funext fun p => (value_eq_iff _ _ _).2 ?_⟩
  rw [← pull_comp]
  exact congrFun hy (φ p)

/-- A class of degree zero is determined by its values. -/
theorem value_injective {X : TopCat.{0}} :
    Function.Injective (value : (incl.op ⋙ intCohomology.A 0).obj (op X) → X → ℤ) :=
  fun x y h => eq_of_pull_ofPt fun p => by rw [pull_ofPt_value, pull_ofPt_value, h]

/-- Values of a pull-back. -/
theorem value_pull {X Y : TopCat.{0}} (f : X ⟶ Y)
    (x : (incl.op ⋙ intCohomology.A 0).obj (op Y)) (p : X) :
    value (pull intCohomology 0 f x) p = value x (f p) := by
  rw [value_eq_iff, ← pull_comp]
  exact pull_ofPt_value x (f p)

/-- Values of a sum. -/
theorem value_add {X : TopCat.{0}} (x y : (incl.op ⋙ intCohomology.A 0).obj (op X)) (p : X) :
    value (x + y) p = value x p + value y p := by
  rw [value_eq_iff, map_add, pull_ofPt_value, pull_ofPt_value, add_smul]

/-- Values of a product. -/
theorem value_mul {X : TopCat.{0}} (x y : (incl.op ⋙ intCohomology.A 0).obj (op X)) (p : X) :
    value (intCohomology.mul X (add_zero 0) x y) p = value x p * value y p := by
  rw [value_eq_iff]
  refine (intCohomology.map_mul (ofPt p) (add_zero 0) x y).trans ?_
  have hx := pull_ofPt_value x p
  have hy := pull_ofPt_value y p
  refine (congrArg₂ (fun a b => intCohomology.mul pt (add_zero 0) a b) hx hy).trans ?_
  rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, intCohomology.one_mul, smul_smul, mul_comm]

/-- Homotopic maps to the integers are equal. -/
theorem eq_of_homotopic_int {X : Type*} [TopologicalSpace X] {g h : C(X, ℤ)} (H : g.Homotopic h) :
    g = h := by
  obtain ⟨H⟩ := H
  ext p
  simpa using PreconnectedSpace.constant inferInstance (H.evalAt p).continuous (x := 0) (y := 1)

end Integral

/-! ### Rings of components and localizations -/

section Rings

open HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.Free
open scoped Topology Topology.Homotopy

variable {P : Operad.EInfinityPair.{0}}

/-- The ring of components is determined by the ring space. -/
def pi0RingEquiv {A : EInfinityRingSpace P} (R S : A.Pi0Ring) : R.ring ≃+* S.ring where
  toEquiv := R.equiv.trans S.equiv.symm
  map_add' x y := (S.equiv.symm_apply_eq).2 (by
    rw [R.map_add, S.map_add]
    simp)
  map_mul' x y := (S.equiv.symm_apply_eq).2 (by
    rw [R.map_mul, S.map_mul]
    simp)

/-- A map of discrete rings that is a localization at `f` is one of rings. -/
theorem isLocalizationAway {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (ι : Hom (ofCommRing P R) (ofCommRing P S)) (hι : ∀ r : R, ι.toContinuousMap r = g r) (f : R)
    (L : ι.LocalizationStructure (ZerothHomotopy.mk (X := (ofCommRing P R).carrier) f)) :
    letI := g.toAlgebra
    IsLocalization.Away f S := by
  let eR : R ≃+* L.R.ring := pi0RingEquiv (discretePi0Ring P R) L.R
  let eS : S ≃+* L.S.ring := pi0RingEquiv (discretePi0Ring P S) L.S
  have hφ (r : R) : L.φ.hom (eR r) = eS (g r) := by
    refine L.S.equiv.injective ((L.φ_mk r).trans ?_)
    rw [hι]
    exact (L.S.equiv.apply_symm_apply _).symm
  let := g.toAlgebra
  let := L.φ.hom.toAlgebra
  let := (L.φ.hom.comp (eR : R →+* L.R.ring)).toAlgebra
  have : IsLocalization.Away f L.S.ring := by
    have := L.isLocalization
    exact IsLocalization.of_ringEquiv_left (M₁ := Submonoid.powers (L.R.equiv.symm (.mk f))) eR
      (Submonoid.map_powers _ _) fun _ => rfl
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers f)
    (AlgEquiv.ofRingEquiv (f := eS.symm) fun r => (eS.symm_apply_eq).2 (hφ r))

/-- The homotopy groups with the action of the ring of components are determined by the ring
space. -/
theorem nonempty_linearEquiv_homotopyModule {A : EInfinityRingSpace P} {R : A.Pi0Ring} {n : ℕ}
    (M N : A.HomotopyModule R n) : Nonempty (M.mod ≃ₗ[R.ring] N.mod) := by
  obtain ⟨c⟩ : Nonempty (P.mul.ops 2) := (P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  have hz (a : A.carrier) : A.mulAct.act c ![a, A.zero] = A.zero := by
    have h := A.act_distrib 1 c (default : P.add.ops 0) ![a, A.zero] Fin.elim0
    have e : Function.update ![a, A.zero] 1 (A.addAct.act (default : P.add.ops 0) Fin.elim0) =
        ![a, A.zero] := Function.update_eq_self 1 ![a, A.zero]
    rw [e] at h
    rw [h, Subsingleton.elim (P.distrib 1 c default) default]
    exact congrArg (A.addAct.act default) (Subsingleton.elim _ _)
  refine ⟨AddEquiv.toLinearEquiv (AddEquiv.mk' (M.equiv.trans N.equiv.symm) fun x y => ?_)
    fun r x => ?_⟩
  · refine (N.equiv.symm_apply_eq).2 ((M.map_add x y).trans ?_)
    rw [N.map_add]
    simp
  · obtain ⟨r, rfl⟩ := R.equiv.symm.surjective r
    obtain ⟨x, rfl⟩ := M.equiv.symm.surjective x
    induction r using Quotient.inductionOn with | _ a => ?_
    induction x using Quotient.inductionOn with | _ γ => ?_
    let γ' : Ω^ (Fin (n + 1)) A.carrier A.zero := ⟨⟨fun t => A.mulAct.act c ![a, γ t],
      (A.mulAct.continuous_act 2).comp (continuous_const.prodMk (continuous_const.matrixVecCons
        (γ.1.continuous.matrixVecCons continuous_const)))⟩,
      fun t ht => (congrArg (fun z => A.mulAct.act c ![a, z]) (γ.2 t ht)).trans (hz a)⟩
    refine (N.equiv.symm_apply_eq).2 ((M.map_smul a c γ γ' fun _ => rfl).trans ?_)
    refine (N.map_smul a c γ γ' fun _ => rfl).symm.trans ?_
    exact congrArg (fun y => N.equiv (R.equiv.symm (.mk a) • N.equiv.symm y))
      (M.equiv.apply_symm_apply ⟦γ⟧).symm

/-- The map from the integers to the zero ring is not a localization at the unit. -/
theorem exists_not_isLocalization : ∃ (P : Operad.EInfinityPair.{0})
    (ι : Hom (ofCommRing P ℤ) (ofCommRing P PUnit)),
    ¬ ι.IsLocalization (ZerothHomotopy.mk (X := (ofCommRing P ℤ).carrier) (1 : ℤ)) := by
  let g : ℤ →+* PUnit := ⟨⟨⟨fun _ => 0, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  refine ⟨RingSpaceWideningReal.treePair, ⟨ContinuousMap.const _ (0 : PUnit), fun _ _ => rfl,
    fun _ _ => rfl⟩, fun ⟨L⟩ => ?_⟩
  have := isLocalizationAway g _ (fun _ => rfl) 1 L
  let := g.toAlgebra
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (1 : ℤ))
    (S := PUnit) (x := 0) (y := 1) rfl
  simp at hk

/-- Some component is not invertible, but every localization at it inverts it: zero among the
integers. -/
theorem exists_invertsPi0 : ∃ (P : Operad.EInfinityPair.{0}) (A : EInfinityRingSpace P)
    (f : ZerothHomotopy A.carrier), (∀ w, A.pi0Mul f w ≠ ZerothHomotopy.mk A.one) ∧
      ∀ L : A.Localization f, L.map.InvertsPi0 f := by
  refine ⟨RingSpaceWideningReal.treePair, ofCommRing _ ℤ, (discretePi0Ring _ ℤ).equiv (0 : ℤ),
    fun w hw => ?_, fun L => L.isLocalization.elim fun S => S.inverts⟩
  obtain ⟨w, rfl⟩ := (discretePi0Ring RingSpaceWideningReal.treePair ℤ).equiv.surjective w
  have h := (discretePi0Ring RingSpaceWideningReal.treePair ℤ).equiv.injective
    (a₂ := (∏ i : Fin 0, (Fin.elim0 i : ℤ) : ℤ))
    (((discretePi0Ring RingSpaceWideningReal.treePair ℤ).map_mul (0 : ℤ) w).trans hw)
  exact zero_ne_one (((zero_mul (M₀ := ℤ) w).symm.trans h).trans (Fin.prod_univ_zero (M := ℤ) _))

/-- The discrete ring of polynomials has a localization at the variable, the Laurent polynomials. -/
theorem exists_localization_polynomial (P : Operad.EInfinityPair.{0}) :
    ∃ L : (ofCommRing P (Polynomial ℤ)).Localization
      (ZerothHomotopy.mk (X := (ofCommRing P (Polynomial ℤ)).carrier) Polynomial.X),
      L.obj = ofCommRing P (LaurentPolynomial ℤ) :=
  ⟨laurentLocalization P, rfl⟩

end Rings

end AdditionalLemmas.ZariskiSpectrumSanity
