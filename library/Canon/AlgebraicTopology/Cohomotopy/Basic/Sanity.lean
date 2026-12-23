import Canon.AlgebraicTopology.Cohomotopy.Basic
import Canon.Geometry.Manifold.Instances.Stiefel
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue

universe u v

open CategoryTheory Set Topology unitInterval ContinuousMap

noncomputable section

namespace Cohomotopy.Sanity

/-- `Δ⁰ = ∂Δ¹` consists of the two vertices `e₀, e₁` of the `1`-simplex: the PL `0`-sphere.
Catalogue: ht-not-r-the-boundary-of-the-standard-r-1-simplex. -/
theorem stdSimplexBoundary_fin_two :
    stdSimplexBoundary ℝ (Fin 2) = {Pi.single 0 1, Pi.single 1 1} := by
  ext x
  simp only [stdSimplexBoundary, stdSimplex, Set.mem_ofPred_eq, mem_insert_iff,
    mem_singleton_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨-, hsum⟩, i, hi⟩
    fin_cases i
    · right; funext j; fin_cases j <;> simp_all
    · left; funext j; fin_cases j <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨⟨fun i ↦ by fin_cases i <;> simp, by simp⟩, 1, by simp⟩
    · exact ⟨⟨fun i ↦ by fin_cases i <;> simp, by simp⟩, 0, by simp⟩

/-- The boundary of a `0`-simplex (a point) is empty: `∂Δ⁰ = S⁻¹ = ∅`.
Catalogue: ht-not-r-the-boundary-of-the-standard-r-1-simplex. -/
theorem stdSimplexBoundary_fin_one : stdSimplexBoundary ℝ (Fin 1) = ∅ := by
  ext x
  simp only [stdSimplexBoundary, stdSimplex, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
    Fin.sum_univ_one]
  rintro ⟨⟨-, hsum⟩, i, hi⟩
  fin_cases i
  simp_all

/-- The barycentre `(1/(r+2), …, 1/(r+2))` of the `(r+1)`-simplex does not lie on `Δ^r`.
Catalogue: ht-not-r-the-boundary-of-the-standard-r-1-simplex. -/
theorem barycenter_not_mem_stdSimplexBoundary (r : ℕ) :
    (fun _ ↦ (1 : ℝ) / (r + 2)) ∉ stdSimplexBoundary ℝ (Fin (r + 2)) := by
  rintro ⟨-, i, hi⟩
  have : (0 : ℝ) < 1 / (r + 2) := by positivity
  exact this.ne' hi

/-- Every point of the affine span of the standard simplex has coordinate sum `1`. -/
theorem sum_eq_one_of_mem_affineSpan {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : y ∈ affineSpan ℝ (stdSimplex ℝ ι)) : ∑ i, y i = 1 := by
  refine affineSpan_induction hy (fun x hx ↦ hx.2) fun c u v w hu hv hw ↦ ?_
  simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hu, hv, hw]
  ring

/-- A point of the standard simplex is in its intrinsic interior iff every barycentric
coordinate is positive. -/
theorem mem_intrinsicInterior_stdSimplex_iff {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) :
    x ∈ intrinsicInterior ℝ (stdSimplex ℝ ι) ↔ ∀ i, 0 < x i := by
  classical
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    refine (hx.1 i).lt_of_ne fun h0 ↦ ?_
    let γ : ℝ → affineSpan ℝ (stdSimplex ℝ ι) := fun t ↦
      ⟨t • ((y : ι → ℝ) -ᵥ Pi.single i 1) +ᵥ (y : ι → ℝ),
        AffineSubspace.smul_vsub_vadd_mem _ t y.2
          (subset_affineSpan ℝ _ (single_mem_stdSimplex ℝ i)) y.2⟩
    have hγ : Continuous γ := by fun_prop
    have hγ0 : γ 0 = y := by ext1; simp [γ]
    have hn : γ ⁻¹' interior ((↑) ⁻¹' stdSimplex ℝ ι) ∈ 𝓝 (0 : ℝ) :=
      hγ.continuousAt.preimage_mem_nhds (hγ0 ▸ isOpen_interior.mem_nhds hy)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
    have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    have := (interior_subset (s := (Subtype.val ⁻¹' stdSimplex ℝ ι :
      Set (affineSpan ℝ (stdSimplex ℝ ι)))) (hball ht)).1 i
    simp only [γ, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Pi.single_eq_same, smul_eq_mul, ← h0] at this
    linarith [half_pos hε]
  · intro h
    refine ⟨⟨x, subset_affineSpan ℝ _ hx⟩, ?_, rfl⟩
    have hU : IsOpen ((↑) ⁻¹' {y : ι → ℝ | ∀ i, 0 < y i} :
        Set (affineSpan ℝ (stdSimplex ℝ ι))) := by
      rw [ofPred_forall]
      exact (isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (continuous_apply i)).preimage continuous_subtype_val
    have hsub : ((↑) ⁻¹' {y : ι → ℝ | ∀ i, 0 < y i} : Set (affineSpan ℝ (stdSimplex ℝ ι))) ⊆
        (↑) ⁻¹' stdSimplex ℝ ι :=
      fun z hz ↦ ⟨fun i ↦ (hz i).le, sum_eq_one_of_mem_affineSpan z.2⟩
    exact interior_maximal hsub hU h

/-- Over `ℝ`, `stdSimplexBoundary` is Mathlib's `intrinsicFrontier` of the standard simplex: its
frontier relative to its affine span (`∅` when `ι` is empty or a point).
Catalogue: ht-not-r-the-boundary-of-the-standard-r-1-simplex. -/
theorem stdSimplexBoundary_eq_intrinsicFrontier (ι : Type*) [Fintype ι] :
    stdSimplexBoundary ℝ ι = intrinsicFrontier ℝ (stdSimplex ℝ ι) := by
  rw [← closure_sdiff_intrinsicInterior, (isClosed_stdSimplex ℝ ι).closure_eq]
  ext x
  simp only [stdSimplexBoundary, mem_ofPred_eq, mem_sdiff]
  refine and_congr_right fun hx ↦ ?_
  rw [mem_intrinsicInterior_stdSimplex_iff hx]
  push Not
  exact exists_congr fun i ↦ ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (hx.1 i)⟩

/-- The unit sphere `Sᵏ ⊆ ℝᵏ⁺¹`. -/
abbrev S (k : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The antipode `−e₀` of the basepoint of `S⁰`. -/
def antipode : S 0 := ⟨-EuclideanSpace.single 0 1, by simp⟩

/-- The two points of `S⁰` used below are distinct. -/
theorem basepoint_ne_antipode : basepoint 0 ≠ antipode := by
  intro h
  have := congrArg (fun y : S 0 ↦ (y : EuclideanSpace ℝ (Fin 1)) 0) h
  simp [basepoint, antipode] at this
  norm_num at this

/-- Homotopic maps from a point into `S⁰` are equal (intermediate value theorem). -/
theorem eq_of_homotopic {f g : C(Unit, S 0)} (hfg : f.Homotopic g) : f = g := by
  obtain ⟨F⟩ := hfg
  have habs (y : S 0) : |(y : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
    have h := mem_sphere_zero_iff_norm.1 y.2
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs] at h
  let φ : I → ℝ := fun t ↦ (F (t, ()) : EuclideanSpace ℝ (Fin 1)) 0
  have hc : Continuous φ := (PiLp.continuous_apply _ _ 0).comp
    (continuous_subtype_val.comp (F.continuous.comp (continuous_id.prodMk continuous_const)))
  have hne0 (t : I) : φ t ≠ 0 := fun ht ↦ by
    have := habs (F (t, ()))
    change |φ t| = 1 at this
    rw [ht] at this
    simp at this
  have key : φ 0 = φ 1 := by
    by_contra hne
    have a0 := habs (F (0, ()))
    have a1 := habs (F (1, ()))
    change |φ 0| = 1 at a0
    change |φ 1| = 1 at a1
    have hanti : φ 0 = -φ 1 := by
      rcases (abs_eq zero_le_one).1 a0 with h | h <;> rcases (abs_eq zero_le_one).1 a1 with h' | h'
        <;> first | exact absurd (h.trans h'.symm) hne | linarith
    rcases le_total (φ 0) 0 with h | h
    · obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc ⟨h, by linarith⟩
      exact hne0 t ht
    · obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hc ⟨by linarith, h⟩
      exact hne0 t ht
  ext x i
  obtain ⟨⟩ := x
  fin_cases i
  simpa [φ, F.apply_zero, F.apply_one] using key

/-- Equal classes in `π⁰(pt)` have equal representatives. -/
theorem eq_of_mk_eq {f g : C(Unit, S 0)}
    (h : (Quot.mk _ f : Cohomotopy Unit 0) = Quot.mk _ g) : f = g :=
  eq_of_homotopic ((Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1
    (Quot.eqvGen_exact h))

/-- `π^k(∅)` is a single point (the empty map).
Catalogue: ht-def-cohomotopy-group. -/
theorem cohomotopy_empty (k : ℕ) :
    Subsingleton (Cohomotopy Empty k) ∧ Nonempty (Cohomotopy Empty k) := by
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨Quot.mk _ (.const _ (basepoint k))⟩⟩
  induction a using Quot.ind
  induction b using Quot.ind
  exact congrArg _ (ContinuousMap.ext fun x ↦ x.elim)

/-- `π⁰(pt) = π₀(S⁰)` has two distinct elements: the classes of the two points of `S⁰`.
Catalogue: ht-def-cohomotopy-group. -/
theorem cohomotopy_unit_zero_nontrivial : Nontrivial (Cohomotopy Unit 0) := by
  refine ⟨⟨Quot.mk _ (.const _ (basepoint 0)), Quot.mk _ (.const _ antipode), fun h ↦ ?_⟩⟩
  exact basepoint_ne_antipode (congrArg (fun f : C(Unit, S 0) ↦ f ()) (eq_of_mk_eq h))

/-- `π¹(pt) = π₀(S¹)` is a single point: any two maps `pt → S¹` are homotopic.
Catalogue: ht-def-cohomotopy-group. -/
theorem cohomotopy_unit_one_subsingleton : Subsingleton (Cohomotopy Unit 1) := by
  have hpc : PathConnectedSpace (S 1) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      exact_mod_cast (by norm_num : 1 < 1 + 1)) 0 zero_le_one)
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quot.ind with | mk f => ?_
  induction b using Quot.ind with | mk g => ?_
  let γ := (PathConnectedSpace.joined (f ()) (g ())).somePath
  exact Quot.sound ⟨{ toFun := fun p ↦ γ p.1
                      continuous_toFun := γ.continuous.comp continuous_fst
                      map_zero_left := fun x ↦ by obtain ⟨⟩ := x; exact γ.source
                      map_one_left := fun x ↦ by obtain ⟨⟩ := x; exact γ.target }⟩

/-- `π^k(X)` is, by definition, the set `[X, Sᵏ]` of free homotopy classes
`ContinuousMap.HomotopyClasses` (`Canon.Geometry.Manifold.Instances.Stiefel`).
Catalogue: ht-def-cohomotopy-group. -/
theorem cohomotopy_eq_homotopyClasses (X : Type u) [TopologicalSpace X] (k : ℕ) :
    Cohomotopy X k =
      ContinuousMap.HomotopyClasses X (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  rfl

/-- Two maps `X → Sᵏ` have the same class in `π^k(X)` iff they are homotopic.
Catalogue: ht-def-cohomotopy-group. -/
theorem mk_eq_mk_iff {X : Type u} [TopologicalSpace X] {k : ℕ} {f g : C(X, S k)} :
    Cohomotopy.mk f = Cohomotopy.mk g ↔ f.Homotopic g :=
  ⟨fun h ↦ (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1 (Quot.eqvGen_exact h),
    Quot.sound⟩

/-- The pullback along `φ : X → Y` of the class of `f : Y → Sᵏ` is the class of `f ∘ φ`.
Catalogue: ht-def-cohomotopy-group. -/
theorem comap_mk {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (φ : C(X, Y)) (f : C(Y, S k)) : Cohomotopy.comap φ (.mk f) = .mk (f.comp φ) :=
  rfl

/-- Homotopic maps `φ ≃ ψ : X → Y` induce the same pullback `π^k(Y) → π^k(X)`.
Catalogue: ht-def-cohomotopy-group. -/
theorem comap_eq_of_homotopic {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {φ ψ : C(X, Y)} (h : φ.Homotopic ψ) :
    Cohomotopy.comap (k := k) φ = Cohomotopy.comap ψ := by
  funext a
  induction a using Quot.ind with | mk f => ?_
  exact Quot.sound ((ContinuousMap.Homotopic.refl f).comp h)

open Classical in
/-- The fold map is `p.2` on `{y₀} × Y` and `p.1` elsewhere on the wedge. -/
theorem foldMap_apply {Y : Type v} [TopologicalSpace Y] [T1Space Y] (y₀ : Y)
    (p : {p : Y × Y // p.1 = y₀ ∨ p.2 = y₀}) :
    foldMap y₀ p = if p.1.1 = y₀ then p.1.2 else p.1.1 := rfl

/-- `f + 0 = f`: the map `f` is a fold-map sum of `f` and the constant map at the basepoint.
Catalogue: ht-con-group-operation-on-cohomotopy-classes-via-the-fold-map. -/
theorem isFoldSum_const_right {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] (y₀ : Y) (f : C(X, Y)) : f.IsFoldSum y₀ (.const X y₀) f := by
  let φ : C(X, {p : Y × Y // p.1 = y₀ ∨ p.2 = y₀}) :=
    ⟨fun x ↦ ⟨(f x, y₀), Or.inr rfl⟩, (f.continuous.prodMk continuous_const).subtype_mk _⟩
  refine ⟨φ, ?_, ?_⟩
  · have : ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ φ =
        f.prodMk (.const X y₀) := by
      ext x <;> rfl
    rw [this]
  · have : (foldMap y₀).comp φ = f := by
      ext x
      rw [ContinuousMap.comp_apply, foldMap_apply]
      split_ifs with h <;> simp_all [φ]
    rw [this]

/-- The fold-map sum is symmetric: if `h` is a fold sum of `f` and `g`, it is one of `g` and `f`.
Catalogue: ht-con-group-operation-on-cohomotopy-classes-via-the-fold-map. -/
theorem isFoldSum_comm {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] (y₀ : Y) {f g h : C(X, Y)} (hs : f.IsFoldSum y₀ g h) : g.IsFoldSum y₀ f h := by
  obtain ⟨φ, h1, h2⟩ := hs
  let sw : C({p : Y × Y // p.1 = y₀ ∨ p.2 = y₀}, {p : Y × Y // p.1 = y₀ ∨ p.2 = y₀}) :=
    ⟨fun p ↦ ⟨p.1.swap, p.2.symm⟩, (continuous_swap.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨sw.comp φ, ?_, ?_⟩
  · have := (ContinuousMap.Homotopic.refl (ContinuousMap.prodSwap (α := Y) (β := Y))).comp h1
    convert this using 1 <;> ext x <;> rfl
  · have : (foldMap y₀).comp (sw.comp φ) = (foldMap y₀).comp φ := by
      ext x
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        foldMap_apply, foldMap_apply]
      rcases (φ x).2 with ha | ha <;> split_ifs <;> simp_all [sw]
    rw [this]
    exact h2

/-- On `π⁰(pt)` the fold sum of the basepoint class with itself is not the class of the antipode:
a map of a point into `S⁰ ∨ S⁰` deforming `(e₀, e₀)` is `(e₀, e₀)`, which folds to `e₀`.
Catalogue: ht-con-group-operation-on-cohomotopy-classes-via-the-fold-map. -/
theorem not_isFoldSum_basepoint_antipode :
    ¬ Cohomotopy.IsFoldSum (X := Unit) (k := 0) (Quot.mk _ (.const _ (basepoint 0)))
      (Quot.mk _ (.const _ (basepoint 0))) (Quot.mk _ (.const _ antipode)) := by
  rintro ⟨f, g, h, hf, hg, hh, φ, h1, h2⟩
  obtain rfl := eq_of_mk_eq hf
  obtain rfl := eq_of_mk_eq hg
  obtain rfl := eq_of_mk_eq hh
  have e1 : (φ ()).1.1 = basepoint 0 := congrArg (fun k : C(Unit, S 0) ↦ k ())
    (eq_of_homotopic ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp h1))
  have e2 : (φ ()).1.2 = basepoint 0 := congrArg (fun k : C(Unit, S 0) ↦ k ())
    (eq_of_homotopic ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp h1))
  have e3 := congrArg (fun k : C(Unit, S 0) ↦ k ()) (eq_of_homotopic h2)
  simp only [ContinuousMap.comp_apply, foldMap_apply, if_pos e1, e2,
    ContinuousMap.const_apply] at e3
  exact basepoint_ne_antipode e3

open PointedTopCat.CWCat in
/-- A constant functor (every restriction the identity of one pointed set) satisfies the
Mayer–Vietoris axiom on the complexes with any property `P`: compatible `a`, `b` are equal and glue
to themselves.
Catalogue: ht-def-mayer-vietoris-axiom. -/
theorem mayerVietorisAxiom_const (P : ObjectProperty PointedTopCat.CWCat.{u}) (Q : Pointed.{v}) :
    MayerVietorisAxiom P ((Functor.const P.FullSubcategoryᵒᵖ).obj Q) := by
  intro X A B D iA iB jA jB _ a b hab
  exact ⟨a, rfl, hab⟩

/-- The axiom is statable on the domain of Hatcher's Theorem 4E.2, the connected based CW
complexes. -/
example : PointedTopCat.CWCat.MayerVietorisAxiom.{0, 0} (fun X ↦ ConnectedSpace X.obj.right)
    ((Functor.const _).obj (Pointed.of PUnit.unit)) :=
  mayerVietorisAxiom_const.{0, 0} _ _

/-- The functor of subsets `X ↦ (Set X, univ)`, restriction by preimage, on the complexes with a
property `P`. -/
def setFunctor (P : ObjectProperty PointedTopCat.CWCat.{u}) : P.FullSubcategoryᵒᵖ ⥤ Pointed.{u}
    where
  obj X := ⟨Set X.unop.obj.obj.right, univ⟩
  map f := ⟨preimage f.unop.hom.hom.right.hom, preimage_univ⟩
  map_id _ := rfl
  map_comp _ _ := rfl

open PointedTopCat.CWCat in
/-- Subsets glue along a Mayer–Vietoris square, on the complexes with any property `P`: `a ⊆ A`,
`b ⊆ B` agreeing on `D = A ∩ B` are the restrictions of `iA(a) ∪ iB(b) ⊆ X`.
Catalogue: ht-def-mayer-vietoris-axiom. -/
theorem mayerVietorisAxiom_setFunctor (P : ObjectProperty PointedTopCat.CWCat.{u}) :
    MayerVietorisAxiom P (setFunctor P) := by
  rintro X A B D iA iB jA jB hsq (a : Set A.obj.obj.right) (b : Set B.obj.obj.right) hab
  change jA.hom.hom.right.hom ⁻¹' a = jB.hom.hom.right.hom ⁻¹' b at hab
  have hc (d : D.obj.obj.right) :
      iA.hom.hom.right.hom (jA.hom.hom.right.hom d) =
        iB.hom.hom.right.hom (jB.hom.hom.right.hom d) :=
    congrArg (fun k : D.obj ⟶ X.obj ↦ k.hom.right.hom d) hsq.comm
  have hint {y : X.obj.obj.right} (hA : y ∈ range iA.hom.hom.right.hom)
      (hB : y ∈ range iB.hom.hom.right.hom) :
      ∃ d, iA.hom.hom.right.hom (jA.hom.hom.right.hom d) = y := by
    have : y ∈ range (jA.hom ≫ iA.hom).hom.right.hom := by rw [hsq.inter]; exact ⟨hA, hB⟩
    exact this
  refine ⟨(iA.hom.hom.right.hom '' a ∪ iB.hom.hom.right.hom '' b : Set X.obj.obj.right), ?_, ?_⟩
  · change iA.hom.hom.right.hom ⁻¹' (iA.hom.hom.right.hom '' a ∪ iB.hom.hom.right.hom '' b) = a
    ext y
    constructor
    · rintro (⟨y', hy', hyy⟩ | ⟨z, hz, hzy⟩)
      · rwa [← hsq.isEmbedding_left.injective hyy]
      · obtain ⟨d, hd⟩ := hint ⟨y, rfl⟩ ⟨z, hzy⟩
        have hdA : jA.hom.hom.right.hom d = y := hsq.isEmbedding_left.injective hd
        have hdB : jB.hom.hom.right.hom d = z :=
          hsq.isEmbedding_right.injective (((hc d).symm.trans hd).trans hzy.symm)
        have hdb : d ∈ jB.hom.hom.right.hom ⁻¹' b := by
          change jB.hom.hom.right.hom d ∈ b
          rw [hdB]
          exact hz
        rw [← hab] at hdb
        rw [← hdA]
        exact hdb
    · intro hy
      exact Or.inl ⟨y, hy, rfl⟩
  · change iB.hom.hom.right.hom ⁻¹' (iA.hom.hom.right.hom '' a ∪ iB.hom.hom.right.hom '' b) = b
    ext y
    constructor
    · rintro (⟨y', hy', hyy⟩ | ⟨z, hz, hzy⟩)
      · obtain ⟨d, hd⟩ := hint ⟨y', hyy⟩ ⟨y, rfl⟩
        have hdA : jA.hom.hom.right.hom d = y' :=
          hsq.isEmbedding_left.injective (hd.trans hyy.symm)
        have hdB : jB.hom.hom.right.hom d = y :=
          hsq.isEmbedding_right.injective ((hc d).symm.trans hd)
        have hda : d ∈ jA.hom.hom.right.hom ⁻¹' a := by
          change jA.hom.hom.right.hom d ∈ a
          rw [hdA]
          exact hy'
        rw [hab] at hda
        rw [← hdB]
        exact hda
      · rwa [← hsq.isEmbedding_right.injective hzy]
    · intro hy
      exact Or.inr ⟨y, hy, rfl⟩

namespace WedgeS0

/-- A discrete space is a CW complex (every point a `0`-cell). -/
@[instance_reducible]
noncomputable def discreteCWSpace (T : Type) [TopologicalSpace T] [DiscreteTopology T] :
    CWSpace T where
  toCWComplex := CWComplex.ofDiscreteTopology

/-- A point of a discrete CW complex lies in its own open `0`-cell. -/
theorem mem_openCell_discrete (T : Type) [TopologicalSpace T] [DiscreteTopology T] (t : T) :
    letI := discreteCWSpace T
    t ∈ RelCWComplex.openCell (C := (univ : Set T)) 0 (⟨t, trivial⟩ : (univ : Set T)) := by
  let _ := discreteCWSpace T
  rw [RelCWComplex.openCell_zero_eq_singleton]
  rfl

/-- Every subset of a discrete CW complex is a subcomplex (its points as `0`-cells). -/
noncomputable def discreteSubcomplex (T : Type) [TopologicalSpace T] [DiscreteTopology T]
    (S : Set T) :
    letI := discreteCWSpace T
    RelCWComplex.Subcomplex (univ : Set T) :=
  letI := discreteCWSpace T
  have hcell (i : RelCWComplex.cell (C := (univ : Set T)) (D := ∅) 0) :
      RelCWComplex.openCell (C := (univ : Set T)) 0 i = {(i : univ).1} := by
    rw [RelCWComplex.openCell_zero_eq_singleton]
    rfl
  { carrier := S
    «I» := fun n ↦ match n with
      | 0 => {i | (i : univ).1 ∈ S}
      | _ + 1 => ∅
    closed' := isClosed_discrete S
    union' := by
      rw [empty_union]
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, ⟨j, hj⟩, hx⟩
        match n, j, hj, hx with
        | 0, j, hj, hx =>
          rw [hcell, mem_singleton_iff] at hx
          rw [hx]; exact hj
        | _ + 1, _, hj, _ => exact hj.elim
      · intro hx
        exact ⟨0, ⟨(⟨x, trivial⟩ : (univ : Set T)), hx⟩, by
          rw [hcell]; rfl⟩ }

/-- A discrete based space `(T, t)` as a based CW complex. -/
noncomputable def discreteCW (T : Type) [TopologicalSpace T] [DiscreteTopology T] (t : T) :
    PointedTopCat.CWCat.{0} :=
  ⟨PointedTopCat.of T t, discreteCWSpace T, (⟨t, trivial⟩ : (univ : Set T)),
    mem_openCell_discrete T t⟩

/-- The underlying space of `discreteCW T t` is discrete. -/
instance discreteTopology_discreteCW (T : Type) [TopologicalSpace T] [DiscreteTopology T]
    (t : T) : DiscreteTopology (discreteCW T t).obj.right :=
  inferInstanceAs (DiscreteTopology T)

/-- The based map between discrete based CW complexes given by a basepoint-preserving function. -/
noncomputable def discreteHom {T U : Type} [TopologicalSpace T] [DiscreteTopology T]
    [TopologicalSpace U] [DiscreteTopology U] {t : T} {u : U} (f : T → U) (hf : f t = u) :
    discreteCW T t ⟶ discreteCW U u :=
  ObjectProperty.homMk (Under.homMk (TopCat.ofHom ⟨f, continuous_of_discreteTopology⟩)
    (by ext x; exact hf))

/-- `S⁰ ∨ S⁰`: three points `{0, 1, 2}`, based at `0`. -/
noncomputable abbrev wedgeS0 : PointedTopCat.CWCat.{0} := discreteCW (Fin 3) 0

/-- `S⁰`: two points `{0, 1}`, based at `0`. -/
noncomputable abbrev sphere0 : PointedTopCat.CWCat.{0} := discreteCW (Fin 2) 0

/-- The point. -/
noncomputable abbrev point : PointedTopCat.CWCat.{0} := discreteCW (Fin 1) 0

/-- The first wedge summand `S⁰ → S⁰ ∨ S⁰`, `0 ↦ 0`, `1 ↦ 1`. -/
noncomputable def inlS0 : sphere0 ⟶ wedgeS0 := discreteHom ![0, 1] rfl

/-- The second wedge summand `S⁰ → S⁰ ∨ S⁰`, `0 ↦ 0`, `1 ↦ 2`. -/
noncomputable def inrS0 : sphere0 ⟶ wedgeS0 := discreteHom ![0, 2] rfl

/-- The basepoint `pt → S⁰`. -/
noncomputable def basepointS0 : point ⟶ sphere0 := discreteHom ![0] rfl

end WedgeS0

open PointedTopCat.CWCat WedgeS0 in
/-- The wedge `S⁰ ∨ S⁰` (three discrete points `{0, 1, 2}` based at `0`) is the union of its two
wedge summands `A = {0, 1}` and `B = {0, 2}`, proper subcomplexes of the discrete CW structure,
meeting in the basepoint `D = pt`: a Mayer–Vietoris square (Hatcher §4.E, p. 449).
Catalogue: ht-def-mayer-vietoris-axiom. -/
theorem mvSquare_wedgeS0_prepWitness :
    IsMayerVietorisSquare inlS0 inrS0 basepointS0 basepointS0 where
  comm := by
    ext x
    change Fin 1 at x
    fin_cases x
    rfl
  isEmbedding_left := by
    refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_of_discreteTopology ?_ (fun _ _ ↦ isClosed_discrete _)).isEmbedding
    change Function.Injective (![0, 1] : Fin 2 → Fin 3)
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  isEmbedding_right := by
    refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_of_discreteTopology ?_ (fun _ _ ↦ isClosed_discrete _)).isEmbedding
    change Function.Injective (![0, 2] : Fin 2 → Fin 3)
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  isEmbedding_inter := by
    refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_of_discreteTopology ?_ (fun _ _ ↦ isClosed_discrete _)).isEmbedding
    intro x y _
    exact Subsingleton.elim (α := Fin 1) x y
  subcomplex := ⟨discreteCWSpace (Fin 3), discreteSubcomplex (Fin 3) {0, 1},
    discreteSubcomplex (Fin 3) {0, 2}, by
      change ({0, 1} : Set (Fin 3)) = range (![0, 1] : Fin 2 → Fin 3)
      ext x; fin_cases x <;> simp, by
      change ({0, 2} : Set (Fin 3)) = range (![0, 2] : Fin 2 → Fin 3)
      ext x; fin_cases x <;> simp⟩
  cover := by
    change range (![0, 1] : Fin 2 → Fin 3) ∪ range ![0, 2] = univ
    ext x; fin_cases x <;> simp
  inter := by
    change range ((![0, 1] : Fin 2 → Fin 3) ∘ (![0] : Fin 1 → Fin 2)) =
      range ![0, 1] ∩ range ![0, 2]
    ext x; fin_cases x <;> simp

/-- Eckmann–Hilton duality in its basic form, reversing the arrows of a category, is Mathlib's
`Opposite`: in `Cᵒᵖ` the arrows `op X ⟶ op Y` are exactly the reversed arrows `f.op` of the
arrows `f : Y ⟶ X` of `C` (`Quiver.Hom.op` is a bijection), identities stay identities, and
composition is reversed (`f.op ≫ g.op = (g ≫ f).op`).
Catalogue: ht-def-eckmann-hilton-duality. -/
theorem opposite_reverses_arrows {C : Type u} [Category.{v} C] (X Y Z : C) :
    Function.Bijective (Quiver.Hom.op : (Y ⟶ X) → (Opposite.op X ⟶ Opposite.op Y)) ∧
      𝟙 (Opposite.op X) = (𝟙 X).op ∧ ∀ (f : Y ⟶ X) (g : Z ⟶ Y), f.op ≫ g.op = (g ≫ f).op :=
  ⟨⟨Quiver.Hom.op_inj, fun g ↦ ⟨g.unop, Quiver.Hom.op_unop g⟩⟩, rfl, fun _ _ ↦ rfl⟩

end Cohomotopy.Sanity
