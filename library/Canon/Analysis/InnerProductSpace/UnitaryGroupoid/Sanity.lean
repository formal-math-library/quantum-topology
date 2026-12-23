/-
Tests for the groupoid of finite-dimensional complex inner product spaces and unitary maps.
-/
import Canon.Analysis.InnerProductSpace.UnitaryGroupoid
import Canon.Lemmas.Analysis.EllTwoSequences
import Canon.Lemmas.Analysis.IsometryEquivCompact
import Canon.Lemmas.Topology.RightZeroCategory
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# Tests for `FVectPos.topologicalCategory`

* Morphisms: a morphism is complex-linear and preserves the inner products
  (`hom_apply_smul_add`, `inner_hom_apply`), and the morphisms from `V` to `W` are the
  complex-linear bijections preserving the inner products (`exists_hom_apply_eq_iff`); the
  adjoint of a morphism is its inverse (`inner_hom_apply_left`).
  Multiplication by `2` is a linear bijection that is not a morphism
  (`not_exists_hom_apply_eq_two_smul`).
* Objects: every finite-dimensional complex vector space with a positive definite Hermitian
  form is an object, unique up to a morphism (`exists_obj_of_core`), the sequence space `ℓ²(ℕ)`
  is not (`not_exists_linearEquiv_ellTwo`); two objects are isomorphic exactly when they have
  the same dimension (`nonempty_hom_iff_finrank_eq`), so that every object is isomorphic to a
  space `ℂⁿ` (`exists_hom_euclidean`).
* The unitary groups: the automorphisms of `ℂⁿ` are the maps given by the unitary matrices
  (`exists_hom_apply_eq_toEuclideanLin_iff`); those of an object of dimension one commute
  (`comp_comm_of_finrank_eq_one`).
* The qubit and the Pauli gates: `pauliX` swaps the two coordinates, is its own inverse, is not
  the identity and does not commute with `pauliZ`.
* The topology: convergence of morphisms is pointwise convergence (`tendsto_hom_iff`); the
  space of morphisms is compact and Hausdorff (`compactSpace_hom`, `t2Space_hom`) and, on a
  nonzero object, not discrete (`not_discreteTopology_hom`); inversion is a homeomorphism
  (`exists_homeomorph_inv`).
* Topological categories: a topological monoid is one with a single object
  (`ofTopologicalMonoid`), and each is a category enriched in topological spaces
  (`enrichedCategory`); composing with a fixed morphism on either side is continuous
  (`continuous_comp_right`, `continuous_comp_left`), which fails for a category with three
  morphisms and a topology on them (`not_exists_topHom_eq_topology`).  In a groupoid that is a
  topological category, composing with a morphism is a homeomorphism
  (`exists_homeomorph_comp_right`), and if an identity is an isolated point then every
  endomorphism of that object is (`isOpen_singleton_of_isOpen_singleton_id`).
-/

namespace FVectPos

namespace UnitaryGroupoidTest

open CategoryTheory Topology Filter

attribute [local instance] TopologicalCategory.topHom

universe u

/-! ### Plumbing -/

/-- The composite `f ≫ g` is the map `g ∘ f`. -/
theorem comp_apply_eq {V W X : FVectPos.{u}} (f : V ⟶ W) (g : W ⟶ X) (x : V) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- The identity morphism is the identity map. -/
theorem id_apply_eq (V : FVectPos.{u}) (x : V) : (𝟙 V : V ⟶ V) x = x :=
  rfl

/-- The inverse of a morphism is the inverse map. -/
theorem inv_apply_hom_apply {V W : FVectPos.{u}} (f : V ⟶ W) (x : V) :
    Groupoid.inv f (f x) = x :=
  LinearIsometryEquiv.symm_apply_apply (show V ≃ₗᵢ[ℂ] W from f) x

/-- Two morphisms that agree as maps are equal. -/
theorem hom_ext_apply {V W : FVectPos.{u}} {f g : V ⟶ W} (h : ∀ x, f x = g x) : f = g :=
  LinearIsometryEquiv.ext h

/-! ### Morphisms -/

/-- A morphism preserves the inner products. -/
theorem inner_hom_apply {V W : FVectPos.{u}} (f : V ⟶ W) (x y : V) :
    inner ℂ (f x) (f y) = inner ℂ x y :=
  LinearIsometryEquiv.inner_map_map (show V ≃ₗᵢ[ℂ] W from f) x y

/-- A morphism is complex-linear. -/
theorem hom_apply_smul_add {V W : FVectPos.{u}} (f : V ⟶ W) (c : ℂ) (x y : V) :
    f (c • x + y) = c • f x + f y := by
  have h1 := map_add (LinearIsometryEquiv.toLinearEquiv f) (c • x) y
  have h2 := map_smul (LinearIsometryEquiv.toLinearEquiv f) c x
  exact h1.trans (congrArg (fun w => w + f y) h2)

/-- The adjoint of a morphism is its inverse. -/
theorem inner_hom_apply_left {V W : FVectPos.{u}} (f : V ⟶ W) (x : V) (y : W) :
    inner ℂ (f x) y = inner ℂ x (Groupoid.inv f y) := by
  have h := inner_hom_apply f x (Groupoid.inv f y)
  have hy : f (Groupoid.inv f y) = y :=
    LinearIsometryEquiv.apply_symm_apply (show V ≃ₗᵢ[ℂ] W from f) y
  rw [hy] at h
  exact h

/-- The morphisms from `V` to `W` are the complex-linear bijections that preserve the inner
products. -/
theorem exists_hom_apply_eq_iff {V W : FVectPos.{u}} (e : V →ₗ[ℂ] W) :
    (∃ f : V ⟶ W, ∀ x, f x = e x) ↔
      Function.Bijective e ∧ ∀ x y, inner ℂ (e x) (e y) = inner ℂ x y := by
  constructor
  · rintro ⟨f, hf⟩
    have he : (e : V → W) = (show V ≃ₗᵢ[ℂ] W from f) := funext fun x => (hf x).symm
    refine ⟨he ▸ LinearIsometryEquiv.bijective _, fun x y => ?_⟩
    rw [← hf x, ← hf y]
    exact inner_hom_apply f x y
  · rintro ⟨hb, hi⟩
    exact ⟨show V ≃ₗᵢ[ℂ] W from (LinearEquiv.ofBijective e hb).isometryOfInner hi, fun x => rfl⟩

/-- Multiplication by `2` is a linear bijection of a nonzero object that is not a morphism. -/
theorem not_exists_hom_apply_eq_two_smul (V : FVectPos.{u}) [Nontrivial V] :
    ¬ ∃ f : V ⟶ V, ∀ x, f x = (2 : ℂ) • x := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have h1 : ‖f x‖ = ‖x‖ := LinearIsometryEquiv.norm_map (show V ≃ₗᵢ[ℂ] V from f) x
  rw [hf x, norm_smul] at h1
  have h2 : 0 < ‖x‖ := norm_pos_iff.2 hx
  norm_num at h1
  linarith

/-! ### Objects -/

/-- Every finite-dimensional complex vector space with a positive definite Hermitian form is an
object, with that form as its inner product, and the object is unique up to a morphism. -/
theorem exists_obj_of_core (E : Type u) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (c : InnerProductSpace.Core ℂ E) :
    ∃ (V : FVectPos.{u}) (e : E ≃ₗ[ℂ] V), (∀ x y, inner ℂ (e x) (e y) = c.inner x y) ∧
      ∀ (W : FVectPos.{u}) (e' : E ≃ₗ[ℂ] W), (∀ x y, inner ℂ (e' x) (e' y) = c.inner x y) →
        ∃ f : V ⟶ W, ∀ x, f (e x) = e' x := by
  let _ : NormedAddCommGroup E := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ E := InnerProductSpace.ofCore c.toCore
  exact ⟨⟨E, inferInstance, inferInstance, inferInstance⟩, LinearEquiv.refl ℂ E, fun x y => rfl,
    fun W e' h => ⟨show E ≃ₗᵢ[ℂ] W from e'.isometryOfInner h, fun x => rfl⟩⟩

/-- Two objects are isomorphic exactly when they have the same dimension. -/
theorem nonempty_hom_iff_finrank_eq (V W : FVectPos.{u}) :
    Nonempty (V ⟶ W) ↔ Module.finrank ℂ V = Module.finrank ℂ W := by
  constructor
  · rintro ⟨f⟩
    exact LinearEquiv.finrank_eq (show V ≃ₗᵢ[ℂ] W from f).toLinearEquiv
  · intro h
    exact ⟨show V ≃ₗᵢ[ℂ] W from
      (stdOrthonormalBasis ℂ V).equiv (stdOrthonormalBasis ℂ W) (finCongr h)⟩

/-- The sequence space `ℓ²(ℕ)` is not the space of an object: it is not finite-dimensional. -/
theorem not_exists_linearEquiv_ellTwo :
    ¬ ∃ V : FVectPos.{0}, Nonempty (V ≃ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2) := by
  rintro ⟨V, ⟨e⟩⟩
  exact EllTwo.not_finiteDimensional e.finiteDimensional

/-- The object `ℂⁿ` with its standard inner product. -/
noncomputable abbrev euclidean (n : ℕ) : FVectPos.{0} :=
  ⟨EuclideanSpace ℂ (Fin n), inferInstance, inferInstance, inferInstance⟩

/-- Every object is isomorphic to the space `ℂⁿ` with its standard inner product, for `n` its
dimension. -/
theorem exists_hom_euclidean (V : FVectPos.{0}) : ∃ n : ℕ, Nonempty (V ⟶ euclidean n) :=
  ⟨Module.finrank ℂ V, (nonempty_hom_iff_finrank_eq V (euclidean (Module.finrank ℂ V))).2
    (finrank_euclideanSpace_fin (𝕜 := ℂ)).symm⟩

/-! ### The unitary groups -/

/-- The automorphisms of an object of dimension one commute with each other. -/
theorem comp_comm_of_finrank_eq_one {V : FVectPos.{u}} (h : Module.finrank ℂ V = 1)
    (f g : V ⟶ V) : f ≫ g = g ≫ f := by
  obtain ⟨v, hv⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨a, ha⟩ := hv.2 (f v)
  obtain ⟨b, hb⟩ := hv.2 (g v)
  refine hom_ext_apply fun x => ?_
  obtain ⟨c, rfl⟩ := hv.2 x
  rw [comp_apply_eq, comp_apply_eq]
  have hf : ∀ (d : ℂ) (y : V), f (d • y) = d • f y :=
    fun d y => map_smul (show V ≃ₗᵢ[ℂ] V from f) d y
  have hg : ∀ (d : ℂ) (y : V), g (d • y) = d • g y :=
    fun d y => map_smul (show V ≃ₗᵢ[ℂ] V from g) d y
  rw [hf c v, hg c v, ← ha, ← hb, hg c (a • v), hg a v, hf c (b • v), hf b v, ← ha, ← hb,
    smul_comm a b v]

/-- The automorphisms of `ℂⁿ` with its standard inner product are the maps `x ↦ U x` given by
the unitary matrices `U`. -/
theorem exists_hom_apply_eq_toEuclideanLin_iff (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    (∃ f : euclidean n ⟶ euclidean n,
        ∀ x : EuclideanSpace ℂ (Fin n), f x = Matrix.toEuclideanLin U x) ↔
      U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  constructor
  · rintro ⟨f, hf⟩
    have h1 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U =
        ((Unitary.linearIsometryEquiv.symm
          (show EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) from f) :
            unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
      ContinuousLinearMap.ext fun x => (hf x).symm
    have h2 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U ∈
        unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
      h1 ▸ Subtype.property _
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul] at h2
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩
    · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective (h2.1.trans (map_one _).symm)
    · exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective (h2.2.trans (map_one _).symm)
  · intro hU
    have h2 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U ∈
        unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
      rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, (Unitary.mem_iff.1 hU).1,
        (Unitary.mem_iff.1 hU).2, map_one]
      exact ⟨rfl, rfl⟩
    exact ⟨show EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) from
      Unitary.linearIsometryEquiv ⟨_, h2⟩, fun x => rfl⟩

/-! ### The qubit and the Pauli gates -/

/-- The qubit: `ℂ²` with its standard inner product. -/
noncomputable abbrev qubit : FVectPos.{0} := euclidean 2

/-- The Pauli gate `X`: the unitary map of the qubit that swaps the two coordinates. -/
noncomputable def pauliX : qubit ⟶ qubit :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)

/-- The Pauli gate `Z`: the unitary map of the qubit that changes the sign of the second
coordinate. -/
noncomputable def pauliZ : qubit ⟶ qubit :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
    LinearIsometryEquiv.unitSMul (if i = 0 then (1 : ℂ) else -1) (by split_ifs <;> simp)

/-- The gate `X` swaps the two coordinates. -/
theorem pauliX_apply (v : EuclideanSpace ℂ (Fin 2)) : pauliX v = !₂[v 1, v 0] := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> rfl

/-- The gate `Z` changes the sign of the second coordinate. -/
theorem pauliZ_apply (v : EuclideanSpace ℂ (Fin 2)) : pauliZ v = !₂[v 0, -v 1] := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact one_mul (v 0)
  · exact neg_one_mul (v 1)

/-- The gate `X` is its own inverse. -/
theorem pauliX_comp_pauliX : pauliX ≫ pauliX = 𝟙 qubit := by
  refine hom_ext_apply fun v => (pauliX_apply (pauliX v)).trans (PiLp.ext fun i => ?_)
  fin_cases i <;> rfl

/-- The gate `X` is not the identity. -/
theorem pauliX_ne_id : pauliX ≠ 𝟙 qubit := by
  intro h
  have h1 : pauliX (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
    congrArg (fun g : qubit ⟶ qubit => g (EuclideanSpace.single 0 1)) h
  have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 0)
    ((pauliX_apply (EuclideanSpace.single 0 1)).symm.trans h1)
  simp at h2

/-- The gates `X` and `Z` do not commute: the automorphisms of the qubit are not a commutative
group. -/
theorem pauliX_comp_pauliZ_ne : pauliX ≫ pauliZ ≠ pauliZ ≫ pauliX := by
  intro h
  have h1 : pauliZ (pauliX (EuclideanSpace.single 0 1)) =
      pauliX (pauliZ (EuclideanSpace.single 0 1)) :=
    congrArg (fun g : qubit ⟶ qubit => g (EuclideanSpace.single 0 1)) h
  rw [pauliX_apply (EuclideanSpace.single 0 1), pauliZ_apply (EuclideanSpace.single 0 1),
    pauliZ_apply, pauliX_apply] at h1
  have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 1) h1
  simp at h2
  norm_num at h2

/-! ### The topology -/

/-- Convergence in the space of morphisms from `V` to `W` is pointwise convergence. -/
theorem tendsto_hom_iff {V W : FVectPos.{u}} {α : Type*} (l : Filter α) (F : α → (V ⟶ W))
    (f : V ⟶ W) :
    Tendsto F l (𝓝 f) ↔ ∀ x, Tendsto (fun a => F a x) l (𝓝 (f x)) := by
  have h1 : IsInducing fun f : V ⟶ W =>
      (LinearIsometryEquiv.toLinearIsometry f).toContinuousLinearMap := ⟨rfl⟩
  have h2 : IsInducing fun (f : V ⟶ W) (x : V) => f x :=
    ContinuousLinearMap.isInducing_coeFn_of_finiteDimensional.comp h1
  exact h2.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- The space of morphisms from `V` to `W` is compact. -/
theorem compactSpace_hom (V W : FVectPos.{u}) : CompactSpace (V ⟶ W) := by
  have h1 : IsInducing fun f : V ⟶ W =>
      (LinearIsometryEquiv.toLinearIsometry f).toContinuousLinearMap := ⟨rfl⟩
  refine isCompact_univ_iff.1 (h1.isCompact_iff.2 ?_)
  rw [Set.image_univ]
  exact LinearIsometryEquiv.isCompact_range_toContinuousLinearMap

/-- The space of morphisms from `V` to `W` is Hausdorff. -/
theorem t2Space_hom (V W : FVectPos.{u}) : T2Space (V ⟶ W) := by
  have h1 : IsEmbedding fun f : V ⟶ W =>
      (LinearIsometryEquiv.toLinearIsometry f).toContinuousLinearMap :=
    ⟨⟨rfl⟩, fun f g h => LinearIsometryEquiv.ext fun x => congrArg (fun A => A x) h⟩
  exact h1.t2Space

/-- The space of automorphisms of a nonzero object is not discrete. -/
theorem not_discreteTopology_hom (V : FVectPos.{u}) [Nontrivial V] :
    ¬ DiscreteTopology (V ⟶ V) := by
  intro hd
  obtain ⟨z, hz1, hzne, hz⟩ := Complex.exists_seq_norm_eq_one_tendsto_one
  let F : ℕ → (V ⟶ V) := fun n => LinearIsometryEquiv.unitSMul (z n) (hz1 n)
  have ht : Tendsto F atTop (𝓝 (𝟙 V)) := by
    refine (tendsto_hom_iff _ _ _).2 fun x => ?_
    have h3 := hz.smul_const x
    rw [one_smul] at h3
    exact h3
  have hev : ∀ᶠ n in atTop, F n ∈ ({𝟙 V} : Set (V ⟶ V)) :=
    ht.eventually_mem ((isOpen_discrete _).mem_nhds rfl)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have h4 : z n • x = x := congrArg (fun g : V ⟶ V => g x) hn
  have h5 : (z n - 1) • x = 0 := by rw [sub_smul, one_smul, h4, sub_self]
  rcases smul_eq_zero.1 h5 with h | h
  · exact hzne n (sub_eq_zero.1 h)
  · exact hx h

/-- Inversion is a homeomorphism from the space of morphisms `V ⟶ W` to that of morphisms
`W ⟶ V`. -/
theorem exists_homeomorph_inv (V W : FVectPos.{u}) :
    ∃ e : (V ⟶ W) ≃ₜ (W ⟶ V), ∀ f, e f = Groupoid.inv f :=
  ⟨{ toFun := fun f => Groupoid.inv f
     invFun := fun f => Groupoid.inv f
     left_inv := fun f => LinearIsometryEquiv.symm_symm f
     right_inv := fun f => LinearIsometryEquiv.symm_symm f
     continuous_toFun := LinearIsometryEquiv.continuous_symm_induced
     continuous_invFun := LinearIsometryEquiv.continuous_symm_induced }, fun _ => rfl⟩

/-! ### Topological categories -/

section Class

universe v w

/-- A topological monoid is a topological category with one object: the morphisms are the
elements of the monoid, with its topology. -/
abbrev ofTopologicalMonoid (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M] :
    TopologicalCategory (SingleObj M) where
  topHom _ _ := inferInstanceAs (TopologicalSpace M)
  continuous_comp _ _ _ := (continuous_snd (X := M) (Y := M)).mul continuous_fst

/-- A topological category is a category enriched in topological spaces: the object of
morphisms from `X` to `Y` is the space `X ⟶ Y`, and the composition is that of the category. -/
abbrev enrichedCategory (C : Type w) [Category.{v} C] [TopologicalCategory C] :
    EnrichedCategory TopCat.{v} C where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ => 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, TopologicalCategory.continuous_comp X Y Z⟩
  id_comp X Y := by
    ext (f : X ⟶ Y)
    exact Category.id_comp f
  comp_id X Y := by
    ext (f : X ⟶ Y)
    exact Category.comp_id f
  assoc W X Y Z := by
    ext ⟨(f : W ⟶ X), (g : X ⟶ Y), (h : Y ⟶ Z)⟩
    exact Category.assoc f g h

/-- The category with one object and the morphisms `0`, `1`, `2`, where the composite of `x`
and `y` is `x` if `y = 0` and `y` otherwise, is not a topological category for the topology on
the morphisms whose open sets are `∅`, `{1}` and the whole set: composing with `1` on the left
is not continuous. -/
theorem not_exists_topHom_eq_topology :
    ¬ ∃ T : @TopologicalCategory Unit RightZeroCategory.category,
      ∀ X Y : Unit,
        @TopologicalCategory.topHom Unit RightZeroCategory.category T X Y =
          RightZeroCategory.topology := by
  rintro ⟨T, hT⟩
  have h := @TopologicalCategory.continuous_comp Unit RightZeroCategory.category T () () ()
  rw [hT () ()] at h
  exact RightZeroCategory.not_continuous_comp h

variable {C : Type w} [Category.{v} C] [TopologicalCategory C]

/-- Composing with a fixed morphism on the right is continuous. -/
theorem continuous_comp_right {X Y Z : C} (g : Y ⟶ Z) : Continuous fun f : X ⟶ Y => f ≫ g :=
  (TopologicalCategory.continuous_comp X Y Z).comp
    (Continuous.prodMk continuous_id continuous_const)

/-- Composing with a fixed morphism on the left is continuous. -/
theorem continuous_comp_left {X Y Z : C} (f : X ⟶ Y) : Continuous fun g : Y ⟶ Z => f ≫ g :=
  (TopologicalCategory.continuous_comp X Y Z).comp
    (Continuous.prodMk continuous_const continuous_id)

variable {G : Type w} [Groupoid.{v} G] [TopologicalCategory G]

/-- In a groupoid that is a topological category, composing with a morphism `g : Y ⟶ Z` is a
homeomorphism from `X ⟶ Y` to `X ⟶ Z`. -/
theorem exists_homeomorph_comp_right {X Y Z : G} (g : Y ⟶ Z) :
    ∃ e : (X ⟶ Y) ≃ₜ (X ⟶ Z), ∀ f, e f = f ≫ g :=
  ⟨{ toFun := fun f => f ≫ g
     invFun := fun f => f ≫ Groupoid.inv g
     left_inv := fun f => by
       show (f ≫ g) ≫ Groupoid.inv g = f
       rw [Category.assoc, Groupoid.comp_inv, Category.comp_id]
     right_inv := fun f => by
       show (f ≫ Groupoid.inv g) ≫ g = f
       rw [Category.assoc, Groupoid.inv_comp, Category.comp_id]
     continuous_toFun := continuous_comp_right g
     continuous_invFun := continuous_comp_right (Groupoid.inv g) }, fun _ => rfl⟩

/-- In a groupoid that is a topological category, if the identity of `X` is an isolated point
of the space of endomorphisms of `X`, then so is every endomorphism of `X`. -/
theorem isOpen_singleton_of_isOpen_singleton_id {X : G} (h : IsOpen ({𝟙 X} : Set (X ⟶ X)))
    (f : X ⟶ X) : IsOpen ({f} : Set (X ⟶ X)) := by
  have he : ({f} : Set (X ⟶ X)) = (fun g : X ⟶ X => g ≫ Groupoid.inv f) ⁻¹' {𝟙 X} := by
    ext g
    rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact Groupoid.comp_inv g
    · intro hg
      have h2 := congrArg (fun k : X ⟶ X => k ≫ f) hg
      simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id, Category.id_comp] at h2
      exact h2
  rw [he]
  exact h.preimage (continuous_comp_right (Groupoid.inv f))

end Class

end UnitaryGroupoidTest

end FVectPos
