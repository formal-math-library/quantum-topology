/-
Tests of graded maps of cubes of graded modules.
-/
import Canon.Algebra.Category.ModuleCat.CubeMapDegree
import Canon.Lemmas.Algebra.ConcentratedGrading
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Tests of graded maps of cubes

* Cubes over the graded modules: homogeneous elements of two different degrees vanish, the
  homogeneous parts span, the gradings can be shifted.  The constant cube at the ring `R`, placed
  in any degree at each vertex, is one; its structure maps are graded of non-zero degrees when
  the degrees differ.  The zero submodules, or the whole module in every degree, are no grading.
  The Laurent polynomials with `T` in degree `1` at one vertex and in degree `2` at the other,
  joined by the identity, are no cube over the graded modules: the identity is not a graded map.
* Properties of maps: the identity has degree `0`, degrees add under composition, the zero map
  has every degree, sums of maps of degree `i` have degree `i`; a map has degree `i` exactly when
  it preserves degrees into the cube with the gradings shifted by `i`; a map of degree `i`
  carries the component of degree `n` of an element to the component of degree `n + i` of its
  image, and the degree of a map that does not kill every homogeneous element is unique.
* Examples: on the constant cube at the ring `R`, graded in degree `d` at the source and in
  degree `e` at the target, the multiplication by `r` has degree `i` exactly when `r = 0` or
  `i = e - d`; the identity of `ℤ` from degree `0` to degree `1` has degree `1`, not `0` and
  not `-1`; a map whose components have different degrees at different vertices has no degree.
  On the Laurent polynomials with their usual grading the multiplication by `T ^ k` has degree
  `k` only, and the multiplication by `1 + T` has no degree.
-/

namespace CubeMapDegreeSanity

open CategoryTheory ModuleCat Submodule

universe u v w

section GradedCube

variable {R : Type u} [Ring R] {I : Type v} {V : Finset I ⥤ ModuleCat.{w} R}
  {𝓥 : ∀ L, ℤ → Submodule R (V.obj L)}

/-- In a cube over the graded modules, an element that is homogeneous of two different degrees
is zero. -/
theorem eq_zero_of_mem_of_mem (h : IsGradedCube V 𝓥) {L : Finset I} {n m : ℤ} (hnm : n ≠ m)
    {x : V.obj L} (hn : x ∈ 𝓥 L n) (hm : x ∈ 𝓥 L m) : x = 0 := by
  have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 (h.1 L)).1
  exact (Submodule.disjoint_def.1 (hind.pairwiseDisjoint hnm)) x hn hm

/-- In a cube over the graded modules, every module is spanned by its homogeneous parts. -/
theorem iSup_eq_top (h : IsGradedCube V 𝓥) (L : Finset I) : ⨆ n, 𝓥 L n = ⊤ :=
  ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 (h.1 L)).2

/-- The gradings of a cube over the graded modules can be shifted: the part of degree `n` of the
shifted cube is the part of degree `n + i`. -/
theorem isGradedCube_shift (h : IsGradedCube V 𝓥) (i : ℤ) :
    IsGradedCube V (fun L n => 𝓥 L (n + i)) := by
  refine ⟨fun L => ?_, fun {L L'} f => ?_⟩
  · obtain ⟨a, b⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 (h.1 L)
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨a.comp (add_left_injective i), ((Equiv.addRight i).iSup_comp (g := 𝓥 L)).trans b⟩
  · obtain ⟨d, hd⟩ := h.2 f
    refine ⟨d, fun n x hx => ?_⟩
    have h1 := hd (n + i) x hx
    rwa [add_right_comm] at h1

end GradedCube

section Properties

variable {R : Type u} [Ring R] {I : Type v} {U V W : Finset I ⥤ ModuleCat.{w} R}
  {𝓤 : ∀ L, ℤ → Submodule R (U.obj L)} {𝓥 : ∀ L, ℤ → Submodule R (V.obj L)}
  {𝓦 : ∀ L, ℤ → Submodule R (W.obj L)}

/-- The identity map of a cube over the graded modules has degree `0`. -/
theorem isCubeMapOfDegree_id (hV : IsGradedCube V 𝓥) : IsCubeMapOfDegree 𝓥 𝓥 (𝟙 V) 0 :=
  ⟨hV, hV, fun L n x hx => by simpa using hx⟩

/-- Degrees add under composition. -/
theorem isCubeMapOfDegree_comp {ψ : U ⟶ V} {φ : V ⟶ W} {i j : ℤ}
    (hψ : IsCubeMapOfDegree 𝓤 𝓥 ψ i) (hφ : IsCubeMapOfDegree 𝓥 𝓦 φ j) :
    IsCubeMapOfDegree 𝓤 𝓦 (ψ ≫ φ) (i + j) := by
  refine ⟨hψ.1, hφ.2.1, fun L n x hx => ?_⟩
  have h := hφ.2.2 L (n + i) _ (hψ.2.2 L n x hx)
  rw [add_assoc] at h
  simpa using h

/-- The zero map of cubes over the graded modules has every degree. -/
theorem isCubeMapOfDegree_zero (hV : IsGradedCube V 𝓥) (hW : IsGradedCube W 𝓦) (i : ℤ) :
    IsCubeMapOfDegree 𝓥 𝓦 (0 : V ⟶ W) i :=
  ⟨hV, hW, fun L n x _ => by simp⟩

/-- The sum of two maps of degree `i` has degree `i`. -/
theorem isCubeMapOfDegree_add {ψ φ : V ⟶ W} {i : ℤ} (hψ : IsCubeMapOfDegree 𝓥 𝓦 ψ i)
    (hφ : IsCubeMapOfDegree 𝓥 𝓦 φ i) : IsCubeMapOfDegree 𝓥 𝓦 (ψ + φ) i :=
  ⟨hψ.1, hψ.2.1, fun L n x hx => by simpa using add_mem (hψ.2.2 L n x hx) (hφ.2.2 L n x hx)⟩

/-- A map of degree `i` to `W` is a degree-preserving map to the cube `W` with its gradings
shifted so that the part of degree `n` is the part of degree `n + i` of `W`. -/
theorem isCubeMapOfDegree_iff_shift (ψ : V ⟶ W) (i : ℤ) :
    IsCubeMapOfDegree 𝓥 𝓦 ψ i ↔ IsCubeMapOfDegree 𝓥 (fun L n => 𝓦 L (n + i)) ψ 0 := by
  constructor
  · intro h
    exact ⟨h.1, isGradedCube_shift h.2.1 i, fun L n x hx => by simpa using h.2.2 L n x hx⟩
  · intro h
    have hW : IsGradedCube W 𝓦 := by
      have h1 := isGradedCube_shift h.2.1 (-i)
      have h2 : (fun L n => 𝓦 L (n + -i + i)) = 𝓦 := by
        funext L n
        rw [neg_add_cancel_right]
      rwa [h2] at h1
    exact ⟨h.1, hW, fun L n x hx => by simpa using h.2.2 L n x hx⟩

/-- A map of degree `i` carries the component of degree `n` of an element to the component of
degree `n + i` of its image, and among cubes over the graded modules this characterises the maps
of degree `i`. -/
theorem isCubeMapOfDegree_iff_decompose (hV : IsGradedCube V 𝓥) (hW : IsGradedCube W 𝓦)
    [∀ L, DirectSum.Decomposition (𝓥 L)] [∀ L, DirectSum.Decomposition (𝓦 L)] (ψ : V ⟶ W)
    (i : ℤ) :
    IsCubeMapOfDegree 𝓥 𝓦 ψ i ↔ ∀ (L : Finset I) (x : V.obj L) (n : ℤ),
      (DirectSum.decompose (𝓦 L) ((ψ.app L).hom x) (n + i) : W.obj L) =
        (ψ.app L).hom (DirectSum.decompose (𝓥 L) x n : V.obj L) := by
  classical
  constructor
  · intro h L x n
    conv_lhs => rw [← DirectSum.sum_support_decompose (𝓥 L) x]
    rw [map_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
      AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single n]
    · exact DirectSum.decompose_of_mem_same _ (h.2.2 L n _ (SetLike.coe_mem _))
    · intro m _ hm
      exact DirectSum.decompose_of_mem_ne _ (h.2.2 L m _ (SetLike.coe_mem _))
        (fun h' => hm (add_right_cancel h'))
    · intro hn
      have h0 : (DirectSum.decompose (𝓥 L) x n : V.obj L) = 0 := by
        simpa using hn
      rw [h0, map_zero, DirectSum.decompose_zero]
      rfl
  · intro h
    refine ⟨hV, hW, fun L n x hx => ?_⟩
    have h1 := h L x n
    rw [DirectSum.decompose_of_mem_same _ hx] at h1
    rw [← h1]
    exact SetLike.coe_mem _

/-- A map that does not kill every homogeneous element has at most one degree. -/
theorem isCubeMapOfDegree_unique {ψ : V ⟶ W} {i j : ℤ} (hi : IsCubeMapOfDegree 𝓥 𝓦 ψ i)
    (hj : IsCubeMapOfDegree 𝓥 𝓦 ψ j) {L : Finset I} {n : ℤ} {x : V.obj L} (hx : x ∈ 𝓥 L n)
    (hne : (ψ.app L).hom x ≠ 0) : i = j := by
  by_contra hij
  exact hne (eq_zero_of_mem_of_mem hi.2.1 (fun h' : n + i = n + j => hij (add_left_cancel h'))
    (hi.2.2 L n x hx) (hj.2.2 L n x hx))

end Properties

section Examples

variable (R : Type u) [CommRing R] (I : Type v)

/-- The constant `I`-cube at the module `R`. -/
abbrev constCube : Finset I ⥤ ModuleCat.{u} R :=
  (Functor.const (Finset I)).obj (ModuleCat.of R R)

/-- The map of constant cubes all of whose components are the multiplication by `r`. -/
abbrev scalarMap (r : R) : constCube R I ⟶ constCube R I :=
  (Functor.const (Finset I)).map (ModuleCat.ofHom (r • LinearMap.id))

variable {R I}

/-- The constant cube at `R`, with `R` placed in degree `f L` at the vertex `L`, is a cube over
the graded modules: its structure map from `L` to `L'` is the identity of `R`, a graded map of
degree `f L' - f L`. -/
theorem isGradedCube_constCube (f : Finset I → ℤ) :
    IsGradedCube (constCube R I) (fun L => concentrated R (f L)) := by
  refine ⟨fun L => isInternal_concentrated R (f L), fun {L L'} _ => ⟨f L' - f L, fun n x hx => ?_⟩⟩
  rcases (mem_concentrated (R := R)).mp hx with rfl | rfl
  · simp
  · simp

/-- The zero submodules are no grading of `ℤ`: with them the identity of the constant cube is
not a graded map of cubes over the graded modules. -/
theorem not_isCubeMapOfDegree_bot :
    ¬ IsCubeMapOfDegree (fun (_ : Finset PUnit.{1}) (_ : ℤ) => (⊥ : Submodule ℤ ℤ))
      (fun _ _ => ⊥) (𝟙 (constCube ℤ PUnit.{1})) 0 := by
  intro h
  have h1 := iSup_eq_top h.1 ∅
  simp at h1

/-- The whole module in every degree is no grading of `ℤ`: with it the identity of the constant
cube is not a graded map of cubes over the graded modules. -/
theorem not_isCubeMapOfDegree_top :
    ¬ IsCubeMapOfDegree (fun (_ : Finset PUnit.{1}) (_ : ℤ) => (⊤ : Submodule ℤ ℤ))
      (fun _ _ => ⊤) (𝟙 (constCube ℤ PUnit.{1})) 0 := by
  intro h
  have h1 := eq_zero_of_mem_of_mem h.1 (L := ∅) (n := 0) (m := 1) (by decide) (x := (1 : ℤ))
    trivial trivial
  exact one_ne_zero (α := ℤ) h1

/-- The multiplication by `r` from `R` in degree `d` to `R` in degree `e` has degree `i` exactly
when `r = 0` or `i = e - d`. -/
theorem isCubeMapOfDegree_scalarMap_iff (r : R) (d e i : ℤ) :
    IsCubeMapOfDegree (fun _ => concentrated R d) (fun _ => concentrated R e) (scalarMap R I r) i ↔
      r = 0 ∨ i = e - d := by
  constructor
  · intro h
    have h1 := h.2.2 ∅ d (1 : R) (mem_concentrated_self (R := R) 1)
    simp only [Functor.const_obj_obj, Functor.const_map_app, hom_ofHom, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, mul_one, mem_concentrated] at h1
    rcases h1 with h1 | h1
    · exact Or.inr (by omega)
    · exact Or.inl h1
  · intro h
    refine ⟨isGradedCube_constCube _, isGradedCube_constCube _, fun L n x hx => ?_⟩
    rcases h with rfl | rfl
    · simp
    · rcases (mem_concentrated (R := R)).mp hx with rfl | rfl
      · simp
      · simp

/-- The identity of `R`, from degree `d` to degree `e`, has degree `e - d`. -/
theorem isCubeMapOfDegree_id_concentrated (d e : ℤ) :
    IsCubeMapOfDegree (fun _ => concentrated R d) (fun _ => concentrated R e)
      (𝟙 (constCube R I)) (e - d) := by
  refine ⟨isGradedCube_constCube _, isGradedCube_constCube _, fun L n x hx => ?_⟩
  rcases (mem_concentrated (R := R)).mp hx with rfl | rfl
  · simp
  · simp

/-- The identity of `ℤ`, from degree `0` to degree `1`, has degree `1`. -/
theorem isCubeMapOfDegree_one :
    IsCubeMapOfDegree (fun _ => concentrated ℤ 0) (fun _ => concentrated ℤ 1)
      (𝟙 (constCube ℤ PUnit.{1})) 1 :=
  isCubeMapOfDegree_id_concentrated 0 1

/-- The identity of `ℤ`, from degree `0` to degree `1`, does not preserve degrees. -/
theorem not_isCubeMapOfDegree_zero :
    ¬ IsCubeMapOfDegree (fun _ => concentrated ℤ 0) (fun _ => concentrated ℤ 1)
      (𝟙 (constCube ℤ PUnit.{1})) 0 := by
  intro h
  have h1 := h.2.2 ∅ 0 (1 : ℤ) (mem_concentrated_self (R := ℤ) 1)
  simp at h1

/-- The identity of `ℤ`, from degree `0` to degree `1`, does not lower degrees by `1`. -/
theorem not_isCubeMapOfDegree_neg_one :
    ¬ IsCubeMapOfDegree (fun _ => concentrated ℤ 0) (fun _ => concentrated ℤ 1)
      (𝟙 (constCube ℤ PUnit.{1})) (-1) := by
  intro h
  have h1 := h.2.2 ∅ 0 (1 : ℤ) (mem_concentrated_self (R := ℤ) 1)
  simp at h1

/-- The identity of `ℤ` in degree `1` has degree `0`. -/
theorem isCubeMapOfDegree_id_one :
    IsCubeMapOfDegree (fun _ => concentrated ℤ 1) (fun _ => concentrated ℤ 1)
      (𝟙 (constCube ℤ PUnit.{1})) 0 :=
  isCubeMapOfDegree_id (isGradedCube_constCube _)

/-- The zero map of `ℤ` in degree `0` has degree `5`. -/
theorem isCubeMapOfDegree_zero_five :
    IsCubeMapOfDegree (fun _ => concentrated ℤ 0) (fun _ => concentrated ℤ 0)
      (0 : constCube ℤ PUnit.{1} ⟶ constCube ℤ PUnit.{1}) 5 :=
  isCubeMapOfDegree_zero (isGradedCube_constCube _) (isGradedCube_constCube _) 5

/-- The identity of `ℤ`, from degree `1` to degree `5`, does not preserve degrees, although
it does so on the part of degree `0`, which is zero. -/
theorem not_isCubeMapOfDegree_one_five :
    ¬ IsCubeMapOfDegree (fun _ => concentrated ℤ 1) (fun _ => concentrated ℤ 5)
      (𝟙 (constCube ℤ PUnit.{1})) 0 := by
  intro h
  have h1 := h.2.2 ∅ 1 (1 : ℤ) (mem_concentrated_self (R := ℤ) 1)
  simp at h1

/-- The cube with `ℤ` in degree `|L|` at the vertex `L` and the identity as structure map is a
cube over the graded modules, its structure map from `∅` being a graded map of degree `1`; its
identity map has degree `0`. -/
theorem isCubeMapOfDegree_id_card :
    IsCubeMapOfDegree (fun L : Finset PUnit.{1} => concentrated ℤ L.card)
      (fun L : Finset PUnit.{1} => concentrated ℤ L.card) (𝟙 (constCube ℤ PUnit.{1})) 0 :=
  isCubeMapOfDegree_id (isGradedCube_constCube _)

/-- A map that has degree `0` at the empty subset and degree `1` at the other vertex of the
`1`-cube is not graded of degree `0`: the degree is asked of every component. -/
theorem not_isCubeMapOfDegree_card :
    ¬ IsCubeMapOfDegree (fun _ => concentrated ℤ 0)
      (fun L : Finset PUnit.{1} => concentrated ℤ L.card) (𝟙 (constCube ℤ PUnit.{1})) 0 := by
  intro h
  have h1 := h.2.2 {PUnit.unit} 0 (1 : ℤ) (mem_concentrated_self (R := ℤ) 1)
  simp at h1

/-- A map whose components have different degrees has no degree at all. -/
theorem not_isCubeMapOfDegree_card_any (i : ℤ) :
    ¬ IsCubeMapOfDegree (fun _ => concentrated ℤ 0)
      (fun L : Finset PUnit.{1} => concentrated ℤ L.card) (𝟙 (constCube ℤ PUnit.{1})) i := by
  intro h
  have h0 := h.2.2 ∅ 0 (1 : ℤ) (mem_concentrated_self (R := ℤ) 1)
  have h1 := h.2.2 {PUnit.unit} 0 (1 : ℤ) (mem_concentrated_self (R := ℤ) 1)
  simp at h0 h1
  omega

end Examples

section Laurent

open AddMonoidAlgebra

variable (I : Type)

/-- The constant `I`-cube at the Laurent polynomials `ℤ[T, T⁻¹]`, as a module over `ℤ`. -/
noncomputable abbrev laurentCube : Finset I ⥤ ModuleCat.{0} ℤ :=
  (Functor.const (Finset I)).obj (ModuleCat.of ℤ (AddMonoidAlgebra ℤ ℤ))

/-- The map of the constant cube at the Laurent polynomials all of whose components are the
multiplication by `p`. -/
noncomputable abbrev laurentMul (p : AddMonoidAlgebra ℤ ℤ) : laurentCube I ⟶ laurentCube I :=
  (Functor.const (Finset I)).map (ModuleCat.ofHom (LinearMap.mulLeft ℤ p))

variable {I}

/-- The monomial `r T ^ k` is homogeneous of degree `n` for the grading with `T ^ k` in degree
`c k` exactly when `r = 0` or `c k = n`. -/
theorem single_mem_gradeBy_iff (c : ℤ → ℤ) (k n r : ℤ) :
    (single k r : AddMonoidAlgebra ℤ ℤ) ∈ gradeBy ℤ c n ↔ r = 0 ∨ c k = n := by
  constructor
  · intro h
    by_cases hr : r = 0
    · exact Or.inl hr
    · exact Or.inr (h k (by simp [hr]))
  · rintro (rfl | rfl)
    · simp
    · exact single_mem_gradeBy c k r

/-- The Laurent polynomials, with `T ^ k` in degree `k` at every vertex, form a cube over the
graded modules. -/
theorem isGradedCube_laurentCube :
    IsGradedCube (laurentCube I) (fun _ => gradeBy ℤ ⇑(AddMonoidHom.id ℤ)) :=
  ⟨fun _ => gradeBy.isInternal _, fun {_ _} _ => ⟨0, fun n x hx => by simpa using hx⟩⟩

/-- The multiplication by `T ^ k` on the Laurent polynomials has degree `k`, and no other
degree. -/
theorem isCubeMapOfDegree_laurentMul_single_iff (k i : ℤ) :
    IsCubeMapOfDegree (fun _ => gradeBy ℤ ⇑(AddMonoidHom.id ℤ))
      (fun _ => gradeBy ℤ ⇑(AddMonoidHom.id ℤ)) (laurentMul I (single k 1)) i ↔ i = k := by
  constructor
  · intro h
    have h1 := h.2.2 ∅ 0 (single 0 1) (single_mem_gradeBy _ 0 1)
    simp only [Functor.const_obj_obj, Functor.const_map_app, hom_ofHom, LinearMap.mulLeft_apply,
      single_mul_single, add_zero, mul_one, single_mem_gradeBy_iff] at h1
    simpa [eq_comm] using h1
  · rintro rfl
    refine ⟨isGradedCube_laurentCube, isGradedCube_laurentCube, fun L n x hx => ?_⟩
    have h1 := SetLike.mul_mem_graded (A := gradeBy ℤ ⇑(AddMonoidHom.id ℤ))
      (single_mem_gradeBy (⇑(AddMonoidHom.id ℤ)) i (1 : ℤ)) hx
    rw [add_comm] at h1
    simpa using h1

/-- The multiplication by `1 + T` on the Laurent polynomials is a map of cubes over the graded
modules that is not graded of any degree: it sends `1`, of degree `0`, to `1 + T`, which is not
homogeneous. -/
theorem not_isCubeMapOfDegree_laurentMul_one_add (i : ℤ) :
    ¬ IsCubeMapOfDegree (fun _ => gradeBy ℤ ⇑(AddMonoidHom.id ℤ))
      (fun _ => gradeBy ℤ ⇑(AddMonoidHom.id ℤ))
      (laurentMul PUnit.{1} (single 0 1 + single 1 1)) i := by
  intro h
  have h1 := h.2.2 ∅ 0 (single 0 1) (single_mem_gradeBy _ 0 1)
  simp only [Functor.const_obj_obj, Functor.const_map_app, hom_ofHom, LinearMap.mulLeft_apply,
    add_mul, single_mul_single, add_zero, mul_one] at h1
  have h2 : (0 : ℤ) = 0 + i := h1 0 (by simp)
  have h3 : (1 : ℤ) = 0 + i := h1 1 (by simp)
  omega

/-- The Laurent polynomials with `T ^ k` in degree `(|L| + 1) k` at the vertex `L`, joined by
the identity, are graded at every vertex but are not a cube over the graded modules: the
identity from the vertex `∅` sends `1` to degree `0` and `T`, of degree `1`, to degree `2`, so
it is not a graded map. -/
theorem not_isGradedCube_laurentCube :
    ¬ IsGradedCube (laurentCube PUnit.{1})
      (fun L => gradeBy ℤ ⇑(AddMonoidHom.mulLeft (L.card + 1 : ℤ))) := by
  intro h
  obtain ⟨d, hd⟩ := h.2 (homOfLE (Finset.empty_subset {PUnit.unit}))
  have h0 := hd 0 (single 0 1) ((single_mem_gradeBy_iff _ 0 0 1).2 (Or.inr (by simp)))
  have h1 := hd 1 (single 1 1) ((single_mem_gradeBy_iff _ 1 1 1).2 (Or.inr (by simp)))
  simp only [Functor.const_obj_obj, Functor.const_obj_map, ModuleCat.hom_id, LinearMap.id_coe,
    id_eq, single_mem_gradeBy_iff] at h0 h1
  simp at h0 h1
  omega

/-- With these gradings, whose structure maps are not graded, the identity is not a graded map
of cubes over the graded modules, although each of its components preserves degrees. -/
theorem not_isCubeMapOfDegree_laurentCube :
    ¬ IsCubeMapOfDegree (fun L => gradeBy ℤ ⇑(AddMonoidHom.mulLeft (L.card + 1 : ℤ)))
      (fun L => gradeBy ℤ ⇑(AddMonoidHom.mulLeft (L.card + 1 : ℤ)))
      (𝟙 (laurentCube PUnit.{1})) 0 :=
  fun h => not_isGradedCube_laurentCube h.1

end Laurent

end CubeMapDegreeSanity
