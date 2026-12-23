import Canon.LanglandsStatement.StackLine
import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.SatakeTheory.WeightLines
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tests of lines on prestacks in groupoids
-/

namespace LanglandsStatement.StackLineSanity

universe u

open CategoryTheory TensorProduct DerivedGeometry

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- The module of the trivial line is the algebra and its map is the map of algebras. -/
theorem trivial_map {a b : X.obj} (φ : a ⟶ b) :
    (StackLine.trivial X).module a = ModuleCat.of _ (X.p.obj a) ∧
      ∀ r : X.p.obj a, (StackLine.trivial X).map φ r = (X.p.map φ).hom r :=
  ⟨rfl, fun _ => rfl⟩

/-- Along a morphism of points every element is a combination of images, and the map is
semilinear over the map of algebras. -/
theorem line_map (L : StackLine X) {a b : X.obj} (φ : a ⟶ b) (y : L.module b) :
    y ∈ Submodule.span (X.p.obj b) (Set.range (L.map φ)) ∧
      ∀ (r : X.p.obj a) (x : L.module a), L.map φ (r • x) = (X.p.map φ).hom r • L.map φ x :=
  ⟨L.span_range_map φ ▸ Submodule.mem_top, L.map_smul φ⟩

/-- Along a morphism of points a line is the base change of its module, by an isomorphism that
restricts to the map of the line. -/
theorem exists_baseChange_equiv (L : StackLine X) {a b : X.obj} (φ : a ⟶ b) :
    letI := (X.p.map φ).hom.toRingHom.toAlgebra
    ∃ e : X.p.obj b ⊗[X.p.obj a] L.module a ≃ₗ[X.p.obj b] L.module b,
      ∀ x, e (1 ⊗ₜ x) = L.map φ x := by
  let _ : Algebra (X.p.obj a) (X.p.obj b) := (X.p.map φ).hom.toRingHom.toAlgebra
  let _ : Module (X.p.obj a) (L.module b) := Module.compHom _ (X.p.map φ).hom.toRingHom
  have : IsScalarTower (X.p.obj a) (X.p.obj b) (L.module b) :=
    .of_algebraMap_smul fun _ _ => rfl
  let f : L.module a →ₗ[X.p.obj a] L.module b :=
    { toFun := L.map φ, map_add' := (L.map φ).map_add, map_smul' := L.map_smul φ }
  have hf : Function.Surjective (f.liftBaseChange (X.p.obj b)) :=
    LinearMap.range_eq_top.1 (top_unique (L.span_range_map φ ▸ Submodule.span_le.2
      (Set.range_subset_iff.2 fun x => ⟨1 ⊗ₜ x, by simp [f]⟩)))
  exact ⟨.ofBijective _ (Module.Invertible.bijective_of_surjective hf), fun x => by simp [f]⟩

/-- A line pulls back along a morphism of prestacks: there is a line on the source with the modules
and the maps of the images. -/
theorem exists_pullback {Y : ClassicalPrestack k} (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (L : StackLine X) :
    ∃ (M : StackLine Y) (e : ∀ a, L.module (F.obj a) ≃+ M.module a),
      ∀ {a b : Y.obj} (φ : a ⟶ b) (x : L.module (F.obj a)),
        e b (L.map (F.map φ) x) = M.map φ (e a x) :=
  ⟨L.pullback F, fun _ => AddEquiv.refl _, fun _ _ => rfl⟩

/-- The lines on the classifying prestack of units over the rational numbers are told apart by
their weights. -/
theorem nonempty_iso_weightLine_iff (m n : ℤ) :
    Nonempty ((SatakeTheory.weightLine ℚ m).Iso (SatakeTheory.weightLine ℚ n)) ↔ m = n :=
  ⟨fun ⟨e⟩ => SatakeTheory.eq_of_iso_weightLine e, fun h => h ▸ ⟨.refl _⟩⟩

/-- The modules are invertible, so they have rank one where they are free. -/
theorem line_rank (L : StackLine X) (a : X.obj) [Nontrivial (X.p.obj a)]
    [Module.Free (X.p.obj a) (L.module a)] : Module.finrank (X.p.obj a) (L.module a) = 1 :=
  Module.Invertible.finrank_eq_one _ _

/-- The rank-two family is not a line: the invertibility excludes it. -/
theorem not_invertible_prod (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ Module.Invertible R (R × R) := by
  intro h
  simpa using Module.Invertible.finrank_eq_one R (R × R)

/-- The maps of a line are bijective along an isomorphism of points. -/
theorem line_map_iso (L : StackLine X) {a b : X.obj} (φ : a ≅ b) :
    Function.Bijective (L.map φ.hom) :=
  Function.bijective_iff_has_inverse.2 ⟨L.map φ.inv,
    fun x => by rw [← L.map_comp, φ.hom_inv_id, L.map_id],
    fun x => by rw [← L.map_comp, φ.inv_hom_id, L.map_id]⟩

/-- Moving along an isomorphism of points and back gives the element back. -/
theorem map_inv_map (L : StackLine X) {a b : X.obj} (φ : a ≅ b) (x : L.module a) :
    L.map φ.inv (L.map φ.hom x) = x := by
  rw [← L.map_comp, φ.hom_inv_id, L.map_id]

/-- A generator pushes forward to a generator, so trivialisations pull back. -/
theorem span_map_generator (L : StackLine X) {a b : X.obj} (φ : a ⟶ b) {e : L.module a}
    (he : Submodule.span (X.p.obj a) {e} = ⊤) :
    Submodule.span (X.p.obj b) {L.map φ e} = ⊤ := by
  refine top_unique (L.span_range_map φ ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top : x ∈ _)
  exact Submodule.mem_span_singleton.2 ⟨_, (L.map_smul φ r e).symm⟩

/-- A line is nowhere killed by a morphism to a point over a non-zero algebra. -/
theorem exists_map_ne_zero (L : StackLine X) {a b : X.obj} (φ : a ⟶ b)
    [Nontrivial (X.p.obj b)] [Module.Free (X.p.obj b) (L.module b)] :
    ∃ x, L.map φ x ≠ 0 := by
  by_contra h
  push Not at h
  have hbot : (⊤ : Submodule (X.p.obj b) (L.module b)) = ⊥ := by
    rw [← L.span_range_map φ, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact h x
  have h1 := Module.Invertible.finrank_eq_one (X.p.obj b) (L.module b)
  rw [← finrank_top, hbot, finrank_bot] at h1
  exact zero_ne_one h1

variable (M : Type u) [AddCommGroup M] [Module k M]

/-- The map of base changes of a module along a map of algebras. -/
noncomputable def baseChangeMap {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    A ⊗[k] M →+ B ⊗[k] M :=
  (TensorProduct.map φ.hom.toLinearMap LinearMap.id).toAddMonoidHom

theorem baseChangeMap_smul {A B : CommAlgCat.{u} k} (φ : A ⟶ B) (r : A) (x : A ⊗[k] M) :
    baseChangeMap M φ (r • x) = φ.hom r • baseChangeMap M φ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => simp [baseChangeMap, smul_tmul']
  | add u v hu hv => simp [smul_add, hu, hv]

theorem span_range_baseChangeMap {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    Submodule.span B (Set.range (baseChangeMap M φ)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul s m =>
    rw [show (s ⊗ₜ[k] m : B ⊗[k] M) = s • ((1 : B) ⊗ₜ[k] m) by simp [smul_tmul']]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(1 : A) ⊗ₜ[k] m, by simp [baseChangeMap]⟩)
  | add u v hu hv => exact Submodule.add_mem _ hu hv

theorem baseChangeMap_id (A : CommAlgCat.{u} k) (x : A ⊗[k] M) :
    baseChangeMap M (𝟙 A) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => simp [baseChangeMap]
  | add u v hu hv => simp [hu, hv]

theorem baseChangeMap_comp {A B C : CommAlgCat.{u} k} (φ : A ⟶ B) (ψ : B ⟶ C) (x : A ⊗[k] M) :
    baseChangeMap M (φ ≫ ψ) x = baseChangeMap M ψ (baseChangeMap M φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => simp [baseChangeMap]
  | add u v hu hv => simp [hu, hv]

/-- An invertible module over the ground ring gives a line on the final prestack, whose module
at an algebra is its base change. -/
theorem exists_line_of_module [Module.Invertible k M] :
    ∃ L : StackLine (ClassicalPrestack.base k), ∀ R : CommAlgCat.{u} k,
      Nonempty (L.module R ≃+ R ⊗[k] M) :=
  ⟨{ module := fun R : CommAlgCat.{u} k => ModuleCat.of R (R ⊗[k] M)
     invertible := fun R : CommAlgCat.{u} k =>
       inferInstanceAs (Module.Invertible R (R ⊗[k] M))
     map := fun φ => baseChangeMap M φ
     map_smul := fun φ r x => baseChangeMap_smul M φ r x
     span_range_map := fun φ => span_range_baseChangeMap M φ
     map_id := fun a x => baseChangeMap_id M a x
     map_comp := fun φ ψ x => baseChangeMap_comp M φ ψ x },
    fun _ => ⟨AddEquiv.refl _⟩⟩

omit [Module k M] in
/-- An isomorphism of the trivial line with itself is a family of units moved by the maps of
algebras. -/
theorem iso_trivial_unit (i : StackLine.Iso (StackLine.trivial X) (StackLine.trivial X))
    {a b : X.obj} (φ : a ⟶ b) :
    IsUnit (show X.p.obj a from i.app a (1 : X.p.obj a)) ∧
      (show X.p.obj b from i.app b (1 : X.p.obj b)) =
        (X.p.map φ).hom (show X.p.obj a from i.app a (1 : X.p.obj a)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y : X.p.obj a, (show X.p.obj a from i.app a y) = 1 :=
      (i.app a).surjective (1 : X.p.obj a)
    have h : (show X.p.obj a from i.app a y) =
        y * (show X.p.obj a from i.app a (1 : X.p.obj a)) :=
      (congrArg (i.app a) (mul_one y).symm).trans (map_smul (i.app a) y (1 : X.p.obj a))
    exact .of_mul_eq_one y ((mul_comm _ _).trans (h.symm.trans hy))
  · exact (congrArg (i.app b) (map_one (X.p.map φ).hom).symm).trans (i.naturality φ _)

/-- The trivial line has automorphisms other than the identity: negation. -/
theorem exists_iso_trivial_neg :
    ∃ i : StackLine.Iso (StackLine.trivial X) (StackLine.trivial X),
      ∀ a, (show X.p.obj a from i.app a (1 : X.p.obj a)) = -1 :=
  ⟨{ app := fun a => LinearEquiv.neg (X.p.obj a)
     naturality := fun φ _ => (map_neg (X.p.map φ).hom _).symm }, fun _ => rfl⟩

end LanglandsStatement.StackLineSanity
