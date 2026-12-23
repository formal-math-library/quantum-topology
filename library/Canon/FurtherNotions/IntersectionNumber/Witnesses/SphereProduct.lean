/-
Intersection numbers on the product of two spheres.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.BilinearForm
import Canon.Lemmas.TopManifold.SphereProductHomology
import Canon.Lemmas.TopManifold.SphereProductSpin
import Canon.FurtherNotions.IntersectionNumber.Witnesses.DisjointClasses
import Canon.FurtherNotions.IntersectionNumber.Witnesses.DualClass

/-!
# The product of two spheres

The two factor spheres of `S² × S²` form a hyperbolic pair.  The antipodal maps of both factors
together are an involution without fixed points, which acts by `-1` on the second homology.

## Main results

* `FurtherNotions.Wall.SphereProduct.exists_hyperbolicPair`: the factor spheres.
* `FurtherNotions.Wall.SphereProduct.map_neg`: the antipodal map of the sphere acts by `-1`.
* `FurtherNotions.Wall.SphereProduct.map_antipode`: so do the antipodal maps of both factors.
-/

open AlgebraicTopology CategoryTheory Metric Set TopManifold
open SingularHomology (integralH2 integralH2Map)
open SingularHomology.SphereProduct

noncomputable section

namespace FurtherNotions.Wall.SphereProduct

/-- The first factor sphere through a point. -/
abbrev first (v : Factor) : C(Factor, Factor × Factor) := (ContinuousMap.id _).prodMk (.const _ v)

/-- The second factor sphere through a point. -/
abbrev second (v : Factor) : C(Factor, Factor × Factor) := (ContinuousMap.const _ v).prodMk (.id _)

/-- Homotopic maps agree on homology. -/
theorem map_eq_of_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (z : integralH2 X) : integralH2Map f z = integralH2Map g z :=
  congrArg (fun φ => (ModuleCat.Hom.hom φ) z) (singularHomologyFunctor_map_eq_of_homotopic
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 (f := TopCat.ofHom f) (g := TopCat.ofHom g) h)

/-- The classes of the factor spheres do not depend on the point. -/
theorem map_factor (v w : Factor) (z : integralH2 Factor) :
    integralH2Map (first v) z = integralH2Map (first w) z ∧
      integralH2Map (second v) z = integralH2Map (second w) z := by
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  obtain ⟨γ⟩ := PathConnectedSpace.joined v w
  exact ⟨map_eq_of_homotopic ⟨⟨⟨fun q => (q.2, γ q.1), by fun_prop⟩,
      fun _ => Prod.ext rfl γ.source, fun _ => Prod.ext rfl γ.target⟩⟩ z,
    map_eq_of_homotopic ⟨⟨⟨fun q => (γ q.1, q.2), by fun_prop⟩,
      fun _ => Prod.ext γ.source rfl, fun _ => Prod.ext γ.target rfl⟩⟩ z⟩

/-- The classes of the factor spheres under the projections. -/
theorem proj_map (v : Factor) (z : integralH2 Factor) :
    integralH2Map proj₁ (integralH2Map (first v) z) = z ∧
      integralH2Map proj₁ (integralH2Map (second v) z) = 0 ∧
      integralH2Map proj₂ (integralH2Map (first v) z) = 0 ∧
      integralH2Map proj₂ (integralH2Map (second v) z) = z :=
  ⟨(map_comp_apply _ _ _).symm.trans (map_id_apply z),
    (map_comp_apply _ _ _).symm.trans (map_eq_zero_of_const _ ⟨v, fun _ => rfl⟩ z),
    (map_comp_apply _ _ _).symm.trans (map_eq_zero_of_const _ ⟨v, fun _ => rfl⟩ z),
    (map_comp_apply _ _ _).symm.trans (map_id_apply z)⟩

/-- A class of `S² × S²` is the sum of classes of the two factor spheres. -/
theorem eq_add (v : Factor) (x : integralH2 (Factor × Factor)) :
    x = integralH2Map (first v) (integralH2Map proj₁ x) +
      integralH2Map (second v) (integralH2Map proj₂ x) := by
  refine bijective_proj.1 (Prod.ext ?_ ?_)
  · show integralH2Map proj₁ x = integralH2Map proj₁ (_ + _)
    rw [map_add, (proj_map v _).1, (proj_map v _).2.1, add_zero]
  · show integralH2Map proj₂ x = integralH2Map proj₂ (_ + _)
    rw [map_add, (proj_map v _).2.2.1, (proj_map v _).2.2.2, zero_add]

section Form

variable {o : Orientation (2 + 2) (Factor × Factor)}
  {Q : LinearMap.BilinForm ℤ (integralH2 (Factor × Factor))}
  (hQ : ∀ x y m, MixedLemmas.IsIntersectionNumber o x y m ↔ m = Q x y)

include hQ

/-- Spheres with disjoint images have the intersection number zero. -/
theorem form_eq_zero_of_disjoint (f g : C(Factor, Factor × Factor)) (h : ∀ p q, f p ≠ g q)
    (x y : integralH2 Factor) : Q (integralH2Map f x) (integralH2Map g y) = 0 :=
  ((hQ _ _ _).1 (isIntersectionNumber_zero_of_disjoint (k := 2)
    TopManifold.SphereProduct.isTopologicalManifold two_pos o f g
    (isCompact_range g.continuous).isClosed (fun _ _ h => notMem_empty _
      (TopManifold.SphereProduct.boundary_eq ▸ h)) h x y)).symm

/-- Two factor spheres of one kind have the intersection number zero. -/
theorem form_factor (v : Factor) (x y : integralH2 Factor) :
    Q (integralH2Map (first v) x) (integralH2Map (first v) y) = 0 ∧
      Q (integralH2Map (second v) x) (integralH2Map (second v) y) = 0 := by
  have hv : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v
  rw [(map_factor v (-v) y).1, (map_factor v (-v) y).2]
  exact ⟨form_eq_zero_of_disjoint hQ _ _ (fun p q h => hv (congrArg Prod.snd h)) x y,
    form_eq_zero_of_disjoint hQ _ _ (fun p q h => hv (congrArg Prod.fst h)) x y⟩

end Form

/-- **The factor spheres** meet once, for one of the orientations. -/
theorem exists_isIntersectionNumber_factors (v : Factor) :
    ∃ (o : Orientation (2 + 2) (Factor × Factor)) (σ : integralH2 Factor),
      (∀ x, ∃ n : ℤ, x = n • σ) ∧ MixedLemmas.IsIntersectionNumber o (integralH2Map (first v) σ)
        (integralH2Map (second v) σ) 1 := by
  obtain ⟨o⟩ := TopManifold.SphereProduct.nonempty_orientation
  obtain ⟨Q, hs, hQ⟩ := MixedLemmas.exists_bilinForm_isIntersectionNumber (k := 2)
    TopManifold.SphereProduct.isTopologicalManifold two_pos o
  obtain ⟨l⟩ := nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
  let ε : integralH2 Factor ≃ₗ[ℤ] ℤ := l.trans ULift.moduleEquiv
  let σ := ε.symm 1
  have hσ : ∀ x : integralH2 Factor, ∃ n : ℤ, x = n • σ := fun x =>
    ⟨ε x, ε.injective (by simp [σ])⟩
  -- some class has the intersection number one with the first factor sphere
  obtain ⟨x, hx⟩ := exists_dualClass (k := 2) TopManifold.SphereProduct.isTopologicalManifold
    two_pos (fun _ _ h => notMem_empty _ (TopManifold.SphereProduct.boundary_eq ▸ h)) o
    (ε.toLinearMap ∘ₗ integralH2Map proj₁)
  have h2 : ε (integralH2Map proj₁ (integralH2Map (first v) σ)) = Q x (integralH2Map (first v) σ) :=
    (hQ _ _ _).1 (hx _)
  -- this number is a multiple of that of the factor spheres
  obtain ⟨a, ha⟩ := hσ (integralH2Map proj₁ x)
  obtain ⟨b, hb⟩ := hσ (integralH2Map proj₂ x)
  have h3 : Q (integralH2Map (second v) σ) (integralH2Map (first v) σ) =
      Q (integralH2Map (first v) σ) (integralH2Map (second v) σ) := by rw [hs]; simp
  rw [(proj_map v σ).1, eq_add v x, ha, hb] at h2
  simp only [map_zsmul, map_add, LinearMap.add_apply, LinearMap.smul_apply,
    (form_factor hQ v σ σ).1, h3] at h2
  set q := Q (integralH2Map (first v) σ) (integralH2Map (second v) σ) with hq
  have h4 : q * b = 1 := by
    rw [show ε σ = 1 from ε.apply_symm_apply 1] at h2
    rw [h2]
    simp only [smul_eq_mul]
    ring
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h4) with h | h
  · exact ⟨o, σ, hσ, (hQ _ _ _).2 (h.symm.trans hq)⟩
  · obtain ⟨o', ho'⟩ := exists_orientation_neg o
    exact ⟨o', σ, hσ, by simpa using ((hQ _ _ (-1)).2 (h.symm.trans hq)).neg_orientation ho'⟩

/-- **The hyperbolic pair** of the two factor spheres, a basis of the second homology. -/
theorem exists_hyperbolicPair : ∃ (o : Orientation (2 + 2) (Factor × Factor))
    (x y : integralH2 (Factor × Factor)), MixedLemmas.IsIntersectionNumber o x x 0 ∧
      MixedLemmas.IsIntersectionNumber o y y 0 ∧ MixedLemmas.IsIntersectionNumber o x y 1 ∧
      ∀ z, ∃ m n : ℤ, z = m • x + n • y := by
  let v : Factor := TopManifold.SphereProduct.pole
  obtain ⟨o, σ, hσ, h1⟩ := exists_isIntersectionNumber_factors v
  obtain ⟨Q, -, hQ⟩ := MixedLemmas.exists_bilinForm_isIntersectionNumber (k := 2)
    TopManifold.SphereProduct.isTopologicalManifold two_pos o
  refine ⟨o, integralH2Map (first v) σ, integralH2Map (second v) σ,
    (hQ _ _ _).2 (form_factor hQ v σ σ).1.symm, (hQ _ _ _).2 (form_factor hQ v σ σ).2.symm, h1,
    fun z => ?_⟩
  obtain ⟨m, hm⟩ := hσ (integralH2Map proj₁ z)
  obtain ⟨n, hn⟩ := hσ (integralH2Map proj₂ z)
  exact ⟨m, n, by rw [eq_add v z, hm, hn, map_zsmul, map_zsmul]⟩

/-- **The antipodal map** of the sphere acts by `-1`: its graph does not meet the diagonal. -/
theorem map_neg (z : integralH2 Factor) :
    integralH2Map (Homeomorph.neg Factor : C(Factor, Factor)) z = -z := by
  let v : Factor := TopManifold.SphereProduct.pole
  obtain ⟨o, σ, hσ, h1⟩ := exists_isIntersectionNumber_factors v
  obtain ⟨Q, hs, hQ⟩ := MixedLemmas.exists_bilinForm_isIntersectionNumber (k := 2)
    TopManifold.SphereProduct.isTopologicalManifold two_pos o
  have h2 : 1 = Q (integralH2Map (first v) σ) (integralH2Map (second v) σ) := (hQ _ _ 1).1 h1
  have h3 : Q (integralH2Map (second v) σ) (integralH2Map (first v) σ) = 1 := by
    rw [hs, ← h2]
    simp
  let α : C(Factor, Factor) := Homeomorph.neg Factor
  obtain ⟨d, hd⟩ := hσ (integralH2Map α σ)
  have h4 : ∀ β : C(Factor, Factor), integralH2Map ((ContinuousMap.id _).prodMk β) σ =
      integralH2Map (first v) σ + integralH2Map (second v) (integralH2Map β σ) := fun β => by
    rw [eq_add v (integralH2Map ((ContinuousMap.id _).prodMk β) σ)]
    exact congrArg₂ (fun x y => integralH2Map (first v) x + integralH2Map (second v) y)
      ((map_comp_apply _ _ _).symm.trans (map_id_apply σ)) (map_comp_apply _ _ _).symm
  have h5 := form_eq_zero_of_disjoint hQ ((ContinuousMap.id _).prodMk (ContinuousMap.id _))
    ((ContinuousMap.id _).prodMk α) (fun p q h => ne_neg_of_mem_unit_sphere ℝ p
      ((congrArg Prod.snd h).trans (congrArg Neg.neg (congrArg Prod.fst h).symm))) σ σ
  rw [h4 (ContinuousMap.id _), h4 α, hd, map_id_apply] at h5
  simp only [map_zsmul, map_add, LinearMap.add_apply, (form_factor hQ v σ σ).1,
    (form_factor hQ v σ σ).2, h3, ← h2] at h5
  obtain rfl : d = -1 := by
    simp only [smul_eq_mul] at h5
    linarith
  obtain ⟨n, rfl⟩ := hσ z
  rw [map_zsmul, hd, neg_one_zsmul, zsmul_neg]

/-- The antipodal maps of both factors of `S² × S²`, an involution without fixed points. -/
abbrev antipode : Factor × Factor ≃ₜ Factor × Factor :=
  (Homeomorph.neg Factor).prodCongr (Homeomorph.neg Factor)

/-- The antipodal maps act by `-1` on the second homology. -/
theorem map_antipode (x : integralH2 (Factor × Factor)) :
    integralH2Map (antipode : C(Factor × Factor, Factor × Factor)) x = -x := by
  let v : Factor := TopManifold.SphereProduct.pole
  rw [eq_add v x, map_add, neg_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (map_comp_apply _ _ _).symm.trans ((map_comp_apply (first (-v))
      (Homeomorph.neg Factor : C(Factor, Factor)) _).trans ((congrArg _ (map_neg _)).trans
        ((_root_.map_neg _ _).trans (congrArg Neg.neg (map_factor _ _ _).1))))
  · exact (map_comp_apply _ _ _).symm.trans ((map_comp_apply (second (-v))
      (Homeomorph.neg Factor : C(Factor, Factor)) _).trans ((congrArg _ (map_neg _)).trans
        ((_root_.map_neg _ _).trans (congrArg Neg.neg (map_factor _ _ _).2))))

end FurtherNotions.Wall.SphereProduct
