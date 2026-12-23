/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.RelativeStateSum
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.DijkgraafWitten
import Canon.Lemmas.StateSum.VecG
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical
import Canon.Lemmas.TensorCat.VecG.Simples
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The relative state sum of untwisted graded vector spaces

For the lines of the untwisted `Vec_G` a colouring is a flat labelling, its states are unique and
the weight of a tetrahedron is the product over its faces of the coordinates of the basis vectors
with alternating exponents.  When these exponents cancel on the inner triangles and both ends
have a vertex joined to every edge, the state sum is a multiple of the product of a vector of the
colourings of either end, so its rank is one.

* `DefectTQFT.Lines.relativeStateSum_apply`: the entries.
* `DefectTQFT.Lines.rank_relativeStateSum`: rank one.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork PreAbstractSimplicialComplex

universe w v

noncomputable section

namespace DefectTQFT.Lines

variable (k : Type w) [Field k] {G : Type v} [Group G] [Finite G] {n : ℕ} (f : Fin n ≃ G)

/-- The line of each degree. -/
abbrev family : Fin n →
    {Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) // IsSimpleObject k Y} :=
  fun i => ⟨VecG.single k _ (f i), VecG.isSimpleObject_single (f i)⟩

variable {k}

omit [Finite G] in
/-- A morphism from a line to a product of two lines is a multiple of `VecG.splitHom`. -/
theorem eq_smul_splitHom {a b c : G}
    (x : VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) b ⟶
      VecG.single k 1 a ⊗ VecG.single k 1 c) :
    x = VecG.mat x PUnit.unit (PUnit.unit, PUnit.unit) • VecG.splitHom a b c := by
  refine VecG.hom_ext (X := VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) b)
    (Y := VecG.single k 1 a ⊗ VecG.single k 1 c) ?_
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
  classical
  rw [VecG.mat_smul, Matrix.smul_apply, VecG.mat_splitHom]
  by_cases h : b = a * c
  · simp [h]
  · rw [if_neg h, smul_zero]
    exact VecG.mat_eq_zero x h

omit [Finite G] in
/-- A morphism from a product of two lines to a line is a multiple of `VecG.fuseHom`. -/
theorem eq_smul_fuseHom {a b c : G}
    (y : VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) a ⊗ VecG.single k 1 c ⟶
      VecG.single k 1 b) :
    y = VecG.mat y (PUnit.unit, PUnit.unit) PUnit.unit • VecG.fuseHom a b c := by
  refine VecG.hom_ext (X := VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) a ⊗
    VecG.single k 1 c) (Y := VecG.single k 1 b) ?_
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
  classical
  rw [VecG.mat_smul, Matrix.smul_apply, VecG.mat_fuseHom]
  by_cases h : a * c = b
  · simp [h]
  · rw [if_neg h, smul_zero]
    exact VecG.mat_eq_zero y h

variable (k)

/-- The number of states of a triangle of labels. -/
abbrev rank (a b c : Fin n) : ℕ :=
  Module.finrank k ((StateSum.categoryModel k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H
    (family k f a) (family k f b) (family k f c))

/-- A triangle of lines has one state when the degrees multiply. -/
theorem rank_eq (a b c : Fin n) [Decidable (f b = f a * f c)] :
    rank k f a b c = if f b = f a * f c then 1 else 0 := by
  let e : (VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) (f b) ⟶
      VecG.single k 1 (f a) ⊗ VecG.single k 1 (f c)) →ₗ[k] k :=
    { toFun := fun x => VecG.mat x PUnit.unit (PUnit.unit, PUnit.unit)
      map_add' := fun x y => by rw [VecG.mat_add]; rfl
      map_smul' := fun r x => by rw [VecG.mat_smul]; rfl }
  have hinj : Function.Injective e := fun x y h => by
    rw [eq_smul_splitHom x, eq_smul_splitHom y]
    exact congrArg (· • _) h
  split_ifs with h
  · refine le_antisymm ((LinearMap.finrank_le_finrank_of_injective hinj).trans
      (Module.finrank_self k).le) ?_
    have : Module.Finite k (VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) (f b) ⟶
        VecG.single k 1 (f a) ⊗ VecG.single k 1 (f c)) := VecG.finite_hom _ _
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨VecG.splitHom (f a) (f b) (f c), fun h0 => ?_⟩
    have := congrArg e h0
    replace this := this.trans e.map_zero
    classical
    simp [e, VecG.mat_splitHom, h] at this
  · exact (Module.finrank_zero_iff (R := k)).2 ⟨fun x y => hinj ((VecG.mat_eq_zero x h).trans
      (VecG.mat_eq_zero y h).symm)⟩

/-- A triangle of lines with a state multiplies. -/
theorem flat_of_fin {a b c : Fin n} (i : Fin (rank k f a b c)) : f b = f a * f c := by
  classical
  by_contra h
  have hr := rank_eq k f a b c
  rw [if_neg h] at hr
  have := i.2
  omega

/-- The one state of a triangle of lines. -/
theorem fin_eq_zero {a b c : Fin n} (i : Fin (rank k f a b c)) : (i : ℕ) = 0 := by
  classical
  have hr := rank_eq k f a b c
  rw [if_pos (flat_of_fin k f i)] at hr
  have := i.2
  omega

/-- The standard basis of the states of a triangle of lines, as morphisms. -/
def basisVec (a b c : Fin n) (i : Fin (rank k f a b c)) :
    VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) (f b) ⟶
      VecG.single k 1 (f a) ⊗ VecG.single k 1 (f c) :=
  Module.finBasis k ((StateSum.categoryModel k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H
    (family k f a) (family k f b) (family k f c)) i

/-- The coordinate of the `i`-th basis vector of the states of a triangle of lines. -/
def entry (a b c : Fin n) (i : ℕ) : k :=
  if h : i < rank k f a b c then
    VecG.mat (basisVec k f a b c ⟨i, h⟩) PUnit.unit (PUnit.unit, PUnit.unit)
  else 1

theorem basisVec_eq (a b c : Fin n) (i : Fin (rank k f a b c)) :
    basisVec k f a b c i = entry k f a b c i • VecG.splitHom (f a) (f b) (f c) := by
  rw [entry, dif_pos i.2]
  exact eq_smul_splitHom _

/-- The trace pairing of the two standard morphisms at a flat triangle. -/
theorem tracePairing_splitHom_fuseHom {a b c : G} (h : b = a * c) :
    StateSum.tracePairing (StateSum.sphericalTrace k) _ _
      (VecG.splitHom (k := k) (ω := 1) a b c) (VecG.fuseHom a b c) = 1 := by
  classical
  rw [StateSum.tracePairing_apply, StateSum.sphericalTrace_eq_scalarTraceForm,
    VecG.scalarTraceForm_single, VecG.mat_comp_apply, Fintype.sum_unique, VecG.mat_splitHom,
    VecG.mat_fuseHom, if_pos h, if_pos h.symm, mul_one]

/-- The basis vectors of the states of a triangle of lines with their dual covectors. -/
theorem exists_dual (a b c : Fin n) :
    ∃ b' : Fin (rank k f a b c) → (VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) (f a) ⊗
        VecG.single k 1 (f c) ⟶ VecG.single k 1 (f b)),
      IsDualPair (StateSum.tracePairing (StateSum.sphericalTrace k) _ _)
        (Module.finBasis k ((StateSum.categoryModel k
          (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H
            (family k f a) (family k f b) (family k f c))) b' ∧
      (∀ x j, StateSum.tracePairing (StateSum.sphericalTrace k) _ _ x (b' j) =
        (Module.finBasis k ((StateSum.categoryModel k
          (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H
            (family k f a) (family k f b) (family k f c))).repr x j) ∧
      ∀ i : Fin (rank k f a b c), entry k f a b c i ≠ 0 ∧
        b' i = (entry k f a b c i)⁻¹ • VecG.fuseHom (f a) (f b) (f c) := by
  classical
  obtain ⟨b', hd, hr⟩ := ((StateSum.sphericalTrace_eq_scalarTraceForm (k := k)
    (C := VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).symm ▸
      VecG.isDualPair_splitHom_fuseHom (k := k) (ω := 1) (f a) (f b) (f c)).exists_dual_of_basis
    (Module.finBasis k ((StateSum.categoryModel k
      (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H
        (family k f a) (family k f b) (family k f c)))
  refine ⟨b', hd, hr, fun i => ?_⟩
  set m := VecG.mat (b' i) (PUnit.unit, PUnit.unit) PUnit.unit
  have h1 : StateSum.tracePairing (StateSum.sphericalTrace k) _ _ (basisVec k f a b c i) (b' i) =
      1 := (hr _ _).trans (by
    show (Module.finBasis k _).repr (Module.finBasis k ((StateSum.categoryModel k
      (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H
        (family k f a) (family k f b) (family k f c)) i) i = 1
    rw [Module.Basis.repr_self, Finsupp.single_eq_same])
  rw [basisVec_eq, eq_smul_fuseHom (b' i), map_smul, map_smul, LinearMap.smul_apply,
    tracePairing_splitHom_fuseHom k (flat_of_fin k f i), smul_eq_mul, smul_eq_mul, mul_one] at h1
  rw [mul_comm] at h1
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_smul_fuseHom (b' i)).trans
    (congrArg (· • _) (eq_inv_of_mul_eq_one_right h1))⟩

variable {k}

theorem entry_ne_zero {a b c : Fin n} (i : Fin (rank k f a b c)) : entry k f a b c i ≠ 0 :=
  ((exists_dual k f a b c).choose_spec.2.2 i).1

/-- `posWeight` and `negWeight` are linear in each morphism. -/
theorem weight_smul {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)
    {a b c d e h : C} (p q r s : k) :
    (∀ (β : h ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (α : d ⊗ c ⟶ e) (γ : e ⊗ a ⟶ h),
      StateSum.posWeight tr a b c d e h (p • β) (q • δ) (r • α) (s • γ) =
        p * q * r * s * StateSum.posWeight tr a b c d e h β δ α γ) ∧
    ∀ (α : e ⟶ d ⊗ c) (γ : h ⟶ e ⊗ a) (β : d ⊗ b ⟶ h) (δ : c ⊗ a ⟶ b),
      StateSum.negWeight tr a b c d e h (p • α) (q • γ) (r • β) (s • δ) =
        p * q * r * s * StateSum.negWeight tr a b c d e h α γ β δ := by
  constructor <;> intros <;>
    simp only [StateSum.posWeight, StateSum.negWeight, Linear.smul_comp, Linear.comp_smul, map_smul,
      MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, smul_eq_mul] <;> ring

/-- The matrix coefficients of the two tetrahedra of lines. -/
theorem coefficient_lines {a b c d e h : Fin n} (i0 : Fin (rank k f d e c))
    (i1 : Fin (rank k f d h b)) (i2 : Fin (rank k f e h a)) (i3 : Fin (rank k f c b a))
    (B : ∀ x y z, Module.Basis (Fin (Module.finrank k ((StateSum.categoryModel k
      (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H x y z))) k ((StateSum.categoryModel k
      (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H x y z))
    (hB : B = fun _ _ _ => Module.finBasis k _) :
    ((B (family k f d) (family k f e) (family k f c)).tensorProduct
        (B (family k f e) (family k f h) (family k f a))).repr
      ((StateSum.categoryModel k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).pos
        (family k f a) (family k f b) (family k f c) (family k f d) (family k f e) (family k f h)
        (B (family k f d) (family k f h) (family k f b) i1 ⊗ₜ[k]
          B (family k f c) (family k f b) (family k f a) i3)) (i0, i2) =
      entry k f d h b i1 * entry k f c b a i3 * (entry k f d e c i0)⁻¹ *
        (entry k f e h a i2)⁻¹ ∧
    ((B (family k f d) (family k f h) (family k f b)).tensorProduct
        (B (family k f c) (family k f b) (family k f a))).repr
      ((StateSum.categoryModel k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).neg
        (family k f a) (family k f b) (family k f c) (family k f d) (family k f e) (family k f h)
        (B (family k f d) (family k f e) (family k f c) i0 ⊗ₜ[k]
          B (family k f e) (family k f h) (family k f a) i2)) (i1, i3) =
      entry k f d e c i0 * entry k f e h a i2 * (entry k f d h b i1)⁻¹ *
        (entry k f c b a i3)⁻¹ := by
  classical
  subst hB
  choose D hD hr hDi using exists_dual k f
  have f0 := flat_of_fin k f i0
  have f1 := flat_of_fin k f i1
  have f2 := flat_of_fin k f i2
  have f3 := flat_of_fin k f i3
  have htr := StateSum.sphericalTrace_eq_scalarTraceForm (k := k)
    (C := VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
  constructor
  · refine ((StateSum.repr_inverseOrZero_tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _
      (hD d e c) (hD e h a) (hr d e c) (hr e h a) _ _ _).trans
      (StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    show StateSum.posWeight (StateSum.sphericalTrace k) _ _ _ _ _ _ (basisVec k f d h b i1)
      (basisVec k f c b a i3) (D d e c i0) (D e h a i2) = _
    rw [basisVec_eq, basisVec_eq, (hDi _ _ _ _).2, (hDi _ _ _ _).2, (weight_smul _ _ _ _ _).1]
    have hg : StateSum.posWeight (StateSum.sphericalTrace k) _ _ _ _ _ _
        (VecG.splitHom (k := k) (ω := 1) (f d) (f h) (f b))
        (VecG.splitHom (f c) (f b) (f a)) (VecG.fuseHom (f d) (f e) (f c))
        (VecG.fuseHom (f e) (f h) (f a)) = 1 := by
      rw [htr]
      refine (VecG.labelModel_gp (k := k) (ω := 1) _ _ _ _ _ _ () () () ()).trans ?_
      rw [if_pos ⟨f1, f3, f0.symm, f2.symm⟩]
      simp
    rw [hg, mul_one]
  · refine ((StateSum.repr_inverseOrZero_tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _
      (hD d h b) (hD c b a) (hr d h b) (hr c b a) _ _ _).trans
      (StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    show StateSum.negWeight (StateSum.sphericalTrace k) _ _ _ _ _ _ (basisVec k f d e c i0)
      (basisVec k f e h a i2) (D d h b i1) (D c b a i3) = _
    rw [basisVec_eq, basisVec_eq, (hDi _ _ _ _).2, (hDi _ _ _ _).2, (weight_smul _ _ _ _ _).2]
    have hg : StateSum.negWeight (StateSum.sphericalTrace k) _ _ _ _ _ _
        (VecG.splitHom (k := k) (ω := 1) (f d) (f e) (f c))
        (VecG.splitHom (f e) (f h) (f a)) (VecG.fuseHom (f d) (f h) (f b))
        (VecG.fuseHom (f c) (f b) (f a)) = 1 := by
      rw [htr]
      refine (VecG.labelModel_gn (k := k) (ω := 1) _ _ _ _ _ _ () () () ()).trans ?_
      rw [if_pos ⟨f0, f2, f1.symm, f3.symm⟩]
      simp
    rw [hg, mul_one]

section Complex

variable {V : Type} [LinearOrder V] [Fintype V] {K : PreAbstractSimplicialComplex V}
  {A : K.OrdEdge → Finset (Fin n)}

/-- The degree of an edge in a colouring. -/
abbrev deg (c : Colouring k (family k f) K A) (e : K.OrdEdge) : G :=
  f (c.1 e).1

omit [Fintype V] in
/-- A colouring is flat. -/
theorem flat (c : Colouring k (family k f) K A) (t : K.OrdTriangle) :
    deg f c t.edge1 = deg f c t.edge0 * deg f c t.edge2 :=
  flat_of_fin k f (c.2 t)

/-- The coordinate of the state of a triangle, as a unit. -/
def stateUnit (c : Colouring k (family k f) K A) (t : K.OrdTriangle) : kˣ :=
  Units.mk0 (entry k f (c.1 t.edge0).1 (c.1 t.edge1).1 (c.1 t.edge2).1 (c.2 t))
    (entry_ne_zero f (c.2 t))

/-- The faces of an ordered tetrahedron, numbered by the opposite vertex. -/
def face (σ : K.OrdTetrahedron) : Fin 4 → K.OrdTriangle :=
  ![σ.face0, σ.face1, σ.face2, σ.face3]

open Classical in
/-- The exponent of the coordinate of the `i`-th face of a tetrahedron. -/
def exponent (P : Set (Fin 4 → V)) (σ : K.OrdTetrahedron) (i : Fin 4) : ℤ :=
  (if σ.toFun ∈ P then -1 else 1) * (-1) ^ (i : ℕ)

omit [Fintype V] in
/-- **The weight of a tetrahedron.** -/
theorem tetrahedronWeight_lines (P : Set (Fin 4 → V)) (c : Colouring k (family k f) K A)
    (σ : K.OrdTetrahedron) :
    (StateSum.categoryModel k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).tetrahedronWeight
        (fun a b d => Module.finBasis k
          ((StateSum.categoryModel k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H a b d)) P
        (fun e => family k f (c.1 e).1) c.2 σ =
      ((∏ i, stateUnit f c (face σ i) ^ exponent P σ i : kˣ) : k) := by
  classical
  have h := coefficient_lines f (a := (c.1 σ.face3.edge2).1) (b := (c.1 σ.face3.edge1).1)
    (c := (c.1 σ.face3.edge0).1) (d := (c.1 σ.face0.edge0).1) (e := (c.1 σ.face0.edge1).1)
    (h := (c.1 σ.face1.edge1).1) (c.2 σ.face0) (c.2 σ.face1) (c.2 σ.face2) (c.2 σ.face3)
    (fun x y z => Module.finBasis k _) rfl
  unfold StateSum.Model.tetrahedronWeight
  by_cases hp : σ.toFun ∈ P
  · refine (if_pos hp).trans ((h.1.trans (show _ =
      (stateUnit f c σ.face1 : k) * (stateUnit f c σ.face3 : k) *
        (stateUnit f c σ.face0 : k)⁻¹ * (stateUnit f c σ.face2 : k)⁻¹ from rfl)).trans ?_)
    rw [Fin.prod_univ_four]
    simp [exponent, face, hp]
    ring
  · refine (if_neg hp).trans ((h.2.trans (show _ =
      (stateUnit f c σ.face0 : k) * (stateUnit f c σ.face2 : k) *
        (stateUnit f c σ.face1 : k)⁻¹ * (stateUnit f c σ.face3 : k)⁻¹ from rfl)).trans ?_)
    rw [Fin.prod_univ_four]
    simp [exponent, face, hp]
    ring

/-- A product of powers of one unit. -/
theorem prod_zpow_eq_zpow_sum {β M : Type*} [CommGroup M] (s : Finset β) (x : M) (z : β → ℤ) :
    ∏ b ∈ s, x ^ z b = x ^ ∑ b ∈ s, z b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

open Classical in
/-- The sum of the exponents at a triangle. -/
def coefficient (P : Set (Fin 4 → V)) [Fintype K.OrdTetrahedron] (t : K.OrdTriangle) : ℤ :=
  ∑ p : K.OrdTetrahedron × Fin 4, if face p.1 p.2 = t then exponent P p.1 p.2 else 0

omit [Fintype V] in
/-- **The weights of all tetrahedra**, collected at the triangles. -/
theorem finprod_tetrahedronWeight_lines [Fintype K.OrdTetrahedron] [Fintype K.OrdTriangle]
    (P : Set (Fin 4 → V)) (c : Colouring k (family k f) K A) :
    (∏ᶠ σ : K.OrdTetrahedron,
      (StateSum.categoryModel k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).tetrahedronWeight
        (fun a b d => Module.finBasis k
          ((StateSum.categoryModel k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).H a b d)) P
        (fun e => family k f (c.1 e).1) c.2 σ) =
      ((∏ t, stateUnit f c t ^ coefficient P t : kˣ) : k) := by
  classical
  rw [finprod_eq_prod_of_fintype]
  simp only [tetrahedronWeight_lines]
  rw [← Units.coe_prod]
  congr 1
  rw [← Fintype.prod_prod_type']
  refine (Finset.prod_fiberwise Finset.univ (fun p : K.OrdTetrahedron × Fin 4 => face p.1 p.2)
    _).symm.trans (Finset.prod_congr rfl fun t _ => ?_)
  rw [coefficient, ← Finset.sum_filter, ← prod_zpow_eq_zpow_sum]
  exact Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]

/-- The trivial colouring. -/
def trivialColouring : Colouring k (family k f) K fun _ => Finset.univ :=
  ⟨fun _ => ⟨f.symm 1, Finset.mem_univ _⟩, fun _ => ⟨0, by
    classical
    refine lt_of_lt_of_eq Nat.zero_lt_one ((rank_eq k f _ _ _).trans (if_pos ?_)).symm
    simp⟩⟩

omit [Fintype V] in
/-- A colouring is determined by the degrees of the edges. -/
theorem colouring_ext {c c' : Colouring k (family k f) K A}
    (h : ∀ e, deg f c e = deg f c' e) : c = c' := by
  obtain ⟨ℓ, s⟩ := c
  obtain ⟨ℓ', s'⟩ := c'
  obtain rfl : ℓ = ℓ' := funext fun e => Subtype.ext (f.injective (h e))
  exact congrArg _ (funext fun t => Fin.ext ((fin_eq_zero k f _).trans (fin_eq_zero k f _).symm))

/-- The colouring moved by a gauge transformation. -/
def gauge (g : V → G) (c : Colouring k (family k f) K fun _ => Finset.univ) :
    Colouring k (family k f) K fun _ => Finset.univ :=
  ⟨fun e => ⟨f.symm (g e.1.2 * deg f c e * (g e.1.1)⁻¹), Finset.mem_univ _⟩, fun t => ⟨0, by
    classical
    have h := flat f c t
    refine lt_of_lt_of_eq Nat.zero_lt_one ((rank_eq k f _ _ _).trans (if_pos ?_)).symm
    simp only [Equiv.apply_symm_apply]
    rw [h]
    simp [OrdTriangle.edge0, OrdTriangle.edge1, OrdTriangle.edge2, mul_assoc]⟩⟩

omit [Fintype V] in
@[simp]
theorem deg_gauge (g : V → G) (c : Colouring k (family k f) K fun _ => Finset.univ)
    (e : K.OrdEdge) : deg f (gauge f g c) e = g e.1.2 * deg f c e * (g e.1.1)⁻¹ :=
  f.apply_symm_apply _

/-- Gauge transformations are invertible. -/
def gaugeEquiv (g : V → G) :
    Colouring k (family k f) K (fun _ => Finset.univ) ≃
      Colouring k (family k f) K (fun _ => Finset.univ) where
  toFun := gauge f g
  invFun := gauge f fun v => (g v)⁻¹
  left_inv c := colouring_ext f fun e => by simp [mul_assoc]
  right_inv c := colouring_ext f fun e => by simp [mul_assoc]

variable {U : Type} [LinearOrder U] [Fintype U] {L : PreAbstractSimplicialComplex U}

omit [Fintype V] [Fintype U] in
/-- Restriction is decided on the degrees. -/
theorem restricts_iff {A' : L.OrdEdge → Finset (Fin n)} (ι : U → V)
    (c : Colouring k (family k f) K A) (c' : Colouring k (family k f) L A') :
    Restricts ι c c' ↔ ∀ (e : L.OrdEdge) (d : K.OrdEdge), d.1 = (ι e.1.1, ι e.1.2) →
      deg f c d = deg f c' e :=
  ⟨fun h e d hd => congrArg f (h.1 e d hd), fun h => ⟨fun e d hd => f.injective (h e d hd),
    fun _ _ _ => (fin_eq_zero k f _).trans (fin_eq_zero k f _).symm⟩⟩

omit [Fintype V] [Fintype U] in
/-- Restriction commutes with gauge transformations. -/
theorem restricts_gauge_iff (ι : U → V) (g : V → G)
    (c : Colouring k (family k f) K fun _ => Finset.univ)
    (c' : Colouring k (family k f) L fun _ => Finset.univ) :
    Restricts ι (gauge f g c) (gauge f (g ∘ ι) c') ↔ Restricts ι c c' := by
  simp only [restricts_iff, deg_gauge, Function.comp_apply]
  refine forall_congr' fun e => forall_congr' fun d => imp_congr_right fun hd => ?_
  rw [show d.1.1 = ι e.1.1 from congrArg Prod.fst hd,
    show d.1.2 = ι e.1.2 from congrArg Prod.snd hd]
  simp

variable (L) in
/-- A vertex below all others that spans a triangle with every edge away from it. -/
def IsConeVertex (v₀ : U) : Prop :=
  ∀ e : L.OrdEdge, e.1.1 ≠ v₀ → v₀ < e.1.1 ∧ ({v₀, e.1.1, e.1.2} : Finset U) ∈ L.faces

omit [Fintype V] [Fintype U] in
/-- Every colouring of a complex with such a vertex is gauge equivalent to the trivial one. -/
theorem exists_gauge_eq {v₀ : U} (h : IsConeVertex L v₀)
    (c : Colouring k (family k f) L fun _ => Finset.univ) :
    ∃ g : U → G, gauge f g (trivialColouring f) = c := by
  classical
  refine ⟨fun u => if hu : v₀ < u ∧ ({v₀, u} : Finset U) ∈ L.faces then
    deg f c ⟨(v₀, u), hu⟩ else 1, colouring_ext f fun e => ?_⟩
  rw [deg_gauge, show deg f (trivialColouring (k := k) f) e = 1 from f.apply_symm_apply 1, mul_one]
  by_cases he : e.1.1 = v₀
  · have h' : v₀ < e.1.2 ∧ ({v₀, e.1.2} : Finset U) ∈ L.faces := he ▸ e.2
    rw [dif_pos h', dif_neg fun hu => hu.1.ne he.symm, inv_one, mul_one]
    exact congrArg (deg f c) (Subtype.ext (Prod.ext he.symm rfl))
  · obtain ⟨hlt, hface⟩ := h e he
    let t : L.OrdTriangle := ⟨(v₀, e.1.1, e.1.2), hlt, e.2.1, hface⟩
    rw [dif_pos (show v₀ < e.1.2 ∧ ({v₀, e.1.2} : Finset U) ∈ L.faces from t.edge1.2),
      dif_pos (show v₀ < e.1.1 ∧ ({v₀, e.1.1} : Finset U) ∈ L.faces from t.edge2.2),
      mul_inv_eq_iff_eq_mul]
    exact flat f c t

variable (ι : U → V) in
/-- The conditions on an end: its simplices are simplices with the same order on edges. -/
def IsEnd (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex U) : Prop :=
  Function.Injective ι ∧ (∀ a b, a < b → ({a, b} : Finset U) ∈ L.faces → ι a < ι b) ∧
    ∀ s ∈ L.faces, s.image ι ∈ K.faces

variable {ι : U → V}

/-- The triangle of the complex at a triangle of an end. -/
def IsEnd.triangle (h : IsEnd ι K L) (t : L.OrdTriangle) : K.OrdTriangle :=
  ⟨(ι t.1.1, ι t.1.2.1, ι t.1.2.2), h.2.1 _ _ t.2.1 t.edge2.2.2, h.2.1 _ _ t.2.2.1 t.edge0.2.2,
    by simpa [Finset.image_insert, Finset.image_singleton] using h.2.2 _ t.2.2.2⟩

omit [Fintype V] [Fintype U] in
/-- The triangles of an end are different triangles. -/
theorem IsEnd.triangle_injective (h : IsEnd ι K L) : Function.Injective h.triangle := by
  intro t t' e
  have e' := congrArg Subtype.val e
  exact Subtype.ext (Prod.ext (h.1 (congrArg Prod.fst e'))
    (Prod.ext (h.1 (congrArg (fun p => p.2.1) e')) (h.1 (congrArg (fun p => p.2.2) e'))))

omit [Fintype V] [Fintype U] in
/-- The coordinate of the state of a triangle of an end. -/
theorem IsEnd.stateUnit_triangle (h : IsEnd ι K L) {A' : L.OrdEdge → Finset (Fin n)}
    {c : Colouring k (family k f) K A} {c' : Colouring k (family k f) L A'}
    (hc : Restricts ι c c') (t : L.OrdTriangle) :
    stateUnit f c (h.triangle t) = stateUnit f c' t := by
  refine Units.ext ?_
  simp only [stateUnit, Units.val_mk0]
  rw [hc.2 t (h.triangle t) rfl, hc.1 t.edge0 (h.triangle t).edge0 rfl,
    hc.1 t.edge1 (h.triangle t).edge1 rfl, hc.1 t.edge2 (h.triangle t).edge2 rfl]

end Complex

section Relative

variable {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [Fintype U₀]
  [LinearOrder U₁] [Fintype U₁] {K : PreAbstractSimplicialComplex V}
  {K₀ : PreAbstractSimplicialComplex U₀} {K₁ : PreAbstractSimplicialComplex U₁}
  [Fintype K.OrdTetrahedron] [Fintype K.OrdTriangle] [Fintype K₀.OrdTriangle]
  [Fintype K₁.OrdTriangle] {ι₀ : U₀ → V} {ι₁ : U₁ → V}

open Classical in
/-- The number of colourings that restrict to two given ones. -/
def extensions (ι₀ : U₀ → V) (ι₁ : U₁ → V)
    (c₁ : Colouring k (family k f) K₁ fun _ => Finset.univ)
    (c₀ : Colouring k (family k f) K₀ fun _ => Finset.univ) : ℕ :=
  (Finset.univ.filter fun c : Colouring k (family k f) K fun _ => Finset.univ =>
    Restricts ι₀ c c₀ ∧ Restricts ι₁ c c₁).card

/-- The product of the coordinates of the states of an end. -/
def endWeight {U : Type} [LinearOrder U] [Fintype U] {L : PreAbstractSimplicialComplex U}
    [Fintype L.OrdTriangle] {ι : U → V} (h : IsEnd ι K L) (P : Set (Fin 4 → V))
    (c : Colouring k (family k f) L fun _ => Finset.univ) : kˣ :=
  ∏ t, stateUnit f c t ^ coefficient P (h.triangle t)

/-- **The entries.**  When the exponents cancel on the inner triangles, an entry is the number of
the colourings with the given restrictions times a factor of either colouring of an end. -/
theorem relativeStateSum_apply (J₁ : Finset (Fin n)) (P : Set (Fin 4 → V)) (h₀ : IsEnd ι₀ K K₀)
    (h₁ : IsEnd ι₁ K K₁) (hι : ∀ a b, ι₀ a ≠ ι₁ b)
    (hbal : ∀ t : K.OrdTriangle, (∀ t₀, t ≠ h₀.triangle t₀) → (∀ t₁, t ≠ h₁.triangle t₁) →
      coefficient P t = 0)
    (c₁ : Colouring k (family k f) K₁ fun _ => Finset.univ)
    (c₀ : Colouring k (family k f) K₀ fun _ => Finset.univ) :
    relativeStateSum k (family k f) J₁ K (fun _ => Finset.univ) P K₀ (fun _ => Finset.univ) ι₀ K₁
        (fun _ => Finset.univ) ι₁ c₁ c₀ =
      (colourDim k (family k f) J₁)⁻¹ ^ (Fintype.card V - Fintype.card U₁) * extensions (K := K) f ι₀ ι₁ c₁ c₀ *
        (endWeight f h₁ P c₁ : k) * (endWeight f h₀ P c₀ : k) := by
  classical
  rw [relativeStateSum, mul_assoc, mul_assoc, extensions, Finset.card_filter, Nat.cast_sum,
    Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  split_ifs with h
  swap
  · simp
  have hd : ∀ j : Fin n, StateSum.sphericalTrace k (family k f j :
      VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (𝟙 _) = 1 := fun j => by
    rw [StateSum.sphericalTrace_id, VecG.scalarDim_eq]
    simp
  rw [finprod_tetrahedronWeight_lines, finprod_eq_one_of_forall_eq_one fun e => by
    rw [hd]; exact ite_self 1, Nat.cast_one, one_mul, mul_one, ← Units.val_mul]
  congr 1
  have hdisj : Disjoint (Finset.univ.map ⟨h₀.triangle, h₀.triangle_injective⟩)
      (Finset.univ.map ⟨h₁.triangle, h₁.triangle_injective⟩) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact hι _ _ (congrArg (fun t : K.OrdTriangle => t.1.1) hb.symm)
  rw [← Finset.prod_subset (Finset.subset_univ ((Finset.univ.map
      ⟨h₀.triangle, h₀.triangle_injective⟩).disjUnion (Finset.univ.map
        ⟨h₁.triangle, h₁.triangle_injective⟩) hdisj)) fun t _ ht => ?_,
    Finset.prod_disjUnion, Finset.prod_map, Finset.prod_map, mul_comm]
  · simp only [Function.Embedding.coeFn_mk, endWeight, h₀.stateUnit_triangle f h.1,
      h₁.stateUnit_triangle f h.2]
  · simp only [Finset.mem_disjUnion, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, not_or, not_exists] at ht
    rw [hbal t (fun a e => ht.1 a e.symm) (fun b e => ht.2 b e.symm), zpow_zero]

omit [Fintype U₀] [Fintype U₁] [Fintype K.OrdTetrahedron] [Fintype K.OrdTriangle]
  [Fintype K₀.OrdTriangle] [Fintype K₁.OrdTriangle] in
/-- The number of extensions is that of the trivial colourings. -/
theorem extensions_eq (h₀ : Function.Injective ι₀) (h₁ : Function.Injective ι₁)
    (hι : ∀ a b, ι₀ a ≠ ι₁ b) {v₀ : U₀} {v₁ : U₁} (hv₀ : IsConeVertex K₀ v₀)
    (hv₁ : IsConeVertex K₁ v₁) (c₁ : Colouring k (family k f) K₁ fun _ => Finset.univ)
    (c₀ : Colouring k (family k f) K₀ fun _ => Finset.univ) :
    extensions (K := K) f ι₀ ι₁ c₁ c₀ =
      extensions (K := K) (K₀ := K₀) (K₁ := K₁) f ι₀ ι₁ (trivialColouring (k := k) f)
        (trivialColouring f) := by
  classical
  obtain ⟨g₀, rfl⟩ := exists_gauge_eq f hv₀ c₀
  obtain ⟨g₁, rfl⟩ := exists_gauge_eq f hv₁ c₁
  set g : V → G := Function.extend ι₀ g₀ (Function.extend ι₁ g₁ fun _ => 1)
  have hg₀ : g ∘ ι₀ = g₀ := funext fun a => h₀.extend_apply _ _ a
  have hg₁ : g ∘ ι₁ = g₁ := funext fun b =>
    (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hι a b ha).trans (h₁.extend_apply _ _ b)
  rw [extensions, extensions, ← hg₀, ← hg₁]
  refine (Finset.card_equiv (gaugeEquiv f g) fun c => ?_).symm
  simp [gaugeEquiv, restricts_gauge_iff]

/-- **Rank one.**  The state sum of a cobordism between complexes with cone vertices has rank
one for the untwisted lines, in characteristic zero. -/
theorem rank_relativeStateSum [CharZero k] {J₁ : Finset (Fin n)}
    (hD : colourDim k (family k f) J₁ ≠ 0) (P : Set (Fin 4 → V))
    (h₀ : IsEnd ι₀ K K₀) (h₁ : IsEnd ι₁ K K₁) (hι : ∀ a b, ι₀ a ≠ ι₁ b)
    (hbal : ∀ t : K.OrdTriangle, (∀ t₀, t ≠ h₀.triangle t₀) → (∀ t₁, t ≠ h₁.triangle t₁) →
      coefficient P t = 0)
    {v₀ : U₀} {v₁ : U₁} (hv₀ : IsConeVertex K₀ v₀) (hv₁ : IsConeVertex K₁ v₁) :
    (relativeStateSum k (family k f) J₁ K (fun _ => Finset.univ) P K₀ (fun _ => Finset.univ) ι₀ K₁
      (fun _ => Finset.univ) ι₁).rank = 1 := by
  classical
  set N := extensions (K := K) (K₀ := K₀) (K₁ := K₁) f ι₀ ι₁ (trivialColouring (k := k) f)
    (trivialColouring f)
  set M := relativeStateSum k (family k f) J₁ K (fun _ => Finset.univ) P K₀ (fun _ => Finset.univ)
    ι₀ K₁ (fun _ => Finset.univ) ι₁
  have happ : ∀ c₁ c₀, M c₁ c₀ = (colourDim k (family k f) J₁)⁻¹ ^ (Fintype.card V - Fintype.card U₁) * N *
      (endWeight f h₁ P c₁ : k) * (endWeight f h₀ P c₀ : k) := fun c₁ c₀ => by
    rw [show N = extensions f ι₀ ι₁ c₁ c₀ from (extensions_eq f h₀.1 h₁.1 hι hv₀ hv₁ c₁ c₀).symm]
    exact relativeStateSum_apply f J₁ P h₀ h₁ hι hbal c₁ c₀
  have hN : (N : k) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨trivialColouring f, ?_⟩)
    simp [restricts_iff, trivialColouring]
  refine le_antisymm ?_ (Nat.pos_of_ne_zero fun h0 => ?_)
  · rw [show M = Matrix.vecMulVec (fun c₁ => (colourDim k (family k f) J₁)⁻¹ ^ (Fintype.card V - Fintype.card U₁) * N *
      (endWeight f h₁ P c₁ : k)) (fun c₀ => (endWeight f h₀ P c₀ : k)) from
        Matrix.ext fun c₁ c₀ => happ c₁ c₀]
    exact Matrix.rank_vecMulVec_le _ _
  · rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    have := congrFun (LinearMap.congr_fun h0 (Pi.single (trivialColouring f) 1))
      (trivialColouring (k := k) f)
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, happ] at this
    simp [hD, hN] at this

end Relative

end DefectTQFT.Lines

end
