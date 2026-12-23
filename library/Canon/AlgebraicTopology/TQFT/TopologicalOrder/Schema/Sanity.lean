import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Schema
import Canon.Lemmas.SimplicialComplex.EdgeSlide
import Canon.Lemmas.SimplicialComplex.ImageOrientation
import Canon.Lemmas.SimplicialComplex.SkewTetrahedron
import Canon.Lemmas.SimplicialComplex.SurfaceTriangle
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

open Module Matrix ManyBodyQuantumSystem Geometry
open scoped Classical InnerProductSpace

noncomputable section

local notation "𝔼" => ℕ → ℝ

namespace HamiltonianSchema.Sanity

theorem pre_eq {K L : PreAbstractSimplicialComplex 𝔼} (h : K.faces = L.faces) : K = L := by
  cases K; cases L; cases h; rfl

/-- If two triangulations of `(Y, P)` have one complex, each cell of the first lies in the cell of
the same simplex for the second, and the transition is affine on simplices, then the first is
below the second. -/
theorem le_of_cell_subset {Y : Type*} [TopologicalSpace Y] {P : PLManifold 2 Y}
    (Δ₁ Δ₂ : SurfaceTriangulation P) (hK : Δ₁.complex.1.faces = Δ₂.complex.1.faces)
    (h : ∀ s ∈ Δ₁.complex.1.faces, Δ₁.cell s ⊆ Δ₂.cell s)
    (hlin : ∀ s ∈ Δ₁.complex.1.faces, ∃ g : 𝔼 →ᵃ[ℝ] 𝔼, ∀ x : Δ₁.complex.1.space,
      (x : 𝔼) ∈ convexHull ℝ (s : Set 𝔼) → (Δ₂.homeo.symm (Δ₁.homeo x) : 𝔼) = g x) :
    Δ₁ ≤ Δ₂ :=
  ⟨fun s hs => ⟨s, hK ▸ hs, h s hs⟩, hlin, Δ₂.complex.2.1, by rw [pre_eq hK]⟩

/-- Triangulations are identified by their cells, not by their parametrisation: two triangulations
of `(Y, P)` by one complex giving every simplex the same cell in `Y`, with affine transitions, are
one point of `TriangulationPoset P`. -/
theorem toAntisymmetrization_eq_of_cell_eq {Y : Type*} [TopologicalSpace Y] {P : PLManifold 2 Y}
    (Δ₁ Δ₂ : SurfaceTriangulation P) (hK : Δ₁.complex.1.faces = Δ₂.complex.1.faces)
    (h : ∀ s ∈ Δ₁.complex.1.faces, Δ₁.cell s = Δ₂.cell s)
    (hlin₁ : ∀ s ∈ Δ₁.complex.1.faces, ∃ g : 𝔼 →ᵃ[ℝ] 𝔼, ∀ x : Δ₁.complex.1.space,
      (x : 𝔼) ∈ convexHull ℝ (s : Set 𝔼) → (Δ₂.homeo.symm (Δ₁.homeo x) : 𝔼) = g x)
    (hlin₂ : ∀ s ∈ Δ₂.complex.1.faces, ∃ g : 𝔼 →ᵃ[ℝ] 𝔼, ∀ x : Δ₂.complex.1.space,
      (x : 𝔼) ∈ convexHull ℝ (s : Set 𝔼) → (Δ₁.homeo.symm (Δ₂.homeo x) : 𝔼) = g x) :
    toAntisymmetrization (· ≤ ·) Δ₁ = toAntisymmetrization (· ≤ ·) Δ₂ :=
  Quotient.sound ⟨le_of_cell_subset Δ₁ Δ₂ hK (fun s hs => (h s hs).subset) hlin₁,
    le_of_cell_subset Δ₂ Δ₁ hK.symm (fun s hs => (h s (hK ▸ hs)).symm.subset) hlin₂⟩

/-- The empty closed surface: the empty complex. -/
def emptySurface : ClosedSurfaceComplex :=
  ⟨⊥, Set.finite_empty, fun v hv => (Set.notMem_empty ({v} : Finset 𝔼) hv).elim⟩

instance : IsEmpty emptySurface.1.space :=
  ⟨fun x => by simpa [emptySurface, SimplicialComplex.space_bot] using x.2⟩

/-- The homeomorphism between two empty spaces. -/
def homeoOfIsEmpty (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] [IsEmpty X]
    [IsEmpty Z] : X ≃ₜ Z where
  toEquiv := Equiv.equivOfIsEmpty _ _
  continuous_toFun := ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty⟩
  continuous_invFun := ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty⟩

instance : IsEmpty (⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space :=
  ⟨fun x => by simpa [SimplicialComplex.space_bot] using x.2⟩

/-- The PL structure of the empty surface: the empty complex. -/
def emptyPL : PLManifold 2 Empty where
  N := 0
  complex := ⊥
  isCombinatorialManifoldWithBoundary := ⟨Set.finite_empty, fun v hv =>
    (Set.notMem_empty ({v} : Finset (EuclideanSpace ℝ (Fin 0))) hv).elim⟩
  homeo := homeoOfIsEmpty _ _

/-- The triangulation of the empty PL surface by the empty complex. -/
def emptyTriangulation (P : PLManifold 2 Empty) : SurfaceTriangulation P where
  complex := emptySurface
  homeo := homeoOfIsEmpty _ _
  isPLMap_homeo := ⟨emptySurface.2.1, _, emptySurface.2.1, rfl, fun _ _ =>
    ⟨AffineMap.const ℝ 𝔼 0, fun x => isEmptyElim x⟩⟩
  isPLMap_homeo_symm := ⟨P.isCombinatorialManifoldWithBoundary.1, _,
    P.isCombinatorialManifoldWithBoundary.1, rfl, fun _ _ =>
      ⟨AffineMap.const ℝ _ 0, fun x => (P.homeo x).elim⟩⟩

theorem faces_eq_empty {P : PLManifold 2 Empty} (Δ : SurfaceTriangulation P) :
    Δ.complex.1.faces = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hs
  obtain ⟨x, hx⟩ := Δ.complex.1.nonempty_of_mem_faces hs
  exact (Δ.homeo ⟨x, Set.mem_biUnion hs (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))⟩).elim

theorem le_of_empty {P : PLManifold 2 Empty} (Δ₁ Δ₂ : SurfaceTriangulation P) : Δ₁ ≤ Δ₂ := by
  have h₁ := faces_eq_empty Δ₁
  have h₂ := faces_eq_empty Δ₂
  refine ⟨fun s hs => by simp [h₁] at hs, fun s hs => by simp [h₁] at hs, Δ₂.complex.2.1, ?_⟩
  rw [pre_eq (h₂.trans h₁.symm)]

/-- The empty surface has one triangulation up to mutual refinement: its poset is a point. -/
theorem triangulationPoset_empty (P : PLManifold 2 Empty) : Nonempty (TriangulationPoset P) ∧
    Subsingleton (TriangulationPoset P) :=
  ⟨⟨toAntisymmetrization _ (emptyTriangulation P)⟩, ⟨fun a b => by
    obtain ⟨Δ₁, rfl⟩ := Quotient.exists_rep a
    obtain ⟨Δ₂, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ⟨le_of_empty _ _, le_of_empty _ _⟩⟩⟩

/-- The empty space, with its piecewise-linear structure `emptyPL`, is a surface with a
triangulation: the empty closed surface complex. -/
theorem nonempty_surfaceTriangulation_emptyPL : Nonempty (SurfaceTriangulation emptyPL) :=
  ⟨emptyTriangulation emptyPL⟩

section TwoLevel

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The two-level system with Hamiltonian `diag(a, x)` in the basis `b`. -/
def twoLevel (b : OrthonormalBasis (Fin 2) ℂ L) (a x : ℝ) : ManyBodyQuantumSystem (Fin 2) L :=
  ⟨b, diagonal ![(a : ℂ), (x : ℂ)], isHermitian_diagonal_iff.mpr fun i => by
    fin_cases i <;> simp [IsSelfAdjoint, Complex.conj_ofReal]⟩

theorem twoLevel_operator_apply (b : OrthonormalBasis (Fin 2) ℂ L) (a x : ℝ) (i : Fin 2) :
    (twoLevel b a x).operator (b i) = ![(a : ℂ), (x : ℂ)] i • b i := by
  simpa [operator, twoLevel] using
    (hasEigenvector_toLin_diagonal ![(a : ℂ), (x : ℂ)] i b.toBasis).apply_eq_smul

theorem twoLevel_energyLevels (b : OrthonormalBasis (Fin 2) ℂ L) (a x : ℝ) :
    (twoLevel b a x).energyLevels = {a, x} := by
  ext E
  simp only [energyLevels, operator, twoLevel, Set.mem_ofPred_eq, hasEigenvalue_toLin_diagonal_iff,
    Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h) <;> simp at h <;> simp [h]
  · rintro (rfl | rfl) <;> simp

theorem twoLevel_groundEnergy (b : OrthonormalBasis (Fin 2) ℂ L) {a x : ℝ} (h : a ≤ x) :
    (twoLevel b a x).groundEnergy = a := by
  rw [groundEnergy, twoLevel_energyLevels]
  exact IsLeast.csInf_eq ⟨by simp, by rintro y (rfl | rfl) <;> simp [h]⟩

/-- Pauli `Z` (levels `-1, 1`) at gap `3`: the excited state `b 1` is within the window.
Catches a window that drops the gap (ground level only). Catalogue: qt-con-ground-state-manifold. -/
theorem mem_lowEnergySpace_pauliZ (b : OrthonormalBasis (Fin 2) ℂ L) :
    b 1 ∈ (twoLevel b (-1) 1).lowEnergySpace 3 := by
  have h1 : (1 : ℝ) ∈ (twoLevel b (-1) 1).energyLevels := by rw [twoLevel_energyLevels]; simp
  have hg := twoLevel_groundEnergy b (show (-1 : ℝ) ≤ 1 by norm_num)
  refine Submodule.mem_iSup_of_mem (1 : ℝ) (Submodule.mem_iSup_of_mem h1
    (Submodule.mem_iSup_of_mem (by rw [hg]; norm_num) ?_))
  rw [Module.End.mem_eigenspace_iff, twoLevel_operator_apply]
  simp

/-- Pauli `Z` at gap `2` (exactly the level spacing): the window is the ground level only, so the
excited state `b 1` is outside it.
Catches a window closed at the gap (`E ≤ λ₀ + Λ`). Catalogue: qt-con-ground-state-manifold. -/
theorem not_mem_lowEnergySpace_pauliZ (b : OrthonormalBasis (Fin 2) ℂ L) :
    b 1 ∉ (twoLevel b (-1) 1).lowEnergySpace 2 := by
  have hg := twoLevel_groundEnergy b (show (-1 : ℝ) ≤ 1 by norm_num)
  have hle : (twoLevel b (-1) 1).lowEnergySpace 2 ≤
      (twoLevel b (-1) 1).operator.eigenspace ((-1 : ℝ) : ℂ) := by
    refine iSup_le fun E => iSup_le fun hE => iSup_le fun hlt => ?_
    rw [twoLevel_energyLevels] at hE
    rw [hg] at hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
    rcases hE with rfl | rfl
    · exact le_rfl
    · norm_num at hlt
  intro h
  have := Module.End.mem_eigenspace_iff.1 (hle h)
  rw [twoLevel_operator_apply] at this
  simp at this
  have h2 : (2 : ℂ) • b 1 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [this]
    exact neg_add_cancel _
  exact b.orthonormal.ne_zero 1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

end TwoLevel

/-- The coordinate vector `e_i` of `ℝ^∞`. -/
abbrev pt (i : ℕ) : 𝔼 := Pi.single i 1

theorem linearIndependent_pt : LinearIndependent ℝ pt := Pi.linearIndependent_single_one ℕ ℝ

/-- The vertex `i` of the `j`-th tetrahedron: `e_{4j+i}`. -/
abbrev bv (j : ℕ) (i : Fin 4) : 𝔼 := pt (4 * j + i)

theorem bv_inj {j j' : ℕ} {i i' : Fin 4} : bv j i = bv j' i' ↔ j = j' ∧ i = i' := by
  rw [bv, bv, linearIndependent_pt.injective.eq_iff, Fin.ext_iff]
  omega

/-- The faces of `n` disjoint tetrahedron boundaries: proper nonempty subsets of the blocks. -/
def tetraAbs (n : ℕ) : PreAbstractSimplicialComplex 𝔼 where
  faces := {t | ∃ j < n, ∃ w : Finset (Fin 4), w.Nonempty ∧ w ≠ Finset.univ ∧ t = w.image (bv j)}
  isRelLowerSet_faces := by
    rintro _ ⟨j, hj, w, hw, hwu, rfl⟩
    refine ⟨hw.image _, fun u hu hne => ?_⟩
    obtain ⟨w', hw', rfl⟩ := Finset.subset_image_iff.1 hu
    exact ⟨j, hj, w', Finset.image_nonempty.1 hne,
      fun h => hwu (Finset.univ_subset_iff.1 (h ▸ hw')), rfl⟩

/-- `n` disjoint tetrahedron boundaries in `ℝ^∞`, the vertices being coordinate vectors. -/
def tetraComplex (n : ℕ) : SimplicialComplex ℝ 𝔼 :=
  SimplicialComplex.ofAffineIndependent (tetraAbs n)
    (linearIndependent_pt.affineIndependent.range.mono fun x hx => by
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨_, ⟨j, -, w, -, -, rfl⟩, hx⟩ := hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨_, rfl⟩)

theorem mem_tetraComplex {n : ℕ} {t : Finset 𝔼} : t ∈ (tetraComplex n).faces ↔
    ∃ j < n, ∃ w : Finset (Fin 4), w.Nonempty ∧ w ≠ Finset.univ ∧ t = w.image (bv j) :=
  Iff.rfl

theorem tetraComplex_finite (n : ℕ) : (tetraComplex n).faces.Finite :=
  ((Finset.range n ×ˢ (Finset.univ : Finset (Finset (Fin 4)))).finite_toSet.image
    fun p => p.2.image (bv p.1)).subset (by
      rintro _ ⟨j, hj, w, -, -, rfl⟩
      exact ⟨(j, w), by simp [hj], rfl⟩)

theorem link_aux₁ : ∀ (i : Fin 4) (w : Finset (Fin 4)), w.Nonempty → i ∉ w →
    insert i w ≠ Finset.univ →
    ∃ u : Finset (Fin 3), u.Nonempty ∧ u ≠ Finset.univ ∧ w = u.image i.succAbove := by
  decide

theorem link_aux₂ : ∀ (i : Fin 4) (u : Finset (Fin 3)), u.Nonempty → u ≠ Finset.univ →
    i ∉ u.image i.succAbove ∧ insert i (u.image i.succAbove) ≠ Finset.univ := by
  decide

/-- The link of the vertex `i` of the `j`-th tetrahedron: the boundary of the opposite triangle. -/
theorem mem_link_tetraComplex {n j : ℕ} (hj : j < n) (i : Fin 4) {t : Finset 𝔼} :
    t ∈ ((tetraComplex n).link {bv j i}).faces ↔ ∃ u : Finset (Fin 3), u.Nonempty ∧
      u ≠ Finset.univ ∧ t = u.image fun k => bv j (i.succAbove k) := by
  constructor
  · rintro ⟨⟨j', -, w, hw, -, rfl⟩, hdisj, j'', -, w'', -, hw''u, hw''⟩
    have hv : bv j i ∈ w''.image (bv j'') := hw'' ▸ Finset.mem_union_left _ (by simp)
    obtain ⟨i'', -, hi''⟩ := Finset.mem_image.1 hv
    obtain rfl := (bv_inj.1 hi'').1
    obtain ⟨a, ha⟩ := hw
    have hva : bv j' a ∈ w''.image (bv j'') :=
      hw'' ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hva
    obtain rfl := (bv_inj.1 hb).1
    have hiw : i ∉ w := fun h => Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self _)
      (Finset.mem_image_of_mem _ h)
    have hins : insert i w = w'' := by
      apply Finset.image_injective (f := bv j'') (fun x y h => (bv_inj.1 h).2)
      rw [← hw'', Finset.image_insert, Finset.insert_eq]
    obtain ⟨u, hu, huu, rfl⟩ := link_aux₁ i w ⟨a, ha⟩ hiw (hins ▸ hw''u)
    exact ⟨u, hu, huu, by rw [Finset.image_image]; rfl⟩
  · rintro ⟨u, hu, huu, rfl⟩
    obtain ⟨hi, hins⟩ := link_aux₂ i u hu huu
    have ht : (u.image fun k => bv j (i.succAbove k)) = (u.image i.succAbove).image (bv j) := by
      rw [Finset.image_image]; rfl
    refine ⟨⟨j, hj, _, hu.image _, fun h => hins (by rw [h]; simp), ht⟩, ?_,
      j, hj, _, Finset.insert_nonempty _ _, hins, ?_⟩
    · rw [ht, Finset.disjoint_singleton_left]
      intro h
      obtain ⟨a, ha, hai⟩ := Finset.mem_image.1 h
      exact hi ((bv_inj.1 hai).2 ▸ ha)
    · rw [ht, Finset.image_insert, Finset.insert_eq]

theorem eqOn_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : E →ₗ[ℝ] E) {s : Set E}
    (h : ∀ x ∈ s, φ x = x) {x : E} (hx : x ∈ convexHull ℝ s) : φ x = x :=
  LinearMap.eqOn_span' (f := φ) (g := LinearMap.id) h
    (convexHull_min Submodule.subset_span (Submodule.span ℝ s).convex hx)

theorem mem_space_of_linear {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (f : E →ₗ[ℝ] F)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) {x : E} (hx : x ∈ K.space) : f x ∈ L.space := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  refine SimplicialComplex.mem_space_iff.2 ⟨s.image f, hf s hs, ?_⟩
  rw [Finset.coe_image, ← f.image_convexHull]
  exact ⟨x, hxs, rfl⟩

theorem inv_of_linear {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {K : SimplicialComplex ℝ E} (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E)
    (hgf : ∀ s ∈ K.faces, ∀ x ∈ s, g (f x) = x) {x : E} (hx : x ∈ K.space) : g (f x) = x := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact eqOn_convexHull (g ∘ₗ f) (fun y hy => hgf s hs y hy) hxs

/-- Linear maps matching the faces of two finite complexes, inverse on vertices, give a PL
homeomorphism. -/
def plEquivOfLinear {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (hK : K.faces.Finite)
    (hL : L.faces.Finite) (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) (hg : ∀ t ∈ L.faces, t.image g ∈ K.faces)
    (hgf : ∀ s ∈ K.faces, ∀ x ∈ s, g (f x) = x) (hfg : ∀ t ∈ L.faces, ∀ y ∈ t, f (g y) = y) :
    SimplicialComplex.PLEquiv K L where
  toFun x := ⟨f x, mem_space_of_linear f hf x.2⟩
  invFun y := ⟨g y, mem_space_of_linear g hg y.2⟩
  left_inv x := Subtype.ext (inv_of_linear f g hgf x.2)
  right_inv y := Subtype.ext (inv_of_linear g f hfg y.2)
  isPLMap_toFun := ⟨hK, K, hK, rfl, fun _ _ => ⟨f.toAffineMap, fun _ _ => rfl⟩⟩
  isPLMap_invFun := ⟨hL, L, hL, rfl, fun _ _ => ⟨g.toAffineMap, fun _ _ => rfl⟩⟩

theorem mem_stdSimplexBoundary_two {t : Finset (Fin 3 →₀ ℝ)} :
    t ∈ (SimplicialComplex.stdSimplexBoundary 2).faces ↔ ∃ u : Finset (Fin 3), u.Nonempty ∧
      u ≠ Finset.univ ∧ t = u.image fun k => Finsupp.single k 1 :=
  ⟨fun ⟨u, hu, h⟩ => ⟨u, hu.1, hu.2, h.symm⟩, fun ⟨u, hu, huu, h⟩ => ⟨u, ⟨hu, huu⟩, h.symm⟩⟩

/-- Every vertex link of `n` disjoint tetrahedron boundaries is a combinatorial circle. -/
theorem link_tetraComplex_isCombinatorialSphere {n j : ℕ} (hj : j < n) (i : Fin 4) :
    ((tetraComplex n).link {bv j i}).IsCombinatorialSphere 1 := by
  let φ : Fin 3 → 𝔼 := fun k => bv j (i.succAbove k)
  let f : 𝔼 →ₗ[ℝ] (Fin 3 →₀ ℝ) := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun k => LinearMap.proj (4 * j + (i.succAbove k : ℕ))
  let g : (Fin 3 →₀ ℝ) →ₗ[ℝ] 𝔼 := Finsupp.linearCombination ℝ φ
  have hfφ : ∀ k, f (φ k) = Finsupp.single k 1 := fun k => by
    ext k'
    have : ((i.succAbove k' : ℕ) = i.succAbove k) ↔ k = k' := by
      rw [← Fin.ext_iff, i.succAbove_right_inj, eq_comm]
    simp [f, φ, Finsupp.single_apply, Pi.single_apply, this]
  have hgφ : ∀ k, g (Finsupp.single k 1) = φ k := fun k => by
    simp only [g, Finsupp.linearCombination_single, one_smul]
  have hKf : ((tetraComplex n).link {bv j i}).faces.Finite :=
    (tetraComplex_finite n).subset fun _ ht => ht.1
  have hLf : (SimplicialComplex.stdSimplexBoundary 2).faces.Finite :=
    ((Finset.univ : Finset (Finset (Fin 3))).finite_toSet.image _).subset
      fun _ ⟨u, _, h⟩ => ⟨u, Finset.mem_coe.2 (Finset.mem_univ _), h⟩
  refine ⟨plEquivOfLinear hKf hLf f g (fun s hs => ?_) (fun t ht => ?_) (fun s hs x hx => ?_)
    (fun t ht y hy => ?_)⟩
  · obtain ⟨u, hu, huu, rfl⟩ := (mem_link_tetraComplex hj i).1 hs
    refine mem_stdSimplexBoundary_two.2 ⟨u, hu, huu, Finset.ext fun y => ?_⟩
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, (hfφ k).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨φ k, ⟨k, hk, rfl⟩, hfφ k⟩
  · obtain ⟨u, hu, huu, rfl⟩ := mem_stdSimplexBoundary_two.1 ht
    refine (mem_link_tetraComplex hj i).2 ⟨u, hu, huu, Finset.ext fun y => ?_⟩
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, (hgφ k).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finsupp.single k 1, ⟨k, hk, rfl⟩, hgφ k⟩
  · obtain ⟨u, -, -, rfl⟩ := (mem_link_tetraComplex hj i).1 hs
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact (congrArg g (hfφ k)).trans (hgφ k)
  · obtain ⟨u, -, -, rfl⟩ := mem_stdSimplexBoundary_two.1 ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    exact (congrArg f (hgφ k)).trans (hfφ k)

/-- `n` disjoint tetrahedron boundaries: a closed surface (the empty one for `n = 0`). -/
def tetraSurface (n : ℕ) : ClosedSurfaceComplex :=
  ⟨tetraComplex n, tetraComplex_finite n, fun v hv => by
    obtain ⟨j, hj, w, -, -, hw⟩ := mem_tetraComplex.1 hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hw ▸ Finset.mem_singleton_self v)
    exact link_tetraComplex_isCombinatorialSphere hj i⟩

namespace Prep

/-- The unit vectors of `ℝ⁴`. -/
def e4 (j : Fin 4) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single j 1)

/-- The coordinates of `ℝ⁴`. -/
def c4 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap

theorem c4_e4 (j : Fin 4) : c4 (e4 j) = Pi.single j 1 := rfl

/-- The unit vectors `e₀, …, e₃` of `ℝ^∞`. -/
def eInf (j : Fin 4) : 𝔼 := Pi.single (j : ℕ) 1

/-- The first four coordinates of `ℝ^∞`. -/
def cInf : 𝔼 →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.pi fun j => LinearMap.proj (j : ℕ)

theorem cInf_eInf (j : Fin 4) : cInf (eInf j) = Pi.single j 1 := by
  funext k
  simp [cInf, eInf, Pi.single_apply, Fin.val_inj]

theorem linearIndependent_e4 : LinearIndependent ℝ e4 := by
  refine LinearIndependent.of_comp c4 ?_
  convert (Pi.basisFun ℝ (Fin 4)).linearIndependent
  funext j
  simp [c4_e4]

theorem linearIndependent_eInf : LinearIndependent ℝ eInf := by
  refine LinearIndependent.of_comp cInf ?_
  convert (Pi.basisFun ℝ (Fin 4)).linearIndependent
  funext j
  simp [cInf_eInf]

/-- `ℝ^∞ → ℝ⁴`: the first four coordinates. -/
def toR4 : 𝔼 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap ∘ₗ cInf

/-- `ℝ⁴ → ℝ^∞`: the inclusion of the first four coordinates. -/
def ofR4 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] 𝔼 := Fintype.linearCombination ℝ eInf ∘ₗ c4

theorem toR4_eInf (j : Fin 4) : toR4 (eInf j) = e4 j := by
  simp [toR4, cInf_eInf, e4]

theorem ofR4_e4 (j : Fin 4) : ofR4 (e4 j) = eInf j := by
  simp [ofR4, c4_e4, Fintype.linearCombination_apply_single]

theorem continuous_toR4 : Continuous toR4 :=
  (LinearMap.continuous_of_finiteDimensional
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap).comp
    (continuous_pi fun j => continuous_apply (j : ℕ))

theorem continuous_ofR4 : Continuous ofR4 := LinearMap.continuous_of_finiteDimensional _

end Prep

namespace Prep

section Sphere

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The faces of the boundary of the tetrahedron with vertices `b`: the proper nonempty subsets. -/
def sphereAbs (b : Fin 4 → E) : PreAbstractSimplicialComplex E where
  faces := {t | ∃ w : Finset (Fin 4), w.Nonempty ∧ w ≠ Finset.univ ∧ t = w.image b}
  isRelLowerSet_faces := by
    rintro _ ⟨w, hw, hwu, rfl⟩
    refine ⟨hw.image _, fun u hu hne => ?_⟩
    obtain ⟨w', hw', rfl⟩ := Finset.subset_image_iff.1 hu
    exact ⟨w', Finset.image_nonempty.1 hne,
      fun h => hwu (Finset.univ_subset_iff.1 (h ▸ hw')), rfl⟩

/-- The boundary of the tetrahedron with affinely independent vertices `b`: a triangulated
2-sphere. -/
def sphere (b : Fin 4 → E) (hb : LinearIndependent ℝ b) : SimplicialComplex ℝ E :=
  SimplicialComplex.ofAffineIndependent (sphereAbs b)
    (hb.affineIndependent.range.mono fun x hx => by
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨_, ⟨w, -, -, rfl⟩, hx⟩ := hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨_, rfl⟩)

variable {b : Fin 4 → E} {hb : LinearIndependent ℝ b}

theorem mem_sphere {t : Finset E} : t ∈ (sphere b hb).faces ↔
    ∃ w : Finset (Fin 4), w.Nonempty ∧ w ≠ Finset.univ ∧ t = w.image b :=
  Iff.rfl

theorem sphere_finite : (sphere b hb).faces.Finite :=
  ((Finset.univ : Finset (Finset (Fin 4))).finite_toSet.image fun w => w.image b).subset (by
    rintro _ ⟨w, -, -, rfl⟩
    exact ⟨w, by simp, rfl⟩)

/-- The link of the vertex `b i`: the boundary of the opposite triangle. -/
theorem mem_link_sphere (i : Fin 4) {t : Finset E} :
    t ∈ ((sphere b hb).link {b i}).faces ↔ ∃ u : Finset (Fin 3), u.Nonempty ∧
      u ≠ Finset.univ ∧ t = u.image fun k => b (i.succAbove k) := by
  have hinj : Function.Injective b := hb.injective
  constructor
  · rintro ⟨⟨w, hw, -, rfl⟩, hdisj, w'', -, hw''u, hw''⟩
    have hiw : i ∉ w := fun h => Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self _)
      (Finset.mem_image_of_mem _ h)
    have hins : insert i w = w'' := by
      apply Finset.image_injective hinj
      rw [← hw'', Finset.image_insert, Finset.insert_eq]
    obtain ⟨u, hu, huu, rfl⟩ := link_aux₁ i w hw hiw (hins ▸ hw''u)
    exact ⟨u, hu, huu, by rw [Finset.image_image]; rfl⟩
  · rintro ⟨u, hu, huu, rfl⟩
    obtain ⟨hi, hins⟩ := link_aux₂ i u hu huu
    have ht : (u.image fun k => b (i.succAbove k)) = (u.image i.succAbove).image b := by
      rw [Finset.image_image]; rfl
    refine ⟨⟨_, hu.image _, fun h => hins (by rw [h]; simp), ht⟩, ?_,
      _, Finset.insert_nonempty _ _, hins, ?_⟩
    · rw [ht, Finset.disjoint_singleton_left]
      intro h
      obtain ⟨a, ha, hai⟩ := Finset.mem_image.1 h
      exact hi (hinj hai ▸ ha)
    · rw [ht, Finset.image_insert, Finset.insert_eq]

/-- Every vertex link of the tetrahedron boundary is a combinatorial circle. -/
theorem link_sphere_isCombinatorialSphere (c : E →ₗ[ℝ] (Fin 4 → ℝ))
    (hc : ∀ j, c (b j) = Pi.single j 1) (i : Fin 4) :
    ((sphere b hb).link {b i}).IsCombinatorialSphere 1 := by
  let φ : Fin 3 → E := fun k => b (i.succAbove k)
  let f : E →ₗ[ℝ] (Fin 3 →₀ ℝ) := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun k => LinearMap.proj (i.succAbove k)) ∘ₗ c
  let g : (Fin 3 →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ φ
  have hfφ : ∀ k, f (φ k) = Finsupp.single k 1 := fun k => by
    ext k'
    have : i.succAbove k' = i.succAbove k ↔ k = k' := by
      rw [i.succAbove_right_inj, eq_comm]
    simp [f, φ, hc, Finsupp.single_apply, Pi.single_apply, this]
  have hgφ : ∀ k, g (Finsupp.single k 1) = φ k := fun k => by
    simp only [g, Finsupp.linearCombination_single, one_smul]
  have hKf : ((sphere b hb).link {b i}).faces.Finite :=
    sphere_finite.subset fun _ ht => ht.1
  have hLf : (SimplicialComplex.stdSimplexBoundary 2).faces.Finite :=
    ((Finset.univ : Finset (Finset (Fin 3))).finite_toSet.image _).subset
      fun _ ⟨u, _, h⟩ => ⟨u, Finset.mem_coe.2 (Finset.mem_univ _), h⟩
  refine ⟨plEquivOfLinear hKf hLf f g (fun s hs => ?_) (fun t ht => ?_) (fun s hs x hx => ?_)
    (fun t ht y hy => ?_)⟩
  · obtain ⟨u, hu, huu, rfl⟩ := (mem_link_sphere i).1 hs
    refine mem_stdSimplexBoundary_two.2 ⟨u, hu, huu, Finset.ext fun y => ?_⟩
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, (hfφ k).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨φ k, ⟨k, hk, rfl⟩, hfφ k⟩
  · obtain ⟨u, hu, huu, rfl⟩ := mem_stdSimplexBoundary_two.1 ht
    refine (mem_link_sphere i).2 ⟨u, hu, huu, Finset.ext fun y => ?_⟩
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, (hgφ k).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finsupp.single k 1, ⟨k, hk, rfl⟩, hgφ k⟩
  · obtain ⟨u, -, -, rfl⟩ := (mem_link_sphere i).1 hs
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact (congrArg g (hfφ k)).trans (hgφ k)
  · obtain ⟨u, -, -, rfl⟩ := mem_stdSimplexBoundary_two.1 ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    exact (congrArg f (hgφ k)).trans (hfφ k)

/-- The tetrahedron boundary is a closed combinatorial surface. -/
theorem sphere_isCombinatorialManifold (c : E →ₗ[ℝ] (Fin 4 → ℝ))
    (hc : ∀ j, c (b j) = Pi.single j 1) : (sphere b hb).IsCombinatorialManifold 2 :=
  ⟨sphere_finite, fun v hv => by
    obtain ⟨w, -, -, hw⟩ := (mem_sphere (hb := hb)).1 hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hw ▸ Finset.mem_singleton_self v)
    exact link_sphere_isCombinatorialSphere c hc i⟩

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {b' : Fin 4 → F} {hb' : LinearIndependent ℝ b'}

/-- Linear maps matching the vertices of two tetrahedron boundaries: a PL homeomorphism. -/
def spherePLEquiv (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E) (hf : ∀ j, f (b j) = b' j)
    (hg : ∀ j, g (b' j) = b j) : SimplicialComplex.PLEquiv (sphere b hb) (sphere b' hb') :=
  plEquivOfLinear sphere_finite sphere_finite f g
    (fun _ ⟨w, hw, hwu, h⟩ => ⟨w, hw, hwu, by
      rw [h, Finset.image_image]; congr 1; funext j; exact hf j⟩)
    (fun _ ⟨w, hw, hwu, h⟩ => ⟨w, hw, hwu, by
      rw [h, Finset.image_image]; congr 1; funext j; exact hg j⟩)
    (fun _ ⟨w, _, _, h⟩ x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (h ▸ hx); rw [hf, hg])
    (fun _ ⟨w, _, _, h⟩ y hy => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (h ▸ hy); rw [hg, hf])

variable [TopologicalSpace E] [TopologicalSpace F]

/-- The PL homeomorphism `spherePLEquiv` as a homeomorphism of polyhedra. -/
def sphereHomeo (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E) (hf : ∀ j, f (b j) = b' j)
    (hg : ∀ j, g (b' j) = b j) (hfc : Continuous f) (hgc : Continuous g) :
    (sphere b hb).space ≃ₜ (sphere b' hb').space where
  toEquiv := (spherePLEquiv f g hf hg).toEquiv
  continuous_toFun := (hfc.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hgc.comp continuous_subtype_val).subtype_mk _

end Sphere

/-- The 2-sphere `∂Δ³`, the boundary of the tetrahedron spanned by the unit vectors of `ℝ⁴`. -/
abbrev TetraSphere : Type := (sphere e4 linearIndependent_e4).space

/-- The PL structure of the 2-sphere `∂Δ³` given by its own triangulation. -/
def tetraPL : PLManifold 2 TetraSphere where
  N := 4
  complex := sphere e4 linearIndependent_e4
  isCombinatorialManifoldWithBoundary :=
    ⟨sphere_finite, fun v hv => Or.inl
      (by convert (sphere_isCombinatorialManifold c4 c4_e4).2 v hv)⟩
  homeo := Homeomorph.refl _

/-- The tetrahedron boundary in `ℝ^∞`, a closed triangulated surface (the 2-sphere). -/
def tetraSurfaceComplex : ClosedSurfaceComplex :=
  ⟨sphere eInf linearIndependent_eInf, sphere_isCombinatorialManifold cInf cInf_eInf⟩

end Prep

/-- The tetrahedron boundary `∂Δ³ ⊂ ℝ^∞` triangulating the PL 2-sphere `∂Δ³ ⊂ ℝ⁴`, by the linear
identification of the vertices `eᵢ ↦ eᵢ` (PL both ways). -/
def tetraTriang_prepWitness : SurfaceTriangulation Prep.tetraPL where
  complex := Prep.tetraSurfaceComplex
  homeo := Prep.sphereHomeo (hb := Prep.linearIndependent_eInf) (hb' := Prep.linearIndependent_e4)
    Prep.toR4 Prep.ofR4 Prep.toR4_eInf Prep.ofR4_e4 Prep.continuous_toR4 Prep.continuous_ofR4
  isPLMap_homeo := (Prep.spherePLEquiv (hb := Prep.linearIndependent_eInf)
    (hb' := Prep.linearIndependent_e4) Prep.toR4 Prep.ofR4 Prep.toR4_eInf
    Prep.ofR4_e4).isPLMap_toFun
  isPLMap_homeo_symm := (Prep.spherePLEquiv (hb := Prep.linearIndependent_eInf)
    (hb' := Prep.linearIndependent_e4) Prep.toR4 Prep.ofR4 Prep.toR4_eInf
    Prep.ofR4_e4).isPLMap_invFun

/-- There is a closed triangulated surface with a triangle: the tetrahedron boundary `∂Δ³`, with
its face `{e₀, e₁, e₂}`. -/
theorem exists_closedSurfaceComplex_triangle :
    ∃ K : ClosedSurfaceComplex, ∃ s ∈ K.1.faces, s.card = 3 := by
  refine ⟨tetraSurface 1, {bv 0 0, bv 0 1, bv 0 2},
    ⟨0, Nat.one_pos, {0, 1, 2}, by decide, by decide, by simp [Finset.image_insert]⟩, ?_⟩
  refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
    exact fun h => by simpa using bv_inj.1 h

/-- The window is the cluster: for a set `low` of levels containing `λ₀`, of width `≤ w`, with every
other level at least `Λ` away from it (the gap condition at one triangulation, `w = e^{-ξ c(Δ)}`),
once `w < Λ` the `Λ`-window is the span of the eigenspaces of the levels in `low`.
Catches a window that drops a level of the cluster, or keeps a level beyond the gap.
Catalogue: qt-def-scaling-limit-of-a-gapped-hamiltonian-schema-ground-state-fu. -/
theorem lowEnergySpace_eq_iSup_cluster {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [FiniteDimensional ℂ L]
    (S : ManyBodyQuantumSystem ι L) {Λ w : ℝ} (low : Finset ℝ)
    (hlow : ↑low ⊆ S.energyLevels) (h0 : S.groundEnergy ∈ low)
    (hw : ∀ E ∈ low, ∀ E' ∈ low, |E - E'| ≤ w)
    (hgap : ∀ E ∈ S.energyLevels, E ∉ low → ∀ E' ∈ low, Λ ≤ |E - E'|) (hlt : w < Λ) :
    S.lowEnergySpace Λ = ⨆ (E : ℝ) (_ : E ∈ low), S.operator.eigenspace (E : ℂ) := by
  have hfin : S.energyLevels.Finite :=
    (Module.End.finite_hasEigenvalue _).preimage Complex.ofReal_injective.injOn
  refine le_antisymm (iSup_le fun E => iSup_le fun hE => iSup_le fun hE' => ?_)
    (iSup_le fun E => iSup_le fun hE => ?_)
  · have hmem : E ∈ low := by
      by_contra hn
      have hge : S.groundEnergy ≤ E := csInf_le hfin.bddBelow hE
      have h1 := hgap E hE hn _ h0
      rw [abs_of_nonneg (sub_nonneg.2 hge)] at h1
      linarith
    exact le_iSup_of_le E (le_iSup_of_le hmem le_rfl)
  · have h1 := (le_abs_self _).trans_lt ((hw E hE _ h0).trans_lt hlt)
    exact le_iSup_of_le E (le_iSup_of_le (hlow hE) (le_iSup_of_le (by linarith) le_rfl))

/-- The window is `0` at every width `Λ ≤ 0`: no level lies below the ground energy.
Catches a window that keeps the ground level, or more, at a width `Λ ≤ 0`.
Catalogue: qt-con-ground-state-manifold. -/
theorem lowEnergySpace_eq_bot_of_nonpos {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (S : ManyBodyQuantumSystem ι L) {Λ : ℝ}
    (hΛ : Λ ≤ 0) : S.lowEnergySpace Λ = ⊥ := by
  have : FiniteDimensional ℂ L := S.basis.toBasis.finiteDimensional_of_finite
  have hfin : S.energyLevels.Finite :=
    (Module.End.finite_hasEigenvalue _).preimage Complex.ofReal_injective.injOn
  refine le_bot_iff.1 (iSup₂_le fun E hE => iSup_le fun hlt => ?_)
  have hle : S.groundEnergy ≤ E := csInf_le hfin.bddBelow hE
  exact absurd hle (not_le.2 (by linarith))

/-- At a width `Λ > 0` below which no level but `λ₀` lies, the window is the ground eigenspace
`L_{λ₀}`.
Catches a window that keeps a level beyond the width, or drops the ground level.
Catalogue: qt-con-ground-state-manifold. -/
theorem lowEnergySpace_eq_eigenspace_groundEnergy {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (S : ManyBodyQuantumSystem ι L) {Λ : ℝ}
    (hΛ : 0 < Λ) (h : ∀ E ∈ S.energyLevels, E < S.groundEnergy + Λ → E = S.groundEnergy) :
    S.lowEnergySpace Λ = S.operator.eigenspace (S.groundEnergy : ℂ) := by
  refine le_antisymm (iSup_le fun E => iSup_le fun hE => iSup_le fun hlt => ?_) ?_
  · exact le_of_eq (by rw [h E hE hlt])
  · by_cases h0 : S.groundEnergy ∈ S.energyLevels
    · exact le_iSup_of_le S.groundEnergy (le_iSup_of_le h0 (le_iSup_of_le (by linarith) le_rfl))
    · have hbot : S.operator.eigenspace (S.groundEnergy : ℂ) = ⊥ := by
        by_contra hne
        exact h0 (Module.End.hasEigenvalue_iff.2 hne)
      rw [hbot]
      exact bot_le

/-- At a width `Λ > 0` up to the gap (every level other than `λ₀` at least `λ₀ + Λ`), the window
is the ground state space.
Catches a window that keeps an excited level inside the gap, or drops the ground level.
Catalogue: qt-con-ground-state-manifold. -/
theorem lowEnergySpace_eq_groundStateSpace {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (S : ManyBodyQuantumSystem ι L) {Λ : ℝ}
    (hΛ : 0 < Λ) (h : ∀ E ∈ S.energyLevels, E ≠ S.groundEnergy → S.groundEnergy + Λ ≤ E) :
    S.lowEnergySpace Λ = S.groundStateSpace :=
  HamiltonianSchema.Sanity.lowEnergySpace_eq_eigenspace_groundEnergy S hΛ fun E hE hlt =>
    Classical.byContradiction fun hne => absurd (h E hE hne) (not_le.2 hlt)

/-- Every system's window is all of `L` once the width passes its spread of levels (the
Hamiltonian is Hermitian, so its eigenspaces span `L`).
Catches a window that drops a level at every width.
Catalogue: qt-con-ground-state-manifold. -/
theorem exists_lowEnergySpace_eq_top {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (S : ManyBodyQuantumSystem ι L) :
    ∃ Λ₀ : ℝ, ∀ Λ, Λ₀ < Λ → S.lowEnergySpace Λ = ⊤ := by
  have : FiniteDimensional ℂ L := S.basis.toBasis.finiteDimensional_of_finite
  have hfin : S.energyLevels.Finite :=
    (Module.End.finite_hasEigenvalue _).preimage Complex.ofReal_injective.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hsymm : S.operator.IsSymmetric := (Matrix.isSymmetric_toLin_iff _).2 S.isHermitian
  have htop : (⨆ μ : ℂ, S.operator.eigenspace μ) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.1 hsymm.orthogonalComplement_iSup_eigenspaces_eq_bot
  refine ⟨M - S.groundEnergy, fun Λ hΛ => ?_⟩
  rw [eq_top_iff, ← htop]
  refine iSup_le fun μ => ?_
  by_cases hμ : S.operator.HasEigenvalue μ
  · have hre : μ = (μ.re : ℂ) :=
      (Complex.conj_eq_iff_re.1 (hsymm.conj_eigenvalue_eq_self hμ)).symm
    have hE : μ.re ∈ S.energyLevels := by
      show S.operator.HasEigenvalue (μ.re : ℂ)
      rw [← hre]
      exact hμ
    have hlt : μ.re < S.groundEnergy + Λ := by linarith [hM hE]
    rw [hre]
    exact le_iSup_of_le μ.re (le_iSup_of_le hE (le_iSup_of_le hlt le_rfl))
  · have hbot : S.operator.eigenspace μ = ⊥ := by
      by_contra hne
      exact hμ (Module.End.hasEigenvalue_iff.2 hne)
    rw [hbot]
    exact bot_le

/-- The width is declared, not fixed by `S`: for Pauli `Z` (levels `-1, 1`) the window is `0` at
`Λ = 0`, the ground line (it holds `b 0`, not `b 1`) at `Λ = 1`, and all of `L` at `Λ = 3`.
Catches a window read as one space, the same at every width.
Catalogue: qt-con-ground-state-manifold. -/
theorem lowEnergySpace_pauliZ_width {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (b : OrthonormalBasis (Fin 2) ℂ L) :
    (twoLevel b (-1) 1).lowEnergySpace 0 = ⊥ ∧
      (twoLevel b (-1) 1).lowEnergySpace 1 = (twoLevel b (-1) 1).groundStateSpace ∧
      b 0 ∈ (twoLevel b (-1) 1).lowEnergySpace 1 ∧ b 1 ∉ (twoLevel b (-1) 1).lowEnergySpace 1 ∧
      (twoLevel b (-1) 1).lowEnergySpace 3 = ⊤ := by
  have hg := twoLevel_groundEnergy b (show (-1 : ℝ) ≤ 1 by norm_num)
  have h1 : (twoLevel b (-1) 1).lowEnergySpace 1 = (twoLevel b (-1) 1).groundStateSpace := by
    refine HamiltonianSchema.Sanity.lowEnergySpace_eq_groundStateSpace _ one_pos fun E hE hne => ?_
    rw [twoLevel_energyLevels] at hE
    rw [hg] at hne ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
    rcases hE with rfl | rfl
    · exact absurd rfl hne
    · norm_num
  have h0 : b 0 ∈ (twoLevel b (-1) 1).lowEnergySpace 1 := by
    rw [h1, groundStateSpace, hg, Module.End.mem_eigenspace_iff, twoLevel_operator_apply]
    simp only [Matrix.cons_val_zero, Complex.ofReal_neg, Complex.ofReal_one]
  have hmono : (twoLevel b (-1) 1).lowEnergySpace 1 ≤ (twoLevel b (-1) 1).lowEnergySpace 2 :=
    iSup_le fun E => iSup_le fun hE => iSup_le fun hlt =>
      le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le (by linarith) le_rfl))
  refine ⟨HamiltonianSchema.Sanity.lowEnergySpace_eq_bot_of_nonpos _ le_rfl, h1, h0,
    fun h => HamiltonianSchema.Sanity.not_mem_lowEnergySpace_pauliZ b (hmono h), ?_⟩
  have hb0 : b 0 ∈ (twoLevel b (-1) 1).lowEnergySpace 3 := by
    have h13 : (twoLevel b (-1) 1).lowEnergySpace 1 ≤ (twoLevel b (-1) 1).lowEnergySpace 3 :=
      iSup_le fun E => iSup_le fun hE => iSup_le fun hlt =>
        le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le (by linarith) le_rfl))
    exact h13 h0
  rw [eq_top_iff, ← b.toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [OrthonormalBasis.coe_toBasis]
  fin_cases i
  · exact hb0
  · exact HamiltonianSchema.Sanity.mem_lowEnergySpace_pauliZ b

/-! ### Triangulations of the 2-sphere `∂Δ³ ⊂ ℝ⁴` and a 1–3 Pachner move -/

section Pachner

open SimplicialComplex StellarTetra

variable {Y : Type*} [TopologicalSpace Y] {P : PLManifold 2 Y}

/-- The cell of a single point of the polyhedron is the corresponding point of the surface: in
particular the cell of a vertex is a point. -/
theorem cell_singleton (Δ : SurfaceTriangulation P) (x : Δ.complex.1.space) :
    Δ.cell {(x : 𝔼)} = {Δ.homeo x} := by
  ext y
  simp only [SurfaceTriangulation.cell, Finset.coe_singleton, convexHull_singleton,
    Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Subtype.ext hz]
  · rintro rfl
    exact ⟨x, rfl, rfl⟩

/-- The cells of the faces of a triangulation cover the surface. -/
theorem iUnion_cell (Δ : SurfaceTriangulation P) :
    ⋃ s ∈ Δ.complex.1.faces, Δ.cell s = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨s, hs, hx⟩ := mem_space_iff.1 (Δ.homeo.symm y).2
  exact Set.mem_biUnion hs ⟨Δ.homeo.symm y, hx, Δ.homeo.apply_symm_apply y⟩

/-- The cells of two faces of a triangulation meet in the cell of their common vertices. -/
theorem cell_inter_cell (Δ : SurfaceTriangulation P) {s t : Finset 𝔼}
    (hs : s ∈ Δ.complex.1.faces) (ht : t ∈ Δ.complex.1.faces) :
    Δ.cell s ∩ Δ.cell t = Δ.cell (s ∩ t) := by
  unfold SurfaceTriangulation.cell
  rw [← Set.image_inter Δ.homeo.injective, Finset.coe_inter,
    ← convexHull_inter_convexHull hs ht]
  rfl

/-- The cell of a smaller set of vertices is contained in the cell of a larger one. -/
theorem cell_mono (Δ : SurfaceTriangulation P) {s t : Finset 𝔼} (h : s ⊆ t) :
    Δ.cell s ⊆ Δ.cell t :=
  Set.image_mono fun _ hx => convexHull_mono (Finset.coe_subset.2 h) hx

/-- Cells are compact. -/
theorem isCompact_cell (Δ : SurfaceTriangulation P) (s : Finset 𝔼) : IsCompact (Δ.cell s) := by
  have : CompactSpace Δ.complex.1.space :=
    isCompact_iff_compactSpace.1 (isCompact_space_of_finite_faces Δ.complex.2.1)
  have hclosed : IsClosed {x : Δ.complex.1.space | (x : 𝔼) ∈ convexHull ℝ (s : Set 𝔼)} :=
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
  exact hclosed.isCompact.image Δ.homeo.continuous

/-- A surface with a triangulation is compact. -/
theorem compactSpace_of_surfaceTriangulation (Δ : SurfaceTriangulation P) : CompactSpace Y :=
  have : CompactSpace Δ.complex.1.space :=
    isCompact_iff_compactSpace.1 (isCompact_space_of_finite_faces Δ.complex.2.1)
  Δ.homeo.compactSpace

/-- The boundary of the tetrahedron with vertices `e₀, e₁, e₂, e₃` in `ℝ^∞`, triangulating the
piecewise linear 2-sphere `∂Δ³ ⊂ ℝ⁴` by the first four coordinates. -/
def boundaryTriangulation : SurfaceTriangulation spherePL where
  complex := ⟨coarse, isCombinatorialManifold_coarse⟩
  homeo := coarseHomeo
  isPLMap_homeo := isPLMap_coarseHomeo
  isPLMap_homeo_symm := isPLMap_coarseHomeo_symm

/-- The boundary of the tetrahedron with the triangle `{e₁, e₂, e₃}` subdivided at a new vertex
`e₄`, triangulating the piecewise linear 2-sphere `∂Δ³ ⊂ ℝ⁴`: the new vertex goes to the centre of
the triangle. -/
def subdividedTriangulation : SurfaceTriangulation spherePL where
  complex := ⟨fine, isCombinatorialManifold_fine⟩
  homeo := fineHomeo
  isPLMap_homeo := isPLMap_fineHomeo
  isPLMap_homeo_symm := isPLMap_fineHomeo_symm

/-- The boundary of the tetrahedron in `ℝ^∞` is a closed surface complex. -/
theorem exists_closedSurfaceComplex_coarse : ∃ K : ClosedSurfaceComplex, K.1 = coarse :=
  ⟨⟨coarse, isCombinatorialManifold_coarse⟩, rfl⟩

/-- The boundary of the tetrahedron with a subdivided triangle is a closed surface complex. -/
theorem exists_closedSurfaceComplex_fine : ∃ K : ClosedSurfaceComplex, K.1 = fine :=
  ⟨⟨fine, isCombinatorialManifold_fine⟩, rfl⟩

/-- A single point is not a closed surface complex. -/
theorem not_exists_closedSurfaceComplex_point (a : 𝔼) :
    ¬ ∃ K : ClosedSurfaceComplex, K.1 = ofPoints {a} := by
  rintro ⟨⟨K, hK⟩, rfl⟩
  refine not_isCombinatorialManifoldWithBoundary_succ_of_subsingleton (K := ofPoints {a})
    ?_ ?_ 1 ⟨hK.1, fun v hv => Or.inl (hK.2 v hv)⟩
  · rw [space_ofPoints]
    exact Set.singleton_nonempty a
  · rw [space_ofPoints]
    exact Set.subsingleton_singleton

/-- A surface with boundary is not a closed surface complex: the triangle with vertices
`e₀, e₁, e₂` and all its faces is a combinatorial surface with boundary, and it is not a closed
surface complex. -/
theorem not_exists_closedSurfaceComplex_disc :
    disc.IsCombinatorialManifoldWithBoundary 2 ∧ ¬ ∃ K : ClosedSurfaceComplex, K.1 = disc := by
  refine ⟨isCombinatorialManifoldWithBoundary_disc, ?_⟩
  rintro ⟨⟨K, hK⟩, rfl⟩
  exact not_isCombinatorialManifold_disc hK

/-- The polyhedron of a closed surface complex is compact. -/
theorem isCompact_space_closedSurfaceComplex (K : ClosedSurfaceComplex) : IsCompact K.1.space :=
  isCompact_space_of_finite_faces K.2.1

/-- The piecewise linear 2-sphere `∂Δ³ ⊂ ℝ⁴` has a triangulation. -/
theorem nonempty_surfaceTriangulation_spherePL : Nonempty (SurfaceTriangulation spherePL) :=
  ⟨boundaryTriangulation⟩

/-- The boundary of the tetrahedron in `ℝ^∞` triangulates the piecewise linear 2-sphere
`∂Δ³ ⊂ ℝ⁴` by the first four coordinates. -/
theorem exists_surfaceTriangulation_coarse : ∃ Δ : SurfaceTriangulation spherePL,
    Δ.complex.1 = coarse ∧
      ∀ x : Δ.complex.1.space, (Δ.homeo x : EuclideanSpace ℝ (Fin 4)) = seqToR4 x :=
  ⟨boundaryTriangulation, rfl, fun _ => rfl⟩

/-- The subdivided boundary of the tetrahedron triangulates the piecewise linear 2-sphere
`∂Δ³ ⊂ ℝ⁴`, the new vertex going to the centre of the subdivided triangle. -/
theorem exists_surfaceTriangulation_fine : ∃ Δ : SurfaceTriangulation spherePL,
    Δ.complex.1 = fine ∧
      ∀ x : Δ.complex.1.space, (Δ.homeo x : EuclideanSpace ℝ (Fin 4)) = seqToR4 (foldSeq x) :=
  ⟨subdividedTriangulation, rfl, fun _ => rfl⟩

/-- The complex with no faces does not triangulate the 2-sphere. -/
theorem not_exists_surfaceTriangulation_bot :
    ¬ ∃ Δ : SurfaceTriangulation spherePL, Δ.complex.1 = ⊥ := by
  rintro ⟨Δ, hΔ⟩
  have key : ∀ z : 𝔼, z ∉ Δ.complex.1.space := fun z hz => by
    rw [hΔ, space_bot] at hz
    exact hz
  exact key _ (Δ.homeo.symm (boundaryTriangulation.homeo
    ⟨edgeMidpoint, edgeMidpoint_mem_space_coarse⟩)).2

/-- The projective map `x ↦ (2 x₀, x₁, x₂, x₃) / (1 + x₀)` is a homeomorphism from the boundary of
the tetrahedron in `ℝ^∞` onto the 2-sphere `∂Δ³ ⊂ ℝ⁴`. -/
theorem exists_homeomorph_skew : ∃ h : coarse.space ≃ₜ tetraR4.space,
    ∀ x : coarse.space, (h x : EuclideanSpace ℝ (Fin 4)) = seqToR4 (skew x) :=
  ⟨skewHomeo.trans coarseHomeo, fun _ => rfl⟩

/-- A homeomorphism that is not piecewise linear is not a triangulation: no triangulation of the
piecewise linear 2-sphere `∂Δ³ ⊂ ℝ⁴` by the boundary of the tetrahedron has the projective map
`x ↦ (2 x₀, x₁, x₂, x₃) / (1 + x₀)` as its homeomorphism. -/
theorem not_exists_surfaceTriangulation_skew :
    ¬ ∃ Δ : SurfaceTriangulation spherePL, Δ.complex.1 = coarse ∧
      ∀ x : Δ.complex.1.space, (Δ.homeo x : EuclideanSpace ℝ (Fin 4)) = seqToR4 (skew x) := by
  rintro ⟨Δ, hΔ, hx⟩
  revert hΔ hx
  obtain ⟨⟨K, hK⟩, homeo, h1, -⟩ := Δ
  intro hΔ hx
  obtain rfl : K = coarse := hΔ
  exact not_isPLMap_of_forall_eq_skew hx h1

/-- The complex of a triangulation by the boundary of the tetrahedron has exactly two
orientations: an orientation and its reverse. -/
theorem exists_orientation_of_complex_eq_coarse (Δ : SurfaceTriangulation P)
    (h : Δ.complex.1 = coarse) :
    ∃ ω : Δ.complex.1.Orientation 2, ω.reverse ≠ ω ∧
      ∀ ω' : Δ.complex.1.Orientation 2, ω' = ω ∨ ω' = ω.reverse := by
  revert h
  obtain ⟨⟨K, hK⟩, homeo, h1, h2⟩ := Δ
  intro h
  obtain rfl : K = coarse := h
  exact ⟨coarseOrientation, coarseOrientation.reverse_ne isOrderedFace_coarse,
    eq_coarseOrientation_or_eq_reverse⟩

/-- In a triangulation of the 2-sphere `∂Δ³ ⊂ ℝ⁴` that reads the first four coordinates, the cell
of a face is the convex hull in `ℝ⁴` of its vertices. -/
theorem val_image_cell (Δ : SurfaceTriangulation spherePL)
    (hΔ : ∀ x : Δ.complex.1.space, (Δ.homeo x : EuclideanSpace ℝ (Fin 4)) = seqToR4 x)
    {s : Finset 𝔼} (hs : s ∈ Δ.complex.1.faces) :
    Subtype.val '' Δ.cell s = convexHull ℝ (seqToR4 '' (s : Set 𝔼)) := by
  rw [← seqToR4.image_convexHull]
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (hΔ x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Δ.homeo ⟨x, Δ.complex.1.convexHull_subset_space hs hx⟩, ⟨⟨x, _⟩, hx, rfl⟩, hΔ _⟩

/-- A 1–3 Pachner move refines strictly: a triangulation by the subdivided boundary of the
tetrahedron whose transition to a triangulation by the boundary of the tetrahedron is the
subdivision map lies strictly below it in the Pachner poset. -/
theorem toAntisymmetrization_lt_of_subdivision (Δ₁ Δ₂ : SurfaceTriangulation P)
    (h₁ : Δ₁.complex.1 = fine) (h₂ : Δ₂.complex.1 = coarse)
    (h : ∀ x : Δ₁.complex.1.space, (Δ₂.homeo.symm (Δ₁.homeo x) : 𝔼) = foldSeq x) :
    (toAntisymmetrization (· ≤ ·) Δ₁ : TriangulationPoset P) <
      toAntisymmetrization (· ≤ ·) Δ₂ := by
  rw [toAntisymmetrization_lt_toAntisymmetrization_iff, lt_iff_le_not_ge]
  refine ⟨⟨fun s hs => ?_, fun s hs => ⟨foldSeq.toAffineMap, fun x _ => h x⟩, ?_⟩,
    fun hle => ?_⟩
  · rw [h₁] at hs
    obtain ⟨t, ht, hst⟩ := exists_foldSeq_mem_convexHull hs
    refine ⟨t, h₂ ▸ ht, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Δ₂.homeo.symm (Δ₁.homeo x), ?_, Δ₂.homeo.apply_symm_apply _⟩
    rw [Set.mem_ofPred_eq, h x]
    exact hst x hx
  · rw [h₁, h₂]
    exact bistellarEquivalent_coarse_fine
  · obtain ⟨t, ht, hst⟩ := hle.1 triangle (h₂ ▸ triangle_mem_faces_coarse)
    rw [h₁] at ht
    refine not_convexHull_triangle_subset_image_foldSeq ht fun y hy => ?_
    have hy' : y ∈ Δ₂.complex.1.space :=
      h₂ ▸ coarse.convexHull_subset_space triangle_mem_faces_coarse hy
    obtain ⟨x, hx, hxy⟩ := hst ⟨⟨y, hy'⟩, hy, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [← h x, hxy, Homeomorph.symm_apply_apply]

/-- The two triangulations of the 2-sphere `∂Δ³ ⊂ ℝ⁴`, by the boundary of the tetrahedron and
by its subdivision, are related by the subdivision map. -/
theorem exists_surfaceTriangulation_subdivision :
    ∃ Δ₁ Δ₂ : SurfaceTriangulation spherePL, Δ₁.complex.1 = fine ∧ Δ₂.complex.1 = coarse ∧
      ∀ x : Δ₁.complex.1.space, (Δ₂.homeo.symm (Δ₁.homeo x) : 𝔼) = foldSeq x :=
  ⟨subdividedTriangulation, boundaryTriangulation, rfl, rfl, coarseHomeo_symm_fineHomeo⟩

/-- The Pachner poset of the 2-sphere has two distinct comparable points. -/
theorem exists_lt_triangulationPoset_spherePL : ∃ a b : TriangulationPoset spherePL, a < b :=
  ⟨_, _, toAntisymmetrization_lt_of_subdivision subdividedTriangulation boundaryTriangulation
    rfl rfl coarseHomeo_symm_fineHomeo⟩

/-- Every point of the Pachner poset is the class of a triangulation. -/
theorem exists_toAntisymmetrization_eq (a : TriangulationPoset P) :
    ∃ Δ : SurfaceTriangulation P, toAntisymmetrization (· ≤ ·) Δ = a :=
  Quotient.exists_rep a

/-- The order of the Pachner poset is refinement of triangulations. -/
theorem toAntisymmetrization_le_iff (Δ₁ Δ₂ : SurfaceTriangulation P) :
    (toAntisymmetrization (· ≤ ·) Δ₁ : TriangulationPoset P) ≤
      toAntisymmetrization (· ≤ ·) Δ₂ ↔ Δ₁ ≤ Δ₂ :=
  toAntisymmetrization_le_toAntisymmetrization_iff

/-- Two triangulations are the same point of the Pachner poset exactly when each refines the
other. -/
theorem toAntisymmetrization_eq_iff (Δ₁ Δ₂ : SurfaceTriangulation P) :
    (toAntisymmetrization (· ≤ ·) Δ₁ : TriangulationPoset P) =
      toAntisymmetrization (· ≤ ·) Δ₂ ↔ Δ₁ ≤ Δ₂ ∧ Δ₂ ≤ Δ₁ :=
  Quotient.eq

/-- The relation of the Pachner poset is antisymmetric: it is a partial order. -/
theorem triangulationPoset_le_antisymm (a b : TriangulationPoset P) (hab : a ≤ b) (hba : b ≤ a) :
    a = b :=
  le_antisymm hab hba

/-! ### The Pachner moves between the two triangulations -/

/-- The subdivision of a triangle is one Pachner move: the complex of a triangulation by the
subdivided boundary of the tetrahedron is the bistellar flip of that of one by the boundary of
the tetrahedron along a triangle and a new vertex (a 1–3 move). -/
theorem exists_bistellarFlip_of_subdivision (Δ₁ Δ₂ : SurfaceTriangulation P)
    (h₁ : Δ₁.complex.1 = fine) (h₂ : Δ₂.complex.1 = coarse) :
    ∃ A B, Δ₂.complex.1.toPreAbstractSimplicialComplex.IsBistellarPair A B ∧ A.card = 3 ∧
      B.card = 1 ∧ Δ₁.complex.1.toPreAbstractSimplicialComplex =
        Δ₂.complex.1.toPreAbstractSimplicialComplex.bistellarFlip A B := by
  have hv := vertex_fin_injective 5
  rw [h₁, h₂, toPreAbstractSimplicialComplex_coarse, toPreAbstractSimplicialComplex_fine]
  refine ⟨_, _, isBistellarPair_tetra.map_of_injective hv, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hv]
    rfl
  · rw [Finset.card_image_of_injective _ hv]
    rfl
  · rw [stellar_eq_bistellarFlip,
      PreAbstractSimplicialComplex.bistellarFlip_map_of_injective _ hv]

/-- The inverse of the subdivision of a triangle is a Pachner move, a 3–1 move: the complex of a
triangulation by the boundary of the tetrahedron is the bistellar flip of that of one by the
subdivided boundary along the new vertex and the triangle of its neighbours. -/
theorem exists_bistellarFlip_symm_of_subdivision (Δ₁ Δ₂ : SurfaceTriangulation P)
    (h₁ : Δ₁.complex.1 = fine) (h₂ : Δ₂.complex.1 = coarse) :
    ∃ A B, Δ₁.complex.1.toPreAbstractSimplicialComplex.IsBistellarPair A B ∧ A.card = 1 ∧
      B.card = 3 ∧ Δ₂.complex.1.toPreAbstractSimplicialComplex =
        Δ₁.complex.1.toPreAbstractSimplicialComplex.bistellarFlip A B := by
  have hv := vertex_fin_injective 5
  rw [h₁, h₂, toPreAbstractSimplicialComplex_coarse, toPreAbstractSimplicialComplex_fine]
  refine ⟨_, _, isBistellarPair_stellar.map_of_injective hv, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hv]
    rfl
  · rw [Finset.card_image_of_injective _ hv]
    rfl
  · rw [tetra_eq_bistellarFlip,
      PreAbstractSimplicialComplex.bistellarFlip_map_of_injective _ hv]

/-- Pachner moves can be undone, so by themselves they do not order the triangulations: between
the complexes of triangulations by the boundary of the tetrahedron and by its subdivision, moves
lead in both directions, while only the subdivision is below the other in the Pachner poset
(`toAntisymmetrization_lt_of_subdivision`). -/
theorem bistellarEquivalent_of_subdivision (Δ₁ Δ₂ : SurfaceTriangulation P)
    (h₁ : Δ₁.complex.1 = fine) (h₂ : Δ₂.complex.1 = coarse) :
    Δ₂.complex.1.toPreAbstractSimplicialComplex.BistellarEquivalent
        Δ₁.complex.1.toPreAbstractSimplicialComplex ∧
      Δ₁.complex.1.toPreAbstractSimplicialComplex.BistellarEquivalent
        Δ₂.complex.1.toPreAbstractSimplicialComplex := by
  rw [h₁, h₂]
  exact ⟨bistellarEquivalent_coarse_fine, bistellarEquivalent_fine_coarse⟩

theorem oppositeEdge_aux : ({2, 3} : Finset (Fin 4)).Nonempty ∧
    ({2, 3} : Finset (Fin 4)) ≠ Finset.univ := by
  decide

/-- An edge of the boundary of the tetrahedron cannot be flipped: the edge `{e₀, e₁}` and the
opposite edge `{e₂, e₃}` do not support a Pachner move in the complex of a triangulation by the
boundary of the tetrahedron, because the opposite edge is already a face. -/
theorem not_isBistellarPair_edge (Δ : SurfaceTriangulation P) (h : Δ.complex.1 = coarse) :
    ¬ Δ.complex.1.toPreAbstractSimplicialComplex.IsBistellarPair edge
      (({2, 3} : Finset (Fin 4)).image fun i : Fin 4 => vertex i) := by
  rw [h]
  exact fun hp => hp.2.2.2.1 (mem_faces_coarse.2 ⟨{2, 3}, oppositeEdge_aux, rfl⟩)

/-! ### The octahedron: two edges of the tetrahedron subdivided, through 2–2 moves -/

/-- The boundary of the octahedron in `ℝ^∞` is a closed surface complex. -/
theorem exists_closedSurfaceComplex_octahedron : ∃ K : ClosedSurfaceComplex, K.1 = octahedron :=
  ⟨⟨octahedron, isCombinatorialManifold_octahedron⟩, rfl⟩

/-- The boundary of the octahedron with vertices `e₀, …, e₅`, triangulating the piecewise linear
2-sphere `∂Δ³ ⊂ ℝ⁴` as the boundary of the tetrahedron with the opposite edges `{e₀, e₁}` and
`{e₂, e₃}` subdivided: the vertices `e₄` and `e₅` go to the midpoints of these edges. -/
def octahedralTriangulation : SurfaceTriangulation spherePL where
  complex := ⟨octahedron, isCombinatorialManifold_octahedron⟩
  homeo := octahedronHomeo
  isPLMap_homeo := isPLMap_octahedronHomeo
  isPLMap_homeo_symm := isPLMap_octahedronHomeo_symm

/-- The boundary of the octahedron triangulates the piecewise linear 2-sphere `∂Δ³ ⊂ ℝ⁴`, two of
its vertices going to the midpoints of two opposite edges of the tetrahedron. -/
theorem exists_surfaceTriangulation_octahedron : ∃ Δ : SurfaceTriangulation spherePL,
    Δ.complex.1 = octahedron ∧ ∀ x : Δ.complex.1.space,
      (Δ.homeo x : EuclideanSpace ℝ (Fin 4)) = seqToR4 (foldOctaSeq x) :=
  ⟨octahedralTriangulation, rfl, fun _ => rfl⟩

/-- Subdividing edges refines strictly: a triangulation by the boundary of the octahedron whose
transition to a triangulation by the boundary of the tetrahedron subdivides two opposite edges at
their midpoints lies strictly below it in the Pachner poset. The complexes are four Pachner moves
apart, two of them 2–2 moves (`exists_bistellarFlip_of_octahedral`). -/
theorem toAntisymmetrization_lt_of_octahedral (Δ₁ Δ₂ : SurfaceTriangulation P)
    (h₁ : Δ₁.complex.1 = octahedron) (h₂ : Δ₂.complex.1 = coarse)
    (h : ∀ x : Δ₁.complex.1.space, (Δ₂.homeo.symm (Δ₁.homeo x) : 𝔼) = foldOctaSeq x) :
    (toAntisymmetrization (· ≤ ·) Δ₁ : TriangulationPoset P) <
      toAntisymmetrization (· ≤ ·) Δ₂ := by
  rw [toAntisymmetrization_lt_toAntisymmetrization_iff, lt_iff_le_not_ge]
  refine ⟨⟨fun s hs => ?_, fun s hs => ⟨foldOctaSeq.toAffineMap, fun x _ => h x⟩, ?_⟩,
    fun hle => ?_⟩
  · rw [h₁] at hs
    obtain ⟨t, ht, hst⟩ := exists_foldOctaSeq_mem_convexHull hs
    refine ⟨t, h₂ ▸ ht, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Δ₂.homeo.symm (Δ₁.homeo x), ?_, Δ₂.homeo.apply_symm_apply _⟩
    rw [Set.mem_ofPred_eq, h x]
    exact hst x hx
  · rw [h₁, h₂]
    exact bistellarEquivalent_coarse_octahedron
  · obtain ⟨t, ht, hst⟩ := hle.1 edge (h₂ ▸ edge_mem_faces_coarse)
    rw [h₁] at ht
    refine not_convexHull_edge_subset_image_foldOctaSeq ht fun y hy => ?_
    have hy' : y ∈ Δ₂.complex.1.space :=
      h₂ ▸ coarse.convexHull_subset_space edge_mem_faces_coarse hy
    obtain ⟨x, hx, hxy⟩ := hst ⟨⟨y, hy'⟩, hy, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [← h x, hxy, Homeomorph.symm_apply_apply]

/-- The two triangulations of the 2-sphere `∂Δ³ ⊂ ℝ⁴`, by the boundary of the tetrahedron and by
the boundary of the octahedron, are related by the subdivision of two opposite edges. -/
theorem exists_surfaceTriangulation_octahedral :
    ∃ Δ₁ Δ₂ : SurfaceTriangulation spherePL, Δ₁.complex.1 = octahedron ∧
      Δ₂.complex.1 = coarse ∧
      ∀ x : Δ₁.complex.1.space, (Δ₂.homeo.symm (Δ₁.homeo x) : 𝔼) = foldOctaSeq x :=
  ⟨octahedralTriangulation, boundaryTriangulation, rfl, rfl, coarseHomeo_symm_octahedronHomeo⟩

/-- The Pachner moves from a triangulation by the boundary of the tetrahedron to one by the
boundary of the octahedron: a 1–3 move, which subdivides a triangle at a new vertex, a 2–2 move,
which replaces an edge by the other diagonal of the two triangles at it, and again a 1–3 move and
a 2–2 move. -/
theorem exists_bistellarFlip_of_octahedral (Δ₁ Δ₂ : SurfaceTriangulation P)
    (h₁ : Δ₁.complex.1 = octahedron) (h₂ : Δ₂.complex.1 = coarse) :
    ∃ K₁ K₂ K₃ : PreAbstractSimplicialComplex 𝔼,
      (∃ A B, Δ₂.complex.1.toPreAbstractSimplicialComplex.IsBistellarPair A B ∧ A.card = 3 ∧
        B.card = 1 ∧ K₁ = Δ₂.complex.1.toPreAbstractSimplicialComplex.bistellarFlip A B) ∧
      (∃ A B, K₁.IsBistellarPair A B ∧ A.card = 2 ∧ B.card = 2 ∧ K₂ = K₁.bistellarFlip A B) ∧
      (∃ A B, K₂.IsBistellarPair A B ∧ A.card = 3 ∧ B.card = 1 ∧ K₃ = K₂.bistellarFlip A B) ∧
      ∃ A B, K₃.IsBistellarPair A B ∧ A.card = 2 ∧ B.card = 2 ∧
        Δ₁.complex.1.toPreAbstractSimplicialComplex = K₃.bistellarFlip A B := by
  rw [h₁, h₂]
  exact exists_bistellarFlip_coarse_octahedron

/-- The 2–2 moves are needed: no chain of 1–3 moves and relabellings of the vertices leads from
the complex of a triangulation by the boundary of the tetrahedron to that of one by the boundary
of the octahedron. Such a chain leaves a vertex with exactly three neighbours, and every vertex of
the octahedron has four. -/
theorem not_reflTransGen_of_octahedral (Δ₁ Δ₂ : SurfaceTriangulation P)
    (h₁ : Δ₁.complex.1 = octahedron) (h₂ : Δ₂.complex.1 = coarse) :
    ¬ Relation.ReflTransGen (fun X Y : PreAbstractSimplicialComplex 𝔼 =>
      (∃ A B, X.IsBistellarPair A B ∧ A.card = 3 ∧ B.card = 1 ∧ Y = X.bistellarFlip A B) ∨
        ∃ e : Equiv.Perm 𝔼, Y = X.map e)
      Δ₂.complex.1.toPreAbstractSimplicialComplex
      Δ₁.complex.1.toPreAbstractSimplicialComplex := by
  rw [h₁, h₂]
  exact not_reflTransGen_coarse_octahedron

/-- The order of the Pachner poset is not generated by subdivisions of triangles: the 2-sphere
has triangulations `Δ₁ < Δ₂` such that no chain of 1–3 moves and relabellings of the vertices
leads from the complex of `Δ₂` to that of `Δ₁`. -/
theorem exists_lt_triangulationPoset_not_reflTransGen :
    ∃ Δ₁ Δ₂ : SurfaceTriangulation spherePL,
      (toAntisymmetrization (· ≤ ·) Δ₁ : TriangulationPoset spherePL) <
        toAntisymmetrization (· ≤ ·) Δ₂ ∧
      ¬ Relation.ReflTransGen (fun X Y : PreAbstractSimplicialComplex 𝔼 =>
        (∃ A B, X.IsBistellarPair A B ∧ A.card = 3 ∧ B.card = 1 ∧ Y = X.bistellarFlip A B) ∨
          ∃ e : Equiv.Perm 𝔼, Y = X.map e)
        Δ₂.complex.1.toPreAbstractSimplicialComplex
        Δ₁.complex.1.toPreAbstractSimplicialComplex :=
  ⟨octahedralTriangulation, boundaryTriangulation,
    toAntisymmetrization_lt_of_octahedral _ _ rfl rfl coarseHomeo_symm_octahedronHomeo,
    not_reflTransGen_of_octahedral _ _ rfl rfl⟩

/-- Comparable points of the Pachner poset are related by Pachner moves: if the class of `Δ₁` is
below that of `Δ₂`, then finitely many bistellar moves and relabellings of the vertices lead from
the complex of `Δ₂` to that of `Δ₁`. -/
theorem bistellarEquivalent_of_toAntisymmetrization_le (Δ₁ Δ₂ : SurfaceTriangulation P)
    (h : (toAntisymmetrization (· ≤ ·) Δ₁ : TriangulationPoset P) ≤
      toAntisymmetrization (· ≤ ·) Δ₂) :
    Δ₂.complex.1.toPreAbstractSimplicialComplex.BistellarEquivalent
      Δ₁.complex.1.toPreAbstractSimplicialComplex :=
  (toAntisymmetrization_le_toAntisymmetrization_iff.1 h).2.2

/-! ### Nested cells do not make a refinement: the transition must be affine -/

/-- The boundary of the tetrahedron triangulating the piecewise linear 2-sphere `∂Δ³ ⊂ ℝ⁴` by a
homeomorphism that slides the edge `{e₀, e₁}`: the piecewise linear map
`x ↦ x + (min(x₀, x₁) / 3) (e₁ - e₀)` followed by the first four coordinates. -/
def slidTriangulation : SurfaceTriangulation spherePL where
  complex := ⟨coarse, isCombinatorialManifold_coarse⟩
  homeo := slidHomeo
  isPLMap_homeo := isPLMap_slidHomeo
  isPLMap_homeo_symm := isPLMap_slidHomeo_symm

/-- The 2-sphere `∂Δ³ ⊂ ℝ⁴` has two triangulations by the boundary of the tetrahedron that
differ by the slide `x ↦ x + (min(x₀, x₁) / 3) (e₁ - e₀)` of the edge `{e₀, e₁}`. -/
theorem exists_surfaceTriangulation_edgeSlide :
    ∃ Δ₁ Δ₂ : SurfaceTriangulation spherePL, Δ₁.complex.1 = coarse ∧ Δ₂.complex.1 = coarse ∧
      ∀ x : Δ₁.complex.1.space, (Δ₂.homeo.symm (Δ₁.homeo x) : 𝔼) = edgeSlide x :=
  ⟨slidTriangulation, boundaryTriangulation, rfl, rfl, coarseHomeo_symm_slidHomeo⟩

/-- Nested cells and Pachner moves do not make a refinement, the transition must be affine on the
simplices: let two triangulations by the boundary of the tetrahedron differ by the slide
`x ↦ x + (min(x₀, x₁) / 3) (e₁ - e₀)`, which fixes the vertices and moves the midpoint of the
edge `{e₀, e₁}`. Then each cell of the first lies in the cell of the second with the same
vertices, and the complexes are equal, so that no Pachner move is needed, but the first is not
below the second in the Pachner poset. -/
theorem not_toAntisymmetrization_le_of_edgeSlide (Δ₁ Δ₂ : SurfaceTriangulation P)
    (h₁ : Δ₁.complex.1 = coarse) (h₂ : Δ₂.complex.1 = coarse)
    (h : ∀ x : Δ₁.complex.1.space, (Δ₂.homeo.symm (Δ₁.homeo x) : 𝔼) = edgeSlide x) :
    (∀ s ∈ Δ₁.complex.1.faces, Δ₁.cell s ⊆ Δ₂.cell s) ∧
      Δ₂.complex.1.toPreAbstractSimplicialComplex.BistellarEquivalent
        Δ₁.complex.1.toPreAbstractSimplicialComplex ∧
      ¬ (toAntisymmetrization (· ≤ ·) Δ₁ : TriangulationPoset P) ≤
        toAntisymmetrization (· ≤ ·) Δ₂ := by
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨Δ₂.homeo.symm (Δ₁.homeo x), ?_, Δ₂.homeo.apply_symm_apply _⟩
    rw [Set.mem_ofPred_eq, h x]
    exact edgeSlide_mem_convexHull (h₁ ▸ hs) hx
  · rw [h₁, h₂]
    exact ⟨isCombinatorialManifold_coarse.1, .refl⟩
  · rw [toAntisymmetrization_le_toAntisymmetrization_iff]
    intro hle
    obtain ⟨g, hg⟩ := hle.2.1 edge (h₁ ▸ edge_mem_faces_coarse)
    refine not_exists_affineMap_edgeSlide ⟨g, fun x hx => ?_⟩
    have hx' : x ∈ Δ₁.complex.1.space :=
      h₁ ▸ coarse.convexHull_subset_space edge_mem_faces_coarse hx
    rw [← hg ⟨x, hx'⟩ hx, h]

/-- The structure asks for no orientation of the surface, where the surface of the source is
oriented: an oriented triangulation is a triangulation with an orientation of its complex. On a
nonempty surface these come in pairs: reversing an orientation of the complex of a triangulation
changes it, and reversing twice gives it back. -/
theorem orientation_reverse_ne [Nonempty Y] (Δ : SurfaceTriangulation P)
    (ω : Δ.complex.1.Orientation 2) : ω.reverse ≠ ω ∧ ω.reverse.reverse = ω := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 (Δ.homeo.symm y).2
  obtain ⟨v, hv⟩ := Δ.complex.1.nonempty_of_mem_faces hs
  have hv' : v ∈ Δ.complex.1.vertices :=
    Δ.complex.1.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  exact ⟨Δ.complex.2.reverse_ne hv' ω,
    SimplicialComplex.Orientation.ext (funext fun f => neg_neg _)⟩

end Pachner

end HamiltonianSchema.Sanity

end
