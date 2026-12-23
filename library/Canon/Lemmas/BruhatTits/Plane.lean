/-
Lattices in the plane over the fraction field of a discrete valuation ring.
-/
import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Submodules of the plane `K²` over a subring `R`

Lemmas on the `R`-submodules of `K² = Fin 2 → K`, for a field `K` that is an algebra over a
commutative ring `R`: their images under matrices, their multiples by scalars of `K`, and the
standard lattice `R²`. Nothing here depends on the definitions of `Canon.BruhatTits.Tree`.
-/

open scoped Pointwise

namespace BruhatTitsB

section General

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]

/-! ### Multiples by scalars of `K` -/

/-- A vector lies in `c L`, for `c ≠ 0`, exactly when its multiple by `c⁻¹` lies in `L`. -/
theorem mem_smul_iff₀ {c : K} (hc : c ≠ 0) {L : Submodule R (Fin 2 → K)} {v : Fin 2 → K} :
    v ∈ c • L ↔ c⁻¹ • v ∈ L := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · intro h
    exact ⟨_, h, smul_inv_smul₀ hc v⟩

/-- Multiplication by a non-zero scalar of `K` preserves and reflects inclusions. -/
theorem smul_le_smul_iff₀ {c : K} (hc : c ≠ 0) {L L' : Submodule R (Fin 2 → K)} :
    c • L ≤ c • L' ↔ L ≤ L' := by
  constructor
  · intro h v hv
    have := h (Submodule.smul_mem_pointwise_smul v c L hv)
    rwa [mem_smul_iff₀ hc, inv_smul_smul₀ hc] at this
  · intro h
    exact smul_mono_right c h

/-- Multiplication by a non-zero scalar of `K` preserves and reflects strict inclusions. -/
theorem smul_lt_smul_iff₀ {c : K} (hc : c ≠ 0) {L L' : Submodule R (Fin 2 → K)} :
    c • L < c • L' ↔ L < L' := by
  simp only [lt_iff_le_not_ge, smul_le_smul_iff₀ hc]

/-- `c L ≤ L'` exactly when `L ≤ c⁻¹ L'`, for `c ≠ 0`. -/
theorem smul_le_iff₀ {c : K} (hc : c ≠ 0) {L L' : Submodule R (Fin 2 → K)} :
    c • L ≤ L' ↔ L ≤ c⁻¹ • L' := by
  rw [← smul_le_smul_iff₀ (inv_ne_zero hc), inv_smul_smul₀ hc]

/-- `L ≤ c L'` exactly when `c⁻¹ L ≤ L'`, for `c ≠ 0`. -/
theorem le_smul_iff₀ {c : K} (hc : c ≠ 0) {L L' : Submodule R (Fin 2 → K)} :
    L ≤ c • L' ↔ c⁻¹ • L ≤ L' := by
  rw [← smul_le_smul_iff₀ (inv_ne_zero hc), inv_smul_smul₀ hc]

/-- `c L < L'` exactly when `L < c⁻¹ L'`, for `c ≠ 0`. -/
theorem smul_lt_iff₀ {c : K} (hc : c ≠ 0) {L L' : Submodule R (Fin 2 → K)} :
    c • L < L' ↔ L < c⁻¹ • L' := by
  rw [← smul_lt_smul_iff₀ (inv_ne_zero hc), inv_smul_smul₀ hc]

/-- `L < c L'` exactly when `c⁻¹ L < L'`, for `c ≠ 0`. -/
theorem lt_smul_iff₀ {c : K} (hc : c ≠ 0) {L L' : Submodule R (Fin 2 → K)} :
    L < c • L' ↔ c⁻¹ • L < L' := by
  rw [← smul_lt_smul_iff₀ (inv_ne_zero hc), inv_smul_smul₀ hc]

/-- Multiplication by a scalar of `K` distributes over sums of submodules. -/
theorem smul_sup₀ (c : K) (L L' : Submodule R (Fin 2 → K)) :
    c • (L ⊔ L') = c • L ⊔ c • L' :=
  Submodule.smul_sup' c L L'

/-- The multiple of the whole plane by a non-zero scalar of `K` is the whole plane. -/
theorem smul_top₀ {c : K} (hc : c ≠ 0) : c • (⊤ : Submodule R (Fin 2 → K)) = ⊤ := by
  ext v
  simp [mem_smul_iff₀ hc]

/-- The multiple of a submodule by the image in `K` of `r : R` is its multiple by `r`. -/
theorem algebraMap_smul_eq (r : R) (L : Submodule R (Fin 2 → K)) :
    algebraMap R K r • L = r • L := by
  ext v
  simp only [Submodule.mem_smul_pointwise_iff_exists, algebraMap_smul]

/-- Multiples by scalars in the image of `R` are contained in the submodule. -/
theorem algebraMap_smul_le (r : R) (L : Submodule R (Fin 2 → K)) :
    algebraMap R K r • L ≤ L := by
  rw [algebraMap_smul_eq]
  rintro v ⟨w, hw, rfl⟩
  exact L.smul_mem r hw

/-! ### Images under matrices -/

/-- The image `g L` of an `R`-submodule `L` of `K²` under the map `v ↦ g v` of a matrix `g`. -/
def mapMat (g : Matrix (Fin 2) (Fin 2) K) (L : Submodule R (Fin 2 → K)) :
    Submodule R (Fin 2 → K) :=
  L.map ((Matrix.mulVecLin g).restrictScalars R)

/-- Membership in the image of a submodule under a matrix. -/
theorem mem_mapMat {g : Matrix (Fin 2) (Fin 2) K} {L : Submodule R (Fin 2 → K)}
    {v : Fin 2 → K} : v ∈ mapMat g L ↔ ∃ w ∈ L, g.mulVec w = v := by
  simp [mapMat]

/-- The image of a vector of `L` under `g` lies in `g L`. -/
theorem mulVec_mem_mapMat (g : Matrix (Fin 2) (Fin 2) K) {L : Submodule R (Fin 2 → K)}
    {v : Fin 2 → K} (hv : v ∈ L) : g.mulVec v ∈ mapMat g L :=
  mem_mapMat.2 ⟨v, hv, rfl⟩

/-- The identity matrix fixes every submodule. -/
@[simp]
theorem mapMat_one (L : Submodule R (Fin 2 → K)) : mapMat (1 : Matrix (Fin 2) (Fin 2) K) L = L := by
  ext v
  simp [mem_mapMat]

/-- The image under a product of matrices is the iterated image. -/
theorem mapMat_mul (g h : Matrix (Fin 2) (Fin 2) K) (L : Submodule R (Fin 2 → K)) :
    mapMat (g * h) L = mapMat g (mapMat h L) := by
  ext v
  simp only [mem_mapMat]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨h.mulVec w, ⟨w, hw, rfl⟩, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by rw [Matrix.mulVec_mulVec]⟩

/-- Images under a matrix are monotone. -/
theorem mapMat_mono (g : Matrix (Fin 2) (Fin 2) K) {L L' : Submodule R (Fin 2 → K)}
    (h : L ≤ L') : mapMat g L ≤ mapMat g L' :=
  Submodule.map_mono h

/-- Images under a matrix commute with multiplication by scalars of `K`. -/
theorem mapMat_smul (g : Matrix (Fin 2) (Fin 2) K) (c : K) (L : Submodule R (Fin 2 → K)) :
    mapMat g (c • L) = c • mapMat g L := by
  ext v
  simp only [mem_mapMat, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨g.mulVec w, ⟨w, hw, rfl⟩, by rw [Matrix.mulVec_smul]⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨c • w, ⟨w, hw, rfl⟩, by rw [Matrix.mulVec_smul]⟩

/-- Images under a matrix distribute over sums of submodules. -/
theorem mapMat_sup (g : Matrix (Fin 2) (Fin 2) K) (L L' : Submodule R (Fin 2 → K)) :
    mapMat g (L ⊔ L') = mapMat g L ⊔ mapMat g L' :=
  Submodule.map_sup _ _ _

/-- The image of a span under a matrix is the span of the image. -/
theorem mapMat_span (g : Matrix (Fin 2) (Fin 2) K) (s : Set (Fin 2 → K)) :
    mapMat g (Submodule.span R s) = Submodule.span R (g.mulVec '' s) := by
  rw [mapMat, Submodule.map_span]
  rfl

/-- An invertible matrix and its inverse act on submodules as mutually inverse maps. -/
theorem mapMat_inv_mapMat (g : GL (Fin 2) K) (L : Submodule R (Fin 2 → K)) :
    mapMat ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
      (mapMat (g : Matrix (Fin 2) (Fin 2) K) L) = L := by
  rw [← mapMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, mapMat_one]

/-- Images under an invertible matrix preserve and reflect inclusions. -/
theorem mapMat_le_mapMat_iff (g : GL (Fin 2) K) {L L' : Submodule R (Fin 2 → K)} :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) L ≤ mapMat (g : Matrix (Fin 2) (Fin 2) K) L' ↔
      L ≤ L' := by
  constructor
  · intro h
    have := mapMat_mono ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) h
    rwa [mapMat_inv_mapMat, mapMat_inv_mapMat] at this
  · exact fun h => mapMat_mono _ h

/-- Images under an invertible matrix preserve and reflect strict inclusions. -/
theorem mapMat_lt_mapMat_iff (g : GL (Fin 2) K) {L L' : Submodule R (Fin 2 → K)} :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) L < mapMat (g : Matrix (Fin 2) (Fin 2) K) L' ↔
      L < L' := by
  simp only [lt_iff_le_not_ge, mapMat_le_mapMat_iff]

/-- The action of an invertible matrix on submodules is injective. -/
theorem mapMat_injective (g : GL (Fin 2) K) :
    Function.Injective (mapMat (R := R) (g : Matrix (Fin 2) (Fin 2) K)) := by
  intro L L' h
  exact le_antisymm ((mapMat_le_mapMat_iff g).1 h.le) ((mapMat_le_mapMat_iff g).1 h.ge)

/-- `g L ≤ L'` exactly when `L ≤ g⁻¹ L'`, for an invertible matrix `g`. -/
theorem mapMat_le_iff (g : GL (Fin 2) K) {L L' : Submodule R (Fin 2 → K)} :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) L ≤ L' ↔
      L ≤ mapMat ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) L' := by
  rw [← mapMat_le_mapMat_iff g⁻¹, mapMat_inv_mapMat]

/-- The multiple of a spanning submodule by a unit of `K` spans the plane. -/
theorem span_smul_eq_top (x : Kˣ) {L : Submodule R (Fin 2 → K)}
    (h : Submodule.span K (L : Set (Fin 2 → K)) = ⊤) :
    Submodule.span K ((x • L : Submodule R (Fin 2 → K)) : Set (Fin 2 → K)) = ⊤ := by
  refine eq_top_iff.2 (le_trans (le_of_eq h.symm) (Submodule.span_le.2 ?_))
  intro v hv
  have h1 : (x : K) • v ∈
      Submodule.span K ((x • L : Submodule R (Fin 2 → K)) : Set (Fin 2 → K)) :=
    Submodule.subset_span (Submodule.smul_mem_pointwise_smul v x L hv)
  have h2 := Submodule.smul_mem _ ((x⁻¹ : Kˣ) : K) h1
  rwa [smul_smul, Units.inv_mul, one_smul] at h2

/-- The image of a spanning submodule under an invertible matrix spans the plane. -/
theorem span_mapMat_eq_top (g : GL (Fin 2) K) {L : Submodule R (Fin 2 → K)}
    (h : Submodule.span K (L : Set (Fin 2 → K)) = ⊤) :
    Submodule.span K ((mapMat (g : Matrix (Fin 2) (Fin 2) K) L : Submodule R (Fin 2 → K)) :
      Set (Fin 2 → K)) = ⊤ := by
  rw [eq_top_iff] at h ⊢
  intro v _
  have hv : ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec v ∈
      Submodule.span K (L : Set (Fin 2 → K)) := h trivial
  have himg : (Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) K))
      (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec v) ∈
      (Submodule.span K (L : Set (Fin 2 → K))).map
        (Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) K)) :=
    Submodule.mem_map_of_mem hv
  rw [Submodule.map_span] at himg
  simpa [mapMat, Matrix.mulVec_mulVec] using himg

/-- The image of a finitely generated spanning submodule under an invertible matrix is again
finitely generated and spanning. -/
theorem isLattice_mapMat (g : GL (Fin 2) K) {L : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) : (mapMat (g : Matrix (Fin 2) (Fin 2) K) L).IsLattice K :=
  ⟨hL.fg.map _, span_mapMat_eq_top g hL.span_eq_top⟩

/-! ### The standard lattice -/

variable (R K) in
/-- The standard lattice `R²` of `K²`: the `R`-span of the standard basis. -/
def stdLattice : Submodule R (Fin 2 → K) :=
  Submodule.span R (Set.range (Pi.basisFun K (Fin 2)))

/-- A vector lies in the standard lattice exactly when its coordinates lie in the image of
`R`. -/
theorem mem_stdLattice {v : Fin 2 → K} :
    v ∈ stdLattice R K ↔ ∀ i, v i ∈ Set.range (algebraMap R K) := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩ i
      by_cases h : i = j
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [h]⟩
    · intro i
      exact ⟨0, by simp⟩
    · intro x y _ _ hx hy i
      exact Subring.add_mem (algebraMap R K).range (hx i) (hy i)
    · intro r x _ hx i
      obtain ⟨s, hs⟩ := hx i
      exact ⟨r * s, by simp [hs, Algebra.smul_def]⟩
  · intro h
    choose r hr using h
    have hv : v = ∑ i, r i • Pi.basisFun K (Fin 2) i := by
      ext i
      simp [Fin.sum_univ_two, Algebra.smul_def, hr]
      fin_cases i <;> simp
    rw [hv]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The standard lattice is finitely generated and spans the plane. -/
theorem isLattice_stdLattice : (stdLattice R K).IsLattice K := by
  refine ⟨Submodule.fg_span (Set.finite_range _), ?_⟩
  rw [stdLattice, Submodule.span_span_of_tower, (Pi.basisFun K (Fin 2)).span_eq]

/-- A matrix maps the standard lattice into itself exactly when its entries lie in the image
of `R`. -/
theorem mapMat_stdLattice_le_iff {g : Matrix (Fin 2) (Fin 2) K} :
    mapMat g (stdLattice R K) ≤ stdLattice R K ↔
      ∀ i j, g i j ∈ Set.range (algebraMap R K) := by
  constructor
  · intro h i j
    have hj : Pi.basisFun K (Fin 2) j ∈ stdLattice R K :=
      Submodule.subset_span (Set.mem_range_self j)
    have := mem_stdLattice.1 (h (mulVec_mem_mapMat g hj)) i
    simpa [Matrix.mulVec_single] using this
  · intro h v hv
    obtain ⟨w, hw, rfl⟩ := mem_mapMat.1 hv
    rw [mem_stdLattice] at hw ⊢
    intro i
    rw [Matrix.mulVec, dotProduct]
    exact Subring.sum_mem (algebraMap R K).range fun j _ =>
      Subring.mul_mem (algebraMap R K).range (h i j) (hw j)

/-- A scalar of `K` maps the standard lattice into itself exactly when it lies in the image
of `R`. -/
theorem smul_stdLattice_le_iff {c : K} :
    c • stdLattice R K ≤ stdLattice R K ↔ c ∈ Set.range (algebraMap R K) := by
  constructor
  · intro h
    have h0 : Pi.basisFun K (Fin 2) 0 ∈ stdLattice R K :=
      Submodule.subset_span (Set.mem_range_self 0)
    have := mem_stdLattice.1 (h (Submodule.smul_mem_pointwise_smul _ c _ h0)) 0
    simpa using this
  · rintro ⟨r, rfl⟩
    exact algebraMap_smul_le r _

end General

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The image in `K` of a uniformiser is not zero. -/
theorem algebraMap_irreducible_ne_zero {ϖ : R} (hϖ : Irreducible ϖ) : algebraMap R K ϖ ≠ 0 := by
  simpa using hϖ.ne_zero

omit [IsFractionRing R K] in
/-- The product of the maximal ideal with a submodule is its multiple by a uniformiser. -/
theorem maximalIdeal_smul_eq {ϖ : R} (hϖ : Irreducible ϖ) (L : Submodule R (Fin 2 → K)) :
    IsLocalRing.maximalIdeal R • L = algebraMap R K ϖ • L := by
  rw [hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul, algebraMap_smul_eq]

omit [IsFractionRing R K] in
/-- Nakayama's lemma for finitely generated submodules of the plane. -/
theorem le_of_le_sup_smul {ϖ : R} (hϖ : Irreducible ϖ) {L L' : Submodule R (Fin 2 → K)}
    (hfg : L.FG) (h : L ≤ L' ⊔ algebraMap R K ϖ • L) : L ≤ L' := by
  rw [← maximalIdeal_smul_eq hϖ] at h
  exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg (IsLocalRing.maximalIdeal_le_jacobson _) h

/-- Every lattice of the plane is the image of the standard lattice under an invertible
matrix. -/
theorem exists_mapMat_eq {L : Submodule R (Fin 2 → K)} (hL : L.IsLattice K) :
    ∃ g : GL (Fin 2) K, mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) = L := by
  have hfr : Module.finrank R L = 2 := by
    simpa using Submodule.IsLattice.finrank_of_pi K L
  let b : Module.Basis (Fin 2) R L := Module.finBasisOfFinrankEq R L hfr
  let bK : Module.Basis (Fin 2) K (Fin 2 → K) := b.extendOfIsLattice K
  let M : Matrix (Fin 2) (Fin 2) K := (Pi.basisFun K (Fin 2)).toMatrix bK
  have : Invertible M := (Pi.basisFun K (Fin 2)).invertibleToMatrix bK
  refine ⟨unitOfInvertible M, ?_⟩
  have hcol : ∀ j, M.mulVec (Pi.basisFun K (Fin 2) j) = (b j : Fin 2 → K) := by
    intro j
    ext i
    simp [M, bK, Module.Basis.toMatrix_apply, Matrix.mulVec_single]
  rw [mapMat, stdLattice, Submodule.map_span, ← Set.range_comp]
  have h1 : ((Matrix.mulVecLin (unitOfInvertible M : Matrix (Fin 2) (Fin 2) K)).restrictScalars R) ∘
      (Pi.basisFun K (Fin 2)) = L.subtype ∘ b := by
    funext j
    simpa using hcol j
  rw [h1, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- A scalar of `K` maps a lattice into itself exactly when it lies in the image of `R`. -/
theorem smul_le_self_iff {L : Submodule R (Fin 2 → K)} (hL : L.IsLattice K) {c : K} :
    c • L ≤ L ↔ c ∈ Set.range (algebraMap R K) := by
  obtain ⟨g, rfl⟩ := exists_mapMat_eq hL
  rw [← mapMat_smul, mapMat_le_mapMat_iff, smul_stdLattice_le_iff]

/-- A non-zero scalar of `K` fixes a lattice exactly when it is a unit of `R`: it and its
inverse lie in the image of `R`. -/
theorem smul_eq_self_iff {L : Submodule R (Fin 2 → K)} (hL : L.IsLattice K) {c : K}
    (hc : c ≠ 0) :
    c • L = L ↔ c ∈ Set.range (algebraMap R K) ∧ c⁻¹ ∈ Set.range (algebraMap R K) := by
  rw [← smul_le_self_iff hL, ← smul_le_self_iff hL, ← le_smul_iff₀ hc]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- Every element of `K` or its inverse lies in the image of `R`. -/
theorem mem_range_or_inv_mem_range (x : K) :
    x ∈ Set.range (algebraMap R K) ∨ x⁻¹ ∈ Set.range (algebraMap R K) := by
  rcases ValuationRing.isInteger_or_isInteger R x with h | h
  · exact Or.inl h
  · exact Or.inr h

omit [IsFractionRing R K] in
/-- An element of `R` whose inverse in `K` does not come from `R` is divisible by any
uniformiser. -/
theorem dvd_of_inv_notMem_range {ϖ : R} (hϖ : Irreducible ϖ) {r : R}
    (h : (algebraMap R K r)⁻¹ ∉ Set.range (algebraMap R K)) : ϖ ∣ r := by
  have hr : ¬IsUnit r := by
    rintro ⟨u, rfl⟩
    refine h ⟨((u⁻¹ : Rˣ) : R), ?_⟩
    rw [eq_comm, inv_eq_iff_eq_inv, eq_comm]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← map_mul, Units.mul_inv, map_one]
  have hmem : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).2 hr
  rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem

/-- If a non-zero scalar `c` of `K` maps a lattice `L` strictly into itself, then `c L` lies in
`ϖ L`, for a uniformiser `ϖ`. -/
theorem smul_le_smul_of_smul_lt {ϖ : R} (hϖ : Irreducible ϖ) {L : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) {c : K} (hc : c ≠ 0) (h : c • L < L) :
    c • L ≤ algebraMap R K ϖ • L := by
  obtain ⟨r, rfl⟩ := (smul_le_self_iff hL).1 h.le
  have hinv : (algebraMap R K r)⁻¹ ∉ Set.range (algebraMap R K) := fun h' =>
    h.ne ((smul_eq_self_iff hL hc).2 ⟨⟨r, rfl⟩, h'⟩)
  obtain ⟨s, rfl⟩ := dvd_of_inv_notMem_range hϖ hinv
  rw [map_mul, ← smul_smul]
  exact smul_mono_right _ (algebraMap_smul_le s L)

/-- Trichotomy for the multiples of a lattice `L` by a non-zero scalar `c` of `K`: `c L` lies
in `ϖ L`, or equals `L`, or `L` lies in `ϖ c L`. -/
theorem smul_trichotomy {ϖ : R} (hϖ : Irreducible ϖ) {L : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) {c : K} (hc : c ≠ 0) :
    c • L ≤ algebraMap R K ϖ • L ∨ c • L = L ∨ L ≤ algebraMap R K ϖ • c • L := by
  by_cases h1 : c ∈ Set.range (algebraMap R K)
  · by_cases h2 : c⁻¹ ∈ Set.range (algebraMap R K)
    · exact Or.inr (Or.inl ((smul_eq_self_iff hL hc).2 ⟨h1, h2⟩))
    · refine Or.inl (smul_le_smul_of_smul_lt hϖ hL hc
        (lt_of_le_of_ne ((smul_le_self_iff hL).2 h1) ?_))
      exact fun h => h2 ((smul_eq_self_iff hL hc).1 h).2
  · have h2 : c⁻¹ ∈ Set.range (algebraMap R K) := (mem_range_or_inv_mem_range c).resolve_left h1
    refine Or.inr (Or.inr ?_)
    have hlt : c⁻¹ • L < L := by
      refine lt_of_le_of_ne ((smul_le_self_iff hL).2 h2) fun h => h1 ?_
      simpa using ((smul_eq_self_iff hL (inv_ne_zero hc)).1 h).2
    have := smul_le_smul_of_smul_lt hϖ hL (inv_ne_zero hc) hlt
    rw [smul_comm, le_smul_iff₀ hc]
    exact this

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- A vector lies in `ϖ R²` exactly when its coordinates are images of multiples of `ϖ`. -/
theorem mem_smul_stdLattice_iff {ϖ : R} (hϖ : Irreducible ϖ) {v : Fin 2 → K} :
    v ∈ algebraMap R K ϖ • stdLattice R K ↔ ∀ i, ∃ r : R, algebraMap R K (ϖ * r) = v i := by
  rw [mem_smul_iff₀ (algebraMap_irreducible_ne_zero hϖ), mem_stdLattice]
  refine forall_congr' fun i => ?_
  simp only [Set.mem_range, Pi.smul_apply, smul_eq_mul, map_mul]
  refine exists_congr fun r => ?_
  rw [eq_inv_mul_iff_mul_eq₀ (algebraMap_irreducible_ne_zero hϖ)]

/-- The basic dichotomy of the rank two lattice `R²`: if `v` lies in `R²` but not in `ϖ R²`,
then any `w` of `R²` is congruent to a multiple of `v` modulo `ϖ R²`, or `v` and `w` span
`R²`. -/
theorem stdLattice_dichotomy {ϖ : R} (hϖ : Irreducible ϖ) {v w : Fin 2 → K}
    (hv : v ∈ stdLattice R K) (hw : w ∈ stdLattice R K)
    (hv' : v ∉ algebraMap R K ϖ • stdLattice R K) :
    (∃ r : R, w - r • v ∈ algebraMap R K ϖ • stdLattice R K) ∨
      stdLattice R K ≤ Submodule.span R {v, w} := by
  obtain ⟨a, ha⟩ := mem_stdLattice.1 hv 0
  obtain ⟨b, hb⟩ := mem_stdLattice.1 hv 1
  obtain ⟨c, hc⟩ := mem_stdLattice.1 hw 0
  obtain ⟨d, hd⟩ := mem_stdLattice.1 hw 1
  have hdvd : ∀ r : R, ¬IsUnit r → ϖ ∣ r := fun r hr => by
    have hmem : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).2 hr
    rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
  have hab : IsUnit a ∨ IsUnit b := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨a', rfl⟩ := hdvd a hcon.1
    obtain ⟨b', rfl⟩ := hdvd b hcon.2
    refine hv' ((mem_smul_stdLattice_iff hϖ).2 fun i => ?_)
    fin_cases i
    · exact ⟨a', ha⟩
    · exact ⟨b', hb⟩
  -- coordinates of the combinations `r v - s w`
  have hcomb : ∀ (r s : R) (i : Fin 2) (x y : R), algebraMap R K x = v i → algebraMap R K y = w i →
      (r • v - s • w) i = algebraMap R K (r * x - s * y) := by
    intro r s i x y hx hy
    simp [Algebra.smul_def, hx, hy]
  by_cases hδ : IsUnit (a * d - b * c)
  · right
    obtain ⟨u, hu⟩ := hδ
    have hv_mem : v ∈ Submodule.span R ({v, w} : Set (Fin 2 → K)) :=
      Submodule.subset_span (by simp)
    have hw_mem : w ∈ Submodule.span R ({v, w} : Set (Fin 2 → K)) :=
      Submodule.subset_span (by simp)
    have hmem : ∀ r s : R, r • v - s • w ∈ Submodule.span R ({v, w} : Set (Fin 2 → K)) :=
      fun r s => Submodule.sub_mem _ (Submodule.smul_mem _ _ hv_mem) (Submodule.smul_mem _ _ hw_mem)
    rw [stdLattice, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · have : Pi.basisFun K (Fin 2) 0 = ((u⁻¹ : Rˣ) * d : R) • v - ((u⁻¹ : Rˣ) * b : R) • w := by
        refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
        · rw [hcomb _ _ 0 a c ha hc]
          have h1 : (↑u⁻¹ * d * a - ↑u⁻¹ * b * c : R) = 1 := by
            linear_combination (-(↑u⁻¹ : R)) * hu + u.inv_mul
          rw [h1]
          simp
        · rw [hcomb _ _ 1 b d hb hd]
          have h1 : (↑u⁻¹ * d * b - ↑u⁻¹ * b * d : R) = 0 := by ring
          rw [h1]
          simp
      exact this ▸ hmem _ _
    · have : Pi.basisFun K (Fin 2) 1 =
          (-((u⁻¹ : Rˣ) * c) : R) • v - (-((u⁻¹ : Rˣ) * a) : R) • w := by
        refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
        · rw [hcomb _ _ 0 a c ha hc]
          have h1 : (-(↑u⁻¹ * c) * a - -(↑u⁻¹ * a) * c : R) = 0 := by ring
          rw [h1]
          simp
        · rw [hcomb _ _ 1 b d hb hd]
          have h1 : (-(↑u⁻¹ * c) * b - -(↑u⁻¹ * a) * d : R) = 1 := by
            linear_combination (-(↑u⁻¹ : R)) * hu + u.inv_mul
          rw [h1]
          simp
      exact this ▸ hmem _ _
  · left
    obtain ⟨δ', hδ'⟩ := hdvd _ hδ
    have hcomb' : ∀ (r : R) (i : Fin 2) (x y : R), algebraMap R K x = v i → algebraMap R K y = w i →
        (w - r • v) i = algebraMap R K (y - r * x) := by
      intro r i x y hx hy
      simp [Algebra.smul_def, hx, hy]
    rcases hab with ⟨ua, hua⟩ | ⟨ub, hub⟩
    · refine ⟨c * ↑ua⁻¹, (mem_smul_stdLattice_iff hϖ).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
      · refine ⟨0, ?_⟩
        rw [hcomb' _ 0 a c ha hc]
        congr 1
        linear_combination c * ua.inv_mul - (c * ↑ua⁻¹) * hua
      · refine ⟨↑ua⁻¹ * δ', ?_⟩
        rw [hcomb' _ 1 b d hb hd]
        congr 1
        linear_combination (-(↑ua⁻¹ : R)) * hδ' + (d) * ua.inv_mul + (-d * ↑ua⁻¹) * hua
    · refine ⟨d * ↑ub⁻¹, (mem_smul_stdLattice_iff hϖ).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
      · refine ⟨-(↑ub⁻¹ * δ'), ?_⟩
        rw [hcomb' _ 0 a c ha hc]
        congr 1
        linear_combination (↑ub⁻¹ : R) * hδ' + (c) * ub.inv_mul + (-c * ↑ub⁻¹) * hub
      · refine ⟨0, ?_⟩
        rw [hcomb' _ 1 b d hb hd]
        congr 1
        linear_combination d * ub.inv_mul - (d * ↑ub⁻¹) * hub

/-- The basic dichotomy of a lattice `L` of the plane: if `v` lies in `L` but not in `ϖ L`, then
any `w` of `L` is congruent to a multiple of `v` modulo `ϖ L`, or `v` and `w` span `L`. -/
theorem lattice_dichotomy {ϖ : R} (hϖ : Irreducible ϖ) {L : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) {v w : Fin 2 → K} (hv : v ∈ L) (hw : w ∈ L)
    (hv' : v ∉ algebraMap R K ϖ • L) :
    (∃ r : R, w - r • v ∈ algebraMap R K ϖ • L) ∨ L ≤ Submodule.span R {v, w} := by
  obtain ⟨g, rfl⟩ := exists_mapMat_eq hL
  obtain ⟨v', hv0, rfl⟩ := mem_mapMat.1 hv
  obtain ⟨w', hw0, rfl⟩ := mem_mapMat.1 hw
  rw [← mapMat_smul] at hv' ⊢
  have hv0' : v' ∉ algebraMap R K ϖ • stdLattice R K := fun h => hv' (mulVec_mem_mapMat _ h)
  rcases stdLattice_dichotomy hϖ hv0 hw0 hv0' with ⟨r, hr⟩ | h
  · refine Or.inl ⟨r, ?_⟩
    have := mulVec_mem_mapMat (g : Matrix (Fin 2) (Fin 2) K) hr
    rwa [Matrix.mulVec_sub, Matrix.mulVec_smul] at this
  · refine Or.inr ?_
    have := mapMat_mono (g : Matrix (Fin 2) (Fin 2) K) h
    rwa [mapMat_span, Set.image_pair] at this

/-- A submodule strictly between `ϖ L` and a lattice `L` of the plane is covered by `L`. -/
theorem covBy_of_smul_lt_of_lt {ϖ : R} (hϖ : Irreducible ϖ) {L N : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) (h1 : algebraMap R K ϖ • L < N) (h2 : N < L) : N ⋖ L := by
  refine ⟨h2, fun P hP hP' => ?_⟩
  obtain ⟨v, hvN, hv⟩ := SetLike.exists_of_lt h1
  obtain ⟨w, hwP, hw⟩ := SetLike.exists_of_lt hP
  rcases lattice_dichotomy hϖ hL (h2.le hvN) (hP'.le hwP) hv with ⟨r, hr⟩ | h
  · refine hw ?_
    have := N.add_mem (h1.le hr) (N.smul_mem r hvN)
    rwa [sub_add_cancel] at this
  · refine hP'.not_ge (h.trans (Submodule.span_le.2 ?_))
    rintro x (rfl | rfl)
    · exact hP.le hvN
    · exact hwP

/-- A submodule strictly between `ϖ L` and a lattice `L` of the plane covers `ϖ L`. -/
theorem smul_covBy_of_smul_lt_of_lt {ϖ : R} (hϖ : Irreducible ϖ)
    {L N : Submodule R (Fin 2 → K)} (hL : L.IsLattice K) (h1 : algebraMap R K ϖ • L < N)
    (h2 : N < L) : algebraMap R K ϖ • L ⋖ N := by
  refine ⟨h1, fun P hP hP' => ?_⟩
  obtain ⟨v, hvP, hv⟩ := SetLike.exists_of_lt hP
  refine hP'.not_ge fun w hwN => ?_
  rcases lattice_dichotomy hϖ hL (h2.le (hP'.le hvP)) (h2.le hwN) hv with ⟨r, hr⟩ | h
  · have := P.add_mem (hP.le hr) (P.smul_mem r hvP)
    rwa [sub_add_cancel] at this
  · refine absurd (h.trans (Submodule.span_le.2 ?_)) h2.not_ge
    rintro x (rfl | rfl)
    · exact hP'.le hvP
    · exact hwN

end DVR

end BruhatTitsB
