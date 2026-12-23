import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Uniformizer
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses
import Canon.Lemmas.FurtherNotions.SemiInfiniteAttractor

/-!
# Orbits in the affine Grassmannian

The point `t^l` does not depend on the uniformizer `t`, and it lies on both of its orbits.  For a
connected reductive group every point lies on the orbit under `L⁺G` of exactly one dominant
cocharacter, which consists of the `k`-points of a smooth scheme, open in its reduced closure, and
on exactly one semi-infinite orbit.  The orbits below `l` form the closure of `S_l`, and `S_l` meets
`Gr^m` only if the closure of `Gr^m` contains `t^l`; all components of the intersection with this
closure then have the dimension `⟨ρ, l + m⟩`.  The orbit `S_l` consists of the points which a
dominant regular cocharacter contracts to `t^l`.

For `GL₂` the orbit of `t^0` under `L⁺G` is one point, and the Weyl conjugate `t^(0,1)` lies on
`Gr^(1,0)` but not on `S_(1,0)`.  The orbit `S_0` contains the class of `[[1, t⁻¹], [0, 1]]`, which
is not the base point, and `S_(1,-1)` that of `[[1, 0], [t⁻¹, 1]]`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfPoint WithConv
open scoped TensorProduct

namespace HopfAlgebra.GrassmannianOrbitSanity

section General

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The point `t^l` does not depend on the uniformizer: for an invertible power series `u` the value
of `l` at `ϖ = t u` has the same class. -/
theorem loopQuotientPoint_tPowAt (l : X →+ ℤ) (ϖ : (LaurentSeries k)ˣ) (u : (PowerSeries k)ˣ)
    (h : (ϖ : LaurentSeries k) = HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ k u) :
    loopQuotientPoint k H (CommAlgCat.of k k)
      (AffineGrassmannian.tPowAt k H ϖ (P.cocharacterHom l)) = P.grassmannianPoint l :=
  P.loopQuotientPoint_tPowAt l ϖ u h

/-- The point `t^l` lies on its `L⁺G`-orbit. -/
theorem point_mem_arcOrbit (l : X →+ ℤ) : P.grassmannianPoint l ∈ P.arcOrbit l :=
  ⟨1, by simp [BorelTorus.grassmannianPoint]⟩

/-- The point `t^l` lies on its semi-infinite orbit. -/
theorem point_mem_semiInfiniteOrbit (l : X →+ ℤ) :
    P.grassmannianPoint l ∈ P.semiInfiniteOrbit l :=
  ⟨1, fun a ha => by
      show algebraMap k (LaurentSeries k) (Coalgebra.counit (R := k) a) = 0
      rw [P.isUnipotentRadical.1.2.1.1.counit_eq_zero ha, map_zero],
    by simp [BorelTorus.grassmannianPoint]⟩

/-- The `L⁺G`-orbit is stable under left multiplication by arcs. -/
theorem mul_mem_arcOrbit (l : X →+ ℤ) (h : ArcGroup k H k) (g : LoopGroup k H k)
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l) :
    loopQuotientPoint k H (CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k h * g) ∈
      P.arcOrbit l := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨h * a, ?_⟩
  rw [loopQuotientPoint_ground_eq_iff] at ha
  rw [loopQuotientPoint_ground_eq_iff]
  rw [map_mul]
  simpa [mul_assoc] using ha

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
include hG

/-- For a connected reductive group every `k`-point of the affine Grassmannian lies on the
`L⁺G`-orbit of exactly one dominant cocharacter. -/
theorem existsUnique_mem_arcOrbit (x : (loopQuotient k H).obj (CommAlgCat.of k k)) :
    ∃! m : X →+ ℤ, P.IsDominant m ∧ x ∈ P.arcOrbit m :=
  P.existsUnique_mem_arcOrbit hG x

/-- For a connected reductive group the `L⁺G`-orbit of a dominant cocharacter `m` consists of the
`k`-points of an open subscheme of its closure with the reduced structure, smooth of dimension
`⟨2ρ, m⟩`. -/
theorem exists_scheme_arcOrbit {m : X →+ ℤ} (hm : P.IsDominant m) :
    ∃ (Y : Over (Spec (CommRingCat.of k)))
        (e : (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{u + 1} ≅
          (pointsClosure (loopQuotient k H) (P.arcOrbit m)).toFunctor)
        (U : Y.left.Opens) (d : ℕ),
      (∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj (CommAlgCat.of k k),
        Set.range z.left ⊆ U ↔
          (e.hom.app (CommAlgCat.of k k) (ULift.up z)).1 ∈ P.arcOrbit m) ∧
      (d : ℤ) = m P.twoRho ∧ SmoothOfRelativeDimension d (U.ι ≫ Y.hom) := by
  have := hG.1
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  obtain ⟨Y, e, U, d, -, h⟩ :=
    BorelTorus.exists_schubertVariety_arcOrbit hev htor hsurj hpos V hgen hμ hm
  exact ⟨Y, e, U, d, h⟩

/-- For a connected reductive group every `k`-point of the affine Grassmannian lies on exactly one
semi-infinite orbit. -/
theorem existsUnique_mem_semiInfiniteOrbit (x : (loopQuotient k H).obj (CommAlgCat.of k k)) :
    ∃! l : X →+ ℤ, x ∈ P.semiInfiniteOrbit l := by
  have := hG.1
  have := hG.2
  obtain ⟨l, hl⟩ := P.exists_mem_semiInfiniteOrbit hG x
  refine ⟨l, hl, fun m (hm : x ∈ P.semiInfiniteOrbit m) => ?_⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, -, -, -, -⟩ :=
    P.exists_latticeModel hG
  rw [BorelTorus.semiInfiniteOrbit_eq_image_semiOrbit hev htor hlpos hrad] at hl hm
  obtain ⟨g, hg, rfl⟩ := hm
  exact D.semiOrbit_unique b hsurj hg
    ((WeightRep.mem_image_loopQuotientPoint_iff fun g hg c hc => D.mul_mem_semiOrbit b hg hc).1 hl)

/-- If a cocharacter `γ` is positive on the positive roots, then `S_l` consists of the points `x`
with `γ(c) x → t^l` as `c → 0`: a point over the affine line has the values `γ(c) x` at `c ≠ 0` and
`t^l` at `0`. -/
theorem mem_semiInfiniteOrbit_iff_exists_limit {γ : X →+ ℤ} (hγ : ∀ α ∈ P.positiveRoots, 0 < γ α)
    (l : X →+ ℤ) (g : LoopGroup k H k) :
    loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit l ↔
      ∃ y : (loopQuotient k H).obj (CommAlgCat.of k (Polynomial k)),
        (loopQuotient k H).map (FurtherNotions.evalAt 0) y = P.grassmannianPoint l ∧
        ∀ c : kˣ, (loopQuotient k H).map (FurtherNotions.evalAt (c : k)) y =
          loopQuotientPoint k H (CommAlgCat.of k k) (FurtherNotions.constantLoop P γ c * g) :=
  FurtherNotions.mem_semiInfiniteOrbit_iff_exists_limit P hG hγ l g

/-- The orbit `S_l` is open in its closure, which is the union of the orbits below it in the
dominance order. -/
theorem closure_semiInfiniteOrbit (l : X →+ ℤ) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    IsLocallyClosed (P.semiInfiniteOrbit l) ∧
      closure (P.semiInfiniteOrbit l) = ⋃ n ∈ {n | P.DominanceLE n l}, P.semiInfiniteOrbit n := by
  have := hG.1
  have := hG.2
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, hbrd, hpos, hgen,
    hμ⟩ := P.exists_latticeModel hG
  exact ⟨P.isLocallyClosed_semiInfiniteOrbit_of_isReductive hG l,
    BorelTorus.closure_semiInfiniteOrbit hev htor hlpos hrad hsurj hbrd hpos V hgen hμ l⟩

/-- If `S_l` meets the orbit `Gr^m` of a dominant cocharacter, then `t^l` lies on an orbit `Gr^n`
with `n ≤ m`. -/
theorem exists_point_mem_arcOrbit {l m : X →+ ℤ} (hm : P.IsDominant m)
    (h : (P.semiInfiniteOrbit l ∩ P.arcOrbit m).Nonempty) :
    ∃ n, P.IsDominant n ∧ P.DominanceLE n m ∧ P.grassmannianPoint l ∈ P.arcOrbit n := by
  let := zariskiTopologyPoints (loopQuotient k H)
  have h' := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.1
    (h.mono (Set.inter_subset_inter_right _ subset_closure))
  rw [P.closure_arcOrbit_eq hG hm] at h'
  simpa [and_assoc] using h'

/-- If `t^l` lies in the closure of the orbit `Gr^m` of a dominant cocharacter, all components of
the intersection of this closure with `S_l` have dimension `⟨ρ, l + m⟩`. -/
theorem dimension_semiInfiniteOrbit_inter (l : X →+ ℤ) {m : X →+ ℤ} (hm : P.IsDominant m) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    P.grassmannianPoint l ∈ closure (P.arcOrbit m) →
      ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
        ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
          pointsDimension (loopQuotient k H) (Subtype.val '' C) = d :=
  (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).2

end General

open GLTwoBorelTorus

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The matrix of a loop of `GL₂`. -/
abbrev loopMatrix : LoopGroup k (G k) k ≃* (Matrix (Fin 2) (Fin 2) (LaurentSeries k))ˣ :=
  GLTwo.matrixEquiv (k := k) (K := k) (R := LaurentSeries k)

/-- The entries of `t^l` are `t` to the values of `l` on the diagonal. -/
theorem loopMatrix_loopPoint (l : ℤ × ℤ →+ ℤ) (i j : Fin 2) :
    (loopMatrix k ((glTwo k).loopPoint l)).val i j =
      if i = j then HahnSeries.single (l (e i)) 1 else 0 := by
  show LaurentPolynomial.toLaurentSeriesAlgHom k
    ((glTwo k).cocharacterHom l ((1 : k) ⊗ₜ[k] GLTwo.x i j)) = _
  rw [show (glTwo k).cocharacterHom l ((1 : k) ⊗ₜ[k] GLTwo.x i j) =
      AddMonoidAlgebra.mapDomainBialgHom k l (diagEntry k i j) from
    congrArg (AddMonoidAlgebra.mapDomainBialgHom k l) (diagAlgHom_x k i j), diagEntry]
  split_ifs
  · refine (congrArg _ (AddMonoidAlgebra.mapDomainBialgHom_single ..)).trans ?_
    simp [LaurentPolynomial.toLaurentSeriesAlgHom]
    refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
    rw [Algebra.smul_def, map_one, one_mul]
    rfl
  · simp

omit [IsAlgClosed k] in
/-- The entries of an arc have no negative coefficients. -/
theorem coeff_arc (a : ArcGroup k (G k) k) (i j : Fin 2) {n : ℤ} (hn : n < 0) :
    ((loopMatrix k (ArcGroup.toLoopGroup k (G k) k a)).val i j).coeff n = 0 := by
  show (HahnSeries.ofPowerSeries ℤ k (a.val.ofConv (1 ⊗ₜ GLTwo.x i j))).coeff n = 0
  rw [PowerSeries.coeff_coe, if_pos hn]

/-- Equal classes of loops differ by a matrix without negative coefficients. -/
theorem coeff_inv_mul {g g' : LoopGroup k (G k) k}
    (h : loopQuotientPoint k (G k) (CommAlgCat.of k k) g =
      loopQuotientPoint k (G k) (CommAlgCat.of k k) g') (i j : Fin 2) {n : ℤ} (hn : n < 0) :
    ((loopMatrix k (g⁻¹ * g')).val i j).coeff n = 0 := by
  obtain ⟨a, ha⟩ := loopQuotientPoint_ground_eq_iff.1 h
  rw [← ha]
  exact coeff_arc k a i j hn

/-- `t^0` is the unit. -/
theorem loopPoint_zero : (glTwo k).loopPoint 0 = 1 :=
  (loopMatrix k).injective <| Units.ext <| Matrix.ext fun i j => by
    rw [loopMatrix_loopPoint, map_one (loopMatrix k), Units.val_one, Matrix.one_apply]
    simp

/-- The inverse of `t^l` has the opposite powers on the diagonal. -/
theorem loopMatrix_inv_loopPoint (l : ℤ × ℤ →+ ℤ) (i j : Fin 2) :
    (loopMatrix k ((glTwo k).loopPoint l)⁻¹).val i j =
      if i = j then HahnSeries.single (-l (e i)) 1 else 0 := by
  have hmul : loopMatrix k ((glTwo k).loopPoint l) * loopMatrix k ((glTwo k).loopPoint (-l)) =
      1 := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_one]
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, loopMatrix_loopPoint]
    fin_cases a <;> fin_cases b <;> simp [HahnSeries.single_mul_single]
  rw [map_inv, inv_eq_of_mul_eq_one_right hmul, loopMatrix_loopPoint, AddMonoidHom.neg_apply]

/-- The point of the cocharacter `(1, 0)` is the class of the diagonal matrix `(t, 1)`. -/
theorem point_fst_eq_of_matrix (g : LoopGroup k (G k) k)
    (hg : (GLTwo.matrixEquiv (k := k) (K := k) (R := LaurentSeries k) g).val =
      !![HahnSeries.single (1 : ℤ) 1, 0; 0, 1]) :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) g =
      (glTwo k).grassmannianPoint (AddMonoidHom.fst ℤ ℤ) := by
  refine congrArg _ ((loopMatrix k).injective (Units.ext ?_))
  ext i j
  rw [hg, loopMatrix_loopPoint]
  fin_cases i <;> fin_cases j <;> simp [e]

/-- `t^(1,0)` is not the base point. -/
theorem point_fst_ne_base :
    (glTwo k).grassmannianPoint (AddMonoidHom.fst ℤ ℤ) ≠
      loopQuotientPoint k (G k) (CommAlgCat.of k k) 1 := fun h => by
  have := coeff_inv_mul k h 0 0 (n := -1) (by norm_num)
  rw [mul_one, loopMatrix_inv_loopPoint] at this
  simp [e] at this

/-- The orbit of the base point under `L⁺G` is the base point. -/
theorem arcOrbit_zero :
    (glTwo k).arcOrbit 0 = {loopQuotientPoint k (G k) (CommAlgCat.of k k) 1} := by
  have h0 := loopPoint_zero k
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨1, by simp [h0]⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [h0, mul_one, loopQuotientPoint_ground_eq_iff]
  exact ⟨a⁻¹, by simp⟩

/-- `t^(1,0)` is not on the orbit of the base point. -/
theorem point_fst_notMem_arcOrbit_zero :
    (glTwo k).grassmannianPoint (AddMonoidHom.fst ℤ ℤ) ∉ (glTwo k).arcOrbit 0 := by
  rw [arcOrbit_zero]
  exact point_fst_ne_base k

/-- The antidiagonal permutation matrix over `k⟦t⟧`. -/
def swapMatrix : (Matrix (Fin 2) (Fin 2) (PowerSeries k))ˣ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The arc given by the antidiagonal permutation matrix. -/
def swapArc : ArcGroup k (G k) k :=
  HopfPoint.ofAlgHom (GLTwo.ofMatrix (k := k) (K := k) (R := PowerSeries k) (swapMatrix k))

/-- The Weyl conjugate `t^(0,1)` lies on `Gr^(1,0)`. -/
theorem point_snd_mem_arcOrbit_fst :
    (glTwo k).grassmannianPoint (AddMonoidHom.snd ℤ ℤ) ∈
      (glTwo k).arcOrbit (AddMonoidHom.fst ℤ ℤ) := by
  have hs : ∀ i j, (loopMatrix k (ArcGroup.toLoopGroup k (G k) k (swapArc k))).val i j =
      HahnSeries.ofPowerSeries ℤ k ((swapMatrix k).val i j) :=
    fun i j => congrArg (HahnSeries.ofPowerSeries ℤ k)
      ((HopfPoint.ofAlgHom_apply _ _).trans (GLTwo.ofMatrix_one_tmul_x _ i j))
  have key : ArcGroup.toLoopGroup k (G k) k (swapArc k) *
        (glTwo k).loopPoint (AddMonoidHom.fst ℤ ℤ) =
      (glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ) *
        ArcGroup.toLoopGroup k (G k) k (swapArc k) := by
    refine (loopMatrix k).injective (Units.ext ?_)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hs, loopMatrix_loopPoint, swapMatrix]
    fin_cases i <;> fin_cases j <;> simp [e]
  refine ⟨swapArc k, ?_⟩
  dsimp only
  rw [key]
  exact (loopQuotientPoint_ground_eq_iff.2 ⟨swapArc k, by simp⟩).symm

/-- A loop of the unipotent radical is upper unitriangular. -/
theorem loopMatrix_radical {n : LoopGroup k (G k) k}
    (hn : ∀ a ∈ (glTwo k).radical, n.val.ofConv a = 0) :
    (loopMatrix k n).val 1 0 = 0 ∧ (loopMatrix k n).val 0 0 = 1 ∧ (loopMatrix k n).val 1 1 = 1 :=
  (GLTwo.forall_mem_map_span_unipotent_iff 1 0 n.val.ofConv).1 hn

/-- The Weyl conjugate `t^(0,1)` does not lie on `S_(1,0)`. -/
theorem point_snd_notMem_semiInfiniteOrbit_fst :
    (glTwo k).grassmannianPoint (AddMonoidHom.snd ℤ ℤ) ∉
      (glTwo k).semiInfiniteOrbit (AddMonoidHom.fst ℤ ℤ) := by
  rintro ⟨n, hn, heq⟩
  obtain ⟨h10, h00, h11⟩ := loopMatrix_radical k hn
  have := coeff_inv_mul k heq.symm 1 1 (n := -1) (by norm_num)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul] at this
  simp only [Matrix.mul_apply, Fin.sum_univ_two, loopMatrix_inv_loopPoint, loopMatrix_loopPoint,
    h10, h11] at this
  simp [e] at this

/-- The loop `[[1, t⁻¹], [0, 1]]`. -/
def unipotentLoop : LoopGroup k (G k) k :=
  (loopMatrix k).symm (MatrixTwo.mk 1 (HahnSeries.single (-1 : ℤ) 1) 0 1 (by simp))

/-- The orbit `S_0` contains the class of `[[1, t⁻¹], [0, 1]]`, which is not the base point. -/
theorem exists_mem_semiInfiniteOrbit_zero_ne :
    ∃ x ∈ (glTwo k).semiInfiniteOrbit 0,
      x ≠ loopQuotientPoint k (G k) (CommAlgCat.of k k) 1 := by
  have hu : ∀ i j, (loopMatrix k (unipotentLoop k)).val i j =
      (MatrixTwo.mk 1 (HahnSeries.single (-1 : ℤ) 1) 0 1 (by simp) :
        (Matrix (Fin 2) (Fin 2) (LaurentSeries k))ˣ).val i j :=
    fun i j => congrArg (fun M : (Matrix (Fin 2) (Fin 2) (LaurentSeries k))ˣ => M.val i j)
      ((loopMatrix k).apply_symm_apply _)
  have h0 := loopPoint_zero k
  refine ⟨_, ⟨unipotentLoop k, (GLTwo.forall_mem_map_span_unipotent_iff 1 0
    (unipotentLoop k).val.ofConv).2 ⟨?_, ?_, ?_⟩, rfl⟩, fun h => ?_⟩
  · exact (hu 1 0).trans (by simp)
  · exact (hu 0 0).trans (by simp)
  · exact (hu 1 1).trans (by simp)
  · dsimp only at h
    rw [h0, mul_one] at h
    have := coeff_inv_mul k h.symm 0 1 (n := -1) (by norm_num)
    rw [inv_one, one_mul, hu] at this
    simp at this

/-- The loop `[[1, 0], [t⁻¹, 1]]`. -/
def lowerLoop : LoopGroup k (G k) k :=
  (loopMatrix k).symm (MatrixTwo.mk 1 0 (HahnSeries.single (-1 : ℤ) 1) 1 (by simp))

/-- The loop `[[1, 0], [t⁻¹, 1]]` of the opposite unipotent radical has its class on `S_(1,-1)`. -/
theorem lowerLoop_mem_semiInfiniteOrbit :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) (lowerLoop k) ∈
      (glTwo k).semiInfiniteOrbit (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) := by
  let u : LoopGroup k (G k) k :=
    (loopMatrix k).symm (MatrixTwo.mk 1 (HahnSeries.single (1 : ℤ) 1) 0 1 (by simp))
  let A : (Matrix (Fin 2) (Fin 2) (PowerSeries k))ˣ :=
    ⟨!![0, -1; 1, PowerSeries.X], !![PowerSeries.X, 1; -1, 0], by simp [Matrix.one_fin_two],
      by simp [Matrix.one_fin_two]⟩
  have hu : (loopMatrix k u).val = !![1, HahnSeries.single (1 : ℤ) 1; 0, 1] :=
    congrArg Units.val ((loopMatrix k).apply_symm_apply _)
  refine ⟨u, (GLTwo.forall_mem_map_span_unipotent_iff 1 0 u.val.ofConv).2
    ⟨congrArg (· 1 0) hu, congrArg (· 0 0) hu, congrArg (· 1 1) hu⟩,
      loopQuotientPoint_ground_eq_iff.2 ?_⟩
  refine ⟨HopfPoint.ofAlgHom (GLTwo.ofMatrix (k := k) (K := k) (R := PowerSeries k) A), ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  refine (loopMatrix k).injective (Units.ext ?_)
  have hA : ∀ i j, (loopMatrix k (ArcGroup.toLoopGroup k (G k) k (HopfPoint.ofAlgHom
      (GLTwo.ofMatrix (k := k) (K := k) (R := PowerSeries k) A)))).val i j =
        HahnSeries.ofPowerSeries ℤ k (A.val i j) := fun i j =>
    congrArg (HahnSeries.ofPowerSeries ℤ k)
      ((HopfPoint.ofAlgHom_apply _ _).trans (GLTwo.ofMatrix_one_tmul_x _ i j))
  have hl : (loopMatrix k (lowerLoop k)).val = !![1, 0; HahnSeries.single (-1 : ℤ) 1, 1] :=
    congrArg Units.val ((loopMatrix k).apply_symm_apply _)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hu, hl]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hA, loopMatrix_loopPoint]
  fin_cases i <;> fin_cases j <;> simp [A, e, HahnSeries.single_mul_single]

end HopfAlgebra.GrassmannianOrbitSanity

end
