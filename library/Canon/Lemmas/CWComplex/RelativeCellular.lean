/-
The relative cellular chain complex of a CW complex and a subcomplex, on the cells.
-/
import Canon.AlgebraicTopology.RelativeCellularChain
import Canon.Lemmas.CWComplex.CellBallMap
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.FilteredMap
import Canon.Lemmas.CWComplex.SkeletonGluing

/-!
# The relative cellular chain complex on the cells

Let `A` be a subcomplex of a CW complex `C`.  The map `C_n(A) → C_n(X)` induced by the inclusion
sends the chain of a cell of `A` to the chain of the same cell of `C`
(`Topology.CWComplex.Subcomplex.cellularChainsInclusion_cellClass`), so it is injective and its
image, the module of chains of `A`, is spanned by the cells of `A`.  Hence the module of relative
`n`-chains `C_n(X) / C_n(A)` is free on the classes of the `n`-cells of `C` that do not lie in
`A` (`Topology.CWComplex.Subcomplex.exists_basis_relativeCellularChainComplex`), and
`0 → C_*(A) → C_*(X) → C_*(X, A) → 0` is a short exact sequence of chain complexes
(`Topology.CWComplex.Subcomplex.exists_shortExact_relativeCellularChainComplex`).
-/

open CategoryTheory Limits AlgebraicTopology Set Metric

universe u v

namespace Topology.CWComplex.Subcomplex

open Topology.RelCWComplex

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X]
  {C : Set X} [CWComplex C] (A : Subcomplex C)

/-- **The inclusion of a subcomplex on the cells.**  The map `C_n(A) → C_n(X)` induced by the
inclusion of a subcomplex sends the cellular chain of an `n`-cell of the subcomplex to the
cellular chain of the same cell of the complex. -/
theorem cellularChainsInclusion_cellClass (n : ℕ) (i : A.I n) :
    (cellularChainsInclusion R A n).hom
        (cellClass R (id : X → X) (A : Set X) n (cellBallMap (C := (A : Set X)) n i)) =
      cellClass R (id : X → X) C n (cellBallMap n (i : cell C n)) :=
  filteredChainMap_cellClass R (id : X → X) (id : X → X) (A : Set X) C (ContinuousMap.id X)
    (mapsTo_id_liftedSkeletonLT A) n (cellBallMap (C := (A : Set X)) n i)
    (cellBallMap_mem_liftedSkeletonLT_succ (C := (A : Set X)) n i)
    (cellBallMap_mem_liftedSkeletonLT (C := (A : Set X)) n i)

/-- The cells of a subcomplex form a basis of its cellular chains which the inclusion carries
to the basis of the cells of the complex. -/
theorem exists_basis_cellularChainsInclusion (n : ℕ) :
    ∃ (bA : Module.Basis (A.I n) R ((cellularChainComplexB R (id : X → X) (A : Set X)).X n))
      (bC : Module.Basis (cell C n) R ((cellularChainComplexB R (id : X → X) C).X n)),
      (∀ i : cell C n, bC i = cellClass R (id : X → X) C n (cellBallMap n i)) ∧
        ∀ i : A.I n, (cellularChainsInclusion R A n).hom (bA i) = bC i := by
  obtain ⟨bA, hA⟩ := exists_basis_cellularChainComplex_id R (A : Set X) n
  obtain ⟨bC, hC⟩ := exists_basis_cellularChainComplex_id R C n
  refine ⟨bA, bC, fun i => hC i _ fun _ => rfl, fun i => ?_⟩
  rw [hA i (cellBallMap (C := (A : Set X)) n i) fun _ => rfl,
    hC (i : cell C n) (cellBallMap n (i : cell C n)) fun _ => rfl]
  exact cellularChainsInclusion_cellClass R A n i

/-- **The cellular chains of a subcomplex are a subcomplex of the cellular chains.**  The map
`C_n(A) → C_n(X)` induced by the inclusion of a subcomplex is injective. -/
theorem cellularChainsInclusion_injective (n : ℕ) :
    Function.Injective (cellularChainsInclusion R A n).hom := by
  obtain ⟨bA, bC, -, h⟩ := exists_basis_cellularChainsInclusion R A n
  have hf : (cellularChainsInclusion R A n).hom =
      Finsupp.linearCombination R (fun i : A.I n => bC i) ∘ₗ bA.repr.toLinearMap := by
    refine bA.ext fun i => ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
      Finsupp.linearCombination_single, one_smul]
    exact h i
  have hli : Function.Injective (Finsupp.linearCombination R fun i : A.I n => bC i) :=
    bC.linearIndependent.comp _ Subtype.val_injective
  rw [hf, LinearMap.coe_comp]
  exact Function.Injective.comp hli bA.repr.injective

/-- The chains of a subcomplex among the cellular chains of the complex are spanned by the
cellular chains of the cells of the subcomplex. -/
theorem cellularChains_eq_span (n : ℕ) :
    cellularChains R A n = Submodule.span R
      (Set.range fun i : A.I n => cellClass R (id : X → X) C n (cellBallMap n (i : cell C n))) := by
  obtain ⟨bA, bC, hC, h⟩ := exists_basis_cellularChainsInclusion R A n
  have h1 : (Set.range fun i : A.I n =>
      cellClass R (id : X → X) C n (cellBallMap n (i : cell C n))) =
      (cellularChainsInclusion R A n).hom '' Set.range bA := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => ((h i).trans (hC i)).symm)
  rw [h1, ← Submodule.map_span, bA.span_eq, Submodule.map_top]
  rfl

/-- The cellular chain of a cell of a subcomplex is a chain of the subcomplex. -/
theorem cellClass_mem_cellularChains (n : ℕ) {i : cell C n} (hi : i ∈ A.I n) :
    cellClass R (id : X → X) C n (cellBallMap n i) ∈ cellularChains R A n := by
  rw [cellularChains_eq_span]
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- **The relative cellular chains are free on the cells outside the subcomplex.**  The module
`C_n(X) / C_n(A)` of relative cellular `n`-chains of a CW complex and a subcomplex `A` has a
basis indexed by the `n`-cells that do not lie in `A`: the basis vector of a cell is the class
of its cellular chain. -/
theorem exists_basis_quotient_cellularChains (n : ℕ) :
    ∃ b : Module.Basis {i : cell C n // i ∉ A.I n} R
        ((cellularChainComplexB R (id : X → X) C).X n ⧸ cellularChains R A n),
      ∀ j, b j = Submodule.Quotient.mk (cellClass R (id : X → X) C n (cellBallMap n j.1)) := by
  obtain ⟨bA, bC, hC, h⟩ := exists_basis_cellularChainsInclusion R A n
  have hp : cellularChains R A n = Submodule.span R (bC '' A.I n) := by
    rw [cellularChains_eq_span, Set.image_eq_range]
    exact congrArg _ (congrArg Set.range (funext fun i => (hC i).symm))
  let v : {i : cell C n // i ∉ A.I n} →
      (cellularChainComplexB R (id : X → X) C).X n ⧸ cellularChains R A n :=
    fun j => Submodule.Quotient.mk (bC j.1)
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff]
    intro l hl
    have h1 : (cellularChains R A n).mkQ
        (Finsupp.linearCombination R (fun j : {i : cell C n // i ∉ A.I n} => bC j.1) l) = 0 := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
      exact Finsupp.sum_congr fun j _ => map_smul _ _ _
    have h2 : Finsupp.linearCombination R (fun j : {i : cell C n // i ∉ A.I n} => bC j.1) l ∈
        Submodule.span R (bC '' A.I n) := by
      rw [← hp]
      exact (Submodule.Quotient.mk_eq_zero _).1 h1
    have h3 : Finsupp.linearCombination R (fun j : {i : cell C n // i ∉ A.I n} => bC j.1) l ∈
        Submodule.span R (bC '' (A.I n)ᶜ) := by
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j.1, j.2, rfl⟩)
    have h4 := (bC.linearIndependent.disjoint_span_image
      (disjoint_compl_right (a := A.I n))).le_bot ⟨h2, h3⟩
    exact (linearIndependent_iff.1
      (bC.linearIndependent.comp _ Subtype.val_injective)) l h4
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro y -
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hx : x ∈ Submodule.span R (Set.range bC) := by
      rw [bC.span_eq]
      exact Submodule.mem_top
    have h5 : Submodule.span R (Set.range bC) ≤
        (Submodule.span R (Set.range v)).comap (cellularChains R A n).mkQ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ A.I n
      · have h6 : (cellularChains R A n).mkQ (bC i) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hp]
          exact Submodule.subset_span ⟨i, hi, rfl⟩
        refine Submodule.mem_comap.2 ?_
        rw [h6]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    exact h5 hx
  refine ⟨Module.Basis.mk hli hsp, fun j => ?_⟩
  rw [Module.Basis.mk_apply, ← hC j.1]

/-- The module of relative cellular `n`-chains of a CW complex and a subcomplex `A` has a basis
indexed by the `n`-cells that do not lie in `A`: the basis vector of a cell is the class of its
cellular chain. -/
theorem exists_basis_relativeCellularChainComplex (n : ℕ) :
    ∃ b : Module.Basis {i : cell C n // i ∉ A.I n} R ((relativeCellularChainComplex R A).X n),
      ∀ j, b j = Submodule.Quotient.mk (cellClass R (id : X → X) C n (cellBallMap n j.1)) :=
  exists_basis_quotient_cellularChains R A n

/-- The differential of the relative cellular chain complex sends the class of a chain to the
class of its cellular boundary. -/
theorem relativeCellularChainComplex_d_mk (n : ℕ)
    (x : (cellularChainComplexB R (id : X → X) C).X (n + 1)) :
    ((relativeCellularChainComplex R A).d (n + 1) n).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (((cellularChainComplexB R (id : X → X) C).d (n + 1) n).hom x) := by
  have h1 : (relativeCellularChainComplex R A).d (n + 1) n = relativeCellularDifferential R A n :=
    ChainComplex.of_d (fun n => ModuleCat.of R
      ((cellularChainComplexB R (id : X → X) C).X n ⧸ cellularChains R A n))
      (relativeCellularDifferential R A) n
  rw [h1]
  rfl

/-- If every `n`-cell of the complex lies in the subcomplex, there are no relative cellular
`n`-chains but zero. -/
theorem subsingleton_relativeCellularChainComplex_X {n : ℕ} (h : ∀ i : cell C n, i ∈ A.I n) :
    Subsingleton ((relativeCellularChainComplex R A).X n) := by
  obtain ⟨b, -⟩ := exists_basis_relativeCellularChainComplex R A n
  have : IsEmpty {i : cell C n // i ∉ A.I n} := ⟨fun j => j.2 (h j.1)⟩
  exact b.repr.toEquiv.subsingleton

/-- If every `n`-cell of the complex lies in the subcomplex, the relative homology vanishes in
degree `n`. -/
theorem isZero_relativeCellularHomology {n : ℕ} (h : ∀ i : cell C n, i ∈ A.I n) :
    IsZero (relativeCellularHomology R A n) :=
  haveI := subsingleton_relativeCellularChainComplex_X R A h
  (HomologicalComplex.ExactAt.of_isZero (ModuleCat.isZero_of_subsingleton _)).isZero_homology

/-- If no `n`-cell of the complex lies in the subcomplex, the subcomplex has no cellular
`n`-chains but zero. -/
theorem cellularChains_eq_bot {n : ℕ} (h : ∀ i : cell C n, i ∉ A.I n) :
    cellularChains R A n = ⊥ := by
  rw [cellularChains_eq_span, Submodule.span_eq_bot]
  rintro _ ⟨i, rfl⟩
  exact absurd i.2 (h i.1)

/-- If no `n`-cell of the complex lies in the subcomplex, every relative cellular `n`-chain is
the class of exactly one cellular `n`-chain of the complex. -/
theorem bijective_mk_relativeCellularChainComplex {n : ℕ} (h : ∀ i : cell C n, i ∉ A.I n) :
    Function.Bijective (Submodule.Quotient.mk :
      (cellularChainComplexB R (id : X → X) C).X n → (relativeCellularChainComplex R A).X n) := by
  refine ⟨fun x y hxy => ?_, Submodule.Quotient.mk_surjective _⟩
  have h1 := (Submodule.Quotient.eq (cellularChains R A n)).1 hxy
  rw [cellularChains_eq_bot R A h, Submodule.mem_bot, sub_eq_zero] at h1
  exact h1

/-- **The relative cellular chain complex of the empty subcomplex.**  For the subcomplex without
cells, the skeleton of the cells of dimension less than `0`, the relative cellular chain
complex is isomorphic to the cellular chain complex, by the maps that send a chain to its
class. -/
theorem exists_iso_relativeCellularChainComplex_skeletonLT_zero :
    ∃ e : cellularChainComplexB R (id : X → X) C ≅
        relativeCellularChainComplex R (skeletonLT C 0),
      ∀ (n : ℕ) (x : (cellularChainComplexB R (id : X → X) C).X n),
        (e.hom.f n).hom x = Submodule.Quotient.mk x := by
  have h0 : ∀ (n : ℕ) (i : cell C n), i ∉ (skeletonLT C 0).I n := by
    intro n i hi
    rw [skeletonLT_I] at hi
    have h1 : (n : ℕ∞) < 0 := hi
    exact absurd h1 (by simp)
  let e : ∀ n : ℕ, (cellularChainComplexB R (id : X → X) C).X n ≅
      (relativeCellularChainComplex R (skeletonLT C 0)).X n := fun n =>
    (LinearEquiv.ofBijective ((cellularChains R (skeletonLT C 0) n).mkQ)
      (bijective_mk_relativeCellularChainComplex R (skeletonLT C 0) (h0 n))).toModuleIso
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_, fun n x => rfl⟩
  rintro i j (rfl : j + 1 = i)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (relativeCellularChainComplex_d_mk R (skeletonLT C 0) j x)

/-- **The short exact sequence of the pair.**  The maps `C_n(A) → C_n(X)` induced by the
inclusion of a subcomplex form a chain map `i`, the quotient maps `C_n(X) → C_n(X) / C_n(A)` form
a chain map `q`, and `0 → C_*(A) → C_*(X) → C_*(X, A) → 0` is a short exact sequence of chain
complexes. -/
theorem exists_shortExact_relativeCellularChainComplex :
    ∃ (i : cellularChainComplexB R (id : X → X) (A : Set X) ⟶
        cellularChainComplexB R (id : X → X) C)
      (q : cellularChainComplexB R (id : X → X) C ⟶ relativeCellularChainComplex R A)
      (w : i ≫ q = 0),
      (∀ n, i.f n = cellularChainsInclusion R A n) ∧
        (∀ (n : ℕ) (x : (cellularChainComplexB R (id : X → X) C).X n),
          (q.f n).hom x = Submodule.Quotient.mk x) ∧
        (ShortComplex.mk i q w).ShortExact := by
  let i : cellularChainComplexB R (id : X → X) (A : Set X) ⟶
      cellularChainComplexB R (id : X → X) C :=
    ChainComplex.ofHom (fun n => cellularChainsInclusion R A n) fun n =>
      (d_comp_cellularChainsInclusion R A n).symm
  let q : cellularChainComplexB R (id : X → X) C ⟶ relativeCellularChainComplex R A :=
    ChainComplex.ofHom (fun n => ModuleCat.ofHom (cellularChains R A n).mkQ) fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => relativeCellularChainComplex_d_mk R A n x)
  have w : i ≫ q = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (Submodule.Quotient.mk_eq_zero (cellularChains R A n)).2 ⟨x, rfl⟩
  refine ⟨i, q, w, fun n => rfl, fun n x => rfl,
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_⟩
  exact
    { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
        (Submodule.ker_mkQ (cellularChains R A n)).symm
      mono_f := (ModuleCat.mono_iff_injective _).2 (cellularChainsInclusion_injective R A n)
      epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }

/-- **The long exact sequence of the pair.**  With the chain maps `i : C_*(A) → C_*(X)` and
`q : C_*(X) → C_*(X, A)` of the short exact sequence of the pair, there is for every `n` a
connecting map `δ : H_(n+1)(X, A) → H_n(A)` such that the sequence
`H_(n+1)(X) → H_(n+1)(X, A) → H_n(A) → H_n(X) → H_n(X, A)` is exact at its three middle
terms. -/
theorem exists_exact_relativeCellularHomology (n : ℕ) :
    ∃ (i : cellularChainComplexB R (id : X → X) (A : Set X) ⟶
        cellularChainComplexB R (id : X → X) C)
      (q : cellularChainComplexB R (id : X → X) C ⟶ relativeCellularChainComplex R A)
      (δ : relativeCellularHomology R A (n + 1) ⟶
        (cellularChainComplexB R (id : X → X) (A : Set X)).homology n)
      (w₁ : HomologicalComplex.homologyMap q (n + 1) ≫ δ = 0)
      (w₂ : δ ≫ HomologicalComplex.homologyMap i n = 0)
      (w₃ : HomologicalComplex.homologyMap i n ≫ HomologicalComplex.homologyMap q n = 0),
      (∀ k, i.f k = cellularChainsInclusion R A k) ∧
        (∀ (k : ℕ) (x : (cellularChainComplexB R (id : X → X) C).X k),
          (q.f k).hom x = Submodule.Quotient.mk x) ∧
        (ShortComplex.mk _ _ w₁).Exact ∧ (ShortComplex.mk _ _ w₂).Exact ∧
        (ShortComplex.mk _ _ w₃).Exact := by
  obtain ⟨i, q, w, hi, hq, h⟩ := exists_shortExact_relativeCellularChainComplex R A
  exact ⟨i, q, h.δ (n + 1) n rfl, h.comp_δ (n + 1) n rfl, h.δ_comp (n + 1) n rfl, _, hi, hq,
    h.homology_exact₃ (n + 1) n rfl, h.homology_exact₁ (n + 1) n rfl, h.homology_exact₂ n⟩

/-- **The long exact sequence of the pair, on elements.**  With the chain maps
`i : C_*(A) → C_*(X)` and `q : C_*(X) → C_*(X, A)` of the short exact sequence of the pair, there
is for every `n` a connecting map `δ : H_(n+1)(X, A) → H_n(A)` such that, in the sequence
`H_(n+1)(X) → H_(n+1)(X, A) → H_n(A) → H_n(X) → H_n(X, A)`, the image of each map is the kernel
of the next. -/
theorem exists_function_exact_relativeCellularHomology (n : ℕ) :
    ∃ (i : cellularChainComplexB R (id : X → X) (A : Set X) ⟶
        cellularChainComplexB R (id : X → X) C)
      (q : cellularChainComplexB R (id : X → X) C ⟶ relativeCellularChainComplex R A)
      (δ : relativeCellularHomology R A (n + 1) ⟶
        (cellularChainComplexB R (id : X → X) (A : Set X)).homology n),
      (∀ k, i.f k = cellularChainsInclusion R A k) ∧
        (∀ (k : ℕ) (x : (cellularChainComplexB R (id : X → X) C).X k),
          (q.f k).hom x = Submodule.Quotient.mk x) ∧
        Function.Exact (HomologicalComplex.homologyMap q (n + 1)).hom δ.hom ∧
        Function.Exact δ.hom (HomologicalComplex.homologyMap i n).hom ∧
        Function.Exact (HomologicalComplex.homologyMap i n).hom
          (HomologicalComplex.homologyMap q n).hom := by
  obtain ⟨i, q, δ, w₁, w₂, w₃, hi, hq, h₁, h₂, h₃⟩ :=
    exists_exact_relativeCellularHomology R A n
  exact ⟨i, q, δ, hi, hq,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₁,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₂,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₃⟩

end Topology.CWComplex.Subcomplex
