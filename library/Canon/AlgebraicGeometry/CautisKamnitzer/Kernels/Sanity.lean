/-
Tests for the kernels of tangle diagrams.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves.Sanity
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle.Sanity
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.EvaluationPiece
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.FixedPoints
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.FlatValues
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointVariety
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CounitAdjunction
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.TangleKernelInvariance
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.GeneratorWeight
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistAdd
import Canon.Lemmas.StatementNotions.CautisKamnitzer.KernelToModules

/-!
# Tests for the kernels of tangle diagrams

* At fixed points of the torus on small charts the kernels of a cap, a cup and the four crossings
  are generated in single weights and live in single degrees; where no chains are related they
  have no sections.
* A cup after the cap next to it is the identity, after its own cap two copies of it, and a shift of
  the cup gives the right adjoint of the cap.  The crossings satisfy the moves of Reidemeister.
* A cap, a cup or a crossing between more strands has its elementary kernel, straight strands have
  the diagonal, isotopic diagrams have isomorphic kernels and a composite has the composite kernel.
* The empty diagram has `ℂ` in degree and weight zero, and the unknot, also with a curl, one
  dimension in each of the bidegrees `(1, 1)` and `(-1, -1)`.
* For the source's action and twists the kernels are those for `w = ![2, 2]`, with the torus turned
  round.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram LaurentCoaction

open scoped TensorProduct

open ZeroObject

open Diagram.Layered (Piece)

namespace CautisKamnitzer.KernelsSanity

open Chain KernelSheavesSanity

/-! ### Kernels and their composition -/

/-- The part of degree `i` of the cohomology of a kernel. -/
abbrev cohomology {N a b : ℕ} {ha : a ≤ N} {hb : b ≤ N} {w : Fin 2 → ℤ} (i : ℤ)
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules :=
  (DerivedCategory.homologyFunctor _ i).obj K

/-- The kernel of the identity: the structure sheaf of the diagonal. -/
abbrev identity {N n : ℕ} (hn : n ≤ N) (w : Fin 2 → ℤ) :
    DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hn 2 w)).Modules :=
  (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w)

/-- The composite of two kernels, that of the functor applied first on the right. -/
abbrev compose {N a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {w : Fin 2 → ℤ}
    (K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules)
    (L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hc 2 w)).Modules :=
  letI := wordOrder b
  ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj K).obj L

/-- The functor of a kernel. -/
abbrev transform {N a b : ℕ} {ha : a ≤ N} {hb : b ≤ N} {w : Fin 2 → ℤ}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    DerivedCategory (chartDiagram ha 2 w).Modules ⥤ DerivedCategory (chartDiagram hb 2 w).Modules :=
  letI := wordOrder a
  (fourierMukai (chartDiagram ha 2 w) (chartDiagram hb 2 w)).obj K

/-! ### Fixed points -/

section Locus

variable {N a b : ℕ} {ha : a ≤ N} {hb : b ≤ N} {d : ℤ} {w : Fin 2 → ℤ}

/-- A sheaf of a locus is generated in one weight alone near a fixed point of it. -/
theorem isGeneratedOnlyIn_of_fixed
    {M : ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules} {Rel : ChainRelation N a N b}
    {U : ChartSet a × ChartSet b} {m : ℤ} (h : IsLocusGenerated d w ha hb M Rel U m)
    (φ : ((chartDiagram ha d w).prod (chartDiagram hb d w)).ring U →ₐ[ℂ] ℂ)
    (hrel : Rel ℂ (fstChain d w ha hb φ) (sndChain d w ha hb φ))
    (hfix : ∀ k ≠ 0, ∀ f ∈ ((chartDiagram ha d w).prod (chartDiagram hb d w)).piece U k, φ f = 0) :
    IsGeneratedOnlyIn M U m := fun k => by
  obtain ⟨x, hx, -⟩ := h
  refine ⟨fun ⟨y, hy⟩ => ?_, ?_⟩
  · exact Subquotient.eq_of_generators M y x (hy m) (hx ⟨U, k⟩ le_rfl).1 φ
      (fun f hf => ((hx ⟨U, m⟩ le_rfl).2 f).1 hf ℂ φ hrel) hfix
  · rintro rfl
    exact ⟨x, fun l => (hx ⟨U, l⟩ le_rfl).1⟩

/-- Where no chains are related the sheaf of a locus has no sections. -/
theorem subsingleton_of_forall_not_rel
    {M : ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules} {Rel : ChainRelation N a N b}
    {U : ChartSet a × ChartSet b} {m : ℤ} (h : IsLocusGenerated d w ha hb M Rel U m)
    (hno : ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (φ : ((chartDiagram ha d w).prod (chartDiagram hb d w)).ring U →ₐ[ℂ] B),
      Rel B (fstChain d w ha hb φ) (sndChain d w ha hb φ) → Subsingleton B) (k : ℤ) :
    Subsingleton (M.obj.obj (⟨U, k⟩ : Site _)) := by
  obtain ⟨x, hx, -⟩ := h
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨f, hf⟩ := (hx ⟨U, k⟩ le_rfl).1 y
  exact hf.symm.trans (((hx ⟨U, k⟩ le_rfl).2 f).2 fun B _ _ φ hφ =>
    @Subsingleton.elim _ (hno B φ hφ) _ _)

end Locus

/-- The chart of a word. -/
abbrev wordChart {n : ℕ} (v : Fin n → Fin 2) : ChartSet n := ⟨{v}, Finset.singleton_nonempty v⟩

theorem isFramedBy_of_word {A : Type} [CommRing A] {N n : ℕ} {hn : n ≤ N} {v : Fin n → Fin 2}
    {L : Chain A N n} (hL : L.IsFramedBy (wordFrame hn v)) :
    ∀ s ∈ chartFrames hn (wordChart v), L.IsFramedBy s := fun s hs => by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
  rw [Finset.mem_singleton.1 hu]
  exact hL

/-- The fixed pair of the words `e` and `e e f` on the correspondence of the cap at the second
place. -/
theorem exists_fixed_cap :
    ∃ (K : Chain ℂ 3 1) (L : Chain ℂ 3 3),
      K.IsFramedBy (wordFrame (by decide) ![0]) ∧ L.IsFramedBy (wordFrame le_rfl ![0, 0, 1]) ∧
      CapRel 1 K L ∧
      (∀ k ≤ 1, ∃ q, K.member k = Submodule.span ℂ ((fun p => Pi.single p 1) '' q)) ∧
      ∀ k ≤ 3, ∃ q, L.member k = Submodule.span ℂ ((fun p => Pi.single p 1) '' q) := by
  obtain ⟨K, hK, hKs⟩ := exists_word_point (N := 3) (show 1 ≤ 3 by decide) ![0]
  obtain ⟨L, hL, hLs⟩ := exists_word_point (N := 3) (n := 3) le_rfl ![0, 0, 1]
  refine ⟨K, L, hK, hL, ⟨fun k hk => ?_, fun k hk hk' => ?_⟩,
    fun k _ => ⟨_, hKs _⟩, fun k _ => ⟨_, hLs _⟩⟩
  · interval_cases k
    · rw [member_zero, member_zero]
    · rw [L.member_eq_space (by omega), K.member_eq_space (by omega), hLs, hKs]
      congr 1
      ext p
      simp [wordFrame, stackFrame, stack, height]
  · obtain rfl : k = 1 := by omega
    rw [L.member_eq_space (by omega), K.member_eq_space (by omega), hLs, hKs,
      comap_shift_span_single]
    congr 2
    ext ⟨c, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    revert c j
    decide

theorem weight_word (w : Fin 2 → ℤ) :
    newWeight (N := 3) (n := 3) le_rfl 2 w ![0, 0, 1] 1 = w 0 + 2 ∧
      newWeight (N := 3) (n := 3) le_rfl 2 w ![0, 0, 1] 2 = w 1 ∧
      newWeight (N := 2) (n := 2) le_rfl 2 w ![0, 1] 0 = w 0 ∧
      newWeight (N := 2) (n := 2) le_rfl 2 w ![0, 1] 1 = w 1 ∧
      newWeight (N := 2) (n := 2) le_rfl 2 w ![1, 0] 0 = w 1 ∧
      newWeight (N := 3) (n := 3) le_rfl 2 w ![0, 1, 0] 0 = w 0 ∧
      newWeight (N := 3) (n := 3) le_rfl 2 w ![0, 1, 0] 1 = w 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [wordFrame, stackFrame, stack, height, torusWeight, Finset.range_add_one,
      Finset.filter_insert, Finset.filter_singleton]


/-- **The sheaves under the kernels of a cap, a cup and the crossings**, on every product of
intersections of charts through given words: each has one generator, killed exactly by the
functions that vanish at the related pairs of chains, and these functions cut out exactly those
pairs; its weight is that of `E'_i` on the second factor for a cap, of `E_{i+1}^∨` on the first
for a cup, zero for a crossing, and the sum of the two for a twisted crossing. -/
theorem sheaves_generated {N n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
    (i : Fin (n + 1)) (U : ChartSet n) (U₁ U₂ : ChartSet (n + 2)) (v v' : Fin (n + 2) → Fin 2)
    (hv : v ∈ U₁.1) (hv' : v' ∈ U₂.1) :
    IsLocusGenerated d w hn hn₂ (capSheaf hn d w hn₂ i)
      (fun _ _ M L => InCapCorrespondence i M L) (U, U₂) (newWeight hn₂ d w v' i.castSucc) ∧
    IsLocusGenerated d w hn₂ hn (cupSheaf hn d w hn₂ i)
      (fun _ _ L M => InCapCorrespondence i M L) (U₁, U) (-newWeight hn₂ d w v i.succ) ∧
    IsLocusGenerated d w hn₂ hn₂ (crossingSheaf d w hn₂ i)
      (fun _ _ L L' => InCrossingLocus i L L') (U₁, U₂) 0 ∧
    IsLocusGenerated d w hn₂ hn₂ (twistedCrossingSheaf d w hn₂ i)
      (fun _ _ L L' => InCrossingLocus i L L') (U₁, U₂)
      (-newWeight hn₂ d w v i.succ + newWeight hn₂ d w v' i.castSucc) :=
  ⟨capSheaf_generated hn d w hn₂ i (U, U₂) v' hv', cupSheaf_generated hn d w hn₂ i (U₁, U) v hv,
    crossingSheaf_generated d w hn₂ i (U₁, U₂),
    twistedCrossingSheaf_generated d w hn₂ i (U₁, U₂) v v' hv hv'⟩

/-- **The kernels lie in the bounded derived category of coherent equivariant sheaves**, the
category in which the source takes them: those of a cap, a cup, every type of crossing and every
diagram. -/
theorem kernels_isBoundedCoherent {N a : ℕ} (w : Fin 2 → ℤ) (ha : a ≤ N) (ha₂ : a + 2 ≤ N)
    (l : Fin 4) (i : Fin (a + 1)) {u v : List Bool} (D : TangleDiagram u v) (hv : v.length ≤ N)
    (hu : u.length ≤ N) :
    isBoundedCoherent _ (capKernel w ha ha₂ i) ∧ isBoundedCoherent _ (cupKernel w ha₂ ha i) ∧
      isBoundedCoherent _ (crossingKernel w ha₂ l i) ∧
      isBoundedCoherent _ (tangleKernel w D N hv hu) :=
  ⟨isBoundedCoherent_capKernel w ha ha₂ i, isBoundedCoherent_cupKernel w ha₂ ha i,
    isBoundedCoherent_crossingKernel w ha₂ l i, isBoundedCoherent_tangleKernel w D hv hu⟩

/-- **The cap at the second of three places**: `E'_2`, of weight `w 0 + 2` at the fixed point,
moves one weight down, in degree zero alone. -/
theorem capKernel_example (w : Fin 2 → ℤ) :
    IsGeneratedOnlyIn (capSheaf (N := 3) (n := 1) (by decide) 2 w le_rfl 1)
      (wordChart ![0], wordChart ![0, 0, 1]) (w 0 + 2) ∧
    IsGeneratedOnlyIn (cohomology 0 (capKernel w (N := 3) (a := 1) (by decide) le_rfl 1))
      (wordChart ![0], wordChart ![0, 0, 1]) (w 0 + 1) ∧
    ∀ i ≠ 0, IsZero (cohomology i (capKernel w (N := 3) (a := 1) (by decide) le_rfl 1)) := by
  obtain ⟨K, L, hK, hL, hrel, hKs, hLs⟩ := exists_fixed_cap
  obtain ⟨φ, h₁, h₂, hfix⟩ := exists_fixed_pair (a := 1) (b := 1 + 2) (by decide) le_rfl 2 w
    (U := (wordChart ![0], wordChart ![0, 0, 1])) (isFramedBy_of_word hK) (isFramedBy_of_word hL)
    hKs hLs
  have h : IsGeneratedOnlyIn (capSheaf (N := 3) (n := 1) (by decide) 2 w le_rfl 1)
      (wordChart ![0], wordChart ![0, 0, 1]) (w 0 + 2) := by
    refine (weight_word w).1 ▸ isGeneratedOnlyIn_of_fixed (capSheaf_generated (N := 3) (n := 1)
      (by decide) 2 w le_rfl 1 _ ![0, 0, 1] (Finset.mem_singleton_self _)) φ ?_ hfix
    show CapRel 1 (fstChain _ _ _ _ φ) (sndChain _ _ _ _ φ)
    rw [show fstChain _ _ _ _ φ = K from h₁, show sndChain _ _ _ _ φ = L from h₂]
    exact hrel
  exact ⟨h, (h.twist (-1) (by ring)).of_iso
    (nonempty_homology_twist_single_iso _ _ _).some.symm,
    fun i hi => isZero_homology_twist_single _ _ hi⟩

/-- **The cup at the second of three places**: `E_3^∨`, of weight `-w 1` at the fixed point, moves
two weights up, in degree zero alone. -/
theorem cupKernel_example (w : Fin 2 → ℤ) :
    IsGeneratedOnlyIn (cupSheaf (N := 3) (n := 1) (by decide) 2 w le_rfl 1)
      (wordChart ![0, 0, 1], wordChart ![0]) (-w 1) ∧
    IsGeneratedOnlyIn (cohomology 0 (cupKernel w (N := 3) (a := 1) le_rfl (by decide) 1))
      (wordChart ![0, 0, 1], wordChart ![0]) (-w 1 + 2) ∧
    ∀ i ≠ 0, IsZero (cohomology i (cupKernel w (N := 3) (a := 1) le_rfl (by decide) 1)) := by
  obtain ⟨K, L, hK, hL, hrel, hKs, hLs⟩ := exists_fixed_cap
  obtain ⟨φ, h₁, h₂, hfix⟩ := exists_fixed_pair (a := 1 + 2) (b := 1) le_rfl (by decide) 2 w
    (U := (wordChart ![0, 0, 1], wordChart ![0])) (isFramedBy_of_word hL) (isFramedBy_of_word hK)
    hLs hKs
  have h : IsGeneratedOnlyIn (cupSheaf (N := 3) (n := 1) (by decide) 2 w le_rfl 1)
      (wordChart ![0, 0, 1], wordChart ![0]) (-w 1) := by
    refine congrArg Neg.neg (weight_word w).2.1 ▸ isGeneratedOnlyIn_of_fixed (cupSheaf_generated
      (N := 3) (n := 1) (by decide) 2 w le_rfl 1 _ ![0, 0, 1] (Finset.mem_singleton_self _)) φ ?_
      hfix
    show CapRel 1 (sndChain _ _ _ _ φ) (fstChain _ _ _ _ φ)
    rw [show fstChain _ _ _ _ φ = L from h₁, show sndChain _ _ _ _ φ = K from h₂]
    exact hrel
  exact ⟨h, (h.twist ((1 : ℕ) + 1) (by norm_num)).of_iso
    (nonempty_homology_twist_single_iso _ _ _).some.symm,
    fun i hi => isZero_homology_twist_single _ _ hi⟩

/-- **The four crossings of two strands**: at the fixed point `e₁, f₁` the two sheaves are
generated in the weights `0` and `w 0 - w 1`, and the kernels in the degrees and weights of
p.17. -/
theorem crossingKernel_example (w : Fin 2 → ℤ) :
    IsGeneratedOnlyIn (crossingSheaf (N := 2) (n := 0) 2 w le_rfl 0)
      (wordChart ![0, 1], wordChart ![0, 1]) 0 ∧
    IsGeneratedOnlyIn (twistedCrossingSheaf (N := 2) (n := 0) 2 w le_rfl 0)
      (wordChart ![0, 1], wordChart ![0, 1]) (w 0 - w 1) ∧
    ∀ l : Fin 4,
      IsGeneratedOnlyIn
        (cohomology (![-1, 1, 1, -1] l) (crossingKernel w (N := 2) (a := 0) le_rfl l 0))
        (wordChart ![0, 1], wordChart ![0, 1]) (![-1, w 0 - w 1 + 3, 2, w 0 - w 1] l) ∧
      ∀ i ≠ ![-1, 1, 1, -1] l,
        IsZero (cohomology i (crossingKernel w (N := 2) (a := 0) le_rfl l 0)) := by
  obtain ⟨L, hL, hLs⟩ := exists_word_point (N := 2) (n := 2) le_rfl ![0, 1]
  obtain ⟨φ, h₁, h₂, hfix⟩ := exists_fixed_pair (a := 0 + 2) (b := 0 + 2) le_rfl le_rfl 2 w
    (U := (wordChart ![0, 1], wordChart ![0, 1])) (isFramedBy_of_word hL) (isFramedBy_of_word hL)
    (fun k _ => ⟨_, hLs _⟩) (fun k _ => ⟨_, hLs _⟩)
  have hrel : CrossRel 0 (fstChain (N := 2) 2 w (le_refl (0 + 2)) le_rfl φ)
      (sndChain 2 w le_rfl le_rfl φ) := by
    rw [show fstChain _ _ _ _ φ = L from h₁, show sndChain _ _ _ _ φ = L from h₂]
    exact fun k _ _ => rfl
  have h0 : IsGeneratedOnlyIn (crossingSheaf (N := 2) (n := 0) 2 w le_rfl 0)
      (wordChart ![0, 1], wordChart ![0, 1]) 0 :=
    isGeneratedOnlyIn_of_fixed (crossingSheaf_generated (N := 2) (n := 0) 2 w le_rfl 0 _)
      φ hrel hfix
  have h2 : IsGeneratedOnlyIn (twistedCrossingSheaf (N := 2) (n := 0) 2 w le_rfl 0)
      (wordChart ![0, 1], wordChart ![0, 1]) (w 0 - w 1) :=
    (show -newWeight (N := 2) (n := 2) le_rfl 2 w ![0, 1] 1 +
        newWeight (N := 2) (n := 2) le_rfl 2 w ![0, 1] 0 = w 0 - w 1 by
      rw [(weight_word w).2.2.1, (weight_word w).2.2.2.1]; ring) ▸ isGeneratedOnlyIn_of_fixed
      (twistedCrossingSheaf_generated (N := 2) (n := 0) 2 w le_rfl 0 _ ![0, 1] ![0, 1]
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)) φ hrel hfix
  refine ⟨h0, h2, fun l => ?_⟩
  fin_cases l
  · exact ⟨(h0.twist (-1) rfl).of_iso (nonempty_homology_twist_single_iso _ _ _).some.symm,
      fun i hi => isZero_homology_twist_single _ _ hi⟩
  · exact ⟨(h2.twist 3 rfl).of_iso (nonempty_homology_twist_single_iso _ _ _).some.symm,
      fun i hi => isZero_homology_twist_single _ _ hi⟩
  · exact ⟨(h0.twist 2 rfl).of_iso (nonempty_homology_twist_single_iso _ _ _).some.symm,
      fun i hi => isZero_homology_twist_single _ _ hi⟩
  · exact ⟨(h2.twist 0 (add_zero _)).of_iso
      (nonempty_homology_twist_single_iso _ _ _).some.symm,
      fun i hi => isZero_homology_twist_single _ _ hi⟩

/-- **Away from the diagonal**: at the fixed pair `e₁, f₁` and `f₁, e₁` of the second component
the four crossings are generated in the weights `-1`, `3`, `2` and `0`. -/
theorem crossingKernel_offDiagonal (w : Fin 2 → ℤ) :
    ∀ l : Fin 4,
      IsGeneratedOnlyIn
        (cohomology (![-1, 1, 1, -1] l) (crossingKernel w (N := 2) (a := 0) le_rfl l 0))
        (wordChart ![0, 1], wordChart ![1, 0]) (![-1, 3, 2, 0] l) := by
  obtain ⟨L, hL, hLs⟩ := exists_word_point (N := 2) (n := 2) le_rfl ![0, 1]
  obtain ⟨L', hL', hLs'⟩ := exists_word_point (N := 2) (n := 2) le_rfl ![1, 0]
  obtain ⟨φ, h₁, h₂, hfix⟩ := exists_fixed_pair (a := 0 + 2) (b := 0 + 2) le_rfl le_rfl 2 w
    (U := (wordChart ![0, 1], wordChart ![1, 0])) (isFramedBy_of_word hL) (isFramedBy_of_word hL')
    (fun k hk => ⟨_, by rw [L.member_eq_space (by omega)]; exact hLs _⟩)
    (fun k hk => ⟨_, by rw [L'.member_eq_space (by omega)]; exact hLs' _⟩)
  have hrel : CrossRel 0 (fstChain (N := 2) 2 w (le_refl (0 + 2)) le_rfl φ)
      (sndChain 2 w le_rfl le_rfl φ) := by
    rw [show fstChain _ _ _ _ φ = L from h₁, show sndChain _ _ _ _ φ = L' from h₂]
    intro k hk hk'
    interval_cases k
    · rw [member_zero, member_zero]
    · exact absurd rfl hk'
    · rw [L.member_eq_space (by omega), L'.member_eq_space (by omega), hLs, hLs']
      congr 2
      ext ⟨c, j⟩
      simp only [Set.mem_range]
      revert c j
      decide
  have h0 : IsGeneratedOnlyIn (crossingSheaf (N := 2) (n := 0) 2 w le_rfl 0)
      (wordChart ![0, 1], wordChart ![1, 0]) 0 :=
    isGeneratedOnlyIn_of_fixed (crossingSheaf_generated (N := 2) (n := 0) 2 w le_rfl 0 _)
      φ hrel hfix
  have h2 : IsGeneratedOnlyIn (twistedCrossingSheaf (N := 2) (n := 0) 2 w le_rfl 0)
      (wordChart ![0, 1], wordChart ![1, 0]) 0 :=
    (show -newWeight (N := 2) (n := 2) le_rfl 2 w ![0, 1] 1 +
        newWeight (N := 2) (n := 2) le_rfl 2 w ![1, 0] 0 = 0 by
      rw [(weight_word w).2.2.2.1, (weight_word w).2.2.2.2.1]; ring) ▸ isGeneratedOnlyIn_of_fixed
      (twistedCrossingSheaf_generated (N := 2) (n := 0) 2 w le_rfl 0 _ ![0, 1] ![1, 0]
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)) φ hrel hfix
  intro l
  fin_cases l
  · exact (h0.twist (-1) rfl).of_iso (nonempty_homology_twist_single_iso _ _ _).some.symm
  · exact (h2.twist 3 rfl).of_iso (nonempty_homology_twist_single_iso _ _ _).some.symm
  · exact (h0.twist 2 rfl).of_iso (nonempty_homology_twist_single_iso _ _ _).some.symm
  · exact (h2.twist 0 rfl).of_iso (nonempty_homology_twist_single_iso _ _ _).some.symm

/-- **The cap and the cup at the first of three places**: at the fixed pair `e₁` and `e₁ f₁ e₂`
their bundles have the weights `w 0` and `-w 1`, and the kernels are generated in the weights `w 0`
and `-w 1 + 1`. -/
theorem capKernel_cupKernel_first (w : Fin 2 → ℤ) :
    IsGeneratedOnlyIn (capSheaf (N := 3) (n := 1) (by decide) 2 w le_rfl 0)
      (wordChart ![0], wordChart ![0, 1, 0]) (w 0) ∧
    IsGeneratedOnlyIn (cupSheaf (N := 3) (n := 1) (by decide) 2 w le_rfl 0)
      (wordChart ![0, 1, 0], wordChart ![0]) (-w 1) ∧
    IsGeneratedOnlyIn (cohomology 0 (capKernel w (N := 3) (a := 1) (by decide) le_rfl 0))
      (wordChart ![0], wordChart ![0, 1, 0]) (w 0) ∧
    IsGeneratedOnlyIn (cohomology 0 (cupKernel w (N := 3) (a := 1) le_rfl (by decide) 0))
      (wordChart ![0, 1, 0], wordChart ![0]) (-w 1 + 1) := by
  obtain ⟨K, hK, hKs⟩ := exists_word_point (N := 3) (show 1 ≤ 3 by decide) ![0]
  obtain ⟨L, hL, hLs⟩ := exists_word_point (N := 3) (n := 3) le_rfl ![0, 1, 0]
  have hKf : ∀ k ≤ 1, ∃ q, K.member k = Submodule.span ℂ ((fun p => Pi.single p 1) '' q) :=
    fun k hk => ⟨_, by rw [K.member_eq_space (by omega)]; exact hKs _⟩
  have hLf : ∀ k ≤ 3, ∃ q, L.member k = Submodule.span ℂ ((fun p => Pi.single p 1) '' q) :=
    fun k hk => ⟨_, by rw [L.member_eq_space (by omega)]; exact hLs _⟩
  have hrel : CapRel 0 K L := by
    refine ⟨fun k hk => ?_, fun k hk hk' => ?_⟩
    · obtain rfl : k = 0 := by omega
      rw [member_zero, member_zero]
    · interval_cases k
      all_goals
        rw [L.member_eq_space (by omega), K.member_eq_space (by omega), hLs, hKs,
          comap_shift_span_single]
        congr 2
        ext ⟨c, j⟩
        simp only [Set.mem_ofPred_eq, Set.mem_range]
        revert c j
        decide
  obtain ⟨-, -, -, -, -, hw, hw'⟩ := weight_word w
  suffices h : IsGeneratedOnlyIn (capSheaf (N := 3) (n := 1) (by decide) 2 w le_rfl 0)
        (wordChart ![0], wordChart ![0, 1, 0]) (w 0) ∧
      IsGeneratedOnlyIn (cupSheaf (N := 3) (n := 1) (by decide) 2 w le_rfl 0)
        (wordChart ![0, 1, 0], wordChart ![0]) (-w 1) by
    refine ⟨h.1, h.2, ?_, ?_⟩
    · exact (h.1.twist (-(0 : ℕ)) (by simp)).of_iso
        (nonempty_homology_twist_single_iso _ _ _).some.symm
    · exact (h.2.twist (((0 : ℕ) : ℤ) + 1) (by simp)).of_iso
        (nonempty_homology_twist_single_iso _ _ _).some.symm
  constructor
  · obtain ⟨φ, h₁, h₂, hfix⟩ := exists_fixed_pair (a := 1) (b := 1 + 2) (by decide) le_rfl 2 w
      (U := (wordChart ![0], wordChart ![0, 1, 0])) (isFramedBy_of_word hK) (isFramedBy_of_word hL)
      hKf hLf
    refine hw ▸ isGeneratedOnlyIn_of_fixed (capSheaf_generated (N := 3) (n := 1)
      (by decide) 2 w le_rfl 0 _ ![0, 1, 0] (Finset.mem_singleton_self _)) φ ?_ hfix
    show CapRel 0 (fstChain _ _ _ _ φ) (sndChain _ _ _ _ φ)
    rw [show fstChain _ _ _ _ φ = K from h₁, show sndChain _ _ _ _ φ = L from h₂]
    exact hrel
  · obtain ⟨φ, h₁, h₂, hfix⟩ := exists_fixed_pair (a := 1 + 2) (b := 1) le_rfl (by decide) 2 w
      (U := (wordChart ![0, 1, 0], wordChart ![0])) (isFramedBy_of_word hL) (isFramedBy_of_word hK)
      hLf hKf
    refine congrArg Neg.neg hw' ▸ isGeneratedOnlyIn_of_fixed (cupSheaf_generated (N := 3) (n := 1)
      (by decide) 2 w le_rfl 0 _ ![0, 1, 0] (Finset.mem_singleton_self _)) φ ?_ hfix
    show CapRel 0 (sndChain _ _ _ _ φ) (fstChain _ _ _ _ φ)
    rw [show fstChain _ _ _ _ φ = L from h₁, show sndChain _ _ _ _ φ = K from h₂]
    exact hrel

/-- No chain on the chart of `e₁ e₂ f₁` has the kernel of `z` as its second member. -/
theorem subsingleton_of_capRel_zero {A : Type} [CommRing A] {K : Chain A 3 1} {L : Chain A 3 3}
    (hL : L.IsFramedBy (wordFrame le_rfl ![0, 0, 1])) (h : CapRel 0 K L) : Subsingleton A := by
  obtain ⟨M, hM, hr⟩ := hL 2
  let r : Fin ((2 : Fin 4) : ℕ) := ⟨1, by decide⟩
  have h2 : M.mulVecLin (Pi.single r 1) ∈ L.member 2 := by
    rw [L.member_eq_space (by omega)]
    exact hr ▸ LinearMap.mem_range_self _ _
  rw [h.2 0 le_rfl (by omega), member_zero, Submodule.mem_comap, Submodule.mem_bot] at h2
  have h3 := congrFun h2 (0, 0)
  have h4 : M (0, 1) r = 1 := by
    simpa [show wordFrame (N := 3) (n := 3) le_rfl ![0, 0, 1] 2 r = (0, 1) by decide]
      using congrFun (congrFun hM r) r
  refine subsingleton_of_zero_eq_one (h3.symm.trans ?_)
  simpa [shift] using h4

/-- Sheaves in one degree with a twist have no sections where the sheaf has none. -/
theorem subsingleton_homology_twist_single {P : Type} [Preorder P] {X : GradedRingDiagram P}
    (M : X.Modules) (m t k : ℤ) {U : P} (h : Subsingleton (M.obj.obj (⟨U, k - t⟩ : X.Site))) :
    Subsingleton (((DerivedCategory.homologyFunctor _ m).obj (shiftedSheaf M m t)).obj.obj
      (⟨U, k⟩ : X.Site)) := by
  obtain ⟨e⟩ := nonempty_homology_twist_single_iso (X := X) M t m
  exact (((ObjectProperty.ι _ ⋙ (evaluation _ _).obj (⟨U, k⟩ : X.Site)).mapIso
    e).toLinearEquiv.toEquiv.subsingleton_congr).2 h

/-- **The correspondence of a cap**: on the charts of `e₁` and `e₁ e₂ f₁` no second member is the
kernel of `z`, and the cap and the cup at the first place have no sections. -/
theorem capKernel_cupKernel_support (w : Fin 2 → ℤ) (k : ℤ) :
    Subsingleton ((cohomology 0 (capKernel w (N := 3) (a := 1) (by decide) le_rfl 0)).obj.obj
      (⟨(wordChart ![0], wordChart ![0, 0, 1]), k⟩ : Site _)) ∧
    Subsingleton ((cohomology 0 (cupKernel w (N := 3) (a := 1) le_rfl (by decide) 0)).obj.obj
      (⟨(wordChart ![0, 0, 1], wordChart ![0]), k⟩ : Site _)) := by
  refine ⟨subsingleton_homology_twist_single _ _ _ _ (subsingleton_of_forall_not_rel
      (capSheaf_generated (N := 3) (n := 1) (by decide) 2 w le_rfl 0 _ ![0, 0, 1]
        (Finset.mem_singleton_self _)) (fun B _ _ φ h => subsingleton_of_capRel_zero
          (((isUniversalFor_chartChain _ _).1 _ (Finset.mem_image_of_mem _
            (Finset.mem_singleton_self _))).map _) h) _),
    subsingleton_homology_twist_single _ _ _ _ (subsingleton_of_forall_not_rel
      (cupSheaf_generated (N := 3) (n := 1) (by decide) 2 w le_rfl 0 _ ![0, 0, 1]
        (Finset.mem_singleton_self _)) (fun B _ _ φ h => subsingleton_of_capRel_zero
          (((isUniversalFor_chartChain _ _).1 _ (Finset.mem_image_of_mem _
            (Finset.mem_singleton_self _))).map _) h) _)⟩

/-! ### Relations of the elementary kernels -/

section Relations

variable {N n : ℕ} (w : Fin 2 → ℤ) (hn : n ≤ N) (hn₂ : n + 2 ≤ N)

/-- **A cup after the cap next to it, on either side, is the identity.** -/
theorem cupKernel_capKernel_next (i : Fin n) :
    Nonempty (compose (cupKernel w hn₂ hn i.castSucc) (capKernel w hn hn₂ i.succ) ≅
      identity hn w) ∧
    Nonempty (compose (cupKernel w hn₂ hn i.succ) (capKernel w hn hn₂ i.castSucc) ≅
      identity hn w) :=
  nonempty_cupKernel_conv_capKernel hn hn₂ w i.2

/-- **A cup after its own cap is the sum of two copies of the identity**, one in degree and weight
`1` and one in degree and weight `-1`, as far as the cohomology tells. -/
theorem cupKernel_capKernel_same (i : Fin (n + 1)) :
    Nonempty (cohomology 1 (compose (cupKernel w hn₂ hn i) (capKernel w hn hn₂ i)) ≅
      (GradedRingDiagram.twist _ 1).obj (diagonalSheaf hn 2 w)) ∧
    Nonempty (cohomology (-1) (compose (cupKernel w hn₂ hn i) (capKernel w hn hn₂ i)) ≅
      (GradedRingDiagram.twist _ (-1)).obj (diagonalSheaf hn 2 w)) ∧
    ∀ k, k ≠ 1 → k ≠ -1 →
      IsZero (cohomology k (compose (cupKernel w hn₂ hn i) (capKernel w hn hn₂ i))) := by
  obtain ⟨⟨a⟩, ⟨b⟩, hz⟩ := homology_cupObject_conv_capObject w hn₂ hn i
  let e : compose (cupKernel w hn₂ hn i) (capKernel w hn hn₂ i) ≅
      (shiftTwist _ 0 1).obj (kernelComp (cupObject hn₂ hn 2 w i) (capObject hn₂ hn 2 w i)) :=
    ((kernelConvolution hn hn₂ hn 2 w).mapIso ((shiftTwistZeroIso _).app _).symm).app _ ≪≫
      kernelCompCupCapIso w hn₂ hn i (s := 0) (show (1 : ℤ) + 0 = 1 by omega)
  refine ⟨⟨(DerivedCategory.homologyFunctor _ 1).mapIso e ≪≫
      (homologyShiftTwistIso 0 1 1 1 (by omega)).app _ ≪≫
      (GradedRingDiagram.twist _ 1).mapIso b⟩,
    ⟨(DerivedCategory.homologyFunctor _ (-1)).mapIso e ≪≫
      (homologyShiftTwistIso 0 1 (-1) (-1) (by omega)).app _ ≪≫
      (GradedRingDiagram.twist _ 1).mapIso a ≪≫
      (twistAddIso (show (-2 : ℤ) + 1 = -1 by omega)).app _⟩, fun k h h' => ?_⟩
  exact (isZero_homology_shiftTwist rfl (hz (0 + k) (by omega) (by omega))).of_iso
    ((DerivedCategory.homologyFunctor _ k).mapIso e)

/-- **A shifted cup is right adjoint to its cap**: the functors of `G` and of `F[-1]{1}`, for the
kernels `G` of a cap and `F` of its cup, on bounded complexes of coherent sheaves. -/
theorem exists_adjunction_capKernel (i : Fin (n + 1)) :
    ∃ (G : BoundedCoherentDerived (chartDiagram hn 2 w) ⥤
        BoundedCoherentDerived (chartDiagram hn₂ 2 w))
      (F : BoundedCoherentDerived (chartDiagram hn₂ 2 w) ⥤
        BoundedCoherentDerived (chartDiagram hn 2 w)),
      Nonempty (G ⋙ (isBoundedCoherent _).ι ≅
        (isBoundedCoherent _).ι ⋙ transform (capKernel w hn hn₂ i)) ∧
      Nonempty (F ⋙ (isBoundedCoherent _).ι ≅ (isBoundedCoherent _).ι ⋙
        transform ((GradedRingDiagram.derivedTwist _ 1).obj ((cupKernel w hn₂ hn i)⟦(-1 : ℤ)⟧))) ∧
      Nonempty (G ⊣ F) := by
  obtain ⟨β, γ, h, hC⟩ := exists_distTriang_counitCone w hn₂ hn i
  obtain ⟨adj, -⟩ := exists_adjunction_counit w hn₂ hn i hC
  exact ⟨_, _, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨adj⟩⟩

/-- **The second and the third move**, for crossings of all directions. -/
theorem crossingKernel_reidemeister (x y z o : Bool) (i : Fin n) :
    Nonempty (compose (crossingKernel w hn₂ (crossingType x y o) i.castSucc)
      (crossingKernel w hn₂ (crossingType y x !o) i.castSucc) ≅ identity hn₂ w) ∧
    Nonempty (compose (crossingKernel w hn₂ (crossingType x y o) i.castSucc)
        (compose (crossingKernel w hn₂ (crossingType x z o) i.succ)
          (crossingKernel w hn₂ (crossingType y z o) i.castSucc)) ≅
      compose (crossingKernel w hn₂ (crossingType y z o) i.succ)
        (compose (crossingKernel w hn₂ (crossingType x z o) i.castSucc)
          (crossingKernel w hn₂ (crossingType x y o) i.succ))) :=
  ⟨nonempty_crossingKernel_reidemeisterTwo (by omega) hn₂ _ x y o,
    nonempty_crossingKernel_reidemeisterThree (by omega) hn₂ i i.2 x y z o⟩

/-- **The first move**: a curl on either side, with a crossing of one of the first two types. -/
theorem crossingKernel_curl (l : Fin 4) (hl : l = 0 ∨ l = 1) (i : Fin n) :
    Nonempty (compose (cupKernel w hn₂ hn i.succ)
      (compose (crossingKernel w hn₂ l i.castSucc) (capKernel w hn hn₂ i.succ)) ≅
        identity hn w) ∧
    Nonempty (compose (cupKernel w hn₂ hn i.castSucc)
      (compose (crossingKernel w hn₂ l i.succ) (capKernel w hn hn₂ i.castSucc)) ≅
        identity hn w) :=
  nonempty_crossingKernel_curl hn hn₂ i i.2 l hl

end Relations

/-! ### Tangles -/

/-- **A diagram that does not fit has a zero object as its kernel.** -/
theorem isZero_tangleKernel {N : ℕ} (w : Fin 2 → ℤ) {u v : List Bool} (D : TangleDiagram u v)
    (hv : v.length ≤ N) (hu : u.length ≤ N) (hD : N < D.width) :
    IsZero (tangleKernel w D N hv hu) := by
  obtain ⟨ls, h⟩ := D
  have hw : ∃ l ∈ ls, N < (l.cod Bool.not PEmpty.elim).length := by
    by_contra! hl
    exact hD.not_ge (TangleDiagram.width_le_iff.2 ⟨hu, hl⟩)
  clear hD
  induction ls generalizing u with
  | nil => simp at hw
  | cons l ls ih =>
    obtain ⟨rfl, h₂⟩ := h
    show IsZero (if hb : (l.cod Bool.not PEmpty.elim).length ≤ N then _ else 0)
    split_ifs with hb
    · refine Functor.map_isZero _ (ih hb h₂ ?_)
      obtain ⟨l', hl', hl''⟩ := hw
      obtain rfl | hl' := List.mem_cons.1 hl'
      · exact absurd hb hl''.not_ge
      · exact ⟨l', hl', hl''⟩
    · exact isZero_zero _

/-- **A cap, a cup and a crossing between two more strands** have the elementary kernels at the
second place; the crossing has that of its type. -/
theorem tangleKernel_elementary {N : ℕ} (w : Fin 2 → ℤ) (h₂ : 2 ≤ N) (h₄ : 2 + 2 ≤ N)
    (a b x y o : Bool) :
    Nonempty (tangleKernel w (u := [a, !x, x, b]) (v := [a, b])
      ⟨[([a], Piece.cap x, [b])], rfl, rfl⟩ N h₂ h₄ ≅ capKernel w h₂ h₄ 1) ∧
    Nonempty (tangleKernel w (u := [a, b]) (v := [a, x, !x, b])
      ⟨[([a], Piece.cup x, [b])], rfl, rfl⟩ N h₄ h₂ ≅ cupKernel w h₄ h₂ 1) ∧
    Nonempty (tangleKernel w (u := [a, x, y, b]) (v := [a, y, x, b])
      ⟨[([a], Piece.cross x y o, [b])], rfl, rfl⟩ N h₄ h₄ ≅
        crossingKernel w h₄ (crossingType x y o) 1) := by
  obtain ⟨e₁, e₂, e₃⟩ := TangleDiagram.evaluate_piece
    (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
    (fun _ ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w))
    (fun {_ b _} Q P ha hc =>
      if hb : b ≤ N then
        letI := wordOrder b
        ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
          (Q hb hc)).obj (P ha hb)
      else 0)
    (fun _ i ha ha₂ => capKernel w ha ha₂ i)
    (fun _ i ha₂ ha => cupKernel w ha₂ ha i)
    (fun l a i ha₂ _ => crossingKernel w ha₂ l i) a b x y o
  refine ⟨?_, ?_, ?_⟩
  · rw [show tangleKernel w (u := [a, !x, x, b]) (v := [a, b])
      ⟨[([a], Piece.cap x, [b])], rfl, rfl⟩ N h₂ h₄ = _ from
        (congrFun (congrFun e₁ h₂) h₄).trans (dif_pos h₂)]
    exact nonempty_kernelComp_diagonalSheaf_right h₂ 2 w _ (isBoundedCoherent_capKernel w h₂ h₄ 1)
  · rw [show tangleKernel w (u := [a, b]) (v := [a, x, !x, b])
      ⟨[([a], Piece.cup x, [b])], rfl, rfl⟩ N h₄ h₂ = _ from
        (congrFun (congrFun e₂ h₄) h₂).trans (dif_pos h₄)]
    exact nonempty_kernelComp_diagonalSheaf_right h₄ 2 w _ (isBoundedCoherent_cupKernel w h₄ h₂ 1)
  · rw [show tangleKernel w (u := [a, x, y, b]) (v := [a, y, x, b])
      ⟨[([a], Piece.cross x y o, [b])], rfl, rfl⟩ N h₄ h₄ = _ from
        (congrFun (congrFun e₃ h₄) h₄).trans (dif_pos h₄)]
    exact nonempty_kernelComp_diagonalSheaf_right h₄ 2 w _
      (isBoundedCoherent_crossingKernel w h₄ _ 1)

/-- **A crossing in a composite gets the given kernel of its type**, composed with the diagonal, and
straight strands have the diagonal; with the kernels of `crossingKernel` the composite is the kernel
of the tangle. -/
theorem composedKernel_crossing {N : ℕ} (w : Fin 2 → ℤ) (h : 2 + 2 ≤ N) (a b x y o : Bool)
    (T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
      DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules) :
    composedKernel w T (u := [a, x, y, b]) (v := [a, y, x, b])
        ⟨[([a], Piece.cross x y o, [b])], rfl, rfl⟩ h h =
      compose (T (crossingType x y o) 2 h 1) (identity h w) ∧
    (∀ (u : List Bool) (hu : u.length ≤ N),
      composedKernel w T (u := u) (v := u) ⟨[], rfl⟩ hu hu = identity hu w) ∧
    ∀ (u v : List Bool) (D : TangleDiagram u v) (hv : v.length ≤ N) (hu : u.length ≤ N),
      composedKernel w (fun l _ ha₂ i => crossingKernel w ha₂ l i) D hv hu =
        tangleKernel w D N hv hu :=
  ⟨(congrFun (congrFun (TangleDiagram.evaluate_piece
    (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
    _ _ _ _ _ a b x y o).2.2 h) h).trans (dif_pos h), fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- **A composite is a bounded complex of coherent sheaves if the given kernels are.** -/
theorem composedKernel_isBoundedCoherent {N : ℕ} (w : Fin 2 → ℤ)
    (T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
      DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules)
    (hT : ∀ l a ha₂ i, isBoundedCoherent _ (T l a ha₂ i)) {u v : List Bool}
    (D : TangleDiagram u v) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    isBoundedCoherent _ (composedKernel w T D hv hu) :=
  isBoundedCoherent_composedKernel w hT D hv hu

/-- **Isotopic diagrams have isomorphic kernels**, and the kernel of a composite is the composite
of the kernels. -/
theorem tangleKernel_isotopic_stack {N : ℕ} (w : Fin 2 → ℤ) {u m v : List Bool}
    (T₁ T₂ : TangleDiagram u m) (T : TangleDiagram m v) (hT₁ : T₁.width ≤ N) (hT₂ : T₂.width ≤ N)
    (hT : T.width ≤ N) (hu : u.length ≤ N) (hm : m.length ≤ N) (hv : v.length ≤ N) :
    (T₁.Isotopic T₂ → Nonempty (tangleKernel w T₁ N hm hu ≅ tangleKernel w T₂ N hm hu)) ∧
    Nonempty (tangleKernel w (T₁.stack T) N hv hu ≅
      compose (tangleKernel w T₁ N hm hu) (tangleKernel w T N hv hm)) :=
  ⟨fun h => nonempty_tangleKernel_iso_of_isotopic eventualKernelRelations h hT₁ hT₂ hm hu,
    nonempty_tangleKernel_stack_iso eventualKernelRelations T₁ T hT₁ hT hv hm hu⟩

/-- **The circle is the cup after the cap**, ending with the diagonal. -/
theorem tangleKernel_circle {N : ℕ} (w : Fin 2 → ℤ) (h : 2 ≤ N) :
    tangleKernel w TangleSanity.circle N (Nat.zero_le N) (Nat.zero_le N) =
      compose (cupKernel w (a := 0) h (Nat.zero_le N) 0)
        (compose (capKernel w (a := 0) (Nat.zero_le N) h 0)
          ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf (Nat.zero_le N) 2 w))) := by
  show (if hb : 2 ≤ N then compose (cupKernel w (a := 0) hb (Nat.zero_le N) 0)
      (if hb' : 0 ≤ N then compose (capKernel w (a := 0) hb' hb 0)
        ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hb' 2 w)) else 0) else 0) = _
  rw [dif_pos h, dif_pos (Nat.zero_le N)]

/-- A circle with a curl, whose strand from the lower left passes over when `o` is true. -/
def curledCircle (o : Bool) : TangleDiagram [] [] :=
  ⟨[([], Piece.cup true, []), ([true], Piece.cup true, [false]),
    ([], Piece.cross true true o, [false, false]), ([true], Piece.cap false, [false]),
    ([], Piece.cap false, [])], rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem isotopic_curledCircle (o : Bool) : (curledCircle o).Isotopic TangleSanity.circle :=
  .rel _ _ (.inr ⟨[([], Piece.cup true, [])], [([], Piece.cap false, [])], _, [], [false],
    ⟨true, o, .inl rfl⟩, rfl, rfl⟩)

/-- **The unknot has one dimension in degree and weight `1` and one in degree and weight `-1`**,
also when it is drawn with a curl. -/
theorem finrank_bigradedCohomology_unknot {N : ℕ} (w : Fin 2 → ℤ) (h₂ : 2 ≤ N) (h₄ : 4 ≤ N)
    (o : Bool) (i j : ℤ) :
    Module.finrank ℂ (bigradedCohomology w
      (tangleKernel w TangleSanity.circle N (Nat.zero_le N) (Nat.zero_le N)) i j) =
        (if i = j ∧ (i = 1 ∨ i = -1) then 1 else 0) ∧
    Module.finrank ℂ (bigradedCohomology w
      (tangleKernel w (curledCircle o) N (Nat.zero_le N) (Nat.zero_le N)) i j) =
        if i = j ∧ (i = 1 ∨ i = -1) then 1 else 0 := by
  have hp : Diagram.FlatWord.IsPath 0 [(false, 0), (true, 0)] 0 := by simp [Diagram.FlatWord.IsPath]
  have h := finrank_bigradedCohomology_flatKernel (N := N) w hp (by simp [Fits, h₂])
  have hc : Diagram.FlatWord.numCircles [(false, 0), (true, 0)] = 0 + 1 :=
    (Diagram.FlatWord.numCircles_circle [] [] 0 hp).trans
      (congrArg (· + 1) Diagram.FlatWord.numCircles_nil)
  rw [hc, flatKernel_false w _ (Nat.zero_le N) h₂ Nat.one_pos,
    flatKernel_true w _ (Nat.zero_le N) h₂ Nat.one_pos, flatKernel] at h
  have e : tangleKernel w TangleSanity.circle N (Nat.zero_le N) (Nat.zero_le N) = _ :=
    tangleKernel_circle w h₂
  have hd (g : ℤ × ℤ) : Diagram.FlatWord.shiftCount ((1, 1) : ℤ × ℤ) (-1, -1) 1 g =
      if g.1 = g.2 ∧ (g.1 = 1 ∨ g.1 = -1) then 1 else 0 := by
    rw [Diagram.FlatWord.shiftCount_succ, Diagram.FlatWord.shiftCount_zero,
      Diagram.FlatWord.shiftCount_zero]
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
    split_ifs <;> omega
  refine ⟨?_, ?_⟩
  · rw [e]
    exact (h i j).2.trans (hd (i, j))
  · obtain ⟨f⟩ := nonempty_tangleKernel_iso_of_isotopic (w := w) eventualKernelRelations
      (isotopic_curledCircle o) (N := N) h₄ h₂ (Nat.zero_le N) (Nat.zero_le N)
    exact ((h.of_iso ⟨(e ▸ f).symm⟩) i j).2.trans (hd (i, j))

/-! ### The bigraded space -/

/-- **A copy of the point in degree `m` and weight `k`** has one dimension in that bidegree and
nothing else, for every action of the torus. -/
theorem finrank_bigradedCohomology_shifted (N : ℕ) (d : ℤ) (w : Fin 2 → ℤ) (m k i j : ℤ) :
    Module.finrank ℂ (bigradedCohomology (d := d) w
      (shiftedSheaf (diagonalSheaf (Nat.zero_le N) d w) m k) i j) =
        if i = m ∧ j = k then 1 else 0 := by
  let X := (chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)
  let A : X.Site := ⟨(⟨Finset.univ, Finset.univ_nonempty⟩, ⟨Finset.univ, Finset.univ_nonempty⟩), j⟩
  let ev : X.Modules ⥤ ModuleCat.{0} ℂ := ObjectProperty.ι _ ⋙ (evaluation _ _).obj A
  by_cases hi : i = m
  swap
  · rw [if_neg fun h => hi h.1]
    have := ModuleCat.subsingleton_of_isZero (ev.map_isZero
      (isZero_homology_twist_single (X := X) (diagonalSheaf (Nat.zero_le N) d w) k hi))
    exact Module.finrank_zero_of_subsingleton (M := ev.obj _)
  subst hi
  obtain ⟨e⟩ := nonempty_homology_twist_single_iso (X := X)
    (diagonalSheaf (Nat.zero_le N) d w) k i
  refine (ev.mapIso e).toLinearEquiv.finrank_eq.trans
    ((finrank_diagonalSheaf_point N d w (⟨A.pos, j - k⟩ : X.Site)).2.trans ?_)
  simp [sub_eq_zero]

/-- **The empty diagram has one dimension in degree and weight zero.** -/
theorem finrank_bigradedCohomology_empty (N : ℕ) (w : Fin 2 → ℤ) (i j : ℤ) :
    Module.finrank ℂ (bigradedCohomology w (tangleKernel w (⟨[], rfl⟩ : TangleDiagram [] []) N
      (Nat.zero_le N) (Nat.zero_le N)) i j) = if i = 0 ∧ j = 0 then 1 else 0 :=
  (hasDimensions_flatKernel_nil i j).2.trans (by
    simp [Diagram.FlatWord.shiftCount_zero, Prod.ext_iff])

/-! ### The action and the twists of the source -/

/-- Turn the torus round: from bounded complexes of coherent sheaves for the source's action to
complexes of modules for the weights here. -/
abbrev fromSource {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    FurtherTheory.EquivariantSheaf.BoundedDerived
        ((chartDiagram ha (-2 * 1) ![-2, -2]).prod (chartDiagram hb (-2 * 1) ![-2, -2])) ⥤
      DerivedCategory ((chartDiagram ha 2 ![2, 2]).prod (chartDiagram hb 2 ![2, 2])).Modules :=
  FurtherTheory.EquivariantSheaf.toModules _ ⋙
    (StatementNotions.EquivariantSheaf.chartPairInversion (show -2 * 1 + 2 = (0 : ℤ) by decide)
      (show ![-2, -2] + ![2, 2] = (0 : Fin 2 → ℤ) by decide) ha hb).transport

/-- **The action and the twists of the source**, where the torus acts by `t ^ (-2 j)` on the `j`-th
vector of a block and `{k}` lowers weights by `k`: when the torus is turned round, the kernels of a
cap, a cup, a crossing and a diagram become those for `w = ![2, 2]`. -/
theorem nonempty_source_iso {N a : ℕ} (ha : a ≤ N) (ha₂ : a + 2 ≤ N) (l : Fin 4) (i : Fin (a + 1))
    {u v : List Bool} (D : TangleDiagram u v) (hD : D.width ≤ N) (hv : v.length ≤ N)
    (hu : u.length ≤ N) :
    Nonempty ((fromSource ha ha₂).obj
      (FurtherTheory.TangleKernel.capKernel 1 ![-2, -2] ha ha₂ rfl i) ≅
        capKernel ![2, 2] ha ha₂ i) ∧
    Nonempty ((fromSource ha₂ ha).obj
      (FurtherTheory.TangleKernel.cupKernel 1 ![-2, -2] ha₂ ha rfl i) ≅
        cupKernel ![2, 2] ha₂ ha i) ∧
    Nonempty ((fromSource ha₂ ha₂).obj
      (FurtherTheory.TangleKernel.crossingKernel 1 ![-2, -2] ha₂ ha₂ rfl rfl l i) ≅
        crossingKernel ![2, 2] ha₂ l i) ∧
    Nonempty ((fromSource hv hu).obj
      (FurtherTheory.TangleKernel.tangleKernel 1 ![-2, -2] D hD) ≅
        tangleKernel ![2, 2] D N hv hu) :=
  have hw : ![-2, -2] + ![2, 2] = (0 : Fin 2 → ℤ) := by decide
  ⟨StatementNotions.CautisKamnitzer.isTransport_capFamily _ hw a i ha ha₂,
    StatementNotions.CautisKamnitzer.isTransport_cupFamily _ hw a i ha₂ ha,
    StatementNotions.CautisKamnitzer.isTransport_crossingFamily _ hw l a i ha₂ ha₂,
    StatementNotions.CautisKamnitzer.nonempty_transport_tangleKernel_iso _ hw D hD hv hu⟩

/-- **The space of a link for the source's action and twists**: its part `(i, j)` is the part
`(i, -j)` for `w = ![2, 2]`. -/
theorem nonempty_source_equiv {N : ℕ} (D : TangleDiagram [] []) (hD : D.width ≤ N) (i j : ℤ) :
    Nonempty (FurtherTheory.TangleKernel.cohomology 1 ![-2, -2]
        (FurtherTheory.TangleKernel.tangleKernel 1 ![-2, -2] D hD) i j ≃ₗ[ℂ]
      bigradedCohomology ![2, 2]
        (tangleKernel ![2, 2] D N (Nat.zero_le N) (Nat.zero_le N)) i (-j)) :=
  StatementNotions.CautisKamnitzer.nonempty_cohomology_tangleKernel_equiv _ (by decide) D hD i j

/-! ### Widths -/

/-- Straight strands are as wide as their ends. -/
theorem width_examples :
    TangleDiagram.width (u := []) (v := []) ⟨[], rfl⟩ = 0 ∧
      TangleDiagram.width (u := [true, false]) (v := [true, false]) ⟨[], rfl⟩ = 2 :=
  ⟨rfl, rfl⟩

/-- The circle is two points wide and the trefoil four. -/
theorem width_circle_braidClosure :
    TangleSanity.circle.width = 2 ∧ (TangleSanity.braidClosure true).width = 4 :=
  ⟨rfl, rfl⟩

/-- **The width is the least number that bounds every line**: the lines between the rows of the
sliced diagram, with those of the ends. -/
theorem width_le_iff_lineDirections {u v : List Bool} (D : TangleDiagram u v) (N : ℕ) :
    D.width ≤ N ↔ ∀ l ∈ D.lineDirections, l.length ≤ N := by
  rw [TangleDiagram.width_le_iff, TangleDiagram.lineDirections]
  simp only [List.mem_reverse, List.forall_mem_cons, List.forall_mem_map]

open Diagram.Layered in
/-- A cup is as wide as its top line, a cap as its bottom line, and a zigzag is three points wide
although it is isotopic to a straight strand. -/
theorem width_turning (x : Bool) :
    TangleDiagram.width (u := []) (v := [x, !x]) ⟨[([], Piece.cup x, [])], rfl, rfl⟩ = 2 ∧
      TangleDiagram.width (u := [!x, x]) (v := []) ⟨[([], Piece.cap x, [])], rfl, rfl⟩ = 2 ∧
      TangleDiagram.width (u := [x]) (v := [x])
        ⟨[([], Piece.cup x, [x]), ([x], Piece.cap x, [])], rfl, rfl, rfl⟩ = 3 ∧
      TangleDiagram.width (u := [x]) (v := [x]) ⟨[], rfl⟩ = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The ends of a diagram are no wider than the diagram, and a stack is as wide as the wider of
its two parts.** -/
theorem width_ends_stack {u m v : List Bool} (T : TangleDiagram u m) (T' : TangleDiagram m v) :
    u.length ≤ T.width ∧ m.length ≤ T.width ∧ (T.stack T').width = max T.width T'.width :=
  ⟨T.length_le_width.1, T.length_le_width.2, TangleDiagram.width_stack T T'⟩

end CautisKamnitzer.KernelsSanity

end
