/-
The grading of the category of dotted cobordisms modulo the local relations.
-/
import Canon.BarNatan.DottedKob
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.BarNatan.DottedMatrix
import Canon.Lemmas.BarNatan.DottedRelations
import Canon.Topology.Knot.Khovanov.BarNatan.Grading
import Mathlib.Algebra.DirectSum.Module

/-!
# The grading of the dotted cobordisms modulo the local relations

A dot has degree `-2`: the degree of a dotted cobordism is the degree of its surface minus twice
the number of its dots (`BarNatan.DottedCobordism.degree`).  The degree is additive under
composition, and each of the local relations (a)-(d) relates dotted cobordisms of one degree.
Hence the morphisms of `BarNatan.Cob3Dotl R k` between two smoothings are the direct sum of the
submodules `BarNatan.Cob3Dotl.homDeg R O O' d` spanned by the dotted cobordisms of degree `d`
(`BarNatan.Cob3Dotl.isInternal_homDeg`), the identities have degree `0` and the degrees add up
under composition: `Cob3Dotl R k` is a graded category as `Cob3l k` is.
-/

/-- Independent submodules are independent as additive subgroups. -/
theorem Submodule.iSupIndep_toAddSubgroup {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {p : ι → Submodule R M} (h : iSupIndep p) : iSupIndep fun i => (p i).toAddSubgroup := by
  intro i
  rw [AddSubgroup.disjoint_def]
  intro x hx hx'
  have h1 : (⨆ (j) (_ : j ≠ i), (p j).toAddSubgroup) ≤ (⨆ (j) (_ : j ≠ i), p j).toAddSubgroup :=
    iSup_le fun j => iSup_le fun hj => Submodule.toAddSubgroup_mono (le_iSup₂_of_le j hj le_rfl)
  exact Submodule.disjoint_def.1 (h i) x hx (h1 hx')

/-- Submodules that span the module span it as additive subgroups. -/
theorem Submodule.iSup_toAddSubgroup_eq_top {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {p : ι → Submodule R M} (h : ⨆ i, p i = ⊤) :
    ⨆ i, (p i).toAddSubgroup = ⊤ := by
  refine top_unique fun x _ => ?_
  have hx : x ∈ ⨆ i, p i := h ▸ Submodule.mem_top
  exact Submodule.iSup_induction p (motive := fun x => x ∈ ⨆ i, (p i).toAddSubgroup) hx
    (fun i x hx => AddSubgroup.mem_iSup_of_mem i hx) (zero_mem _) fun _ _ hx hy => add_mem hx hy

namespace BarNatan

open CategoryTheory Finset

variable {k : ℕ}

namespace DottedCobordism

variable {O O' O'' : Smoothing k}

/-- The degree of a dotted cobordism: the degree of the cobordism in which every dot is replaced
by a handle.  A dot, like a handle, lowers the degree by `2`. -/
def degree (C : DottedCobordism O O') : ℤ :=
  (C.weigh 1).degree

/-- The degree of dotted cobordisms is additive under composition. -/
theorem degree_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    (C.comp C').degree = C.degree + C'.degree := by
  unfold degree
  rw [weigh_comp, Cobordism.degree_comp]

/-- A product cobordism has degree `0`. -/
theorem degree_id (O : Smoothing k) : (DottedCobordism.id O).degree = 0 := by
  unfold degree
  rw [weigh_id, Cobordism.degree_id]

/-- A cobordism without dots keeps its degree. -/
theorem degree_ofCobordism (C : Cobordism O O') : (ofCobordism C).degree = C.degree := by
  unfold degree
  rw [weigh_ofCobordism]

/-- A further closed component of genus `g` with `d` dots raises the degree by
`2 - 2 * g - 2 * d`. -/
theorem degree_addClosed (C : DottedCobordism O O') (g d : ℕ) :
    (C.addClosed g d).degree = C.degree + (2 - 2 * (g : ℤ) - 2 * (d : ℤ)) := by
  change ∑ r ∈ univ.image (C.weigh 1).cls, partWeight O O' (r.sup (C.weigh 1).genus) r +
      ((((g, d) ::ₘ C.closed).map fun c : ℕ × ℕ => c.1 + 1 * c.2).map
        fun g : ℕ => 2 - 2 * (g : ℤ)).sum =
    ∑ r ∈ univ.image (C.weigh 1).cls, partWeight O O' (r.sup (C.weigh 1).genus) r +
      ((C.closed.map fun c : ℕ × ℕ => c.1 + 1 * c.2).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum + _
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons]
  push_cast
  ring

/-- The tube between two new loops has degree `0`. -/
theorem degree_neck (O : Smoothing k) : (neck O).degree = 0 := by
  rw [neck, degree_ofCobordism]
  unfold Cobordism.degree
  rw [Cobordism.sum_partWeight_neckOn O univ]
  rfl

/-- A family of disks on `n` new loops, the disk of the loop `j` carrying `d j` dots, has degree
`∑ j, (1 - 2 * d j)`. -/
theorem degree_caps (O : Smoothing k) {n : ℕ} (d : Fin n → ℕ) :
    (caps O d).degree = ∑ j, (1 - 2 * (d j : ℤ)) := by
  unfold degree
  rw [weigh_caps]
  unfold Cobordism.degree
  rw [Cobordism.sum_partWeight_disksOn O _ univ]
  change ∑ j ∈ univ.filter _, _ + 0 = _
  rw [add_zero, filter_true_of_mem fun j _ => mem_univ _]
  refine sum_congr rfl fun j _ => ?_
  rw [one_mul]

/-- The degree of a dotted cobordism is the degree of its surface minus twice the number of its
dots. -/
theorem deg_eq_degree (C : DottedCobordism O O') : C.deg = C.degree := by
  have h : C.toCobordism.deg = C.toCobordism.degree := C.toCobordism.degree_eq_sub.symm
  unfold deg degree totalDots
  rw [degree_weigh, h]
  push_cast
  ring

/-- The degree of dotted cobordisms, every dot having degree `-2`, is additive under
composition. -/
theorem deg_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    (C.comp C').deg = C.deg + C'.deg := by
  rw [deg_eq_degree, deg_eq_degree, deg_eq_degree, degree_comp]

/-- The identity dotted cobordism has degree `0`. -/
theorem deg_id (O : Smoothing k) : (DottedCobordism.id O).deg = 0 := by
  rw [deg_eq_degree, degree_id]

/-- A cobordism regarded as a dotted cobordism without dots keeps its degree. -/
theorem deg_ofCobordism (C : Cobordism O O') : (ofCobordism C).deg = C.deg := by
  rw [deg_eq_degree, degree_ofCobordism]
  exact C.degree_eq_sub

/-- A further closed component of genus `g` with `d` dots raises the degree by
`2 - 2 * g - 2 * d`: a sphere has degree `2`, a sphere with one dot and a torus have degree `0`,
and every dot lowers the degree by `2`. -/
theorem deg_addClosed (C : DottedCobordism O O') (g d : ℕ) :
    (C.addClosed g d).deg = C.deg + (2 - 2 * (g : ℤ) - 2 * (d : ℤ)) := by
  rw [deg_eq_degree, deg_eq_degree, degree_addClosed]

/-- A family of disks on `n` new loops has degree `∑ j, (1 - 2 * d j)`: a disk without dots has
degree `1` and a disk with one dot has degree `-1`. -/
theorem deg_caps (O : Smoothing k) {n : ℕ} (d : Fin n → ℕ) :
    (caps O d).deg = ∑ j, (1 - 2 * (d j : ℤ)) := by
  rw [deg_eq_degree, degree_caps]

end DottedCobordism

/-! ### Homogeneous formal combinations -/

namespace Cob3Dot

variable (R : Type) [CommRing R] {O O' O'' : Smoothing k}

/-- To prove a property of all formal combinations of dotted cobordisms between two smoothings,
it suffices to prove it for zero, for the dotted cobordisms, for sums and for multiples. -/
theorem hom_induction {P : (Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') → Prop} (zero : P 0)
    (freeMk : ∀ C : DottedCobordism O O', P (Cob3Dot.freeMk R C))
    (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (r : R) f, P f → P (r • f))
    (f : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') : P f := by
  have key : ∀ c : DottedCobordism O O' →₀ R, P c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => exact zero
    | add f g hf hg => exact add f g hf hg
    | single C r =>
      have h1 : (Finsupp.single C r : DottedCobordism O O' →₀ R) =
          r • Finsupp.single C (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1]
      exact smul r _ (freeMk C)
  exact key f

/-- The formal `R`-linear combinations of dotted cobordisms of degree `d`. -/
noncomputable def homogeneous (O O' : Smoothing k) (d : ℤ) :
    Submodule R (Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') :=
  Submodule.span R {x | ∃ C : DottedCobordism O O', C.degree = d ∧ x = Cob3Dot.freeMk R C}

/-- A dotted cobordism is homogeneous of its degree. -/
theorem freeMk_mem_homogeneous (C : DottedCobordism O O') :
    Cob3Dot.freeMk R C ∈ homogeneous R O O' C.degree :=
  Submodule.subset_span ⟨C, rfl, rfl⟩

/-- The composite of two dotted cobordisms in the linear envelope. -/
theorem freeMk_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    Cob3Dot.freeMk R C ≫ Cob3Dot.freeMk R C' = Cob3Dot.freeMk R (C.comp C') :=
  ((Free.embedding R (Cob3Dot k)).map_comp _ _).symm

/-- The composite of homogeneous formal combinations is homogeneous, and the degrees add up. -/
theorem comp_mem_homogeneous {d d' : ℤ} {f : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'}
    {g : Cob3Dot.freeOf R O' ⟶ Cob3Dot.freeOf R O''} (hf : f ∈ homogeneous R O O' d)
    (hg : g ∈ homogeneous R O' O'' d') : f ≫ g ∈ homogeneous R O O'' (d + d') := by
  refine Submodule.span_induction (p := fun f _ => f ≫ g ∈ homogeneous R O O'' (d + d'))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨C, hC, rfl⟩
    refine Submodule.span_induction
      (p := fun g _ => Cob3Dot.freeMk R C ≫ g ∈ homogeneous R O O'' (d + d')) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨C', hC', rfl⟩
      rw [freeMk_comp, ← hC, ← hC', ← DottedCobordism.degree_comp]
      exact freeMk_mem_homogeneous R _
    · rw [Limits.comp_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [Preadditive.comp_add]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Linear.comp_smul]
      exact Submodule.smul_mem _ r hx
  · rw [Limits.zero_comp]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [Preadditive.add_comp]
    exact add_mem hx hy
  · intro r x _ hx
    rw [Linear.smul_comp]
    exact Submodule.smul_mem _ r hx

/-- The formal combinations that the local relations set to zero are homogeneous. -/
theorem exists_mem_homogeneous_of_mem_dottedGen {x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'}
    (hx : x ∈ dottedGen R O O') : ∃ d, x ∈ homogeneous R O O' d := by
  rcases hx with ⟨C, -, rfl⟩ | ⟨C, rfl⟩ | ⟨C, -, rfl⟩ | ⟨D, rfl⟩
  · exact ⟨_, freeMk_mem_homogeneous R C⟩
  · refine ⟨C.degree, sub_mem ?_ (freeMk_mem_homogeneous R C)⟩
    have h := freeMk_mem_homogeneous R (C.addClosed 0 1)
    rw [DottedCobordism.degree_addClosed] at h
    simpa using h
  · exact ⟨_, freeMk_mem_homogeneous R C⟩
  · refine ⟨D.degree, sub_mem (sub_mem ?_ ?_) ?_⟩
    · have h := freeMk_mem_homogeneous R ((DottedCobordism.neck O).comp D)
      rwa [DottedCobordism.degree_comp, DottedCobordism.degree_neck, zero_add] at h
    · have h := freeMk_mem_homogeneous R ((DottedCobordism.caps O ![1, 0]).comp D)
      rw [DottedCobordism.degree_comp, DottedCobordism.degree_caps] at h
      simpa using h
    · have h := freeMk_mem_homogeneous R ((DottedCobordism.caps O ![0, 1]).comp D)
      rw [DottedCobordism.degree_comp, DottedCobordism.degree_caps] at h
      simpa using h

/-! ### The homogeneous parts -/

/-- The part of degree `d` of a formal combination of dotted cobordisms: the dotted cobordisms
of degree `d` with their coefficients. -/
noncomputable def degPart (d : ℤ) (f : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') :
    Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O' :=
  (Finsupp.filter (fun C : DottedCobordism O O' => C.degree = d)
    (f : DottedCobordism O O' →₀ R) : DottedCobordism O O' →₀ R)

/-- The part of degree `d` of zero is zero. -/
theorem degPart_zero (d : ℤ) :
    degPart R d (0 : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') = 0 :=
  Finsupp.filter_zero (fun C : DottedCobordism O O' => C.degree = d)

/-- Taking the part of degree `d` is additive. -/
theorem degPart_add (d : ℤ) (f g : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') :
    degPart R d (f + g) = degPart R d f + degPart R d g :=
  Finsupp.filter_add (p := fun C : DottedCobordism O O' => C.degree = d)
    (v := (f : DottedCobordism O O' →₀ R)) (v' := (g : DottedCobordism O O' →₀ R))

/-- Taking the part of degree `d` commutes with negation. -/
theorem degPart_neg (d : ℤ) (f : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') :
    degPart R d (-f) = -degPart R d f :=
  Finsupp.filter_neg (fun C : DottedCobordism O O' => C.degree = d)
    (f : DottedCobordism O O' →₀ R)

/-- Taking the part of degree `d` commutes with the multiplication by scalars. -/
theorem degPart_smul (d : ℤ) (r : R) (f : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') :
    degPart R d (r • f) = r • degPart R d f :=
  Finsupp.filter_smul (p := fun C : DottedCobordism O O' => C.degree = d) (b := r)
    (v := (f : DottedCobordism O O' →₀ R))

/-- The part of degree `d` of a dotted cobordism of degree `d` is the dotted cobordism. -/
theorem degPart_freeMk_of_eq {d : ℤ} {C : DottedCobordism O O'} (h : C.degree = d) :
    degPart R d (Cob3Dot.freeMk R C) = Cob3Dot.freeMk R C :=
  Finsupp.filter_single_of_pos (fun C : DottedCobordism O O' => C.degree = d) (b := (1 : R)) h

/-- The part of degree `d` of a dotted cobordism of another degree is zero. -/
theorem degPart_freeMk_of_ne {d : ℤ} {C : DottedCobordism O O'} (h : C.degree ≠ d) :
    degPart R d (Cob3Dot.freeMk R C) = 0 :=
  Finsupp.filter_single_of_neg (fun C : DottedCobordism O O' => C.degree = d) (b := (1 : R)) h

/-- A homogeneous formal combination of degree `d` is its own part of degree `d`. -/
theorem degPart_of_mem {d : ℤ} {f : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'}
    (hf : f ∈ homogeneous R O O' d) : degPart R d f = f := by
  refine Submodule.span_induction (p := fun f _ => degPart R d f = f) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨C, hC, rfl⟩
    exact degPart_freeMk_of_eq R hC
  · exact degPart_zero R d
  · intro x y _ _ hx hy
    rw [degPart_add, hx, hy]
  · intro r x _ hx
    rw [degPart_smul, hx]

/-- A homogeneous formal combination of degree `e` has no part of another degree `d`. -/
theorem degPart_of_mem_of_ne {d e : ℤ} (hde : e ≠ d)
    {f : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'} (hf : f ∈ homogeneous R O O' e) :
    degPart R d f = 0 := by
  refine Submodule.span_induction (p := fun f _ => degPart R d f = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨C, hC, rfl⟩
    exact degPart_freeMk_of_ne R (hC.trans_ne hde)
  · exact degPart_zero R d
  · intro x y _ _ hx hy
    rw [degPart_add, hx, hy, add_zero]
  · intro r x _ hx
    rw [degPart_smul, hx, smul_zero]

/-! ### The local relations are homogeneous -/

/-- The part of degree `d` of a composite `a ≫ x ≫ b`, with `x` one of the formal combinations
that the local relations set to zero, vanishes modulo the local relations. -/
theorem dottedRel_degPart_comp (d : ℤ) {P Q : Smoothing k}
    {x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'} (hx : x ∈ dottedGen R O O')
    (a : Cob3Dot.freeOf R P ⟶ Cob3Dot.freeOf R O) (b : Cob3Dot.freeOf R O' ⟶ Cob3Dot.freeOf R Q) :
    dottedRel R k (degPart R d (a ≫ x ≫ b)) 0 := by
  obtain ⟨e, he⟩ := exists_mem_homogeneous_of_mem_dottedGen R hx
  have hrefl : dottedRel R k (0 : Cob3Dot.freeOf R P ⟶ Cob3Dot.freeOf R Q) 0 :=
    (dottedRel.instCongruence R).equivalence.refl 0
  refine hom_induction R (P := fun a => dottedRel R k (degPart R d (a ≫ x ≫ b)) 0) ?_ ?_ ?_ ?_ a
  · rw [Limits.zero_comp, degPart_zero]
    exact hrefl
  · intro A
    refine hom_induction R
      (P := fun b => dottedRel R k (degPart R d (Cob3Dot.freeMk R A ≫ x ≫ b)) 0) ?_ ?_ ?_ ?_ b
    · rw [Limits.comp_zero, Limits.comp_zero, degPart_zero]
      exact hrefl
    · intro B
      have hy := comp_mem_homogeneous R (freeMk_mem_homogeneous R A)
        (comp_mem_homogeneous R he (freeMk_mem_homogeneous R B))
      by_cases hd : A.degree + (e + B.degree) = d
      · rw [degPart_of_mem R (hd ▸ hy)]
        refine AddSubgroup.subset_closure ⟨O, O', Cob3Dot.freeMk R A, x, Cob3Dot.freeMk R B, hx, ?_⟩
        rw [sub_zero]
      · rw [degPart_of_mem_of_ne R hd hy]
        exact hrefl
    · intro f g hf hg
      rw [Preadditive.comp_add, Preadditive.comp_add, degPart_add]
      have h := dottedRel_add R _ _ _ _ hf hg
      rwa [add_zero] at h
    · intro r f hf
      rw [Linear.comp_smul, Linear.comp_smul, degPart_smul]
      have h := dottedRel_smul R r _ _ hf
      rwa [smul_zero] at h
  · intro f g hf hg
    rw [Preadditive.add_comp, degPart_add]
    have h := dottedRel_add R _ _ _ _ hf hg
    rwa [add_zero] at h
  · intro r f hf
    rw [Linear.smul_comp, degPart_smul]
    have h := dottedRel_smul R r _ _ hf
    rwa [smul_zero] at h

/-- **The local relations are homogeneous.**  If two formal combinations of dotted cobordisms
are equal modulo the local relations, so are their parts of degree `d`. -/
theorem dottedRel_degPart (d : ℤ) {P Q : Smoothing k}
    {f g : Cob3Dot.freeOf R P ⟶ Cob3Dot.freeOf R Q} (h : dottedRel R k f g) :
    dottedRel R k (degPart R d f) (degPart R d g) := by
  have hsub : degPart R d f - degPart R d g = degPart R d (f - g) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, degPart_add, degPart_neg]
  change degPart R d f - degPart R d g ∈ AddSubgroup.closure _
  rw [hsub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => degPart R d y ∈ AddSubgroup.closure {y : Cob3Dot.freeOf R P ⟶
      Cob3Dot.freeOf R Q | ∃ (O O' : Smoothing k) (a : Cob3Dot.freeOf R P ⟶ Cob3Dot.freeOf R O)
      (x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') (b : Cob3Dot.freeOf R O' ⟶
      Cob3Dot.freeOf R Q), x ∈ dottedGen R O O' ∧ y = a ≫ x ≫ b}) ?_ ?_ ?_ ?_ h
  · rintro y ⟨O, O', a, x, b, hx, rfl⟩
    have h1 := dottedRel_degPart_comp R d hx a b
    change _ - 0 ∈ AddSubgroup.closure _ at h1
    rwa [sub_zero] at h1
  · rw [degPart_zero]
    exact zero_mem _
  · intro y z _ _ hy hz
    rw [degPart_add]
    exact add_mem hy hz
  · intro y _ hy
    rw [degPart_neg]
    exact neg_mem hy

end Cob3Dot

/-! ### The grading of the quotient -/

namespace Cob3Dotl

variable (R : Type) [CommRing R] {O O' O'' : Smoothing k}

/-- The morphisms of `Cob3Dotl R k` from `O` to `O'` that are homogeneous of degree `d`: the
`R`-linear combinations of the dotted cobordisms of degree `d`. -/
noncomputable def homDeg (O O' : Smoothing k) (d : ℤ) :
    Submodule R (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :=
  Submodule.span R {f | ∃ C : DottedCobordism O O', C.degree = d ∧ f = Cob3Dotl.homMk R C}

/-- A dotted cobordism is homogeneous of its degree. -/
theorem homMk_mem_homDeg (C : DottedCobordism O O') :
    Cob3Dotl.homMk R C ∈ homDeg R O O' C.degree :=
  Submodule.subset_span ⟨C, rfl, rfl⟩

/-- The identity of a smoothing is homogeneous of degree `0`. -/
theorem id_mem_homDeg (O : Smoothing k) : 𝟙 (Cob3Dotl.of R O) ∈ homDeg R O O 0 := by
  have h := homMk_mem_homDeg R (DottedCobordism.id O)
  rwa [Cob3Dotl.homMk_id, DottedCobordism.degree_id] at h

/-- The composite of two homogeneous morphisms is homogeneous, and the degrees add up. -/
theorem comp_mem_homDeg {d d' : ℤ} {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'}
    {g : Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O''} (hf : f ∈ homDeg R O O' d)
    (hg : g ∈ homDeg R O' O'' d') : f ≫ g ∈ homDeg R O O'' (d + d') := by
  refine Submodule.span_induction (p := fun f _ => f ≫ g ∈ homDeg R O O'' (d + d'))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨C, hC, rfl⟩
    refine Submodule.span_induction
      (p := fun g _ => Cob3Dotl.homMk R C ≫ g ∈ homDeg R O O'' (d + d')) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨C', hC', rfl⟩
      rw [Cob3Dotl.homMk_comp, ← hC, ← hC', ← DottedCobordism.degree_comp]
      exact homMk_mem_homDeg R _
    · rw [Limits.comp_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [Preadditive.comp_add]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Linear.comp_smul]
      exact Submodule.smul_mem _ r hx
  · rw [Limits.zero_comp]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [Preadditive.add_comp]
    exact add_mem hx hy
  · intro r x _ hx
    rw [Linear.smul_comp]
    exact Submodule.smul_mem _ r hx

/-- The homogeneous morphisms span all the morphisms. -/
theorem iSup_homDeg (O O' : Smoothing k) : ⨆ d, homDeg R O O' d = ⊤ := by
  refine top_unique fun f _ => ?_
  refine hom_induction R (zero_mem _) (fun C => ?_) (fun _ _ hf hg => add_mem hf hg)
    (fun r _ hf => Submodule.smul_mem _ r hf) f
  exact Submodule.mem_iSup_of_mem C.degree (homMk_mem_homDeg R C)

/-- A homogeneous morphism of degree `d` is the class of a homogeneous formal combination of
dotted cobordisms of degree `d`. -/
theorem exists_map_eq_of_mem_homDeg {d : ℤ} {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'}
    (hf : f ∈ homDeg R O O' d) : ∃ c ∈ Cob3Dot.homogeneous R O O' d,
      (CategoryTheory.Quotient.functor (dottedRel R k)).map c = f := by
  refine Submodule.span_induction (p := fun f _ => ∃ c ∈ Cob3Dot.homogeneous R O O' d,
    (CategoryTheory.Quotient.functor (dottedRel R k)).map c = f) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨Cob3Dot.freeMk R C, hC ▸ Cob3Dot.freeMk_mem_homogeneous R C, rfl⟩
  · exact ⟨0, zero_mem _, (CategoryTheory.Quotient.functor (dottedRel R k)).map_zero _ _⟩
  · rintro x y _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', add_mem hc hc', (CategoryTheory.Quotient.functor (dottedRel R k)).map_add⟩
  · rintro r x _ ⟨c, hc, rfl⟩
    exact ⟨r • c, Submodule.smul_mem _ r hc, map_smul R r c⟩

/-- The homogeneous morphisms of distinct degrees are independent: a homogeneous morphism of
degree `d` that is a sum of homogeneous morphisms of other degrees is zero. -/
theorem iSupIndep_homDeg (O O' : Smoothing k) : iSupIndep (homDeg R O O') := by
  intro d
  rw [Submodule.disjoint_def]
  intro f hf hf'
  obtain ⟨c, hc, rfl⟩ := exists_map_eq_of_mem_homDeg R hf
  obtain ⟨c', hc', hcc'⟩ : ∃ c' : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O',
      Cob3Dot.degPart R d c' = 0 ∧ (CategoryTheory.Quotient.functor (dottedRel R k)).map c' =
        (CategoryTheory.Quotient.functor (dottedRel R k)).map c := by
    refine Submodule.iSup_induction (fun e => ⨆ (_ : e ≠ d), homDeg R O O' e)
      (motive := fun f => ∃ c' : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O',
        Cob3Dot.degPart R d c' = 0 ∧ (CategoryTheory.Quotient.functor (dottedRel R k)).map c' = f)
      hf' ?_ ?_ ?_
    · intro e x hx
      by_cases he : e = d
      · rw [iSup_neg (fun h => h he), Submodule.mem_bot] at hx
        exact ⟨0, Cob3Dot.degPart_zero R d,
          ((CategoryTheory.Quotient.functor (dottedRel R k)).map_zero _ _).trans hx.symm⟩
      · rw [iSup_pos he] at hx
        obtain ⟨c', hc', rfl⟩ := exists_map_eq_of_mem_homDeg R hx
        exact ⟨c', Cob3Dot.degPart_of_mem_of_ne R he hc', rfl⟩
    · exact ⟨0, Cob3Dot.degPart_zero R d,
        (CategoryTheory.Quotient.functor (dottedRel R k)).map_zero _ _⟩
    · rintro x y ⟨c₁, h₁, rfl⟩ ⟨c₂, h₂, rfl⟩
      exact ⟨c₁ + c₂, by rw [Cob3Dot.degPart_add, h₁, h₂, add_zero],
        (CategoryTheory.Quotient.functor (dottedRel R k)).map_add⟩
  have h1 : dottedRel R k c c' :=
    (CategoryTheory.Quotient.functor_map_eq_iff (dottedRel R k) c c').1 hcc'.symm
  have h2 := Cob3Dot.dottedRel_degPart R d h1
  rw [Cob3Dot.degPart_of_mem R hc, hc'] at h2
  exact ((CategoryTheory.Quotient.functor_map_eq_iff (dottedRel R k) c 0).2 h2).trans
    ((CategoryTheory.Quotient.functor (dottedRel R k)).map_zero _ _)

/-- **The category of dotted cobordisms modulo the local relations is graded.**  The module of
the morphisms of `Cob3Dotl R k` between two smoothings is the direct sum of its submodules of
the homogeneous morphisms of the various degrees. -/
theorem isInternal_homDeg (O O' : Smoothing k) : DirectSum.IsInternal (homDeg R O O') :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_homDeg R O O')
    (iSup_homDeg R O O')

/-- The grading of `Cob3Dotl R k`: the morphisms of degree `d` between two smoothings are the
combinations of the dotted cobordisms of degree `d`. -/
noncomputable def homGrading (k : ℕ) : HomGrading (Cob3Dotl R k) where
  homDeg X Y d :=
    (homDeg R (Cob3Dotl.smoothing R X) (Cob3Dotl.smoothing R Y) d).toAddSubgroup
  iSupIndep_homDeg _ _ := Submodule.iSupIndep_toAddSubgroup (iSupIndep_homDeg R _ _)
  iSup_homDeg _ _ := Submodule.iSup_toAddSubgroup_eq_top (iSup_homDeg R _ _)
  comp_mem hf hg := comp_mem_homDeg R hf hg
  id_mem _ := id_mem_homDeg R _

/-- In the grading of `Cob3Dotl R k`, a dotted cobordism is homogeneous of its degree, a dot
having degree `-2`. -/
theorem homMk_mem_homGrading (C : DottedCobordism O O') :
    Cob3Dotl.homMk R C ∈ (homGrading R k).homDeg _ _ C.deg := by
  rw [DottedCobordism.deg_eq_degree]
  exact homMk_mem_homDeg R C

/-- In the grading of `Cob3Dotl R k`, the class of a cobordism without dots is homogeneous of the
degree that the cobordism has in `Cob3 k`. -/
theorem toDotl_map_mem_homGrading (C : Cobordism O O') :
    (Cob3.toDotl R k).map (X := O) (Y := O') C ∈ (homGrading R k).homDeg _ _ C.deg := by
  have h : (Cob3.toDotl R k).map (X := O) (Y := O') C =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) := rfl
  rw [h, ← DottedCobordism.deg_ofCobordism]
  exact homMk_mem_homGrading R _

end Cob3Dotl

end BarNatan
