import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Canon.DerivedGeometry.DG.RestrictScalars
import Mathlib.Data.Finsupp.Basic
import Mathlib.Order.RelClasses

/-!
# Restricting semifree modules along a free triangular extension of algebras

Let `φ : A → B` be a map of dg algebras such that `B` is free over `A` on homogeneous elements
whose differentials only involve elements of lower rank.  Then a semifree module over `B` is,
over `A`, semifree on the products of its generators with these elements.  For `B = A ⊗ Ω(Δⁿ)`
this gives the path objects of semifree modules.

## Main definitions and results

* `DerivedGeometry.TriangularBasis φ`: the elements.
* `DerivedGeometry.TriangularBasis.restrict T M`: the semifree module over `A`.
* `DerivedGeometry.TriangularBasis.unfold T M`: its comparison with the restriction of scalars,
  bijective in each degree.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

/-- Homogeneous elements of the target of `φ` that form a basis over the source and whose
differentials involve only elements of lower rank. -/
structure TriangularBasis (φ : A ⟶ B) where
  /-- The index of an element. -/
  index : Type u
  /-- The degree of an element. -/
  degree : index → ℤ
  /-- The rank of an element. -/
  rank : index → ℕ
  /-- The elements. -/
  elem : index → B.carrier
  /-- Their degrees. -/
  elem_mem : ∀ b, elem b ∈ B.deg (degree b)
  /-- Every element is one combination of them. -/
  bijective : Function.Bijective fun x : index →₀ A.carrier =>
    x.sum fun b a => φ.toAlgHom a * elem b
  /-- The differential lowers ranks. -/
  d_elem : ∀ b, ∃ x : index →₀ A.carrier,
    (x.sum fun b' a => φ.toAlgHom a * elem b') = B.d (elem b) ∧
      ∀ b', x b' ≠ 0 → rank b' < rank b

namespace TriangularBasis

variable {φ : A ⟶ B} (T : TriangularBasis φ) (M : SemifreeModule B)

/-- The combination with given coefficients. -/
noncomputable def combine : (T.index →₀ A.carrier) →+ B.carrier :=
  Finsupp.liftAddHom fun b => (AddMonoidHom.mulRight (T.elem b)).comp
    φ.toAlgHom.toRingHom.toAddMonoidHom

/-- A combination, as a sum. -/
theorem combine_apply (x : T.index →₀ A.carrier) :
    T.combine x = x.sum fun b a => φ.toAlgHom a * T.elem b :=
  Finsupp.liftAddHom_apply _ _

/-- The combination is bijective. -/
theorem combine_bijective : Function.Bijective T.combine := by
  convert T.bijective using 1
  exact funext T.combine_apply

/-- The combination of one coefficient. -/
theorem combine_single (b : T.index) (a : A.carrier) :
    T.combine (Finsupp.single b a) = φ.toAlgHom a * T.elem b :=
  Finsupp.liftAddHom_apply_single _ b a

/-- A homogeneous combination has homogeneous coefficients. -/
theorem coeff_mem {n : ℤ} {x : T.index →₀ A.carrier} (hx : T.combine x ∈ B.deg n) (b : T.index) :
    x b ∈ A.deg (n - T.degree b) := by
  classical
  let part : (T.index →₀ A.carrier) →+ (T.index →₀ A.carrier) := Finsupp.liftAddHom fun b =>
    (Finsupp.singleAddHom b).comp
      ((GradedRing.proj A.deg (n - T.degree b)))
  have key : ∀ y, T.combine (part y) = GradedRing.proj B.deg n (T.combine y) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | single b a =>
      rw [Finsupp.liftAddHom_apply_single]
      simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, combine_single]
      induction a using DirectSum.Decomposition.inductionOn A.deg with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, add_mul, ha, ha']
      | @homogeneous m a =>
        have hm : φ.toAlgHom (a : A.carrier) * T.elem b ∈ B.deg (m + T.degree b) :=
          SetLike.mul_mem_graded (φ.map_mem a.2) (T.elem_mem b)
        rw [GradedRing.proj_apply, GradedRing.proj_apply]
        by_cases h : m = n - T.degree b
        · subst h
          rw [sub_add_cancel] at hm
          rw [decompose_of_mem_same _ a.2, decompose_of_mem_same _ hm]
        · rw [decompose_of_mem_ne _ a.2 h, map_zero, zero_mul,
            decompose_of_mem_ne _ hm (fun e => h (by omega))]
  have hpx : part x = x := T.combine_bijective.1 (by
    rw [key, GradedRing.proj_apply, decompose_of_mem_same _ hx])
  have hb : part x b = GradedRing.proj A.deg (n - T.degree b) (x b) := by
    rw [Finsupp.liftAddHom_apply, Finsupp.sum_apply]
    refine (Finsupp.sum_eq_single b (fun c _ hc => ?_) fun _ => by simp).trans
      Finsupp.single_eq_same
    exact Finsupp.single_eq_of_ne hc.symm
  rw [← hpx, hb, GradedRing.proj_apply]
  exact SetLike.coe_mem _

/-- The element of `B ⊗ M` given by a generator and an element of the basis. -/
noncomputable abbrev value (p : M.basis × T.index) : (M.toDGModule.restrictScalars φ).carrier :=
  show M.basis →₀ B.carrier from Finsupp.single p.1 (T.elem p.2)

/-- The comparison of coefficients. -/
noncomputable abbrev unfoldLinear :
    (M.basis × T.index →₀ A.carrier) →ₗ[A.carrier] (M.toDGModule.restrictScalars φ).carrier :=
  Finsupp.linearCombination A.carrier (T.value M)

/-- The coefficient of the comparison at one generator. -/
theorem unfoldLinear_apply (x : M.basis × T.index →₀ A.carrier) (i : M.basis) :
    (show M.basis →₀ B.carrier from T.unfoldLinear M x) i = T.combine (x.curry i) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, show Finsupp.curry (0 : M.basis × T.index →₀ A.carrier) = 0 from Finsupp.ext fun _ => Finsupp.ext fun _ => rfl]
    exact (map_zero T.combine).symm
  | add x y hx hy =>
    rw [map_add, show (x + y).curry = x.curry + y.curry from by ext; simp]
    exact (congrArg₂ (· + ·) hx hy).trans (map_add T.combine _ _).symm
  | single p a =>
    obtain ⟨j, b⟩ := p
    rw [Finsupp.linearCombination_single]
    change (φ.toAlgHom a • (Finsupp.single j (T.elem b) : M.basis →₀ B.carrier)) i = _
    rw [Finsupp.smul_single, smul_eq_mul, Finsupp.curry_single]
    by_cases h : i = j
    · subst h
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, combine_single]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h, map_zero]

/-- The comparison of coefficients is bijective. -/
theorem unfoldLinear_bijective : Function.Bijective (T.unfoldLinear M) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Finsupp.ext fun p => ?_, fun y => ?_⟩
  · have h := congrArg (fun z => (show M.basis →₀ B.carrier from z) p.1) hx
    rw [T.unfoldLinear_apply M] at h
    have h' : x.curry p.1 = 0 := T.combine_bijective.1 (h.trans (map_zero T.combine).symm)
    exact (Finsupp.curry_apply x p.1 p.2).symm.trans (DFunLike.congr_fun h' p.2)
  · change ∃ x, T.unfoldLinear M x = y
    induction (show M.basis →₀ B.carrier from y) using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
    | single i c =>
      obtain ⟨x, rfl⟩ := T.combine_bijective.2 c
      induction x using Finsupp.induction_linear with
      | zero => exact ⟨0, by rw [map_zero, map_zero, Finsupp.single_zero]; rfl⟩
      | add x x' hx hx' =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hx'
        exact ⟨a + b, by rw [map_add, map_add, Finsupp.single_add, ha, hb]; rfl⟩
      | single b a =>
        refine ⟨Finsupp.single (i, b) a, ?_⟩
        rw [Finsupp.linearCombination_single, combine_single]
        change φ.toAlgHom a • (Finsupp.single i (T.elem b) : M.basis →₀ B.carrier) = _
        rw [Finsupp.smul_single, smul_eq_mul]

/-- The differential of the restriction on generators. -/
noncomputable def differential (p : M.basis × T.index) : M.basis × T.index →₀ A.carrier :=
  Classical.choose ((T.unfoldLinear_bijective M).2
    ((M.toDGModule.restrictScalars φ).d (T.value M p)))

/-- The differential of the restriction unfolds to that of the module. -/
theorem unfold_differential (p : M.basis × T.index) :
    T.unfoldLinear M (T.differential M p) = (M.toDGModule.restrictScalars φ).d (T.value M p) :=
  Classical.choose_spec ((T.unfoldLinear_bijective M).2
    ((M.toDGModule.restrictScalars φ).d (T.value M p)))

/-- The element of a generator and a basis element is homogeneous. -/
theorem value_mem (p : M.basis × T.index) :
    T.value M p ∈ (M.toDGModule.restrictScalars φ).deg (M.degree p.1 + T.degree p.2) :=
  M.single_mem (T.elem_mem p.2) (add_comm _ _)

/-- Homogeneous elements unfold from combinations with homogeneous coefficients. -/
theorem unfold_coeff_mem {n : ℤ} {x : M.basis × T.index →₀ A.carrier}
    (hx : T.unfoldLinear M x ∈ (M.toDGModule.restrictScalars φ).deg n) (p : M.basis × T.index) :
    x p ∈ A.deg (n - (M.degree p.1 + T.degree p.2)) := by
  have h : T.combine (x.curry p.1) ∈ B.deg (n - M.degree p.1) :=
    T.unfoldLinear_apply M x p.1 ▸ hx p.1
  have h' := T.coeff_mem h p.2
  rw [Finsupp.curry_apply] at h'
  rwa [← sub_sub]

/-- Generators in a differential have a lower rank, first in the module and then in the basis. -/
theorem differential_rank {p q : M.basis × T.index} (h : T.differential M p q ≠ 0) :
    M.rank q.1 < M.rank p.1 ∨ M.rank q.1 = M.rank p.1 ∧ T.rank q.2 < T.rank p.2 := by
  classical
  by_contra hne
  have hi := congrArg (fun z => (show M.basis →₀ B.carrier from z) q.1)
    (T.unfold_differential M p)
  rw [T.unfoldLinear_apply M] at hi
  change _ = SemifreeModule.extendD B M.differential (Finsupp.single p.1 (T.elem p.2)) q.1 at hi
  rw [SemifreeModule.extendD_single, Finsupp.add_apply, Finsupp.smul_apply] at hi
  have hδ : M.differential p.1 q.1 = 0 := by
    by_contra hc
    exact hne (Or.inl (M.rank_lt _ _ hc))
  rw [hδ, smul_zero, add_zero] at hi
  by_cases hq : q.1 = p.1
  · obtain ⟨w, hw, hr⟩ := T.d_elem p.2
    rw [hq, Finsupp.single_eq_same, ← hw, ← T.combine_apply] at hi
    have := DFunLike.congr_fun (T.combine_bijective.1 hi) q.2
    rw [Finsupp.curry_apply] at this
    refine h ?_
    rw [show q = (p.1, q.2) from Prod.ext hq rfl, this]
    by_contra hc
    exact hne (Or.inr ⟨congrArg M.rank hq, hr _ hc⟩)
  · rw [Finsupp.single_eq_of_ne hq, ← map_zero T.combine] at hi
    have := DFunLike.congr_fun (T.combine_bijective.1 hi) q.2
    rw [Finsupp.curry_apply] at this
    exact h this

/-- The comparison commutes with the differentials. -/
theorem unfold_extendD (x : M.basis × T.index →₀ A.carrier) :
    T.unfoldLinear M (SemifreeModule.extendD A (T.differential M) x) =
      (M.toDGModule.restrictScalars φ).d (T.unfoldLinear M x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p a =>
    rw [SemifreeModule.extendD_single, map_add, map_smul, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, (M.toDGModule.restrictScalars φ).d_smul_twist,
      T.unfold_differential]

/-- A semifree module over `B`, as a semifree module over `A` on the products of the generators
with the basis elements. -/
noncomputable def restrict : SemifreeModule A :=
  SemifreeModule.ofWellFounded (M.basis × T.index) (fun p => M.degree p.1 + T.degree p.2)
    (T.differential M)
    (fun p q => T.unfold_coeff_mem M (by
      rw [T.unfold_differential]
      exact (M.toDGModule.restrictScalars φ).d_mem (T.value_mem M p)) q)
    (Subrelation.wf (fun {q p} h => by
        show Prod.Lex (· < ·) (· < ·) (M.rank q.1, T.rank q.2) (M.rank p.1, T.rank p.2)
        rcases T.differential_rank M h with h' | ⟨h', h''⟩
        · exact Prod.Lex.left _ _ h'
        · rw [h']
          exact Prod.Lex.right _ h'')
      (InvImage.wf (fun p : M.basis × T.index => (M.rank p.1, T.rank p.2))
        (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)))
    (fun p => (T.unfoldLinear_bijective M).1 (by
      rw [T.unfold_extendD, T.unfold_differential,
        (M.toDGModule.restrictScalars φ).d_d, map_zero]))

/-- The comparison of the semifree model with the restriction of scalars. -/
noncomputable def unfold : (T.restrict M).toDGModule ⟶ M.toDGModule.restrictScalars φ :=
  (T.restrict M).lift (T.value M) (T.value_mem M) fun p => (T.unfold_differential M p).symm

/-- The comparison is bijective. -/
theorem unfold_bijective : Function.Bijective (T.unfold M).toLinearMap :=
  T.unfoldLinear_bijective M

/-- The comparison is onto in each degree. -/
theorem exists_unfold_eq {n : ℤ} {y : (M.toDGModule.restrictScalars φ).carrier}
    (hy : y ∈ (M.toDGModule.restrictScalars φ).deg n) :
    ∃ x ∈ (T.restrict M).toDGModule.deg n, (T.unfold M).toLinearMap x = y := by
  obtain ⟨x, rfl⟩ := (T.unfoldLinear_bijective M).2 y
  exact ⟨x, fun p => T.unfold_coeff_mem M hy p, rfl⟩

/-- Maps into the semifree model are the maps into the restriction of scalars. -/
theorem comp_unfold_bijective (N : DGModule A) :
    Function.Bijective fun f : N ⟶ (T.restrict M).toDGModule => f ≫ T.unfold M := by
  refine ⟨fun f g h => DGModule.hom_ext fun x => (T.unfold_bijective M).1 ?_, fun g => ?_⟩
  · exact congrArg (fun e : N ⟶ _ => e.toLinearMap x) h
  let e := LinearEquiv.ofBijective (T.unfold M).toLinearMap (T.unfold_bijective M)
  refine ⟨{ toLinearMap := e.symm.toLinearMap.comp g.toLinearMap
            map_mem := fun {n x} hx => ?_
            map_d := fun x => (T.unfold_bijective M).1 ?_ },
    DGModule.hom_ext fun x => e.apply_symm_apply _⟩
  · obtain ⟨z, hz, hzx⟩ := T.exists_unfold_eq M (g.map_mem hx)
    refine Eq.mpr (congrArg (· ∈ (T.restrict M).toDGModule.deg n) ?_) hz
    exact (T.unfold_bijective M).1 ((e.apply_symm_apply _).trans hzx.symm)
  · refine (e.apply_symm_apply _).trans ((g.map_d x).trans ?_)
    rw [(T.unfold M).map_d]
    exact congrArg _ (e.apply_symm_apply _).symm

end TriangularBasis

end DerivedGeometry
