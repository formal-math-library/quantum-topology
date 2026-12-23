import Canon.DerivedGeometry.DG.Quotient
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.HomotopyBoundary

/-!
# The classes of degree one along an isomorphism on `H₀`

Let `φ : B → A` be a map of semifree algebras that is bijective on `H₀`. If every cycle of degree
one of `A` is, among the indecomposables, the image of an element `b` whose boundary moves only
by squares of boundaries under changes of coordinates congruent to the identity, then it is
homologous to the image of a cycle of `B`: the first degree of the comparison of homology with
the linear complex.

* `DerivedGeometry.boundaryZero`, `DerivedGeometry.boundarySquare`: `d(A₁)` and its square;
* `DerivedGeometry.IsFlatBoundary`: the condition on `d b`;
* `DerivedGeometry.exists_cycle_lift_degree_one`: the lift.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (A : CommDGAlgCat.{u} k)

/-- The boundaries of degree zero. -/
def boundaryZero : Submodule k A.obj.carrier :=
  (A.obj.deg 1).map A.obj.d

/-- The combinations of products of two boundaries of degree zero. -/
def boundarySquare : Submodule k A.obj.carrier :=
  Submodule.span k {x | ∃ c ∈ A.obj.deg 1, ∃ e ∈ A.obj.deg 1, A.obj.d c * A.obj.d e = x}

variable {A}

theorem boundaryZero_le_deg : boundaryZero A ≤ A.obj.deg 0 := by
  rintro _ ⟨c, hc, rfl⟩
  simpa using A.obj.d_mem hc

/-- In a semifree algebra the boundaries of degree zero are an ideal in degree zero. -/
theorem mul_mem_boundaryZero (G : FreeGenerators A) {a x : A.obj.carrier}
    (ha : a ∈ A.obj.deg 0) (hx : x ∈ boundaryZero A) : a * x ∈ boundaryZero A := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨a * c, by simpa using SetLike.mul_mem_graded ha hc, ?_⟩
  rw [A.obj.d_mul c ha, G.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (A.obj.d_mem ha), zero_mul,
    zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

/-- A product of two boundaries of degree zero bounds an element that dies among the
indecomposables. -/
theorem exists_primitive_of_mem_boundarySquare {x : A.obj.carrier} (hx : x ∈ boundarySquare A) :
    ∃ q ∈ indecomposableKernel A 1, A.obj.d q = x := by
  suffices h : boundarySquare A ≤ (indecomposableKernel A 1).map A.obj.d from h hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c, hc, e, he, rfl⟩
  refine ⟨A.obj.d c * e, d_mul_mem_indecomposableKernel hc he, ?_⟩
  have hdc : A.obj.d c ∈ A.obj.deg 0 := by simpa using A.obj.d_mem hc
  rw [A.obj.d_mul e hdc, A.obj.d_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one,
    one_smul]

/-- The boundaries of the elements of degree one that die among the indecomposables are
combinations of products of two boundaries. -/
theorem d_mem_boundarySquare {q : A.obj.carrier}
    (hq : q ∈ indecomposableKernel A 1) : A.obj.d q ∈ boundarySquare A := by
  refine indecomposableKernel_le (M := (boundarySquare A).comap A.obj.d) (fun c hc e he => ?_)
    (fun i j a b hi hj hij _ _ => by omega) hq
  have hdc : A.obj.d c ∈ A.obj.deg 0 := by simpa using A.obj.d_mem hc
  rw [Submodule.mem_comap, A.obj.d_mul e hdc, A.obj.d_d, zero_mul, zero_add, Int.negOnePow_zero,
    Units.val_one, one_smul]
  exact Submodule.subset_span ⟨c, hc, e, he, rfl⟩

variable [Algebra ℚ k] {B : CommDGAlgCat.{u} k}

/-- A boundary is flat if changes of coordinates congruent to the identity move it only by
products of two boundaries. -/
def IsFlatBoundary (G : FreeGenerators B) (x : B.obj.carrier) : Prop :=
  ∀ y : G.Index → B.obj.carrier, (∀ i, y i ∈ B.obj.deg (G.degree i : ℤ)) →
    (∀ i, G.degree i = 0 → y i - G.gen i ∈ boundaryZero B) →
      G.extend y x - x ∈ boundarySquare B

/-- Two graded maps that agree modulo boundaries at the generators of degree zero do so in
degree zero. -/
theorem extend_sub_mem_boundaryZero (GA : FreeGenerators A) (GB : FreeGenerators B)
    {y y' : GA.Index → B.obj.carrier} (hy : ∀ i, y i ∈ B.obj.deg (GA.degree i : ℤ))
    (hy' : ∀ i, y' i ∈ B.obj.deg (GA.degree i : ℤ))
    (h : ∀ i, GA.degree i = 0 → y i - y' i ∈ boundaryZero B)
    {r : A.obj.carrier} (hr : r ∈ A.obj.deg 0) :
    GA.extend y r - GA.extend y' r ∈ boundaryZero B := by
  let C : A.obj.carrier → Prop := fun r => GA.extend y r ∈ B.obj.deg 0 ∧
    GA.extend y' r ∈ B.obj.deg 0 ∧ GA.extend y r - GA.extend y' r ∈ boundaryZero B
  refine (GA.deg_induction (C := C) ?_ ?_ ?_ ?_ ?_ hr).2.2
  · refine ⟨?_, ?_, ?_⟩ <;> simp [GA.extend_one, SetLike.one_mem_graded B.obj.deg]
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · intro r r' ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    simp only [C, map_add]
    exact ⟨add_mem h₁ h₁', add_mem h₂ h₂',
      by rw [add_sub_add_comm]; exact add_mem h₃ h₃'⟩
  · intro c r ⟨h₁, h₂, h₃⟩
    simp only [C, map_smul]
    exact ⟨Submodule.smul_mem _ c h₁, Submodule.smul_mem _ c h₂,
      by rw [← smul_sub]; exact Submodule.smul_mem _ c h₃⟩
  · intro i hi r ⟨h₁, h₂, h₃⟩
    have hi0 : GA.degree i = 0 := by omega
    have hyi : y i ∈ B.obj.deg 0 := by simpa [hi0] using hy i
    have hyi' : y' i ∈ B.obj.deg 0 := by simpa [hi0] using hy' i
    simp only [C, GA.extend_gen_mul hy, GA.extend_gen_mul hy']
    refine ⟨by simpa using SetLike.mul_mem_graded hyi h₁,
      by simpa using SetLike.mul_mem_graded hyi' h₂, ?_⟩
    have e : y i * GA.extend y r - y' i * GA.extend y' r =
        y i * (GA.extend y r - GA.extend y' r) + (y i - y' i) * GA.extend y' r := by
      rw [mul_sub, sub_mul]
      abel
    rw [e]
    refine add_mem (mul_mem_boundaryZero GB hyi h₃) ?_
    rw [B.property (sub_mem hyi hyi') h₂, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    exact mul_mem_boundaryZero GB h₂ (h i hi0)

/-- The two-sided ideal of elements whose part of degree zero is a boundary. -/
noncomputable def augmentationIdeal (G : FreeGenerators A) : TwoSidedIdeal A.obj.carrier :=
  have key : ∀ x y : A.obj.carrier, (decompose A.obj.deg (x * y) 0 : A.obj.carrier) =
      (decompose A.obj.deg x 0 : A.obj.carrier) * decompose A.obj.deg y 0 := fun x y => by
    induction x using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => simp
    | add a b ha hb =>
        simp only [add_mul, decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, hb]
    | @homogeneous i a =>
      induction y using DirectSum.Decomposition.inductionOn A.obj.deg with
      | zero => simp
      | add c e hc he =>
        simp only [mul_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hc, he]
      | @homogeneous j c =>
        rcases lt_or_ge i 0 with hi | hi
        · simp [G.eq_zero_of_neg hi a.2]
        rcases lt_or_ge j 0 with hj | hj
        · simp [G.eq_zero_of_neg hj c.2]
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hj0 : j = 0
          · subst hj0
            rw [decompose_of_mem_same _ a.2, decompose_of_mem_same _ c.2, decompose_of_mem_same _
              (by simpa using SetLike.mul_mem_graded a.2 c.2)]
          · rw [decompose_of_mem_ne _ c.2 hj0, decompose_of_mem_ne _
              (SetLike.mul_mem_graded a.2 c.2) (by omega), mul_zero]
        · rw [decompose_of_mem_ne _ a.2 hi0, decompose_of_mem_ne _
            (SetLike.mul_mem_graded a.2 c.2) (by omega), zero_mul]
  TwoSidedIdeal.mk' {x | (decompose A.obj.deg x 0 : A.obj.carrier) ∈ boundaryZero A}
    (by simp) (fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      simpa using add_mem hx hy)
    (fun {x} hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [decompose_neg, DFinsupp.neg_apply, Submodule.coe_neg]
      exact neg_mem hx)
    (fun {x y} hy => by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [key]
      exact mul_mem_boundaryZero G (SetLike.coe_mem _) hy)
    (fun {x y} hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [key, A.property (SetLike.coe_mem _) (SetLike.coe_mem _), mul_zero, Int.negOnePow_zero,
        Units.val_one, one_smul]
      exact mul_mem_boundaryZero G (SetLike.coe_mem _) hx)

omit [Algebra ℚ k] in
theorem mem_augmentationIdeal (G : FreeGenerators A) {x : A.obj.carrier} :
    x ∈ augmentationIdeal G ↔ (decompose A.obj.deg x 0 : A.obj.carrier) ∈ boundaryZero A :=
  by simp [augmentationIdeal, TwoSidedIdeal.mem_mk']

omit [Algebra ℚ k] in
theorem isDGIdeal_augmentationIdeal (G : FreeGenerators A) :
    DGQuotient.IsDGIdeal A.obj (augmentationIdeal G) where
  component_mem {x} hx n := by
    rw [mem_augmentationIdeal] at hx ⊢
    by_cases hn : n = 0
    · subst hn
      rwa [decompose_of_mem_same _ (SetLike.coe_mem _)]
    · rw [decompose_of_mem_ne _ (SetLike.coe_mem _) hn]
      exact zero_mem _
  d_mem {x} _ := by
    rw [mem_augmentationIdeal]
    refine ⟨decompose A.obj.deg x 1, SetLike.coe_mem _, ?_⟩
    rw [CommDGAlgCat.d_decompose, sub_self]

/-- **Degree one.** Under the hypotheses on `H₀` and on the linear complexes, every cycle of
degree one of `A` is homologous to the image of a cycle of `B`. -/
theorem exists_cycle_lift_degree_one (φ : B ⟶ A) (GA : FreeGenerators A) (GB : FreeGenerators B)
    (hinj : ∀ b ∈ B.obj.deg 0, φ.hom.toAlgHom b ∈ boundaryZero A → b ∈ boundaryZero B)
    (hsurj : ∀ a ∈ A.obj.deg 0, ∃ b ∈ B.obj.deg 0, a - φ.hom.toAlgHom b ∈ boundaryZero A)
    (hlin : ∀ a ∈ A.obj.deg 1, A.obj.d a = 0 → ∃ b ∈ B.obj.deg 1, ∃ c ∈ A.obj.deg 2,
      a - φ.hom.toAlgHom b - A.obj.d c ∈ indecomposableKernel A 1 ∧
        IsFlatBoundary GB (B.obj.d b))
    {a : A.obj.carrier} (ha : a ∈ A.obj.deg 1) (hda : A.obj.d a = 0) :
    ∃ b ∈ B.obj.deg 1, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg 2, a = φ.hom.toAlgHom b + A.obj.d c := by
  -- values of a section up to degree one
  obtain ⟨y, hy, hyd⟩ := GA.exists_values (S := B) 2
    (fun i => {x | x ∈ B.obj.deg (GA.degree i : ℤ) ∧
      (GA.degree i = 0 → φ.hom.toAlgHom x - GA.gen i ∈ boundaryZero A)})
    (fun _ => {0}) (fun _ _ hx => hx.1)
    (fun i => by
      by_cases h : GA.degree i = 0
      · obtain ⟨b, hb, hb'⟩ := hsurj (GA.gen i) (by simpa [h] using GA.gen_mem i)
        exact ⟨b, by simpa [h] using hb, fun _ => by simpa using neg_mem hb'⟩
      · exact ⟨0, zero_mem _, fun h' => absurd h' h⟩)
    (fun y hy i hi hgood => by
      have hdeg : ∀ l, y l ∈ B.obj.deg (GA.degree l : ℤ) := fun l => (hy l).1
      rcases (show GA.degree i = 0 ∨ GA.degree i = 1 by omega) with h | h
      · refine ⟨y i, hy i, ?_⟩
        have h₁ := GA.eq_zero_of_neg (m := (GA.degree i : ℤ) - 1) (by omega)
          (A.obj.d_mem (GA.gen_mem i))
        have h₂ := GB.eq_zero_of_neg (m := (GA.degree i : ℤ) - 1) (by omega)
          (B.obj.d_mem (hdeg i))
        simp [h₁, h₂]
      · have hdg : A.obj.d (GA.gen i) ∈ boundaryZero A :=
          ⟨GA.gen i, by simpa [h] using GA.gen_mem i, rfl⟩
        have hmem := GA.extend_mem_deg hdeg (boundaryZero_le_deg hdg)
        have hb : GA.extend y (A.obj.d (GA.gen i)) ∈ boundaryZero B := by
          refine hinj _ hmem ?_
          rw [GA.map_extend hdeg]
          have e := extend_sub_mem_boundaryZero GA GA
            (fun l => φ.hom.map_mem (hdeg l)) GA.gen_mem (fun l hl => (hy l).2 hl)
            (boundaryZero_le_deg hdg)
          rw [GA.extend_gen_eq_self] at e
          simpa using add_mem e hdg
        obtain ⟨v, hv, hdv⟩ := hb
        exact ⟨v, ⟨by simpa [h] using hv, fun h0 => absurd h0 (by omega)⟩, sub_eq_zero.2 hdv⟩)
  have hdeg : ∀ l, y l ∈ B.obj.deg (GA.degree l : ℤ) := fun l => (hy l).1
  have hzero : ∀ {m : ℤ}, m ≤ 1 → ∀ {r : A.obj.carrier}, r ∈ A.obj.deg m →
      B.obj.d (GA.extend y r) = GA.extend y (A.obj.d r) :=
    fun {m} hm {r} hr => GA.d_extend hdeg (fun l hl => hyd l (by omega)) hr
  -- its composite with `φ` is the identity on `H₀`
  have hcong : ∀ r ∈ A.obj.deg 0, φ.hom.toAlgHom (GA.extend y r) - r ∈ boundaryZero A := by
    intro r hr
    have e := extend_sub_mem_boundaryZero GA GA (fun l => φ.hom.map_mem (hdeg l)) GA.gen_mem
      (fun l hl => (hy l).2 hl) hr
    rwa [GA.extend_gen_eq_self, ← GA.map_extend hdeg] at e
  obtain ⟨b₁, hb₁, c, hc, hq, hflat⟩ := hlin a ha hda
  let q := a - φ.hom.toAlgHom b₁ - A.obj.d c
  -- the boundary of `b₁` is a combination of products of two boundaries
  have hsq : B.obj.d b₁ ∈ boundarySquare B := by
    have hdb : B.obj.d b₁ ∈ B.obj.deg 0 := by simpa using B.obj.d_mem hb₁
    have e : φ.hom.toAlgHom (B.obj.d b₁) = -A.obj.d q := by
      simp [q, φ.hom.map_d, hda, A.obj.d_d]
    have hu := hflat (fun i => GA.extend y (φ.hom.toAlgHom (GB.gen i)))
      (fun i => GA.extend_mem_deg hdeg (φ.hom.map_mem (GB.gen_mem i))) (fun i hi => by
        have hg : φ.hom.toAlgHom (GB.gen i) ∈ A.obj.deg 0 := by
          simpa [hi] using φ.hom.map_mem (GB.gen_mem i)
        refine hinj _ ?_ (by rw [map_sub]; exact hcong _ hg)
        exact sub_mem (GA.extend_mem_deg hdeg hg) (by simpa [hi] using GB.gen_mem i))
    rw [GA.extend_comp hdeg, e, map_neg] at hu
    have hmap : GA.extend y (A.obj.d q) ∈ boundarySquare B := by
      refine (show boundarySquare A ≤ (boundarySquare B).comap (GA.extend y) from ?_)
        (d_mem_boundarySquare hq)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, e, he, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, GA.extend_mul hdeg, ← hzero le_rfl hc,
        ← hzero le_rfl he]
      exact Submodule.subset_span
        ⟨_, GA.extend_mem_deg hdeg hc, _, GA.extend_mem_deg hdeg he, rfl⟩
    simpa using sub_mem (neg_mem hmap) hu
  obtain ⟨qB, hqB, hdqB⟩ := exists_primitive_of_mem_boundarySquare hsq
  -- the rest is a cycle that dies among the indecomposables
  let q' := q + φ.hom.toAlgHom qB
  have hq' : q' ∈ indecomposableKernel A (((1 : ℕ) : ℤ)) := by
    simpa using add_mem hq (indecomposableKernel_map φ hqB)
  have hdq' : A.obj.d q' = 0 := by
    simp [q', q, ← φ.hom.map_d, hdqB, hda, A.obj.d_d]
  have hqdeg : q' ∈ A.obj.deg 1 := by simpa using indecomposableKernel_le_deg _ hq'
  obtain ⟨w, hw, -, hdw⟩ := sub_eq_boundary_of_mem_indecomposableKernel GA
    (π := (ObjectProperty.homMk (DGQuotient.quotientMap (isDGIdeal_augmentationIdeal GA)) :
      A ⟶ ⟨DGQuotient.quotient (isDGIdeal_augmentationIdeal GA),
        DGQuotient.isGradedCommutative_quotient _ A.property⟩))
    (u := GA.gen) (v := fun i => φ.hom.toAlgHom (y i)) (n := 1) GA.gen_mem
    (fun i => φ.hom.map_mem (hdeg i))
    (fun i _ => by simp [FreeGenerators.defect_apply, GA.extend_gen_eq_self])
    (fun i hi => by
      rw [FreeGenerators.defect_apply, ← GA.map_extend hdeg, ← GA.map_extend hdeg, ← φ.hom.map_d,
        hzero (show (GA.degree i : ℤ) ≤ 1 by omega) (GA.gen_mem i), sub_self])
    (fun i => by
      rw [← sub_eq_zero, ← map_sub]
      refine DGQuotient.mk_eq_zero.2 ((mem_augmentationIdeal GA).2 ?_)
      by_cases h : GA.degree i = 0
      · rw [decompose_of_mem_same _ (by
          simpa [h] using sub_mem (φ.hom.map_mem (hdeg i)) (GA.gen_mem i))]
        exact (hy i).2 h
      · rw [decompose_of_mem_ne _ (sub_mem (φ.hom.map_mem (hdeg i)) (GA.gen_mem i)) (by omega)]
        exact zero_mem _)
    (fun m hm x hx hπx _ => by
      obtain rfl : m = 0 := by omega
      have h := (mem_augmentationIdeal GA).1 (DGQuotient.mk_eq_zero.1 hπx)
      rw [decompose_of_mem_same _ (by simpa using hx)] at h
      obtain ⟨c, hc, hdc⟩ := h
      refine ⟨c, by simpa using hc, DGQuotient.mk_eq_zero.2 ((mem_augmentationIdeal GA).2 ?_), hdc⟩
      rw [decompose_of_mem_ne _ hc (by omega)]
      exact zero_mem _)
    le_rfl hq' hdq'
  rw [GA.extend_gen_eq_self, ← GA.map_extend hdeg] at hdw
  refine ⟨b₁ - qB + GA.extend y q',
    add_mem (sub_mem hb₁ (by simpa using indecomposableKernel_le_deg _ hqB))
      (GA.extend_mem_deg hdeg hqdeg), ?_, c - w, sub_mem hc (by simpa using hw), ?_⟩
  · rw [map_add, map_sub, hdqB, sub_self, zero_add, hzero le_rfl hqdeg, hdq', map_zero]
  · rw [map_add, map_sub, map_sub, ← hdw]
    simp only [q', q]
    abel

end DerivedGeometry
