/-
From the invariants of the induction on the height to Kashiwara's theorem on global bases.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Canon.Lemmas.Crystal.Global.Invariant
import Canon.Lemmas.Crystal.Global.Triangular
import Canon.Lemmas.Crystal.Loop.InfinityBasis
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# Global bases: from the invariants to the theorem

The construction of the global bases carries an invariant for every height
(`QuantumGroup.LusztigAlgebraB.GlobalInv`, `QuantumGroup.IntegrableModule.RootForm.GlobalInv`).  This file
deduces Kashiwara's theorem from the invariants at all heights.  The argument is linear algebra
in a graded vector space and is written once, for a space `V` over `ℚ(q)` with a grading `W`, a
form `VA` over `ℚ[q, q⁻¹]`, a lattice `L` over the ring `A₀` of functions regular at `0`, a set
`B` of classes modulo `q L` and a bar involution.
-/

namespace Crystal

open scoped Pointwise

section Graded

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  {ω : Type*} [DecidableEq ω] (W : ω → Submodule (RatFunc ℚ) V) [DirectSum.Decomposition W]

/-- In a graded vector space, the homogeneous components of an element of a submodule, over a
ring of scalars, that is the sum of its homogeneous parts lie in the submodule. -/
theorem decompose_mem_of_mem_iSup {R : Type*} [Ring R] [Module R V] [SMul R (RatFunc ℚ)]
    [IsScalarTower R (RatFunc ℚ) V] (P : Submodule R V) {x : V}
    (hx : x ∈ ⨆ ξ, P ⊓ (W ξ).restrictScalars R) (ξ : ω) :
    (DirectSum.decompose W x ξ : V) ∈ P := by
  refine Submodule.iSup_induction _
    (motive := fun x => (DirectSum.decompose W x ξ : V) ∈ P) hx ?_ ?_ ?_
  · intro ν x hx
    by_cases h : ν = ξ
    · subst h
      rw [DirectSum.decompose_of_mem_same W hx.2]
      exact hx.1
    · rw [DirectSum.decompose_of_mem_ne W hx.2 h]
      exact zero_mem _
  · rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem hx hy

/-- In a graded vector space, an additive map that preserves the homogeneous parts commutes
with taking homogeneous components. -/
theorem decompose_map_of_forall_mem (φ : V →+ V) (hφ : ∀ ξ x, x ∈ W ξ → φ x ∈ W ξ) (x : V)
    (ξ : ω) : (DirectSum.decompose W (φ x) ξ : V) = φ (DirectSum.decompose W x ξ : V) := by
  induction x using DirectSum.Decomposition.inductionOn W with
  | zero => simp
  | @homogeneous ν m =>
    by_cases h : ν = ξ
    · subst h
      rw [DirectSum.decompose_of_mem_same W (hφ _ _ m.2), DirectSum.decompose_of_mem_same W m.2]
    · rw [DirectSum.decompose_of_mem_ne W (hφ _ _ m.2) h, DirectSum.decompose_of_mem_ne W m.2 h,
        map_zero]
  | add x y hx hy =>
    rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, hx, hy, map_add]

/-- In a graded vector space, an element all of whose homogeneous components vanish is zero. -/
theorem eq_zero_of_forall_decompose_eq_zero {x : V}
    (h : ∀ ξ, (DirectSum.decompose W x ξ : V) = 0) : x = 0 := by
  apply (DirectSum.decompose W).injective
  rw [DirectSum.decompose_zero]
  ext ξ
  rw [h ξ, DirectSum.zero_apply, ZeroMemClass.coe_zero]

end Graded

section Global

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [Module ℚ V]
  {ω : Type*} (W : ω → Submodule (RatFunc ℚ) V)
  (VA : Submodule (QuantumGroup.laurentSubalgebra ℚ ℚ) V) (L : Submodule regularAtZero V)
  (bar : V →+ V)

omit [Module ℚ V] in
/-- Let `V` be a graded vector space with a form `VA` and a lattice `L` that are the sums of
their homogeneous parts, and an additive map `bar` that preserves the grading.  If no nonzero
homogeneous element of `VA` lies in `q L` with `bar` image in `L`, then no nonzero element of
`VA` does. -/
theorem eq_zero_of_graded (hW : iSupIndep W) (hWtop : ⨆ ξ, W ξ = ⊤)
    (hVA : VA ≤ ⨆ ξ, VA ⊓ (W ξ).restrictScalars (QuantumGroup.laurentSubalgebra ℚ ℚ))
    (hL : L ≤ ⨆ ξ, L ⊓ (W ξ).restrictScalars regularAtZero)
    (hbarW : ∀ ξ x, x ∈ W ξ → bar x ∈ W ξ)
    (inj : ∀ ξ, ∀ x ∈ VA, x ∈ W ξ → x ∈ (RatFunc.X : RatFunc ℚ) • L → bar x ∈ L → x = 0)
    {d : V} (hd : d ∈ VA) (hdq : d ∈ (RatFunc.X : RatFunc ℚ) • L) (hdb : bar d ∈ L) : d = 0 := by
  classical
  let _ := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hW
    hWtop).chooseDecomposition
  refine eq_zero_of_forall_decompose_eq_zero W fun ξ => ?_
  refine inj ξ _ (decompose_mem_of_mem_iSup W VA (hVA hd) ξ) (DirectSum.decompose W _ ξ).2 ?_ ?_
  · obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hdq
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (decompose_mem_of_mem_iSup W L (hL hl) ξ)
  · rw [← decompose_map_of_forall_mem W bar hbarW]
    exact decompose_mem_of_mem_iSup W L (hL hdb) ξ

/-- **From the invariants to the global basis**, in a graded vector space `V` over `ℚ(q)` with
a form `VA` over `ℚ[q, q⁻¹]`, a lattice `L`, a set `B` of classes modulo `q L` that is a basis of
`L / q L` over `ℚ`, and a bar involution.  Call global the elements of `VA ∩ L` that are fixed by
the bar involution and whose class belongs to `B`.  If, weight by weight, no nonzero element of
`VA` lies in `q L` with bar image in `L`, the global elements span `VA`, and every member of `B`
is the class of a global element, then the triple is balanced, every member of `B` is the class
of exactly one global element, and the global elements form a basis of `VA` over `ℚ[q, q⁻¹]`
and of `V` over `ℚ(q)`. -/
theorem global_basis_of_graded (B : Set (V ⧸ (RatFunc.X : RatFunc ℚ) • L))
    (hW : iSupIndep W) (hWtop : ⨆ ξ, W ξ = ⊤)
    (hVA : VA ≤ ⨆ ξ, VA ⊓ (W ξ).restrictScalars (QuantumGroup.laurentSubalgebra ℚ ℚ))
    (hL : L ≤ ⨆ ξ, L ⊓ (W ξ).restrictScalars regularAtZero)
    (hbarW : ∀ ξ x, x ∈ W ξ → bar x ∈ W ξ)
    (hbar : ∀ (a : RatFunc ℚ) (x : V), bar (a • x) = QuantumGroup.ratFuncBar a • bar x)
    (hbb : ∀ x, bar (bar x) = x)
    (hBind : LinearIndependent ℚ (fun b : B => (b : V ⧸ (RatFunc.X : RatFunc ℚ) • L)))
    (hBspan : ∀ x ∈ L,
      (Submodule.Quotient.mk x : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ Submodule.span ℚ B)
    (hspanVA : Submodule.span (RatFunc ℚ) (VA : Set V) = ⊤)
    (inj : ∀ ξ, ∀ x ∈ VA, x ∈ W ξ → x ∈ (RatFunc.X : RatFunc ℚ) • L → bar x ∈ L → x = 0)
    (span : ∀ ξ, ∀ x ∈ VA, x ∈ W ξ →
      x ∈ Submodule.span (QuantumGroup.laurentSubalgebra ℚ ℚ)
        ({x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} ∩ (W ξ : Set V)))
    (exists_mk : ∀ b ∈ B, ∃ g, (g ∈ VA ∧ g ∈ L ∧ bar g = g ∧ Submodule.Quotient.mk g ∈ B) ∧
      (Submodule.Quotient.mk g : V ⧸ (RatFunc.X : RatFunc ℚ) • L) = b) :
    IsBalanced VA.toAddSubgroup L (AddSubgroup.map bar L.toAddSubgroup) ∧
      (∀ b ∈ B, ∃! x, x ∈ {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} ∧
        Submodule.Quotient.mk x = b) ∧
      LinearIndependent (QuantumGroup.laurentSubalgebra ℚ ℚ)
        (fun x : {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} => (x : V)) ∧
      Submodule.span (QuantumGroup.laurentSubalgebra ℚ ℚ)
        {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} = VA ∧
      LinearIndependent (RatFunc ℚ)
        (fun x : {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} => (x : V)) ∧
      Submodule.span (RatFunc ℚ)
        {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} = ⊤ := by
  have hφ : Function.Injective
      (fun g : {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} =>
        (⟨Submodule.Quotient.mk (g : V), g.2.2.2.2⟩ : B)) := by
    intro g g' h
    have h' : (Submodule.Quotient.mk (g : V) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) =
        Submodule.Quotient.mk (g' : V) := congrArg Subtype.val h
    refine Subtype.ext (sub_eq_zero.mp (eq_zero_of_graded W VA L bar hW hWtop hVA hL hbarW inj
      (sub_mem g.2.1 g'.2.1) ((Submodule.Quotient.eq _).mp h') ?_))
    rw [map_sub, g.2.2.2.1, g'.2.2.2.1]
    exact sub_mem g.2.2.1 g'.2.2.1
  refine global_basis_of_family bar VA L B
    (fun g : {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} => (g : V))
    hbar hbb hBspan (hBind.comp _ hφ) (fun g => g.2.1) (fun g => g.2.2.1)
    (fun g => g.2.2.2.1) (fun g => g.2.2.2.2) ?_ ?_ hspanVA
  · intro b hb
    obtain ⟨g, hg, hgb⟩ := exists_mk b hb
    exact ⟨⟨g, hg⟩, hgb⟩
  · refine hVA.trans (iSup_le fun ξ x hx => ?_)
    refine Submodule.span_mono ?_ (span ξ x hx.1 hx.2)
    rintro y ⟨hy, -⟩
    exact ⟨⟨y, hy⟩, rfl⟩

end Global

end Crystal

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- `L(∞)` is the sum of its parts in the weight spaces of `f`. -/
theorem crystalLattice_le_iSup_weightSpace :
    crystalLattice C ≤ ⨆ ξ, crystalLattice C ⊓
      (weightSpace C ξ).restrictScalars Crystal.regularAtZero := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, rfl⟩
  exact Submodule.mem_iSup_of_mem (LusztigFree.weight w)
    ⟨mono_mem_crystalLattice C w, mono_mem_weightSpace C w⟩

/-- The rational form of `f` spans `f` over `ℚ(q)`. -/
theorem span_rationalForm :
    Submodule.span (RatFunc ℚ) (rationalForm C : Set (LusztigAlgebraB C)) = ⊤ := by
  have key : ∀ a : FreeAlgebra (RatFunc ℚ) I, mk C a ∈
      Submodule.span (RatFunc ℚ) (rationalForm C : Set (LusztigAlgebraB C)) := by
    intro a
    induction a using LusztigFree.induction_word with
    | hw w => exact Submodule.subset_span (mk_word_mem_integralForm C _ w)
    | hadd a b ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | hsmul c a ha =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  refine eq_top_iff.mpr fun P _ => ?_
  obtain ⟨a, rfl⟩ := mk_surjective C P
  exact key a

variable {C}

/-- **The global basis of the negative part, from the invariants.**  If the invariant of the
construction holds at every height, then the triple of the rational form of `f`, the lattice
`L(∞)` and its bar image is balanced, every member of `B(∞)` is the class of exactly one member
of the global basis, and the global basis is a basis of the rational form over `ℚ[q, q⁻¹]` and
of `f` over `ℚ(q)`. -/
theorem global_basis_of_globalInv (h : IntegrableModule.RootForm.LoopOutput C)
    (hgr : Subalgebra.toSubmodule (rationalForm C) ≤ ⨆ ξ, Subalgebra.toSubmodule (rationalForm C) ⊓
      (weightSpace C ξ).restrictScalars (laurentSubalgebra ℚ ℚ))
    (hf : ∀ r, GlobalInv C r) :
    Crystal.IsBalanced
        (Subalgebra.toSubmodule (rationalForm C)).toAddSubgroup (crystalLattice C)
        (AddSubgroup.map (bar C).toAddMonoidHom (crystalLattice C).toAddSubgroup) ∧
      (∀ b ∈ crystalImage C, ∃! G, G ∈ globalBasis C ∧ Submodule.Quotient.mk G = b) ∧
      LinearIndependent (laurentSubalgebra ℚ ℚ)
        (fun G : globalBasis C => (G : LusztigAlgebraB C)) ∧
      Submodule.span (laurentSubalgebra ℚ ℚ) (globalBasis C) =
        Subalgebra.toSubmodule (rationalForm C) ∧
      LinearIndependent (RatFunc ℚ) (fun G : globalBasis C => (G : LusztigAlgebraB C)) ∧
      Submodule.span (RatFunc ℚ) (globalBasis C) = ⊤ := by
  have hcb := h.isCrystalBasis
  have hspan : ∀ ξ : I →₀ ℕ, ∀ x ∈ rationalForm C, x ∈ weightSpace C ξ →
      x ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        ({G | G ∈ rationalForm C ∧ G ∈ crystalLattice C ∧ bar C G = G ∧
          (Submodule.Quotient.mk G :
            LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C} ∩
          (weightSpace C ξ : Set (LusztigAlgebraB C))) := by
    intro ξ
    rw [← globalBasis_eq C]
    exact (hf ξ.degree).span ξ le_rfl
  rw [globalBasis_eq C]
  refine Crystal.global_basis_of_graded (weightSpace C) (Subalgebra.toSubmodule (rationalForm C))
    (crystalLattice C) (bar C).toAddMonoidHom (crystalImage C) (iSupIndep_weightSpace C)
    (iSup_weightSpace C) hgr (crystalLattice_le_iSup_weightSpace C)
    (fun ξ x hx => bar_mem_weightSpace C hx) (bar_smul C) (bar_bar C) hcb.basis_indep
    hcb.basis_span (span_rationalForm C) (fun ξ => (hf ξ.degree).inj ξ le_rfl)
    hspan ?_
  rintro b ⟨hb0, w, rfl⟩
  have hw : mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := fun hcon =>
    hb0 ((Submodule.Quotient.mk_eq_zero _).mpr hcon)
  obtain ⟨G, hG, -, hGw⟩ := (hf w.length).exists_mk w le_rfl hw
  exact ⟨G, (mem_globalBasis_iff C).mp hG, (Submodule.Quotient.eq _).mpr hGw⟩

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- If the rational form of `f` is the sum of its parts in the weight spaces, so is the rational
form of `V(λ)`. -/
theorem rationalForm_le_iSup_weightSpace
    (hgr : Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ≤
      ⨆ ξ, Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ⊓
        (LusztigAlgebraB.weightSpace C ξ).restrictScalars (laurentSubalgebra ℚ ℚ)) :
    rationalForm C n ≤ ⨆ ξ, rationalForm C n ⊓
      (weightSpace C n ξ).restrictScalars (laurentSubalgebra ℚ ℚ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, hP, rfl⟩
  refine Submodule.iSup_induction _ (motive := fun P => P • vector C n ∈
    (⨆ ξ, rationalForm C n ⊓ (weightSpace C n ξ).restrictScalars (laurentSubalgebra ℚ ℚ)))
    (hgr hP) ?_ ?_ ?_
  · intro η P hP
    exact Submodule.mem_iSup_of_mem η
      ⟨Submodule.subset_span ⟨P, hP.1, rfl⟩, smul_vector_mem_weightSpace C n hP.2⟩
  · rw [zero_smul]
    exact zero_mem _
  · intro P Q hP hQ
    rw [add_smul]
    exact add_mem hP hQ

/-- The bar involution of `V(λ)` preserves the weight spaces. -/
theorem bar_mem_weightSpace {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ξ) : bar C n x ∈ weightSpace C n ξ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨P, hP, rfl⟩
    rw [bar_smul_vector]
    exact smul_vector_mem_weightSpace C n (LusztigAlgebraB.bar_mem_weightSpace C hP)
  · rw [map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro a x _ hx
    rw [bar_smul]
    exact Submodule.smul_mem _ _ hx

variable {C}

/-- **The global basis of `V(λ)`, from the invariants.**  If the invariant of the construction
holds at every height, then the triple of the rational form of `V(λ)`, the lattice `L(λ)` and
its bar image is balanced, every member of `B(λ)` is the class of exactly one member of the
global basis, and the global basis is a basis of the rational form over `ℚ[q, q⁻¹]` and of
`V(λ)` over `ℚ(q)`. -/
theorem global_basis_of_globalInv (h : LoopOutput C)
    (hgr : Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ≤
      ⨆ ξ, Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ⊓
        (LusztigAlgebraB.weightSpace C ξ).restrictScalars (laurentSubalgebra ℚ ℚ))
    (hV : ∀ r, GlobalInv C n r) :
    Crystal.IsBalanced (rationalForm C n).toAddSubgroup (crystalLattice C n)
        (AddSubgroup.map (bar C n) (crystalLattice C n).toAddSubgroup) ∧
      (∀ b ∈ crystalImage C n, ∃! G, G ∈ globalBasis C n ∧ Submodule.Quotient.mk G = b) ∧
      LinearIndependent (laurentSubalgebra ℚ ℚ)
        (fun G : globalBasis C n => (G : IntegrableModule.RootForm C n)) ∧
      Submodule.span (laurentSubalgebra ℚ ℚ) (globalBasis C n) = rationalForm C n ∧
      LinearIndependent (RatFunc ℚ) (fun G : globalBasis C n => (G : IntegrableModule.RootForm C n)) ∧
      Submodule.span (RatFunc ℚ) (globalBasis C n) = ⊤ := by
  have hcb := h.basis n
  have hspan : ∀ ξ : I →₀ ℕ, ∀ x ∈ rationalForm C n, x ∈ weightSpace C n ξ →
      x ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        ({G | G ∈ rationalForm C n ∧ G ∈ crystalLattice C n ∧ bar C n G = G ∧
          (Submodule.Quotient.mk G :
            IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
              crystalImage C n} ∩ (weightSpace C n ξ : Set (IntegrableModule.RootForm C n))) := by
    intro ξ
    rw [← globalBasis_eq C n]
    exact (hV ξ.degree).span ξ le_rfl
  rw [globalBasis_eq C n]
  refine Crystal.global_basis_of_graded (weightSpace C n) (rationalForm C n)
    (crystalLattice C n) (bar C n) (crystalImage C n) (iSupIndep_weightSpace C n)
    (iSup_weightSpace C n) (rationalForm_le_iSup_weightSpace C n hgr)
    (crystalLattice_eq_iSup C n).le (fun ξ x hx => bar_mem_weightSpace C n hx) (bar_smul C n)
    (bar_bar C n) hcb.basis_indep hcb.basis_span (span_dividedPowerSpan C n _)
    (fun ξ => (hV ξ.degree).inj ξ le_rfl) hspan ?_
  rintro b ⟨hb0, w, rfl⟩
  have hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun hcon =>
    hb0 ((Submodule.Quotient.mk_eq_zero _).mpr hcon)
  obtain ⟨G, hG, -, hGw⟩ := (hV w.length).exists_mk w le_rfl hw
  exact ⟨G, (mem_globalBasis_iff C n).mp hG, (Submodule.Quotient.eq _).mpr hGw⟩

end IntegrableModule.RootForm

/-- **Kashiwara's theorem on global bases, from the invariants.**  If the invariants of the
construction of the global bases hold at every height, for the negative part and for every
integrable highest weight module, then the conclusion of Kashiwara's theorem holds: the two
triples are balanced, every member of `B(∞)` and of `B(λ)` is the class of exactly one member of
the global basis, and the global bases are bases of the rational forms over `ℚ[q, q⁻¹]` and of
the negative part and of `V(λ)` over `ℚ(q)`. -/
theorem global_basis_existence_of_globalInv {I : Type*} {C : CartanDatum I}
    (h : IntegrableModule.RootForm.LoopOutput C)
    (hgr : Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ≤
      ⨆ ξ, Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ⊓
        (LusztigAlgebraB.weightSpace C ξ).restrictScalars (laurentSubalgebra ℚ ℚ))
    (hf : ∀ r, LusztigAlgebraB.GlobalInv C r) (hV : ∀ n r, IntegrableModule.RootForm.GlobalInv C n r) :
    Crystal.IsBalanced
        (Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C)).toAddSubgroup
        (LusztigAlgebraB.crystalLattice C)
        (AddSubgroup.map (LusztigAlgebraB.bar C).toAddMonoidHom
          (LusztigAlgebraB.crystalLattice C).toAddSubgroup) ∧
      (∀ b ∈ LusztigAlgebraB.crystalImage C,
        ∃! G, G ∈ LusztigAlgebraB.globalBasis C ∧ Submodule.Quotient.mk G = b) ∧
      LinearIndependent (laurentSubalgebra ℚ ℚ)
        (fun G : LusztigAlgebraB.globalBasis C => (G : LusztigAlgebraB C)) ∧
      Submodule.span (laurentSubalgebra ℚ ℚ) (LusztigAlgebraB.globalBasis C) =
        Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ∧
      LinearIndependent (RatFunc ℚ)
        (fun G : LusztigAlgebraB.globalBasis C => (G : LusztigAlgebraB C)) ∧
      Submodule.span (RatFunc ℚ) (LusztigAlgebraB.globalBasis C) = ⊤ ∧
      ∀ n : I → ℕ,
        Crystal.IsBalanced (IntegrableModule.RootForm.rationalForm C n).toAddSubgroup
            (IntegrableModule.RootForm.crystalLattice C n)
            (AddSubgroup.map (IntegrableModule.RootForm.bar C n)
              (IntegrableModule.RootForm.crystalLattice C n).toAddSubgroup) ∧
          (∀ b ∈ IntegrableModule.RootForm.crystalImage C n,
            ∃! G, G ∈ IntegrableModule.RootForm.globalBasis C n ∧ Submodule.Quotient.mk G = b) ∧
          LinearIndependent (laurentSubalgebra ℚ ℚ)
            (fun G : IntegrableModule.RootForm.globalBasis C n => (G : IntegrableModule.RootForm C n)) ∧
          Submodule.span (laurentSubalgebra ℚ ℚ) (IntegrableModule.RootForm.globalBasis C n) =
            IntegrableModule.RootForm.rationalForm C n ∧
          LinearIndependent (RatFunc ℚ)
            (fun G : IntegrableModule.RootForm.globalBasis C n => (G : IntegrableModule.RootForm C n)) ∧
          Submodule.span (RatFunc ℚ) (IntegrableModule.RootForm.globalBasis C n) = ⊤ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := LusztigAlgebraB.global_basis_of_globalInv h hgr hf
  exact ⟨h1, h2, h3, h4, h5, h6,
    fun n => IntegrableModule.RootForm.global_basis_of_globalInv n h hgr (hV n)⟩

end QuantumGroup
