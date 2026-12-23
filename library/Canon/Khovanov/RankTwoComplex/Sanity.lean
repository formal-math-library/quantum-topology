/-
Tests for the complex of a rank two Frobenius system.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Khovanov.RankTwoGrading
import Canon.Khovanov.GradedComplex.Sanity
import Canon.Khovanov.RankTwoCube.Sanity
import Canon.Khovanov.RankTwoGrading.Sanity
import Canon.Khovanov.SignAssignment.Sanity
import Canon.Lemmas.Khovanov.DeformedFirstPage
import Canon.Lemmas.Khovanov.RankTwoComplexBaseChange
import Canon.Lemmas.Khovanov.RankTwoHomologyInternal
import Canon.Lemmas.Khovanov.RankTwoKhovanov
import Canon.Lemmas.Khovanov.RankTwoSignIso
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Tests for the complex of a rank two Frobenius system

The modules, the degrees of the generators and the differentials of the complexes, their values on
the round circle, the curls and the Hopf link with the standard signs, and the link between the
graded and the ungraded complex.  Neither complex depends on the sign assignment; that of `F₅`
goes by change of rings to the complex of every pair of parameters, among them those of `F₃` over
`ℤ[t]` and of `F₆` over `𝔽₂[H]`, whose values on a curl are computed.
-/

namespace KhovanovB

namespace RankTwoComplexSanity

open Diagram Diagram.Example BasicSanity CategoryTheory

universe u w

section General

variable {R : Type u} [CommRing R] (h t : R) (D : PD) (o : D.Orientation)
  (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ)

/-- The generator of the enhanced state `s` in the place `i` of the complex. -/
def gen (i : ℤ) (s : EnhancedState D) : (rankTwoComplex h t D o σ hσ).X i :=
  fun v => if v.1 = s then 1 else 0

/-- Property. Over a non-zero ring the module in place `i` is free, of rank the number of the
enhanced states with the 1-smoothing at `i + n` crossings, `n` the number of negative crossings. -/
theorem finrank_X [Nontrivial R] (n : ℕ)
    (hn : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = n) (i : ℤ) :
    Module.finrank R ((rankTwoComplex h t D o σ hσ).X i) =
      (Finset.univ.filter fun s : EnhancedState D => s.height = i + n).card := by
  subst hn
  rw [← Fintype.card_subtype]
  exact Module.finrank_pi R

/-- Property. The differential sends the generator of `s` to the combination of the generators
with the coefficients of the matrix of the cube. -/
theorem d_gen (i : ℤ) (s : EnhancedState D)
    (hs : s.height = i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (w : {y : EnhancedState D // y.height =
      i + 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}) :
    ((rankTwoComplex h t D o σ hσ).d i (i + 1)).hom (gen h t D o σ hσ i s) w =
      rankTwoIncidence h t D σ hσ s w.1 := by
  have key : ((rankTwoComplex h t D o σ hσ).d i (i + 1)).hom (gen h t D o σ hσ i s) =
      Matrix.vecMul (fun v : {x : EnhancedState D // x.height =
          i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card} =>
          if v.1 = s then (1 : R) else 0)
        (Matrix.of fun (x : {x : EnhancedState D // x.height =
            i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
          (y : {y : EnhancedState D // y.height =
            i + 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}) =>
          rankTwoIncidence h t D σ hσ x.1 y.1) :=
    congrArg (fun φ : (rankTwoComplex h t D o σ hσ).X i ⟶
      (rankTwoComplex h t D o σ hσ).X (i + 1) => φ.hom (gen h t D o σ hσ i s))
      (CochainComplex.of_d _ _ i)
  rw [key]
  show ∑ v : {x : EnhancedState D // x.height =
      i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card},
    (if v.1 = s then (1 : R) else 0) * rankTwoIncidence h t D σ hσ v.1 w.1 = _
  rw [Finset.sum_eq_single ⟨s, hs⟩]
  · simp
  · intro v _ hv
    simp [show v.1 ≠ s from fun e => hv (Subtype.ext e)]
  · simp

variable {τ : Type w} [SetLike τ R] [AddSubgroupClass τ R] (𝒜 : ℤ → τ) [GradedRing 𝒜]
  (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)

/-- Link. With the degrees forgotten the graded complex is the complex of modules: the same
modules and the same differentials. -/
theorem forget_eq (i : ℤ) :
    ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i).carrier =
        (((rankTwoComplex h t D o σ hσ).X i) : Type u) ∧
      HEq ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).d i (i + 1)).1
        ((rankTwoComplex h t D o σ hσ).d i (i + 1)).hom := by
  refine ⟨rfl, ?_⟩
  have h1 : ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).d i (i + 1)).1 =
      Matrix.vecMulLinear (Matrix.of fun (x : {x : EnhancedState D // x.height =
          i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
        (y : {y : EnhancedState D // y.height =
          i + 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}) =>
        rankTwoIncidence h t D σ hσ x.1 y.1) :=
    congrArg (fun φ : (rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i ⟶
      (rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X (i + 1) => φ.1)
      (CochainComplex.of_d _ _ i)
  have h2 : ((rankTwoComplex h t D o σ hσ).d i (i + 1)).hom =
      Matrix.vecMulLinear (Matrix.of fun (x : {x : EnhancedState D // x.height =
          i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
        (y : {y : EnhancedState D // y.height =
          i + 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}) =>
        rankTwoIncidence h t D σ hσ x.1 y.1) :=
    congrArg (fun φ : (rankTwoComplex h t D o σ hσ).X i ⟶
      (rankTwoComplex h t D o σ hσ).X (i + 1) => φ.hom)
      (CochainComplex.of_d
        (fun i => ModuleCat.of R ({x : EnhancedState D // x.height =
          i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card} → R))
        (fun i => ModuleCat.ofHom (Matrix.vecMulLinear (Matrix.of
          fun (x : {x : EnhancedState D // x.height =
              i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
            (y : {y : EnhancedState D // y.height =
              i + 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}) =>
            rankTwoIncidence h t D σ hσ x.1 y.1))) i)
  exact (heq_of_eq h1).trans (heq_of_eq h2.symm)

/-- Property. A multiple `r` of the generator of `s` is homogeneous of degree `j` exactly when
`r` is homogeneous of degree `j` minus the degree of `s`. -/
theorem smul_gen_mem_deg_iff (i : ℤ) (s : EnhancedState D)
    (hs : s.height = i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (r : R) (j : ℤ) :
    (fun v => if v.1 = s then r else 0) ∈
        ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i).deg j ↔
      r ∈ 𝒜 (j - rankTwoDegree D o s) := by
  constructor
  · intro hm
    have := hm ⟨s, hs⟩
    simpa using this
  · intro hr v
    show (if v.1 = s then r else 0) ∈ 𝒜 (j - rankTwoDegree D o v.1)
    split_ifs with hv
    · rw [hv]
      exact hr
    · exact zero_mem _

/-- Property. The homology in every place is the internal direct sum of its parts of one quantum
degree, and multiplying a part by an element of degree `a` raises its degree by `a`: the homology
is a bigraded module. -/
theorem homologyPart_bigraded (i : ℤ) :
    DirectSum.IsInternal (fun j : ℤ => rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i j) ∧
      ∀ (a j : ℤ) (r : R) (x : (rankTwoComplex h t D o σ hσ).homology i), r ∈ 𝒜 a →
        x ∈ rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i j →
          r • x ∈ rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i (a + j) := by
  refine ⟨RankTwo.isInternal_rankTwoHomologyPart 𝒜 hh ht D o σ hσ i, ?_⟩
  rintro a j r _ hr ⟨z, hz, rfl⟩
  refine ⟨r • z, ?_, map_smul ((rankTwoComplex h t D o σ hσ).homologyπ i).hom r z⟩
  have h1 := ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i).smul_mem hr hz
  show ((rankTwoComplex h t D o σ hσ).iCycles i).hom (r • z) ∈
    (show AddSubgroup ((rankTwoComplex h t D o σ hσ).X i) from
      ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i).deg (a + j))
  rw [map_smul]
  exact h1

/-- Give-back. The part of degree `j` is the cohomology of the subcomplex `C^{*,j}` of the
chains of degree `j`: each of its cycles has a class in the part, every element of the part is such
a class, and the class vanishes exactly when the cycle is the differential of a chain of degree
`j`. -/
theorem homologyPart_eq_subcomplex (p j : ℤ) :
    (∀ x ∈ rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ (p + 1) j,
      ∃ c, ((rankTwoComplex h t D o σ hσ).iCycles (p + 1)).hom c ∈
          (show AddSubgroup ((rankTwoComplex h t D o σ hσ).X (p + 1)) from
            ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X (p + 1)).deg j) ∧
        ((rankTwoComplex h t D o σ hσ).homologyπ (p + 1)).hom c = x) ∧
    ∀ c, ((rankTwoComplex h t D o σ hσ).iCycles (p + 1)).hom c ∈
        (show AddSubgroup ((rankTwoComplex h t D o σ hσ).X (p + 1)) from
          ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X (p + 1)).deg j) →
      ((rankTwoComplex h t D o σ hσ).homologyπ (p + 1)).hom c ∈
          rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ (p + 1) j ∧
        (((rankTwoComplex h t D o σ hσ).homologyπ (p + 1)).hom c = 0 ↔
          ∃ w, w ∈ (show AddSubgroup ((rankTwoComplex h t D o σ hσ).X p) from
              ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X p).deg j) ∧
            ((rankTwoComplex h t D o σ hσ).d p (p + 1)).hom w =
              ((rankTwoComplex h t D o σ hσ).iCycles (p + 1)).hom c) := by
  let K := rankTwoComplex h t D o σ hσ
  refine ⟨fun x ⟨c, hc, hx⟩ => ⟨c, hc, hx⟩, fun c hc => ⟨⟨c, hc, rfl⟩, ?_⟩⟩
  have hex := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk (K.toCycles p (p + 1))
    (K.homologyπ (p + 1)) (K.toCycles_comp_homologyπ p (p + 1)))
    (K.homologyIsCokernel p (p + 1) (by simp))
  have hi : ∀ z, (K.iCycles (p + 1)).hom ((K.toCycles p (p + 1)).hom z) =
      (K.d p (p + 1)).hom z := fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i p (p + 1))) z
  constructor
  · intro h0
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex c h0
    change (K.toCycles p (p + 1)).hom y = c at hy
    let P : ∀ n : ℤ, ℤ → AddSubgroup (K.X n) := fun n =>
      ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X n).deg
    have hP : ∀ n, DirectSum.IsInternal (P n) := fun n =>
      ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X n).isInternal
    have hd : ∀ k, ∀ m ∈ P p k, (K.d p (p + 1)).hom m ∈ P (p + 1) k := fun k m hm => by
      have h1 := GradedModuleCatB.hom_mem_deg
        ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).d p (p + 1)) hm
      simpa only [K, P, rankTwoComplex, rankTwoGradedComplex, CochainComplex.of_d] using! h1
    refine ⟨GradedModule.component (hP p) j y, GradedModule.component_mem (hP p) j y, ?_⟩
    refine (GradedModule.map_component (hP p) (hP (p + 1))
      (K.d p (p + 1)).hom.toAddMonoidHom hd j y).trans ?_
    show GradedModule.component (hP (p + 1)) j ((K.d p (p + 1)).hom y) = _
    rw [← hi, hy, GradedModule.component_of_mem (hP (p + 1)) (x := (K.iCycles (p + 1)).hom c) hc]
  · rintro ⟨w, -, hw⟩
    rw [← hi] at hw
    rw [← (ModuleCat.mono_iff_injective _).1 inferInstance hw]
    exact LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (K.toCycles_comp_homologyπ p (p + 1))) w

variable {h t D o σ hσ} {hh ht} in
/-- Property. When the ground ring lives in even degrees, only the quantum degrees of the parity
of the number of components occur; for a knot they are odd. -/
theorem homologyPart_parity (h𝒜 : ∀ n : ℤ, Odd n → ∀ r ∈ 𝒜 n, r = 0) {i j : ℤ}
    (hj : rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i j ≠ ⊥) :
    Even (j - (Fintype.card D.Component : ℤ)) ∧
      (Fintype.card D.Component = 1 → Odd j) := by
  have he : Even (j - (Fintype.card D.Component : ℤ)) := by
    by_contra hodd
    refine hj ((AddSubgroup.eq_bot_iff_forall _).2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    have h0 : ((rankTwoComplex h t D o σ hσ).iCycles i).hom z = 0 := funext fun v => by
      have hv := even_quantumDegree_sub_card D.isPlanar o v.1
      refine h𝒜 _ ?_ _ (hz v)
      rw [quantumDegree_eq_qDegree, ← qDegree_eq_cube] at hv
      change Even (v.1.qDegree +
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card - _) at hv
      rw [← Int.not_even_iff_odd]
      intro hv'
      apply hodd
      have hsum := hv'.sub hv
      simp only [rankTwoDegree] at hsum
      rw [Int.even_iff] at hsum ⊢
      omega
    have : z = 0 := (ModuleCat.mono_iff_injective _).1 inferInstance (h0.trans (map_zero _).symm)
    rw [this, map_zero]
  refine ⟨he, fun h1 => ?_⟩
  rw [h1] at he
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by push_cast at hk; omega⟩

variable {h t D o σ hσ} {hh ht} in
/-- Property. The class, when it is not zero, of a cycle of degree `k` lies in the part of degree
`j` only for `j = k`. -/
theorem mem_homologyPart_iff_of_ne_zero {i k : ℤ}
    (z : (rankTwoComplex h t D o σ hσ).cycles i)
    (hz : ((rankTwoComplex h t D o σ hσ).iCycles i).hom z ∈
      (show AddSubgroup ((rankTwoComplex h t D o σ hσ).X i) from
        ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i).deg k))
    (hne : ((rankTwoComplex h t D o σ hσ).homologyπ i).hom z ≠ 0) (j : ℤ) :
    ((rankTwoComplex h t D o σ hσ).homologyπ i).hom z ∈
      rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i j ↔ j = k := by
  refine ⟨fun hj => ?_, fun hj => hj ▸ ⟨z, hz, rfl⟩⟩
  by_contra hjk
  exact hne <| AddSubgroup.disjoint_def.1
    ((RankTwo.isInternal_rankTwoHomologyPart 𝒜 hh ht D o σ hσ i).addSubgroup_iSupIndep.pairwiseDisjoint hjk)
    hj ⟨z, hz, rfl⟩

variable {h t D} in
/-- Value. For a diagram without crossings the homology in place `0` is free on the enhanced
states, a tensor power of `A`, each in its quantum degree. -/
theorem exists_homologyEquiv_noCrossing (h0 : D.numCrossings = 0) :
    ∃ e : (rankTwoComplex h t D o σ hσ).homology 0 ≃ₗ[R] (EnhancedState D → R),
      ∀ (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (j : ℤ) x,
        x ∈ rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ 0 j ↔
          ∀ v, e x v ∈ 𝒜 (j - rankTwoDegree D o v) := by
  let K := rankTwoComplex h t D o σ hσ
  have hheight : ∀ x : EnhancedState D, x.height = 0 := fun x => by
    simp only [EnhancedState.height, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro c
    exact (Fin.cast h0 c).elim0
  have hn : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => (Fin.cast h0 c).elim0)
  have hall : ∀ x : EnhancedState D, x.height =
      0 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := fun x => by
    rw [hn, hheight]
    rfl
  have hd : K.d 0 1 = 0 := ModuleCat.hom_ext (LinearMap.ext fun f => funext fun v =>
    absurd v.2 (by rw [hheight, hn]; decide))
  have hd' : K.d (-1) 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    have hf : f = 0 := funext fun v => absurd v.2 (by rw [hheight, hn]; decide)
    rw [hf, map_zero, map_zero]
  have : IsIso (K.iCycles 0) := K.isIso_iCycles 0 1 (by simp) hd
  have : IsIso (K.homologyπ 0) := K.isIso_homologyπ (-1) 0 (by simp) hd'
  let e₁ : K.homology 0 ≃ₗ[R] K.X 0 :=
    ((asIso (K.homologyπ 0)).symm ≪≫ asIso (K.iCycles 0)).toLinearEquiv
  let f₂ : K.X 0 ≃ₗ[R] (EnhancedState D → R) :=
    LinearEquiv.funCongrLeft R R (Equiv.subtypeUnivEquiv hall).symm
  refine ⟨e₁.trans f₂, fun hh ht j x => ?_⟩
  have hz : ∀ z, e₁ ((K.homologyπ 0).hom z) = (K.iCycles 0).hom z := fun z => by
    show ((K.homologyπ 0) ≫ ((asIso (K.homologyπ 0)).symm ≪≫ asIso (K.iCycles 0)).hom).hom z = _
    rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, IsIso.hom_inv_id_assoc]
  constructor
  · rintro ⟨z, hz', rfl⟩ v
    show e₁ ((K.homologyπ 0).hom z) _ ∈ _
    rw [hz]
    exact hz' ⟨v, hall v⟩
  · intro hx
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).1 inferInstance x
    refine ⟨z, fun w => ?_, rfl⟩
    have := hx w.1
    rw [show (e₁.trans f₂) ((K.homologyπ 0).hom z) w.1 =
      e₁ ((K.homologyπ 0).hom z) w from rfl, hz] at this
    exact this

end General

/-- Property. Extension of scalars along a homomorphism of rings `φ` carries the complex of `h`,
`t` to the complex of `φ h`, `φ t`. -/
theorem extendScalars_iso {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (h t : R)
    (D : PD) (o : D.Orientation) (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) :
    Nonempty (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (rankTwoComplex h t D o σ hσ) ≅ rankTwoComplex (φ h) (φ t) D o σ hσ) :=
  RankTwo.nonempty_extendScalarsIso φ h t D o σ hσ

/-- Give-back. With the standard signs the homology at `h = t = 0` is the sum over the quantum
degrees of Khovanov homology, and at `h = 0`, `t = 1` over `ℚ` it is Lee homology. -/
theorem homology_zero_zero_and_zero_one {R : Type} [CommRing R] (D : PD) (o : D.Orientation) (i : ℤ) :
    Nonempty ((rankTwoComplex (0 : R) 0 D o edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign D)).homology i ≃ₗ[R]
        DirectSum ℤ fun j => homology R D o i j) ∧
      Nonempty ((rankTwoComplex (0 : ℚ) 1 D o edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign D)).homology i ≃ₗ[ℚ]
        leeHomologyDegree D o i) :=
  ⟨RankTwo.nonempty_khovanovHomologyEquiv o (SignAssignmentSanity.isSignAssignment_edgeSign D) i, RankTwo.nonempty_leeHomologyEquiv o (SignAssignmentSanity.isSignAssignment_edgeSign D) i⟩

/-- Value. On the round circle `1` has the degree `-1` and `X` the degree `1`. -/
theorem degree_unknot :
    rankTwoDegree unknot (unlinkOrientation 1 fun _ => true) (mk unknot (st0 1) [] []) = -1 ∧
      rankTwoDegree unknot (unlinkOrientation 1 fun _ => true) (mk unknot (st0 1) [] [loop]) =
        1 := by
  decide

/-- Value. On the curl with one negative crossing the generators `1`, `X` of the place `-1` have
the degrees `1`, `3`, and `1 ⊗ 1`, `X ⊗ 1`, `X ⊗ X` in the place `0` the degrees `-1`, `1`, `3`:
the differential `Δ` keeps the degree, and the homology sits in the degrees of the circle. -/
theorem degree_kinkNeg :
    rankTwoDegree kinkNeg kinkNegOrientation (mk kinkNeg (nst false) [] []) = 1 ∧
      rankTwoDegree kinkNeg kinkNegOrientation (mk kinkNeg (nst false) [nd 0] []) = 3 ∧
      rankTwoDegree kinkNeg kinkNegOrientation (mk kinkNeg (nst true) [] []) = -1 ∧
      rankTwoDegree kinkNeg kinkNegOrientation (mk kinkNeg (nst true) [nd 0] []) = 1 ∧
      rankTwoDegree kinkNeg kinkNegOrientation (mk kinkNeg (nst true) [nd 0, nd 2] []) = 3 := by
  decide

/-- Value. The complex of the curl with one negative crossing sits in the places `-1` and `0`,
with the ranks `2` and `4`. -/
theorem finrank_kinkNeg :
    Module.finrank ℤ ((rankTwoComplex (0 : ℤ) 0 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg)).X (-1)) =
        2 ∧
      Module.finrank ℤ ((rankTwoComplex (0 : ℤ) 0 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg)).X 0) =
        4 ∧
      Module.finrank ℤ ((rankTwoComplex (0 : ℤ) 0 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg)).X 1) =
        0 := by
  obtain ⟨-, -, hn, -⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i : ℤ) := finrank_X (0 : ℤ) 0 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg) 1 hn i
  exact ⟨(h (-1)).trans (by decide), (h 0).trans (by decide), (h 1).trans (by decide)⟩

/-- Value. In the complex of the curl with one negative crossing at `h = 2`, `t = 3` the
differential sends the generator `1` to `1 ⊗ X + X ⊗ 1 - 2 (1 ⊗ 1)`. -/
theorem d_kinkNeg
    (w : {y : EnhancedState kinkNeg // y.height = -1 + 1 + (Finset.univ.filter fun c :
      Fin kinkNeg.numCrossings => kinkNeg.sign kinkNegOrientation c = -1).card}) :
    ((rankTwoComplex (2 : ℤ) 3 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg)).d (-1) (-1 + 1)).hom
        (gen (2 : ℤ) 3 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg) (-1)
          (mk kinkNeg (nst false) [] [])) w =
      if w.1 = mk kinkNeg (nst true) [nd 0] [] ∨ w.1 = mk kinkNeg (nst true) [nd 2] [] then 1
      else if w.1 = mk kinkNeg (nst true) [] [] then -2 else 0 :=
  (d_gen (2 : ℤ) 3 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg) (-1) _ (by decide) w).trans
    (RankTwoCubeSanity.incidence_kinkNeg w.1)

/-- Value. In the same complex it sends `X` to `X ⊗ X + 3 (1 ⊗ 1)`: the comultiplication, with
`t` on `1 ⊗ 1` and no term in `h`. -/
theorem d_kinkNeg_X
    (w : {y : EnhancedState kinkNeg // y.height = -1 + 1 + (Finset.univ.filter fun c :
      Fin kinkNeg.numCrossings => kinkNeg.sign kinkNegOrientation c = -1).card}) :
    ((rankTwoComplex (2 : ℤ) 3 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg)).d (-1) (-1 + 1)).hom
        (gen (2 : ℤ) 3 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg) (-1)
          (mk kinkNeg (nst false) [nd 0] [])) w =
      if w.1 = mk kinkNeg (nst true) [nd 0, nd 2] [] then 1
      else if w.1 = mk kinkNeg (nst true) [] [] then 3 else 0 :=
  (d_gen (2 : ℤ) 3 kinkNeg kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg) (-1) _ (by decide) w).trans
    (RankTwoCubeSanity.incidence_kinkNeg_X w.1)

/-- Value. In the complex of the kink with a positive crossing at `h = 2`, `t = 3` it sends
`X ⊗ X` to `2 X + 3`: the product. -/
theorem d_kink
    (w : {y : EnhancedState kink // y.height = 0 + 1 + (Finset.univ.filter fun c :
      Fin kink.numCrossings => kink.sign kinkOrientation c = -1).card}) :
    ((rankTwoComplex (2 : ℤ) 3 kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink)).d 0 (0 + 1)).hom
        (gen (2 : ℤ) 3 kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0
          (mk kink (kst false) [kd 0, kd 2] [])) w =
      if w.1 = mk kink (kst true) [kd 0] [] then 2
      else if w.1 = mk kink (kst true) [] [] then 3 else 0 :=
  (d_gen (2 : ℤ) 3 kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0 _ (by decide) w).trans
    (RankTwoCubeSanity.incidence_kink w.1)

/-- Value. In the homology of the round circle over a non-zero graded ring the class of `1` lies in
the part of degree `-1` and not in that of degree `1`. -/
theorem homologyPart_unknot {R : Type} [CommRing R] [Nontrivial R] {τ : Type} [SetLike τ R]
    [AddSubgroupClass τ R] (𝒜 : ℤ → τ) [GradedRing 𝒜] (h t : R) (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)
    (z : (rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
      edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)).cycles 0)
    (hz : ((rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
      edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)).iCycles 0).hom z =
        fun v => if v.1 = mk unknot (st0 1) [] [] then 1 else 0) :
    ((rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
        edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)).homologyπ 0).hom z ∈
      rankTwoHomologyPart h t 𝒜 hh ht unknot
        (unlinkOrientation 1 fun _ => true) edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot) 0 (-1) ∧
    ((rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
        edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)).homologyπ 0).hom z ∉
      rankTwoHomologyPart h t 𝒜 hh ht unknot
        (unlinkOrientation 1 fun _ => true) edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot) 0 1 := by
  let K := rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
    edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)
  have hd : K.d (-1) 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    have hf : f = 0 := funext fun v => absurd v.2 (by
      have : (v.1.height : ℤ) = 0 := by
        simp only [EnhancedState.height, Nat.cast_eq_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro x
        exact x.elim0
      rw [this]
      decide)
    rw [hf, map_zero, map_zero]
  have : IsIso (K.homologyπ 0) := K.isIso_homologyπ (-1) 0 (by simp) hd
  refine ⟨⟨z, ?_, rfl⟩, ?_⟩
  · show (K.iCycles 0).hom z ∈ (show AddSubgroup (K.X 0) from
      ((rankTwoGradedComplex h t 𝒜 hh ht unknot
        (unlinkOrientation 1 fun _ => true) edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)).X 0).deg (-1))
    rw [hz]
    refine (smul_gen_mem_deg_iff h t unknot _ edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot) 𝒜 hh ht
      0 _ (by decide) 1 (-1)).2 ?_
    rw [degree_unknot.1, sub_self]
    exact SetLike.one_mem_graded 𝒜
  · rintro ⟨z', hz', e⟩
    have e' : z' = z := by
      have := congrArg (inv (K.homologyπ 0)).hom e
      simpa [← LinearMap.comp_apply, ← ModuleCat.hom_comp] using this
    subst e'
    have h1 : (K.iCycles 0).hom z' ∈ (show AddSubgroup (K.X 0) from
      ((rankTwoGradedComplex h t 𝒜 hh ht unknot
        (unlinkOrientation 1 fun _ => true) edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)).X 0).deg 1) := hz'
    rw [hz] at h1
    have h2 := (smul_gen_mem_deg_iff h t unknot _ edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot) 𝒜
      hh ht 0 _ (by decide) 1 1).1 h1
    rw [degree_unknot.1] at h2
    exact absurd (DirectSum.degree_eq_of_mem_mem 𝒜 h2 (SetLike.one_mem_graded 𝒜) one_ne_zero)
      (by decide)

/-- Property. The class of `1` of the previous test exists: the generator is a cycle. -/
theorem exists_cycle_unknot {R : Type} [CommRing R] (h t : R) :
    ∃ z : (rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
        edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)).cycles 0,
      ((rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
        edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)).iCycles 0).hom z =
          fun v => if v.1 = mk unknot (st0 1) [] [] then 1 else 0 := by
  set K := rankTwoComplex h t unknot (unlinkOrientation 1 fun _ => true)
    edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign unknot)
  have hd : K.d 0 1 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun v => absurd v.2 (by
      have : (v.1.height : ℤ) = 0 := by
        simp only [EnhancedState.height, Nat.cast_eq_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro x
        exact x.elim0
      rw [this]
      decide))
  have : IsIso (K.iCycles 0) := K.isIso_iCycles 0 1 (by simp) hd
  refine ⟨(inv (K.iCycles 0)).hom
    (fun v => if v.1 = mk unknot (st0 1) [] [] then 1 else 0), ?_⟩
  show (inv (K.iCycles 0) ≫ K.iCycles 0).hom _ = _
  rw [IsIso.inv_hom_id]
  rfl

/-- Value. In the kink with a positive crossing the quantum degrees of the generators carry the
shift by the number of positive crossings. -/
theorem degree_kink :
    rankTwoDegree kink kinkOrientation (mk kink (kst false) [] []) = -3 ∧
      rankTwoDegree kink kinkOrientation (mk kink (kst false) [kd 0] []) = -1 ∧
      rankTwoDegree kink kinkOrientation (mk kink (kst false) [kd 0, kd 2] []) = 1 ∧
      rankTwoDegree kink kinkOrientation (mk kink (kst true) [] []) = -3 ∧
      rankTwoDegree kink kinkOrientation (mk kink (kst true) [kd 0] []) = -1 := by
  decide

/-- Example and value. Over `ℤ[h, t]` with `deg h = 2`, `deg t = 4`, on the curl with one
positive crossing: in place `0` the generator `X ⊗ X` has degree `1` and not `3`, and both parts
`h X` and `t` of its image in place `1` have degree `1`. On the curl with one negative crossing
the generator `1` of place `-1` has degree `1` and not `-1`. -/
theorem gradedComplex_universal_kinks :
    let C := rankTwoGradedComplex universalH universalT universalGrading
      RankTwoGradingSanity.variables_mem.1 RankTwoGradingSanity.variables_mem.2 kink
      kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink)
    let C' := rankTwoGradedComplex universalH universalT universalGrading
      RankTwoGradingSanity.variables_mem.1 RankTwoGradingSanity.variables_mem.2 kinkNeg
      kinkNegOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg)
    ((fun v => if v.1 = mk kink (kst false) [kd 0, kd 2] [] then 1 else 0) ∈ (C.X 0).deg 1 ∧
      (fun v => if v.1 = mk kink (kst false) [kd 0, kd 2] [] then 1 else 0) ∉ (C.X 0).deg 3 ∧
      (fun v => if v.1 = mk kink (kst true) [kd 0] [] then universalH else 0) ∈ (C.X 1).deg 1 ∧
      (fun v => if v.1 = mk kink (kst true) [] [] then universalT else 0) ∈ (C.X 1).deg 1) ∧
    ((fun v => if v.1 = mk kinkNeg (nst false) [] [] then 1 else 0) ∈ (C'.X (-1)).deg 1 ∧
      (fun v => if v.1 = mk kinkNeg (nst false) [] [] then 1 else 0) ∉ (C'.X (-1)).deg (-1)) := by
  intro C C'
  have h0 : (1 : MvPolynomial (Fin 2) ℤ) ∈ universalGrading 0 := SetLike.one_mem_graded _
  have hne : ∀ n : ℤ, n ≠ 0 → (1 : MvPolynomial (Fin 2) ℤ) ∉ universalGrading n := fun n hn e =>
    hn (MvPolynomial.IsWeightedHomogeneous.inj_right one_ne_zero e h0)
  refine ⟨⟨(smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ 0 _ (by decide) _ 1).2 ?_, fun e => ?_,
    (smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ 1 _ (by decide) _ 1).2 ?_,
    (smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ 1 _ (by decide) _ 1).2 ?_⟩,
    (smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ (-1) _ (by decide) _ 1).2 ?_, fun e => ?_⟩
  · rw [degree_kink.2.2.1]
    exact h0
  · have e' := (smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ 0 _ (by decide) _ 3).1 e
    rw [degree_kink.2.2.1] at e'
    exact hne _ (by decide) e'
  · rw [degree_kink.2.2.2.2]
    exact RankTwoGradingSanity.variables_mem.1
  · rw [degree_kink.2.2.2.1]
    exact RankTwoGradingSanity.variables_mem.2
  · rw [degree_kinkNeg.1]
    exact h0
  · have e' := (smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ (-1) _ (by decide) _ (-1)).1 e
    rw [degree_kinkNeg.1] at e'
    exact hne _ (by decide) e'

/-- Value. The complex of the kink with a positive crossing sits in the degrees `0` and `1`, with
ranks `4` and `2`. -/
theorem finrank_kink :
    Module.finrank ℤ ((rankTwoComplex (0 : ℤ) 0 kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink)).X 0) = 4 ∧
      Module.finrank ℤ ((rankTwoComplex (0 : ℤ) 0 kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink)).X 1) = 2 ∧
      Module.finrank ℤ
        ((rankTwoComplex (0 : ℤ) 0 kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink)).X (-1)) = 0 := by
  obtain ⟨hn, -, -, -⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i : ℤ) := finrank_X (0 : ℤ) 0 kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0 hn i
  exact ⟨(h 0).trans (by decide), (h 1).trans (by decide), (h (-1)).trans (by decide)⟩

/-- Value. On the Hopf link with two positive crossings, at `h = t = 0`, the class of `1 ⊗ 1` in
the place `2` lies in the part of degree `-6` and in no other. -/
theorem homologyPart_hopf {R : Type} [CommRing R] [Nontrivial R] {τ : Type} [SetLike τ R]
    [AddSubgroupClass τ R] (𝒜 : ℤ → τ) [GradedRing 𝒜] :
    ∃ x : (rankTwoComplex (0 : R) 0 hopf hopfOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign hopf)).homology 2,
      ∀ j, (x ∈ rankTwoHomologyPart (0 : R) 0 𝒜 (zero_mem _) (zero_mem _) hopf hopfOrientation
        edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign hopf) 2 j ↔ j = -6) := by
  set K := rankTwoComplex (0 : R) 0 hopf hopfOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign hopf)
  have hn : (Finset.univ.filter fun c : Fin hopf.numCrossings =>
      hopf.sign hopfOrientation c = -1).card = 0 := by decide
  let top : {x : EnhancedState hopf // x.height = 2 + (Finset.univ.filter fun c :
      Fin hopf.numCrossings => hopf.sign hopfOrientation c = -1).card} :=
    ⟨mk hopf (hst true true) [] [], by decide⟩
  have hdeg : rankTwoDegree hopf hopfOrientation top.1 = -6 := by decide
  have hd : K.d 2 3 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun v => absurd v.2 ?_)
    have h2 : v.1.height ≤ 2 := by
      simp only [EnhancedState.height]
      exact_mod_cast (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 2))
    omega
  have : IsIso (K.iCycles 2) := K.isIso_iCycles 2 3 (by simp) hd
  let z : K.cycles 2 := (inv (K.iCycles 2)).hom (fun v => if v.1 = top.1 then 1 else 0)
  have hz : (K.iCycles 2).hom z = fun v => if v.1 = top.1 then 1 else 0 := by
    show (inv (K.iCycles 2) ≫ K.iCycles 2).hom _ = _
    rw [IsIso.inv_hom_id]
    rfl
  refine ⟨(K.homologyπ 2).hom z, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨z', hz', e⟩
    by_contra hj
    have hex := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk (K.toCycles 1 2)
      (K.homologyπ 2) (K.toCycles_comp_homologyπ 1 2)) (K.homologyIsCokernel 1 2 (by simp))
    obtain ⟨y, hy : (K.toCycles 1 2).hom y = z' - z⟩ :=
      (ShortComplex.moduleCat_exact_iff _).1 hex (z' - z) (by
        show (K.homologyπ 2).hom (z' - z) = 0
        rw [map_sub, sub_eq_zero]
        exact e)
    have hi : (K.iCycles 2).hom ((K.toCycles 1 2).hom y) = (K.d 1 2).hom y :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i 1 2)) y
    rw [hy, map_sub, hz] at hi
    have hcol : (K.d 1 2).hom y top = 0 := by
      have hkey : ∀ x : EnhancedState hopf, x.height = 1 →
          rankTwoIncidence (0 : R) 0 hopf edgeSign
              (SignAssignmentSanity.isSignAssignment_edgeSign _) x top.1 = 0 := fun x hx => by
        have h0 : ∀ x : EnhancedState hopf, x.height = 1 → rankTwoIncidence (0 : ℤ) 0 hopf
            edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign _) x (mk hopf (hst true true) [] []) = 0 := by decide +kernel
        have h1 := RankTwoCubeSanity.incidence_map (0 : ℤ) 0 (Int.castRingHom R) hopf edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _) x
          top.1
        rw [h0 x hx, map_zero] at h1
        exact h1.symm
      have hd' : (K.d 1 2).hom y = Matrix.vecMul y (Matrix.of
          fun (x : {x : EnhancedState hopf // x.height = 1 + (Finset.univ.filter fun c :
              Fin hopf.numCrossings => hopf.sign hopfOrientation c = -1).card})
            (w : {w : EnhancedState hopf // w.height = 1 + 1 + (Finset.univ.filter fun c :
              Fin hopf.numCrossings => hopf.sign hopfOrientation c = -1).card}) =>
            rankTwoIncidence (0 : R) 0 hopf edgeSign
                (SignAssignmentSanity.isSignAssignment_edgeSign _) x.1 w.1) :=
        congrArg (fun φ : (rankTwoComplex (0 : R) 0 hopf hopfOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign hopf)).X 1 ⟶
          (rankTwoComplex (0 : R) 0 hopf hopfOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign hopf)).X (1 + 1) => φ.hom y)
          (CochainComplex.of_d _ _ 1)
      rw [hd']
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun x _ => ?_
      show y x * rankTwoIncidence (0 : R) 0 hopf edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _) x.1 top.1 = 0
      rw [hkey x.1 (by rw [x.2, hn]; rfl), mul_zero]
    have h1 := congrFun hi top
    rw [hcol] at h1
    have h2 : (K.iCycles 2).hom z' top ∈ 𝒜 (j - -6) := hdeg ▸ hz' top
    have h3 : (K.iCycles 2).hom z' top = 1 := by
      have h4 : (K.iCycles 2).hom z' top - (if top.1 = top.1 then (1 : R) else 0) = 0 := h1
      rwa [if_pos rfl, sub_eq_zero] at h4
    rw [h3] at h2
    have := DirectSum.degree_eq_of_mem_mem 𝒜 h2 (SetLike.one_mem_graded 𝒜) one_ne_zero
    omega
  · rintro rfl
    refine ⟨z, ?_, rfl⟩
    show (K.iCycles 2).hom z ∈ (show AddSubgroup (K.X 2) from
      ((rankTwoGradedComplex (0 : R) 0 𝒜 (zero_mem _) (zero_mem _) hopf hopfOrientation
        edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign hopf)).X 2).deg (-6))
    rw [hz]
    refine (smul_gen_mem_deg_iff (0 : R) 0 hopf _ edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign hopf) 𝒜 (zero_mem _) (zero_mem _)
      2 _ top.2 1 (-6)).2 ?_
    rw [hdeg, sub_self]
    exact SetLike.one_mem_graded 𝒜

/-- A row of the matrix of the curl with one positive crossing at a generator other than `X ⊗ X`
does not depend on `h` and `t`. -/
theorem incidence_kink_cast {R : Type u} [CommRing R] (h t : R) (x w : EnhancedState kink)
    (hs : x.state = kst false)
    (hl : (x.label (kink.dartCircle x.state (kd 0)) &&
      x.label (kink.dartCircle x.state (kd 2))) = false) :
    rankTwoIncidence h t kink edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign _) x w =
      ((rankTwoIncidence (0 : ℤ) 0 kink edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _) x w : ℤ) : R) := by
  have hne : ∀ c : kink.Crossing,
      kink.dartCircle (kst false) (c, 0) ≠ kink.dartCircle (kst false) (c, 2) := by decide
  unfold rankTwoIncidence rankTwoEdgeCoeff
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  simp only [kd] at hl
  split_ifs with h1 h2 h3
  · unfold rankTwoMulCoeff
    rw [hl]
    simp
  · exact absurd h3.1 (by rw [hs]; exact hne _)
  all_goals simp

/-- Value. In the complex of the curl with one positive crossing the differential into the place
`1` is onto for every `h` and `t`, as it must be for a complex equivalent to that of the circle:
`1 ⊗ 1` goes to `1` and `1 ⊗ X` to `X`. -/
theorem d_kink_surjective {R : Type u} [CommRing R] (h t : R) :
    Function.Surjective
      ((rankTwoComplex h t kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink)).d 0 (0 + 1)).hom := by
  intro f
  have hall : ∀ w : {y : EnhancedState kink // y.height = 0 + 1 + (Finset.univ.filter fun c :
      Fin kink.numCrossings => kink.sign kinkOrientation c = -1).card},
      (w.1 = mk kink (kst true) [] [] ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
            (SignAssignmentSanity.isSignAssignment_edgeSign _) (mk kink (kst false) [] []) w.1 = 1 ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
            (SignAssignmentSanity.isSignAssignment_edgeSign _)
                (mk kink (kst false) [kd 2] []) w.1 = 0) ∨
      (w.1 = mk kink (kst true) [kd 0] [] ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
            (SignAssignmentSanity.isSignAssignment_edgeSign _) (mk kink (kst false) [] []) w.1 = 0 ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
            (SignAssignmentSanity.isSignAssignment_edgeSign _)
                (mk kink (kst false) [kd 2] []) w.1 = 1) := by
    decide
  refine ⟨f ⟨mk kink (kst true) [] [], by decide⟩ •
      gen h t kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0 (mk kink (kst false) [] []) +
    f ⟨mk kink (kst true) [kd 0] [], by decide⟩ •
      gen h t kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0 (mk kink (kst false) [kd 2] []), funext fun w => ?_⟩
  rw [map_add, map_smul, map_smul]
  show f _ * ((rankTwoComplex h t kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink)).d 0 (0 + 1)).hom
      (gen h t kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0 _) w +
    f _ * ((rankTwoComplex h t kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink)).d 0 (0 + 1)).hom
      (gen h t kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0 _) w = f w
  rw [d_gen h t kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0 _ (by decide) w,
    d_gen h t kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0 _ (by decide) w,
    incidence_kink_cast h t _ _ rfl (by decide), incidence_kink_cast h t _ _ rfl (by decide)]
  rcases hall w with ⟨hw, h1, h2⟩ | ⟨hw, h1, h2⟩
  all_goals
    rw [h1, h2]
    simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add]
    exact congrArg f (Subtype.ext hw.symm)

/-- Property. The complexes of two sign assignments are isomorphic, and so are the complexes of
graded modules, by isomorphisms that keep the degree. -/
theorem sign_independence {R : Type u} [CommRing R] (h t : R) {τ : Type w} [SetLike τ R]
    [AddSubgroupClass τ R] (𝒜 : ℤ → τ) [GradedRing 𝒜] (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (D : PD)
    (o : D.Orientation) (σ σ' : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ)
    (hσ' : IsSignAssignment D σ') :
    Nonempty (rankTwoComplex h t D o σ hσ ≅ rankTwoComplex h t D o σ' hσ') ∧
      Nonempty (rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ ≅
        rankTwoGradedComplex h t 𝒜 hh ht D o σ' hσ') :=
  ⟨RankTwo.nonempty_rankTwoComplexIso_of_signs h t o hσ hσ',
    RankTwo.nonempty_rankTwoGradedComplexIso_of_signs 𝒜 hh ht o hσ hσ'⟩

/-- Property. The complex of any parameters `h`, `t` is the extension of scalars of that of `F₅`
along the homomorphism of `ℤ[h, t]` with these values, for every sign assignment. -/
theorem complex_of_universal {S : Type} [CommRing S] (h t : S) (D : PD) (o : D.Orientation)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) :
    Nonempty (((ModuleCat.extendScalars (MvPolynomial.eval₂Hom (Int.castRingHom S)
        ![h, t])).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (rankTwoComplex universalH universalT D o σ hσ) ≅ rankTwoComplex h t D o σ hσ) := by
  have := extendScalars_iso (MvPolynomial.eval₂Hom (Int.castRingHom S) ![h, t]) universalH
    universalT D o σ hσ
  simpa using! this

/-- Value. On the curl with one positive crossing `X ⊗ X` goes to `h X + t` for every `h`, `t`. -/
theorem incidence_kink_mul {R : Type u} [CommRing R] (h t : R) (w : EnhancedState kink) :
    rankTwoIncidence h t kink edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign _)
        (mk kink (kst false) [kd 0, kd 2] []) w =
      if w = mk kink (kst true) [kd 0] [] then h
      else if w = mk kink (kst true) [] [] then t else 0 := by
  have hout : ∀ w : EnhancedState kink, w = mk kink (kst true) [kd 0] [] ∨
      w = mk kink (kst true) [] [] ∨
      ¬ w.state = Function.update (kst false) (0 : Fin 1) true := by decide
  have hsum : ∀ f : kink.Crossing → R, ∑ c, f c = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
  unfold rankTwoIncidence
  rw [hsum]
  rcases hout w with rfl | rfl | hw
  · simp +decide [edgeSign, rankTwoEdgeCoeff, rankTwoMulCoeff, mk, kst, kd]
  · simp +decide [edgeSign, rankTwoEdgeCoeff, rankTwoMulCoeff, mk, kst, kd]
  · rw [if_neg, if_neg]
    · simp [rankTwoEdgeCoeff, mk, hw]
    · rintro rfl; exact hw (by decide)
    · rintro rfl; exact hw (by decide)

/-- Example and value. For `F₃`, over `ℤ[t]` with `t` of degree `4` and `h = 0`, the differential
of the curl with one positive crossing sends `X ⊗ X`, of degree `1`, to `t` times `1`, of degree
`1` as well. -/
theorem gradedComplex_kink_ringOfT :
    letI := MvPolynomial.weightedGradedAlgebra ℤ (fun _ : Fin 1 => (4 : ℤ))
    ∀ (ht : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ∈
        MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ : Fin 1 => (4 : ℤ)) 4),
      let 𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ : Fin 1 => (4 : ℤ))
      let C := rankTwoGradedComplex (0 : MvPolynomial (Fin 1) ℤ) (MvPolynomial.X 0) 𝒜
        (zero_mem _) ht kink kinkOrientation edgeSign
        (SignAssignmentSanity.isSignAssignment_edgeSign kink)
      (fun v => if v.1 = mk kink (kst false) [kd 0, kd 2] [] then 1 else 0) ∈ (C.X 0).deg 1 ∧
      (fun v => if v.1 = mk kink (kst true) [] [] then MvPolynomial.X 0 else 0) ∈ (C.X 1).deg 1 ∧
      ∀ w, ((rankTwoComplex (0 : MvPolynomial (Fin 1) ℤ) (MvPolynomial.X 0) kink kinkOrientation
          edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign kink)).d 0 (0 + 1)).hom
          (gen _ _ kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign
            kink) 0 (mk kink (kst false) [kd 0, kd 2] [])) w =
        if w.1 = mk kink (kst true) [] [] then MvPolynomial.X 0 else 0 := by
  let := MvPolynomial.weightedGradedAlgebra ℤ (fun _ : Fin 1 => (4 : ℤ))
  intro ht 𝒜 C
  refine ⟨(smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ 0 _ (by decide) _ 1).2 ?_,
    (smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ 1 _ (by decide) _ 1).2 ?_, fun w => ?_⟩
  · rw [degree_kink.2.2.1]
    exact SetLike.one_mem_graded 𝒜
  · rw [degree_kink.2.2.2.1]
    exact ht
  · rw [d_gen _ _ _ _ _ _ 0 _ (by decide) w, incidence_kink_mul]
    by_cases hw : w.1 = mk kink (kst true) [] [] <;> simp +decide [hw]

/-- Example and value. For Bar-Natan's `F₆`, over `𝔽₂[H]` with `H` of degree `2` and `t = 0`, the
differential of the curl with one positive crossing sends `X ⊗ X`, of degree `1`, to `H` times
`X`, of degree `1` as well. -/
theorem gradedComplex_kink_barNatan :
    letI := MvPolynomial.weightedGradedAlgebra (ZMod 2) (fun _ : Fin 1 => (2 : ℤ))
    ∀ (hH : (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ∈
        MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) (fun _ : Fin 1 => (2 : ℤ)) 2),
      let 𝒜 := MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) (fun _ : Fin 1 => (2 : ℤ))
      let C := rankTwoGradedComplex (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) 0 𝒜
        hH (zero_mem _) kink kinkOrientation edgeSign
        (SignAssignmentSanity.isSignAssignment_edgeSign kink)
      (fun v => if v.1 = mk kink (kst false) [kd 0, kd 2] [] then 1 else 0) ∈ (C.X 0).deg 1 ∧
      (fun v => if v.1 = mk kink (kst true) [kd 0] [] then MvPolynomial.X 0 else 0) ∈
        (C.X 1).deg 1 ∧
      ∀ w, ((rankTwoComplex (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) 0 kink
          kinkOrientation edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign kink)).d 0 (0 + 1)).hom
          (gen _ _ kink kinkOrientation edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign
            kink) 0 (mk kink (kst false) [kd 0, kd 2] [])) w =
        if w.1 = mk kink (kst true) [kd 0] [] then MvPolynomial.X 0 else 0 := by
  let := MvPolynomial.weightedGradedAlgebra (ZMod 2) (fun _ : Fin 1 => (2 : ℤ))
  intro hH 𝒜 C
  refine ⟨(smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ 0 _ (by decide) _ 1).2 ?_,
    (smul_gen_mem_deg_iff _ _ _ _ _ _ _ _ _ 1 _ (by decide) _ 1).2 ?_, fun w => ?_⟩
  · rw [degree_kink.2.2.1]
    exact SetLike.one_mem_graded 𝒜
  · rw [degree_kink.2.2.2.2]
    exact hH
  · rw [d_gen _ _ _ _ _ _ 0 _ (by decide) w, incidence_kink_mul]
    by_cases hw : w.1 = mk kink (kst true) [kd 0] [] <;> simp +decide [hw]

/-- Property. The degree of a generator is twice the number of circles labelled `X`, which is its
degree in the tensor power of `A` with `X` in degree `2`, minus the numbers of circles and of
1-smoothings, plus `2 n₋ - n₊`. -/
theorem degree_eq (D : PD) (o : D.Orientation) (x : EnhancedState D) :
    rankTwoDegree D o x = 2 * (Finset.univ.filter fun C => x.label C = true).card -
        Finset.card (Finset.univ : Finset (D.Circle x.state)) - x.height +
      (2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (D.Circle x.state)))
    fun C => x.label C = true
  simp only [Bool.not_eq_true] at h
  unfold rankTwoDegree EnhancedState.qDegree
  omega

/-- Property. Read in the tensor powers of `A`, with `h`, `t`, `X` in degrees `2`, `4`, `2`, an
edge that lowers the number of circles by one has degree `0` and one that raises it by one degree
`2`: an entry from `x` to `y` has the degree `2 (#X x - #X y) + (k y - k x) + 1`, `k` the numbers
of circles, which is what makes the differential of the complex keep the degree. -/
theorem incidence_degree {R : Type u} [CommRing R] (h t : R) {τ : Type w} [SetLike τ R]
    [AddSubgroupClass τ R] (𝒜 : ℤ → τ) [GradedRing 𝒜] (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (D : PD)
    (o : D.Orientation) (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ)
    (x y : EnhancedState D) (hxy : y.height = x.height + 1) :
    rankTwoIncidence h t D σ hσ x y ∈
      𝒜 (2 * ((Finset.univ.filter fun C => x.label C = true).card -
          (Finset.univ.filter fun C => y.label C = true).card : ℤ) +
        ((Finset.card (Finset.univ : Finset (D.Circle y.state)) : ℤ) -
          Finset.card (Finset.univ : Finset (D.Circle x.state))) + 1) := by
  have h1 := rankTwoIncidence_mem 𝒜 hh ht hσ o x y
  rw [degree_eq, degree_eq, hxy] at h1
  convert h1 using 2
  ring

/-- Value. On the curl with one negative crossing `1` goes to `1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)` and
`X` to `X ⊗ X + t (1 ⊗ 1)`, for every `h` and `t`. -/
theorem incidence_kinkNeg_comul {R : Type u} [CommRing R] (h t : R) (w : EnhancedState kinkNeg) :
    rankTwoIncidence h t kinkNeg edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign _)
        (mk kinkNeg (nst false) [] []) w =
      (if w = mk kinkNeg (nst true) [nd 0] [] ∨ w = mk kinkNeg (nst true) [nd 2] [] then 1
        else if w = mk kinkNeg (nst true) [] [] then -h else 0) ∧
    rankTwoIncidence h t kinkNeg edgeSign (SignAssignmentSanity.isSignAssignment_edgeSign _)
        (mk kinkNeg (nst false) [nd 0] []) w =
      (if w = mk kinkNeg (nst true) [nd 0, nd 2] [] then 1
        else if w = mk kinkNeg (nst true) [] [] then t else 0) := by
  have hout : ∀ w : EnhancedState kinkNeg, w = mk kinkNeg (nst true) [nd 0] [] ∨
      w = mk kinkNeg (nst true) [nd 2] [] ∨ w = mk kinkNeg (nst true) [nd 0, nd 2] [] ∨
      w = mk kinkNeg (nst true) [] [] ∨
      ¬ w.state = Function.update (nst false) (0 : Fin 1) true := by decide
  have hsum : ∀ f : kinkNeg.Crossing → R, ∑ c, f c = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
  unfold rankTwoIncidence
  rw [hsum, hsum]
  rcases hout w with rfl | rfl | rfl | rfl | hw
  iterate 4
    constructor <;> simp +decide [edgeSign, rankTwoEdgeCoeff, rankTwoComulCoeff, mk, nst, nd]
  constructor <;> rw [if_neg, if_neg]
  · simp [rankTwoEdgeCoeff, mk, hw]
  · rintro rfl; exact hw (by decide)
  · rintro (rfl | rfl) <;> exact hw (by decide)
  · simp [rankTwoEdgeCoeff, mk, hw]
  · rintro rfl; exact hw (by decide)
  · rintro rfl; exact hw (by decide)

/-- Value. For every `h` and `t` the homology of the curl with one negative crossing vanishes in
the place `-1`, and the class of `1 ⊗ 1` in the place `0` is not zero: it lies in the part of
degree `-1`, as for the circle, and in no other. -/
theorem homology_kinkNeg {R : Type} [CommRing R] [Nontrivial R] {τ : Type} [SetLike τ R]
    [AddSubgroupClass τ R] (𝒜 : ℤ → τ) [GradedRing 𝒜] (h t : R) (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) :
    Subsingleton ((rankTwoComplex h t kinkNeg kinkNegOrientation edgeSign
        (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg)).homology (-1)) ∧
      ∃ x : (rankTwoComplex h t kinkNeg kinkNegOrientation edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg)).homology 0,
        x ≠ 0 ∧ ∀ j, (x ∈ rankTwoHomologyPart h t 𝒜 hh ht kinkNeg kinkNegOrientation edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg) 0 j ↔ j = -1) := by
  set K := rankTwoComplex h t kinkNeg kinkNegOrientation edgeSign
    (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg) with hK
  let a : {x : EnhancedState kinkNeg // x.height = -1 + (Finset.univ.filter fun c :
      Fin kinkNeg.numCrossings => kinkNeg.sign kinkNegOrientation c = -1).card} :=
    ⟨mk kinkNeg (nst false) [] [], by decide⟩
  let b : {x : EnhancedState kinkNeg // x.height = -1 + (Finset.univ.filter fun c :
      Fin kinkNeg.numCrossings => kinkNeg.sign kinkNegOrientation c = -1).card} :=
    ⟨mk kinkNeg (nst false) [nd 0] [], by decide⟩
  have hab : ∀ v : {x : EnhancedState kinkNeg // x.height = -1 + (Finset.univ.filter fun c :
      Fin kinkNeg.numCrossings => kinkNeg.sign kinkNegOrientation c = -1).card},
      v.1 = a.1 ∨ v.1 = b.1 := by decide
  have hd : ∀ (f : K.X (-1)) w, (K.d (-1) (-1 + 1)).hom f w =
      f a * rankTwoIncidence h t kinkNeg edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _) a.1 w.1 +
        f b * rankTwoIncidence h t kinkNeg edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _) b.1 w.1 := fun f w => by
    have hf : f = f a • gen h t kinkNeg kinkNegOrientation edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg) (-1) a.1 +
        f b • gen h t kinkNeg kinkNegOrientation edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign kinkNeg) (-1) b.1 := by
      funext v
      show f v = f a * (if v.1 = a.1 then 1 else 0) + f b * if v.1 = b.1 then 1 else 0
      rcases hab v with hv | hv <;> obtain rfl := Subtype.ext hv <;> simp +decide [a, b]
    conv_lhs => rw [hf]
    rw [map_add, map_smul, map_smul]
    exact congrArg₂ (fun u v => f a * u + f b * v) (d_gen _ _ _ _ _ _ (-1) _ a.2 w)
      (d_gen _ _ _ _ _ _ (-1) _ b.2 w)
  have hrow := incidence_kinkNeg_comul h t
  have hneg : (K.iCycles (-1)).hom = 0 := LinearMap.ext fun z => by
    set f := (K.iCycles (-1)).hom z
    have hz : (K.d (-1) (-1 + 1)).hom f = 0 :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d (-1) (-1 + 1))) z
    have ha := (hd f ⟨mk kinkNeg (nst true) [nd 0] [], by decide⟩).symm.trans (congrFun hz _)
    have hb := (hd f ⟨mk kinkNeg (nst true) [nd 0, nd 2] [], by decide⟩).symm.trans (congrFun hz _)
    rw [(hrow _).1, (hrow _).2] at ha hb
    simp +decide at ha hb
    funext v
    rcases hab v with hv | hv <;> obtain rfl := Subtype.ext hv
    exacts [ha, hb]
  refine ⟨⟨fun x y => ?_⟩, ?_⟩
  · have h0 : ∀ x : K.homology (-1), x = 0 := fun x => by
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (-1))).1 inferInstance x
      rw [show z = 0 from (ModuleCat.mono_iff_injective (K.iCycles (-1))).1 inferInstance
        ((LinearMap.congr_fun hneg z).trans (map_zero _).symm), map_zero]
    rw [h0 x, h0 y]
  have hd1 : K.d 0 1 = 0 := ModuleCat.hom_ext (LinearMap.ext fun f => funext fun v =>
    absurd v.2 (by
      have : ∀ x : EnhancedState kinkNeg, x.height ≠ 1 + (Finset.univ.filter fun c :
          Fin kinkNeg.numCrossings => kinkNeg.sign kinkNegOrientation c = -1).card := by decide
      exact this v.1))
  have : IsIso (K.iCycles 0) := K.isIso_iCycles 0 1 (by simp) hd1
  let z : K.cycles 0 := (inv (K.iCycles 0)).hom
    (fun v => if v.1 = mk kinkNeg (nst true) [] [] then 1 else 0)
  have hz : (K.iCycles 0).hom z =
      fun v => if v.1 = mk kinkNeg (nst true) [] [] then 1 else 0 := by
    show (inv (K.iCycles 0) ≫ K.iCycles 0).hom _ = _
    rw [IsIso.inv_hom_id]
    rfl
  have hne : (K.homologyπ 0).hom z ≠ 0 := fun e => by
    obtain ⟨y, hy : (K.toCycles (-1) 0).hom y = z⟩ :=
      (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
        (ShortComplex.mk (K.toCycles (-1) 0) (K.homologyπ 0) (K.toCycles_comp_homologyπ (-1) 0))
        (K.homologyIsCokernel (-1) 0 (by simp))) z e
    have hi : (K.d (-1) (-1 + 1)).hom y =
        fun v => if v.1 = mk kinkNeg (nst true) [] [] then 1 else 0 := by
      refine Eq.trans ?_ hz
      rw [← hy]
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i (-1) 0)) y).symm
    have e11 := (hd y ⟨mk kinkNeg (nst true) [] [], by decide⟩).symm.trans (congrFun hi _)
    have e1X := (hd y ⟨mk kinkNeg (nst true) [nd 2] [], by decide⟩).symm.trans (congrFun hi _)
    have eXX := (hd y ⟨mk kinkNeg (nst true) [nd 0, nd 2] [], by decide⟩).symm.trans (congrFun hi _)
    rw [(hrow _).1, (hrow _).2] at e11 e1X eXX
    simp +decide at e11 e1X eXX
    rw [e1X, eXX] at e11
    simp at e11
  refine ⟨_, hne, mem_homologyPart_iff_of_ne_zero 𝒜 z ?_ hne⟩
  rw [hz]
  refine (smul_gen_mem_deg_iff h t kinkNeg _ edgeSign _ 𝒜 hh ht 0 _ (by decide) 1 (-1)).2 ?_
  rw [degree_kinkNeg.2.2.1, sub_self]
  exact SetLike.one_mem_graded 𝒜

/-- Value. For every `h` and `t` the homology of the curl with one positive crossing vanishes in
the place `1`, and in the place `0` the cycles `X ⊗ 1 - 1 ⊗ X` and
`X ⊗ X - h (1 ⊗ X) - t (1 ⊗ 1)` give classes that lie in the parts of degrees `-1` and `1`, as
for the circle, and in no others. -/
theorem homology_kink {R : Type} [CommRing R] [Nontrivial R] {τ : Type} [SetLike τ R]
    [AddSubgroupClass τ R] (𝒜 : ℤ → τ) [GradedRing 𝒜] (h t : R) (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) :
    Subsingleton ((rankTwoComplex h t kink kinkOrientation edgeSign
        (SignAssignmentSanity.isSignAssignment_edgeSign kink)).homology 1) ∧
      ∃ z : Bool → (rankTwoComplex h t kink kinkOrientation edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign kink)).cycles 0,
        ((rankTwoComplex h t kink kinkOrientation edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign kink)).iCycles 0).hom (z false) =
          (fun v => if v.1 = mk kink (kst false) [kd 0] [] then 1
            else if v.1 = mk kink (kst false) [kd 2] [] then -1 else 0) ∧
        ((rankTwoComplex h t kink kinkOrientation edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign kink)).iCycles 0).hom (z true) =
          (fun v => if v.1 = mk kink (kst false) [kd 0, kd 2] [] then 1
            else if v.1 = mk kink (kst false) [kd 2] [] then -h
            else if v.1 = mk kink (kst false) [] [] then -t else 0) ∧
        ∀ b j, (((rankTwoComplex h t kink kinkOrientation edgeSign
              (SignAssignmentSanity.isSignAssignment_edgeSign kink)).homologyπ 0).hom (z b) ∈
            rankTwoHomologyPart h t 𝒜 hh ht kink kinkOrientation edgeSign
              (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0 j ↔
          j = if b then 1 else -1) := by
  set K := rankTwoComplex h t kink kinkOrientation edgeSign
    (SignAssignmentSanity.isSignAssignment_edgeSign kink) with hK
  have hsurj : Function.Surjective (K.d 0 (0 + 1)).hom := d_kink_surjective h t
  refine ⟨⟨fun x y => ?_⟩, ?_⟩
  · have h0 : ∀ x : K.homology 1, x = 0 := fun x => by
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 1)).1 inferInstance x
      obtain ⟨y, hy⟩ := hsurj ((K.iCycles 1).hom z)
      have : (K.toCycles 0 1).hom y = z :=
        (ModuleCat.mono_iff_injective (K.iCycles 1)).1 inferInstance
          ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i 0 1)) y).trans hy)
      rw [← this]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_comp_homologyπ 0 1)) y
    rw [h0 x, h0 y]
  let g : EnhancedState kink → K.X 0 := gen h t kink kinkOrientation edgeSign
    (SignAssignmentSanity.isSignAssignment_edgeSign kink) 0
  let u : Bool → K.X 0 := fun b => if b then
      g (mk kink (kst false) [kd 0, kd 2] []) - h • g (mk kink (kst false) [kd 2] []) -
        t • g (mk kink (kst false) [] [])
    else g (mk kink (kst false) [kd 0] []) - g (mk kink (kst false) [kd 2] [])
  have hall : ∀ w : {y : EnhancedState kink // y.height = 0 + 1 + (Finset.univ.filter fun c :
      Fin kink.numCrossings => kink.sign kinkOrientation c = -1).card},
      (w.1 = mk kink (kst true) [] [] ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _) (mk kink (kst false) [] []) w.1 = 1 ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _)
            (mk kink (kst false) [kd 0] []) w.1 = 0 ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _)
            (mk kink (kst false) [kd 2] []) w.1 = 0) ∨
      (w.1 = mk kink (kst true) [kd 0] [] ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _) (mk kink (kst false) [] []) w.1 = 0 ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _)
            (mk kink (kst false) [kd 0] []) w.1 = 1 ∧
        rankTwoIncidence (0 : ℤ) 0 kink edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _)
            (mk kink (kst false) [kd 2] []) w.1 = 1) := by decide
  have hu : ∀ b, (K.d 0 (0 + 1)).hom (u b) = 0 := fun b => funext fun w => by
    have e : ∀ s : EnhancedState kink, s.height = 0 + (Finset.univ.filter fun c :
        Fin kink.numCrossings => kink.sign kinkOrientation c = -1).card →
        (K.d 0 (0 + 1)).hom (g s) w = rankTwoIncidence h t kink edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign _) s w.1 := fun s hs =>
      d_gen _ _ _ _ _ _ 0 s hs w
    cases b
    · show (K.d 0 (0 + 1)).hom (g _ - g _) w = 0
      rw [map_sub]
      show (K.d 0 (0 + 1)).hom (g _) w - (K.d 0 (0 + 1)).hom (g _) w = 0
      rw [e _ (by decide), e _ (by decide), incidence_kink_cast h t _ _ rfl (by decide),
        incidence_kink_cast h t _ _ rfl (by decide)]
      rcases hall w with ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩ <;> simp [h1, h2]
    · show (K.d 0 (0 + 1)).hom (g _ - h • g _ - t • g _) w = 0
      rw [map_sub, map_sub, map_smul, map_smul]
      show (K.d 0 (0 + 1)).hom (g _) w - h * (K.d 0 (0 + 1)).hom (g _) w -
        t * (K.d 0 (0 + 1)).hom (g _) w = 0
      rw [e _ (by decide), e _ (by decide), e _ (by decide),
        incidence_kink_cast h t (mk kink (kst false) [kd 2] []) _ rfl (by decide),
        incidence_kink_cast h t (mk kink (kst false) [] []) _ rfl (by decide), incidence_kink_mul]
      rcases hall w with ⟨hw, h0, -, h2⟩ | ⟨hw, h0, -, h2⟩ <;> rw [h0, h2, hw] <;>
        simp +decide
  choose z hz using fun b => (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (K.iCycles 0) (K.d 0 (0 + 1))
      (K.iCycles_d _ _)) (K.cyclesIsKernel 0 (0 + 1) (by simp))) (u b) (hu b)
  have hd' : K.d (-1) 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    have hh' : ∀ x : EnhancedState kink, x.height ≠ -1 + (Finset.univ.filter fun c :
        Fin kink.numCrossings => kink.sign kinkOrientation c = -1).card := by decide
    have hf : f = 0 := funext fun v => absurd v.2 (hh' v.1)
    rw [hf, map_zero, map_zero]
  have : IsIso (K.homologyπ 0) := K.isIso_homologyπ (-1) 0 (by simp) hd'
  have hg : ∀ (s : EnhancedState kink) (r : R) (n : ℤ), s.height = 0 + (Finset.univ.filter fun c :
      Fin kink.numCrossings => kink.sign kinkOrientation c = -1).card →
      r ∈ 𝒜 (n - rankTwoDegree kink kinkOrientation s) →
      (fun v => if v.1 = s then r else 0) ∈ (show AddSubgroup (K.X 0) from
        ((rankTwoGradedComplex h t 𝒜 hh ht kink kinkOrientation edgeSign
          (SignAssignmentSanity.isSignAssignment_edgeSign kink)).X 0).deg n) := fun s r n hs hr =>
    (smul_gen_mem_deg_iff h t kink _ edgeSign _ 𝒜 hh ht 0 s hs r n).2 hr
  have hf : (K.iCycles 0).hom (z false) = fun v => if v.1 = mk kink (kst false) [kd 0] [] then 1
      else if v.1 = mk kink (kst false) [kd 2] [] then -1 else 0 := (hz false).trans <|
    funext fun v => by
      show (if v.1 = mk kink (kst false) [kd 0] [] then (1 : R) else 0) -
        (if v.1 = mk kink (kst false) [kd 2] [] then 1 else 0) = _
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) (by decide)
      all_goals simp
  have htr : (K.iCycles 0).hom (z true) = fun v =>
      if v.1 = mk kink (kst false) [kd 0, kd 2] [] then 1
      else if v.1 = mk kink (kst false) [kd 2] [] then -h
      else if v.1 = mk kink (kst false) [] [] then -t else 0 := (hz true).trans <|
    funext fun v => by
      show (if v.1 = mk kink (kst false) [kd 0, kd 2] [] then (1 : R) else 0) -
        h * (if v.1 = mk kink (kst false) [kd 2] [] then 1 else 0) -
        t * (if v.1 = mk kink (kst false) [] [] then 1 else 0) = _
      split_ifs <;> simp_all +decide
  refine ⟨z, hf, htr, fun b => mem_homologyPart_iff_of_ne_zero 𝒜 (z b) ?_ fun e => ?_⟩
  · rw [show (K.iCycles 0).hom (z b) = u b from hz b]
    cases b
    · refine sub_mem (hg _ 1 _ (by decide) ?_) (hg _ 1 _ (by decide) ?_)
      all_goals
        rw [show rankTwoDegree kink kinkOrientation _ = -1 by decide]
        exact SetLike.one_mem_graded 𝒜
    · have hs : ∀ (r : R) (s : EnhancedState kink),
          r • g s = fun v => if v.1 = s then r else 0 := fun r s => funext fun v => by
        show r * (if v.1 = s then 1 else 0) = _
        split_ifs <;> simp
      show g _ - h • g _ - t • g _ ∈ _
      rw [hs, hs]
      refine sub_mem (sub_mem (hg _ 1 _ (by decide) ?_) (hg _ h _ (by decide) ?_))
        (hg _ t _ (by decide) ?_)
      · rw [degree_kink.2.2.1]
        exact SetLike.one_mem_graded 𝒜
      · rw [show rankTwoDegree kink kinkOrientation (mk kink (kst false) [kd 2] []) = -1 by decide]
        exact hh
      · rw [degree_kink.1]
        exact ht
  · have h1 : (K.iCycles 0).hom (z b) = 0 := by
      rw [show z b = 0 from (ModuleCat.mono_iff_injective (K.homologyπ 0)).1 inferInstance
        (e.trans (map_zero _).symm), map_zero]
    cases b
    · rw [hf] at h1
      exact one_ne_zero ((if_pos rfl).symm.trans
        (congrFun h1 ⟨mk kink (kst false) [kd 0] [], by decide⟩))
    · rw [htr] at h1
      exact one_ne_zero ((if_pos rfl).symm.trans
        (congrFun h1 ⟨mk kink (kst false) [kd 0, kd 2] [], by decide⟩))

end RankTwoComplexSanity

end KhovanovB
