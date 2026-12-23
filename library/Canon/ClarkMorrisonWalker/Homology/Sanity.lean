/-
Tests for the tautological functor and the homology of complexes over disoriented cobordisms.
-/
import Canon.ClarkMorrisonWalker.Cube.Sanity
import Canon.ClarkMorrisonWalker.Homology
import Canon.Diagram.Witnesses.Moves
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.ClarkMorrisonWalker.DiscClosing
import Canon.Lemmas.ClarkMorrisonWalker.Discs
import Canon.Lemmas.ClarkMorrisonWalker.DottedDiscs
import Canon.Lemmas.ClarkMorrisonWalker.HomologyGrading
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests for disoriented Khovanov homology of complexes

Over a ring mapping to the field with two elements, the empty surface is a nonzero element of
degree zero at the empty smoothing, and the two discs on a circle are nonzero elements of degrees
`1` and `-1`.  A complex with one smoothing in height one and quantum shift `k` has its homology in
height one alone, with the class of a cobordism of degree `n` in quantum degree `n + k` and in no
other, and a map of smoothings acts on it by gluing on top.  The functor on formal sums is the
additive extension of the one at the empty smoothing.  For every diagram the homology is the direct
sum of its quantum parts, and that of the round circle has classes in the bidegrees `(0, 1)` and
`(0, -1)`.  The functor's product, coproduct, unit and counit are Khovanov's, and the torus is two.
-/

namespace ClarkMorrisonWalker.HomologyTest

open CategoryTheory Sum Discs
open scoped TensorProduct

section

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The tautological functor acts by gluing on top. -/
theorem tautologicalFunctor_map_apply {O X Y : DisCob R ω} (f : O ⟶ X) (g : X ⟶ Y) :
    ((DisCob.tautologicalFunctor R ω O).map g).hom f = f ≫ g :=
  rfl

/-- At every object `O` the module of every smoothing is spanned in one way by gluing on top of one
element at `O`. -/
theorem tautologicalFunctor_universal :
    ∀ O : DisCob R ω, ∃ x : (DisCob.tautologicalFunctor R ω O).obj O,
      ∀ (X : DisCob R ω) (y : (DisCob.tautologicalFunctor R ω O).obj X),
        ∃! g : O ⟶ X, ((DisCob.tautologicalFunctor R ω O).map g).hom x = y :=
  fun O => ⟨𝟙 O, fun _ y => ⟨y, Category.id_comp y, fun g h => (Category.id_comp g).symm.trans h⟩⟩

/-- The functor on formal sums takes one smoothing to the module of that smoothing; it is additive,
so it is the extension of the tautological functor to formal direct sums by direct sums. -/
theorem sumFunctor_embedding :
    Nonempty (Mat_.embedding (DisCob R ω) ⋙ DisCob.sumFunctor R ω ≅
      DisCob.emptyTautological R ω) :=
  ⟨NatIso.ofComponents
    (fun X => (LinearEquiv.piUnique R fun _ : PUnit =>
      (DisCob.emptyTautological R ω).obj X).toModuleIso)
    fun {X _} _ => ModuleCat.hom_ext (LinearMap.ext fun v =>
      letI : Unique ((Mat_.embedding (DisCob R ω)).obj X).ι := inferInstanceAs (Unique PUnit)
      (matrixAct_apply _ v _).trans (Fintype.sum_unique _))⟩

/-- The homology in a height is the cycles of the complex of modules there modulo the boundaries. -/
theorem khFunctor_obj_cycles (C : CochainComplex (Mat_ (DisCob R ω)) ℤ) (r : ℤ) :
    ∃ π : LinearMap.ker ((DisCob.sumFunctor R ω).map (C.d r (r + 1))).hom →ₗ[R]
        (khFunctor R ω r).obj C,
      Function.Surjective π ∧ ∀ z, π z = 0 ↔ z.1 ∈
        LinearMap.range ((DisCob.sumFunctor R ω).map (C.d (r - 1) r)).hom := by
  refine ⟨cycleClass C r, fun y => ?_, fun z => cycleClass_eq_zero_iff C z⟩
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (((khChains R ω).obj C).homologyπ r)).1
    inferInstance y
  obtain ⟨x, -, hx⟩ := exists_cycleLift_eq z
  exact ⟨x, congrArg (((khChains R ω).obj C).homologyπ r) hx⟩

/-- Homotopic chain maps induce the same map on homology, so homotopy equivalent complexes, as
those of diagrams related by a Reidemeister move, have isomorphic homology. -/
theorem khFunctor_homotopy_invariant {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ} (r : ℤ) :
    (∀ {φ ψ : C ⟶ C'}, Homotopy φ ψ → (khFunctor R ω r).map φ = (khFunctor R ω r).map ψ) ∧
      (HomotopyEquiv C C' → Nonempty ((khFunctor R ω r).obj C ≅ (khFunctor R ω r).obj C')) :=
  ⟨fun h => khFunctor_map_eq_of_homotopy h r, fun e =>
    ⟨(khFunctor R ω r).map e.hom, (khFunctor R ω r).map e.inv,
      by rw [← Functor.map_comp, khFunctor_map_eq_of_homotopy e.homotopyHomInvId,
        CategoryTheory.Functor.map_id],
      by rw [← Functor.map_comp, khFunctor_map_eq_of_homotopy e.homotopyInvHomId,
        CategoryTheory.Functor.map_id]⟩⟩

/-- A homogeneous chain map moves each part of the homology by its degree. -/
theorem khFunctor_map_homologyPart_le {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ} {φ : C ⟶ C'}
    {s : ∀ r, (C.X r).ι → ℤ} {s' : ∀ r, (C'.X r).ι → ℤ} {n : ℤ} (hφ : IsHomogeneous φ s s' n)
    (r j : ℤ) :
    (homologyPart C s r j).map ((khFunctor R ω r).map φ).hom ≤ homologyPart C' s' r (j + n) :=
  hφ.map_homologyPart_le r j

/-- **The dotted caps on the dotted discs of a circle**: the counit takes the disc to zero and
the dotted disc to one, and with a dot on the cap the two change places. -/
theorem tautologicalFunctor_map_cap_eq (d e : ℕ) :
    ((DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)).map
        (DisCob.ofSurface (cap e))).hom (cupClass d) =
      if d + e = 1 then 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω) else 0 := by
  rw [tautologicalFunctor_map_apply]
  exact cupClass_comp_cap d e

/-- Over the Gaussian integers at `ω = i` the module of the empty smoothing is the ground ring,
by the multiples of the empty surface. -/
theorem tautologicalFunctor_empty :
    Function.Bijective fun c : GaussianInt =>
      (c • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) :
        (DisCob.tautologicalFunctor GaussianInt gaussianI
          (DisCob.of DisorientedSmoothing.empty)).obj
          (DisCob.of DisorientedSmoothing.empty)) := by
  refine ⟨fun a b h => sub_eq_zero.1 ((DisCob.smul_id_empty_eq_zero_iff _).1 ?_), fun x => ?_⟩
  · exact (sub_smul a b _).trans (sub_eq_zero.2 h)
  · obtain ⟨c, hc⟩ := DisCob.exists_eq_smul_id x
    exact ⟨c, hc.symm⟩

/-- Over the Gaussian integers at `ω = i` the disc and the dotted disc are independent in the
module of a circle, whatever the two scalars. -/
theorem tautologicalFunctor_circle_independent {a b : GaussianInt}
    (h : a • (cupClass 0 : (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶
        DisCob.of circle) + b • cupClass 1 = 0) : a = 0 ∧ b = 0 :=
  Discs.cupClass_independent h

/-- **`F` of `k` circles is `V ^ ⊗ k`**: where the scalars act faithfully on the empty surface it
is free on the `2 ^ k` choices of a disc or a dotted disc at each circle. -/
theorem tautologicalFunctor_circles_free (C : Type) [Fintype C]
    (h : ∀ c : R, c • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω) = 0 → c = 0) :
    have : IsEmpty (DisorientedSmoothing.ofCircles C).Source := inferInstanceAs (IsEmpty PEmpty)
    have : IsEmpty (DisorientedSmoothing.ofCircles C).Sink := inferInstanceAs (IsEmpty PEmpty)
    ∃ b : Module.Basis (C → Bool) R
        ((DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)).obj
          (DisCob.of (DisorientedSmoothing.ofCircles C))),
      ∀ d, b d = DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d)) := by
  intro hSrc hSnk
  let : Fintype (DisorientedSmoothing.ofCircles C).Circle := ‹Fintype C›
  let b := DisCob.cupsBasis (DisorientedSmoothing.ofCircles C) h
  have hb : ∀ d, b d = DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d)) := fun d =>
    Module.Basis.mk_apply _ _ d
  exact ⟨b, hb⟩

/-- **Over the Gaussian integers at `ω = i` the module of `k` circles is free of rank `2 ^ k`**:
its elements are the families of Gaussian integers, one for each choice of dots. -/
theorem tautologicalFunctor_circles_gaussian (C : Type) [Fintype C] :
    let F := DisCob.tautologicalFunctor GaussianInt gaussianI
      (DisCob.of DisorientedSmoothing.empty)
    ∃ e : F.obj (DisCob.of (DisorientedSmoothing.ofCircles C)) → (C → Bool) → GaussianInt,
      Function.Bijective e ∧ ∀ x y, e (x + y) = e x + e y := by
  intro F
  obtain ⟨b, -⟩ := tautologicalFunctor_circles_free (R := GaussianInt) (ω := gaussianI) C
    fun c hc => (DisCob.smul_id_empty_eq_zero_iff c).1 hc
  exact ⟨b.equivFun, b.equivFun.bijective, fun x y => map_add b.equivFun x y⟩

/-- In this basis the quantum degree is Khovanov's: one for each disc without a dot, minus one
for each dotted disc. -/
theorem tautologicalFunctor_basis_degree (C : Type) [Fintype C] (d : C → Bool) :
    have : IsEmpty (DisorientedSmoothing.ofCircles C).Source := inferInstanceAs (IsEmpty PEmpty)
    have : IsEmpty (DisorientedSmoothing.ofCircles C).Sink := inferInstanceAs (IsEmpty PEmpty)
    (DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d)) :
        (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
          DisCob.of (DisorientedSmoothing.ofCircles C)) ∈
      DisCob.ofDegree R ω (∑ c, if d c then -1 else 1) DisorientedSmoothing.empty
        (DisorientedSmoothing.ofCircles C) := by
  intro hSrc hSnk
  let : Fintype (DisorientedSmoothing.ofCircles C).Circle := ‹Fintype C›
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  show DisorientedSurface.eulerChar _ - 2 * ∑ᶠ c : C, ((DisCob.dotsOf
    (S := DisorientedSmoothing.ofCircles C) d c : ℕ) : ℤ) = _
  rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
  show ∑ᶠ _c : C, (1 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) - _ = _
  simp only [finsum_eq_sum_of_fintype, Nat.card_of_isEmpty, add_zero, Nat.cast_zero, sub_zero,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases h : d c <;> simp [DisCob.dotsOf, h]

section operations

local instance : IsEmpty circle.Source := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty circle.Sink := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty (EndMark (DisorientedSmoothing.ofCircles Bool) circle) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

local instance : IsEmpty (EndMark circle (DisorientedSmoothing.ofCircles Bool)) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- **The pair of pants merging two circles acts as Khovanov's product**: `v₊` is the unit and the
square of `v₋` is zero, `v₊` being the disc without a dot. -/
theorem tautologicalFunctor_merge (p q : Bool) :
    ((DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)).map (DisCob.ofSurface
        (Handle.connected (DisorientedSmoothing.ofCircles Bool) circle 0 0))).hom
        (DisCob.cupPair p q) =
      if p && q then 0 else DisCob.cupDisc (p || q) := by
  rw [tautologicalFunctor_map_apply]
  exact DisCob.cupPair_comp_merge p q

/-- **The pair of pants splitting a circle acts as Khovanov's coproduct**. -/
theorem tautologicalFunctor_split (p : Bool) :
    ((DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)).map (DisCob.ofSurface
        (Handle.connected circle (DisorientedSmoothing.ofCircles Bool) 0 0))).hom
        (DisCob.cupDisc p) =
      if p then DisCob.cupPair true true
      else DisCob.cupPair false true + DisCob.cupPair true false := by
  rw [tautologicalFunctor_map_apply]
  exact DisCob.cupDisc_comp_split p

/-- **The disc below acts as Khovanov's counit**, taking `v₊` to zero and `v₋` to one. -/
theorem tautologicalFunctor_counit (p : Bool) :
    ((DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)).map
        (DisCob.capDisc false : (DisCob.of circle : DisCob R ω) ⟶ _)).hom (DisCob.cupDisc p) =
      if p then 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω) else 0 := by
  rw [tautologicalFunctor_map_apply, DisCob.cupDisc_comp_capDisc]
  cases p <;> rfl

/-- **The disc above acts as Khovanov's unit**, taking one to `v₊`. -/
theorem tautologicalFunctor_unit :
    ((DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)).map
        (DisCob.cupDisc false : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _)).hom
        (𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω)) = DisCob.cupDisc false := by
  rw [tautologicalFunctor_map_apply, Category.id_comp]

/-- **The torus has the value two, Bar-Natan's `η ∘ m ∘ Δ ∘ ε`**: the closed torus acts on the
module of the empty smoothing as the unit followed by the coproduct, the product and the counit,
and both are multiplication by two. -/
theorem tautologicalFunctor_torus :
    let F := DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)
    (F.map (DisCob.ofSurface
        (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty 1 0))).hom (𝟙 _) =
      (2 : R) • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ∧
    (F.map (DisCob.capDisc false : (DisCob.of circle : DisCob R ω) ⟶ _)).hom
        ((F.map (DisCob.ofSurface
            (Handle.connected (DisorientedSmoothing.ofCircles Bool) circle 0 0))).hom
          ((F.map (DisCob.ofSurface
              (Handle.connected circle (DisorientedSmoothing.ofCircles Bool) 0 0))).hom
            ((F.map (DisCob.cupDisc false : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
              _)).hom (𝟙 _)))) =
      (2 : R) • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω) := by
  intro F
  refine ⟨?_, ?_⟩
  · rw [tautologicalFunctor_map_apply, Category.id_comp]
    exact Handle.ofSurface_torus
  · show (((𝟙 _ ≫ (DisCob.cupDisc false : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _)) ≫ DisCob.ofSurface
          (Handle.connected circle (DisorientedSmoothing.ofCircles Bool) 0 0)) ≫ DisCob.ofSurface
          (Handle.connected (DisorientedSmoothing.ofCircles Bool) circle 0 0)) ≫
        (DisCob.capDisc false : (DisCob.of circle : DisCob R ω) ⟶ _) = _
    rw [Category.id_comp, DisCob.cupDisc_comp_split, if_neg (by simp), Preadditive.add_comp,
      DisCob.cupPair_comp_merge, DisCob.cupPair_comp_merge, Preadditive.add_comp]
    simp [DisCob.cupDisc_comp_capDisc, two_smul]

/-- **Bar-Natan's Exercise 9.3**: where scalars act faithfully on the empty surface the tautological
functor at the empty smoothing is the functor of his Definition 7.1.  One pair of identifications,
of the module of a circle with `V = R[ε]` and of that of two circles with `V ⊗ V`, takes the disc to
`v₊ = 1` and the dotted disc to `v₋ = ε`, the pants to the product and to the coproduct of `V`, and
the discs below and above to its counit and its unit. -/
theorem tautologicalFunctor_eq_khovanov
    (h : ∀ c : R, c • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω) = 0 → c = 0) :
    let F := DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)
    ∃ (e : F.obj (DisCob.of circle) ≃ₗ[R] DualNumber R)
      (e₂ : F.obj (DisCob.of (DisorientedSmoothing.ofCircles Bool)) ≃ₗ[R]
        DualNumber R ⊗[R] DualNumber R)
      (Δ : DualNumber R →ₗ[R] DualNumber R ⊗[R] DualNumber R),
      Δ 1 = (1 : DualNumber R) ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1 ∧
      Δ DualNumber.eps = (DualNumber.eps : DualNumber R) ⊗ₜ DualNumber.eps ∧
      (∀ p, e (DisCob.cupDisc p) = if p then DualNumber.eps else 1) ∧
      (∀ x, e ((F.map (DisCob.ofSurface
          (Handle.connected (DisorientedSmoothing.ofCircles Bool) circle 0 0))).hom x) =
        LinearMap.mul' R (DualNumber R) (e₂ x)) ∧
      (∀ x, e₂ ((F.map (DisCob.ofSurface
          (Handle.connected circle (DisorientedSmoothing.ofCircles Bool) 0 0))).hom x) =
        Δ (e x)) ∧
      (∀ x, (F.map (DisCob.capDisc false : (DisCob.of circle : DisCob R ω) ⟶ _)).hom x =
        (e x).snd • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω)) ∧
      e ((F.map (DisCob.cupDisc false : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
        _)).hom (𝟙 _)) = 1 := by
  intro F
  let : Fintype circle.Circle := inferInstanceAs (Fintype Unit)
  let : Fintype (DisorientedSmoothing.ofCircles Bool).Circle := inferInstanceAs (Fintype Bool)
  have : IsEmpty (DisorientedSmoothing.ofCircles Bool).Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (DisorientedSmoothing.ofCircles Bool).Sink := inferInstanceAs (IsEmpty PEmpty)
  let v : Module.Basis (Fin 2) R (DualNumber R) := Module.Basis.finTwoProd R
  have v0 : v 0 = 1 := Module.Basis.finTwoProd_zero R
  have v1 : v 1 = DualNumber.eps := Module.Basis.finTwoProd_one R
  have s0 : finTwoEquiv.symm false = (0 : Fin 2) := rfl
  have s1 : finTwoEquiv.symm true = (1 : Fin 2) := rfl
  let b := DisCob.cupsBasis circle h
  let b₂ := DisCob.cupsBasis (DisorientedSmoothing.ofCircles Bool) h
  let i : (circle.Circle → Bool) ≃ Fin 2 :=
    (Equiv.funUnique Unit Bool).trans finTwoEquiv.symm
  let i₂ : ((DisorientedSmoothing.ofCircles Bool).Circle → Bool) ≃ Fin 2 × Fin 2 :=
    ((Equiv.boolArrowEquivProd Bool).trans (Equiv.prodComm _ _)).trans
      (finTwoEquiv.symm.prodCongr finTwoEquiv.symm)
  let e := b.equiv v i
  let e₂ := b₂.equiv (v.tensorProduct v) i₂
  let Δ : DualNumber R →ₗ[R] DualNumber R ⊗[R] DualNumber R :=
    v.constr R ![v 0 ⊗ₜ v 1 + v 1 ⊗ₜ v 0, v 1 ⊗ₜ v 1]
  have Δ0 : Δ (v 0) = v 0 ⊗ₜ v 1 + v 1 ⊗ₜ v 0 := v.constr_basis R _ 0
  have Δ1 : Δ (v 1) = v 1 ⊗ₜ v 1 := v.constr_basis R _ 1
  have he : ∀ p, e (DisCob.cupDisc p) = v (finTwoEquiv.symm p) := fun p => by
    have hb : b (fun _ => p) = DisCob.cupDisc p := Module.Basis.mk_apply _ _ _
    rw [← hb]
    exact b.equiv_apply (fun _ => p) v i
  have he₂ : ∀ p q, e₂ (DisCob.cupPair p q) = v (finTwoEquiv.symm p) ⊗ₜ v (finTwoEquiv.symm q) :=
    fun p q => by
    have hb : b₂ (fun c : Bool => bif c then p else q) = DisCob.cupPair p q :=
      Module.Basis.mk_apply _ _ _
    rw [← hb]
    exact (b₂.equiv_apply (fun c : Bool => bif c then p else q) (v.tensorProduct v) i₂).trans
      (Module.Basis.tensorProduct_apply v v _ _)
  have hb₁ : ∀ d, b d = DisCob.cupDisc (d ()) := fun d => Module.Basis.mk_apply _ _ _
  have hb₂ : ∀ d : Bool → Bool, b₂ d = DisCob.cupPair (d true) (d false) := fun d => by
    refine (Module.Basis.mk_apply _ _ _).trans ?_
    exact congrArg (fun d' => DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d')))
      (funext fun c => by cases c <;> rfl)
  refine ⟨e, e₂, Δ, by rw [← v0, Δ0, v1], by rw [← v1, Δ1], fun p => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, ?_⟩
  · refine (he p).trans ?_
    cases p <;> simp [s0, s1, v0, v1]
  · refine LinearMap.congr_fun (b₂.ext (f₁ := e.toLinearMap ∘ₗ (F.map (DisCob.ofSurface
      (Handle.connected (DisorientedSmoothing.ofCircles Bool) circle 0 0))).hom)
      (f₂ := LinearMap.mul' R (DualNumber R) ∘ₗ e₂.toLinearMap) fun d => ?_) x
    show e (b₂ d ≫ DisCob.ofSurface _) = LinearMap.mul' R (DualNumber R) (e₂ (b₂ d))
    rw [show b₂ d = _ from hb₂ d, he₂, DisCob.cupPair_comp_merge, LinearMap.mul'_apply]
    cases d true <;> cases d false <;> simp [he, s0, s1, v0, v1]
  · refine LinearMap.congr_fun (b.ext (f₁ := e₂.toLinearMap ∘ₗ (F.map (DisCob.ofSurface
      (Handle.connected circle (DisorientedSmoothing.ofCircles Bool) 0 0))).hom)
      (f₂ := Δ ∘ₗ e.toLinearMap) fun d => ?_) x
    show e₂ (b d ≫ DisCob.ofSurface _) = Δ (e (b d))
    rw [hb₁, he, DisCob.cupDisc_comp_split]
    cases d () <;> simp [he₂, s0, s1, Δ0, Δ1]
  · refine LinearMap.congr_fun (b.ext
      (f₁ := (F.map (DisCob.capDisc false : (DisCob.of circle : DisCob R ω) ⟶ _)).hom)
      (f₂ := LinearMap.toSpanSingleton R
        (F.obj (DisCob.of DisorientedSmoothing.empty)) (𝟙 _) ∘ₗ
        TrivSqZeroExt.sndHom R R ∘ₗ e.toLinearMap) fun d => ?_) x
    show b d ≫ DisCob.capDisc false =
      (e (b d)).snd • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω)
    rw [hb₁, he, DisCob.cupDisc_comp_capDisc]
    cases d () <;> simp [s0, s1, v0, v1]
  · show e (𝟙 _ ≫ DisCob.cupDisc false) = 1
    exact ((congrArg e (Category.id_comp _)).trans (he false)).trans v0

end operations

variable [Algebra R (ZMod 2)]

/-- At the empty smoothing the module is not zero, and on a circle the disc and the dotted disc
are different nonzero elements. -/
theorem tautologicalFunctor_nonzero :
    (∃ x : (DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)).obj
        (DisCob.of DisorientedSmoothing.empty), x ≠ 0) ∧
      ∃ x y : (DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)).obj
          (DisCob.of circle),
        x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
  refine ⟨⟨(𝟙 _ : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _),
    DisCob.id_empty_ne_zero ω⟩, cupClass 0, cupClass 1, ?_, ?_, ?_⟩
  · exact fun h => cupClass_notMem (R := R) (ω := ω) (d := 0) zero_le_one
      (n := 0) (by norm_num) (h ▸ Submodule.zero_mem _)
  · exact fun h => cupClass_notMem (R := R) (ω := ω) (d := 1) le_rfl
      (n := 0) (by norm_num) (h ▸ Submodule.zero_mem _)
  · exact fun h => cupClass_notMem (R := R) (ω := ω) (d := 1) le_rfl
      (n := 1) (by norm_num) (h ▸ cupClass_mem 0)

/-- The dotted cap carries the disc to the nonzero element of the empty smoothing. -/
theorem tautologicalFunctor_map_cap :
    ((DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)).map
        (DisCob.ofSurface (cap 1))).hom (cupClass 0) ≠ 0 := by
  rw [tautologicalFunctor_map_apply]
  intro h
  refine DisCob.ofCobordism_notMem_ofDegree (R := R) ω (n := 1) one_ne_zero _
    (value_sphere (d := 0) (e := 1) rfl) ?_
  rw [← DisCob.ofCobordism_comp]
  exact (congrArg (· ∈ _) h).mpr (Submodule.zero_mem _)

end

/-- The category over the field with two elements. -/
abbrev Cat : Type 1 := DisCob (ZMod 2) 1

/-- The complex with one smoothing, in height one. -/
noncomputable def line (S : DisorientedSmoothing) : CochainComplex (Mat_ Cat) ℤ where
  X r := ⟨{_i : Unit // r = 1}, fun _ => DisCob.of S⟩
  d _ _ := 0

/-- The chain of one cobordism in height one. -/
noncomputable def lineChain {S : DisorientedSmoothing}
    (x : (DisCob.of DisorientedSmoothing.empty : Cat) ⟶ DisCob.of S) :
    ((khChains (ZMod 2) 1).obj (line S)).X 1 :=
  fun _ => x

/-- The complexes of modules of the lines have no differential. -/
theorem khChains_line_d (S : DisorientedSmoothing) (i j : ℤ) :
    ((khChains (ZMod 2) 1).obj (line S)).d i j = 0 :=
  (DisCob.sumFunctor (ZMod 2) 1).map_zero _ _

instance (S : DisorientedSmoothing) (r : ℤ) :
    IsIso (((khChains (ZMod 2) 1).obj (line S)).iCycles r) :=
  HomologicalComplex.isIso_iCycles _ r (r + 1) (CochainComplex.next ℤ r) (khChains_line_d S _ _)

instance (S : DisorientedSmoothing) (r : ℤ) :
    IsIso (((khChains (ZMod 2) 1).obj (line S)).homologyπ r) :=
  HomologicalComplex.isIso_homologyπ _ (r - 1) r (CochainComplex.prev ℤ r) (khChains_line_d S _ _)

/-- The class of one cobordism in height one. -/
noncomputable def lineClass {S : DisorientedSmoothing}
    (x : (DisCob.of DisorientedSmoothing.empty : Cat) ⟶ DisCob.of S) :
    (khFunctor (ZMod 2) 1 1).obj (line S) :=
  (((khChains (ZMod 2) 1).obj (line S)).homologyπ 1).hom
    ((inv (((khChains (ZMod 2) 1).obj (line S)).iCycles 1)).hom (lineChain x))

/-- A class is in a part exactly when its cobordism has the degree less the shift. -/
theorem lineClass_mem_iff {S : DisorientedSmoothing}
    (x : (DisCob.of DisorientedSmoothing.empty : Cat) ⟶ DisCob.of S) (k j : ℤ) :
    lineClass x ∈ homologyPart (line S) (fun _ _ => k) 1 j ↔
      x ∈ DisCob.ofDegree (ZMod 2) 1 (j - k) DisorientedSmoothing.empty S := by
  have hi : (((khChains (ZMod 2) 1).obj (line S)).iCycles 1).hom
      ((inv (((khChains (ZMod 2) 1).obj (line S)).iCycles 1)).hom (lineChain x)) = lineChain x := by
    rw [← ModuleCat.comp_apply, IsIso.inv_hom_id]
    rfl
  constructor
  · rintro ⟨z, hz, e⟩
    have hz' := (ModuleCat.mono_iff_injective
      (((khChains (ZMod 2) 1).obj (line S)).homologyπ 1)).1 inferInstance e
    subst hz'
    have := hz ⟨(), rfl⟩ (Set.mem_univ _)
    erw [hi] at this
    exact this
  · intro hx
    refine ⟨_, ?_, rfl⟩
    show _ ∈ homogeneousChains _ _ _
    erw [hi]
    exact fun p _ => hx

/-- The empty surface, shifted by three, has bidegree `(1, 3)` and no other quantum degree. -/
theorem homologyPart_line_empty :
    lineClass (𝟙 _) ∈ homologyPart (line DisorientedSmoothing.empty) (fun _ _ => 3) 1 3 ∧
      ∀ j ≠ 3, lineClass (𝟙 _) ∉
        homologyPart (line DisorientedSmoothing.empty) (fun _ _ => 3) 1 j := by
  refine ⟨(lineClass_mem_iff _ 3 3).2 ?_, fun j hj h => ?_⟩
  · rw [sub_self, ← DisCob.ofSurface_product]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have := Fintype.ofFinite (DisorientedSurface.product DisorientedSmoothing.empty).Region
    have hE : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Region :=
      inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
    show (DisorientedSurface.product DisorientedSmoothing.empty).eulerChar - 2 * _ = 0
    rw [DisorientedSurface.eulerChar_product, finsum_eq_zero_of_forall_eq_zero fun r => hE.elim r]
    rfl
  · exact DisCob.id_empty_notMem_ofDegree (R := ZMod 2) 1 (sub_ne_zero.2 hj)
      ((lineClass_mem_iff _ 3 j).1 h)

/-- On a circle the disc sits one above the shift and the dotted disc one below. -/
theorem homologyPart_line_circle (k : ℤ) :
    lineClass (cupClass 0) ∈ homologyPart (line circle) (fun _ _ => k) 1 (k + 1) ∧
      lineClass (cupClass 1) ∈ homologyPart (line circle) (fun _ _ => k) 1 (k - 1) ∧
      lineClass (cupClass 0) ∉ homologyPart (line circle) (fun _ _ => k) 1 (k - 1) ∧
      lineClass (cupClass 1) ∉ homologyPart (line circle) (fun _ _ => k) 1 (k + 1) := by
  simp only [lineClass_mem_iff]
  refine ⟨?_, ?_, cupClass_notMem zero_le_one (by push_cast; omega),
    cupClass_notMem le_rfl (by push_cast; omega)⟩
  · simpa using cupClass_mem (R := ZMod 2) (ω := 1) 0
  · rw [show k - 1 - k = 1 - 2 * ((1 : ℕ) : ℤ) by push_cast; ring]
    exact cupClass_mem 1

/-- The homology of a line is in height one alone, and there it is not zero. -/
theorem khFunctor_line :
    (∀ r ≠ 1, Subsingleton ((khFunctor (ZMod 2) 1 r).obj (line DisorientedSmoothing.empty))) ∧
      Nontrivial ((khFunctor (ZMod 2) 1 1).obj (line DisorientedSmoothing.empty)) := by
  refine ⟨fun r hr => ?_, ⟨⟨lineClass (𝟙 _), 0, fun h => ?_⟩⟩⟩
  · have hι : IsEmpty ((line DisorientedSmoothing.empty).X r).ι := ⟨fun i => hr i.2⟩
    have hX : Subsingleton (((khChains (ZMod 2) 1).obj (line DisorientedSmoothing.empty)).X r) :=
      ⟨fun a b => funext fun i => hι.elim i⟩
    refine ⟨fun a b => ?_⟩
    let e := asIso (((khChains (ZMod 2) 1).obj (line DisorientedSmoothing.empty)).homologyπ r)
    let e' := asIso (((khChains (ZMod 2) 1).obj (line DisorientedSmoothing.empty)).iCycles r)
    exact (e.symm ≪≫ e').toLinearEquiv.injective (hX.elim _ _)
  · exact homologyPart_line_empty.2 4 (by norm_num) (h ▸ Submodule.zero_mem _)

/-- The chain map between lines of one morphism. -/
noncomputable def lineMap {S T : DisorientedSmoothing} (g : (DisCob.of S : Cat) ⟶ DisCob.of T) :
    line S ⟶ line T where
  f _ := fun _ _ => g
  comm' _ _ _ := (Limits.comp_zero).trans (Limits.zero_comp).symm

/-- The map induced on homology glues on top. -/
theorem khFunctor_map_lineMap {S T : DisorientedSmoothing}
    (g : (DisCob.of S : Cat) ⟶ DisCob.of T)
    (x : (DisCob.of DisorientedSmoothing.empty : Cat) ⟶ DisCob.of S) :
    ((khFunctor (ZMod 2) 1 1).map (lineMap g)).hom (lineClass x) = lineClass (x ≫ g) := by
  show ((((khChains (ZMod 2) 1).obj (line S)).homologyπ 1) ≫
    HomologicalComplex.homologyMap ((khChains (ZMod 2) 1).map (lineMap g)) 1).hom _ = _
  rw [HomologicalComplex.homologyπ_naturality]
  refine congrArg (((khChains (ZMod 2) 1).obj (line T)).homologyπ 1).hom ?_
  refine (ModuleCat.mono_iff_injective
    (((khChains (ZMod 2) 1).obj (line T)).iCycles 1)).1 inferInstance ?_
  refine Eq.trans ?_ (congrArg (fun f => f.hom (lineChain (x ≫ g))) (IsIso.inv_hom_id
    (((khChains (ZMod 2) 1).obj (line T)).iCycles 1)).symm)
  refine (congrArg (fun f => f.hom ((inv (((khChains (ZMod 2) 1).obj (line S)).iCycles 1)).hom
    (lineChain x))) (HomologicalComplex.cyclesMap_i
      ((khChains (ZMod 2) 1).map (lineMap g)) 1) :).trans ?_
  refine (congrArg (fun f => (((khChains (ZMod 2) 1).map (lineMap g)).f 1).hom (f.hom (lineChain x)))
    (IsIso.inv_hom_id (((khChains (ZMod 2) 1).obj (line S)).iCycles 1))).trans ?_
  funext q
  have : Unique ((line S).X 1).ι := ⟨⟨⟨(), rfl⟩⟩, fun _ => rfl⟩
  exact (matrixAct_apply _ _ q).trans (Fintype.sum_unique _)

/-- The dotted cap carries the class of the disc to a class that is not zero. -/
theorem khFunctor_map_cap :
    ((khFunctor (ZMod 2) 1 1).map (lineMap (DisCob.ofSurface (cap 1)))).hom
      (lineClass (cupClass 0)) ≠ 0 := by
  rw [khFunctor_map_lineMap]
  intro h
  have hz : lineClass (cupClass 0 ≫ DisCob.ofSurface (cap 1)) ∈
      homologyPart (line DisorientedSmoothing.empty) (fun _ _ => 0) 1 1 := h ▸ Submodule.zero_mem _
  refine DisCob.ofCobordism_notMem_ofDegree (R := ZMod 2) 1 one_ne_zero _
    (value_sphere (d := 0) (e := 1) rfl) ?_
  rw [← DisCob.ofCobordism_comp]
  have h' := (lineClass_mem_iff _ 0 1).1 hz
  rw [sub_zero] at h'
  exact h'

section TwoTerm

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}
  (g : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T)

/-- The entries of the differential of a complex with two smoothings. -/
noncomputable def step : ∀ a b : Bool,
    (DisCob.of (cond a T S) : DisCob R ω) ⟶ DisCob.of (cond b T S)
  | false, true => g
  | false, false => 0
  | true, _ => 0

variable (S T) in
/-- The one smoothing in each of the heights zero and one. -/
noncomputable abbrev term (r : ℤ) : Mat_ (DisCob R ω) :=
  ⟨{b : Bool // r = cond b 1 0}, fun b => DisCob.of (cond b.1 T S)⟩

/-- The complex of one morphism, from height zero to height one. -/
noncomputable abbrev twoTerm : CochainComplex (Mat_ (DisCob R ω)) ℤ where
  X := term S T
  d i j := (fun p q => step g p.1 q.1 : ∀ (p : (term S T i).ι) (q : (term S T j).ι), _)
  shape i j h := funext fun p => funext fun q => by
    obtain ⟨(_ | _), hp⟩ := p
    · obtain ⟨(_ | _), hq⟩ := q
      · rfl
      · exact absurd (show i + 1 = j by simp only [cond_true, cond_false] at hp hq; omega) h
    · rfl
  d_comp_d' i j k _ _ := funext fun p => funext fun q => by
    refine (Mat_.comp_apply _ _ p q).trans (Finset.sum_eq_zero fun m _ => ?_)
    obtain ⟨(_ | _), hp⟩ := p <;> obtain ⟨(_ | _), hm⟩ := m <;>
      obtain ⟨(_ | _), hq⟩ := q <;> first | exact Limits.comp_zero | exact Limits.zero_comp

/-- The homotopy to zero of the identity of the complex of an isomorphism. -/
noncomputable def stepInv (g' : (DisCob.of T : DisCob R ω) ⟶ DisCob.of S) : ∀ a b : Bool,
    (DisCob.of (cond a T S) : DisCob R ω) ⟶ DisCob.of (cond b T S)
  | true, false => g'
  | true, true => 0
  | false, _ => 0

/-- The morphisms one height down that a morphism back gives. -/
noncomputable def back (g' : (DisCob.of T : DisCob R ω) ⟶ DisCob.of S) (i j : ℤ) :
    (twoTerm g).X i ⟶ (twoTerm g).X j :=
  (fun a b => stepInv g' a.1 b.1 : ∀ (_ : (term S T i).ι) (_ : (term S T j).ι), _)

/-- At each height the identity is the differential and the morphism back, in either order. -/
theorem id_term_eq (i : ℤ) (p q : (term S S i : Mat_ (DisCob R ω)).ι) :
    (𝟙 (term S S i : Mat_ (DisCob R ω))) p q =
      (∑ m : (term S S (i + 1) : Mat_ (DisCob R ω)).ι,
          step (𝟙 _) p.1 m.1 ≫ stepInv (𝟙 _) m.1 q.1) +
        ∑ m : (term S S (i - 1) : Mat_ (DisCob R ω)).ι,
          stepInv (𝟙 _) p.1 m.1 ≫ step (𝟙 _) m.1 q.1 := by
  obtain ⟨(_ | _), hp⟩ := p <;> obtain ⟨(_ | _), hq⟩ := q <;> subst hp
  · refine Eq.trans ?_ (congrArg₂ (· + ·)
      (Fintype.sum_eq_single (⟨true, rfl⟩ : (term S S (0 + 1) : Mat_ (DisCob R ω)).ι) ?_)
      (Finset.sum_eq_zero fun m _ => Limits.zero_comp)).symm
    · exact (Mat_.id_apply_self _ _).trans ((Category.id_comp _).symm.trans (add_zero _).symm)
    · rintro ⟨(_ | _), hm⟩ hne
      · exact Limits.zero_comp
      · exact absurd rfl hne
  · exact absurd hq zero_ne_one
  · exact absurd hq one_ne_zero
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (Finset.sum_eq_zero fun m _ => Limits.zero_comp)
      (Fintype.sum_eq_single (⟨false, sub_self 1⟩ : (term S S (1 - 1) : Mat_ (DisCob R ω)).ι) ?_)).symm
    · exact (Mat_.id_apply_self _ _).trans ((Category.id_comp _).symm.trans (zero_add _).symm)
    · rintro ⟨(_ | _), hm⟩ hne
      · exact absurd rfl hne
      · exact Limits.zero_comp

/-- The complex of an identity has no homology in any degree. -/
theorem khFunctor_twoTerm_id (S : DisorientedSmoothing) (r : ℤ) :
    Subsingleton ((khFunctor R ω r).obj (twoTerm (𝟙 (DisCob.of S : DisCob R ω)))) := by
  let C : CochainComplex (Mat_ (DisCob R ω)) ℤ := twoTerm (𝟙 (DisCob.of S : DisCob R ω))
  let u : ∀ i j, C.X i ⟶ C.X j := back (𝟙 _) (𝟙 _)
  have h : Homotopy (𝟙 C) 0 :=
    { hom := u
      zero := fun i j hij => funext fun p => funext fun q => by
        obtain ⟨(_ | _), hp⟩ := p
        · rfl
        · obtain ⟨(_ | _), hq⟩ := q
          · exact absurd (show j + 1 = i by simp only [cond_true, cond_false] at hp hq; omega) hij
          · rfl
      comm := fun i => by
        rw [dNext_eq u (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
          prevD_eq u (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1),
          HomologicalComplex.zero_f, add_zero, HomologicalComplex.id_f]
        refine funext fun p => funext fun q => ?_
        rw [Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply]
        exact id_term_eq i p q }
  have h0 : 𝟙 ((khFunctor R ω r).obj (twoTerm (𝟙 (DisCob.of S : DisCob R ω)))) = 0 :=
    ((khFunctor R ω r).map_id _).symm.trans ((khFunctor_map_eq_of_homotopy h r).trans
      (((HomologicalComplex.homologyFunctor (ModuleCat.{1} R) (ComplexShape.up ℤ) r).congr_map
        (((DisCob.sumFunctor R ω).mapHomologicalComplex (ComplexShape.up ℤ)).map_zero _ _)).trans (Functor.map_zero _ _ _)))
  exact ⟨fun a b => (congr($(h0).hom a)).trans (congr($(h0).hom b)).symm⟩

/-- The chain of one cobordism at the target. -/
noncomputable def targetChain (x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
    DisCob.of T) : ((khChains R ω).obj (twoTerm g)).X 1 := fun
  | ⟨true, _⟩ => x
  | ⟨false, h⟩ => absurd h one_ne_zero

instance : IsIso (((khChains R ω).obj (twoTerm g)).iCycles 1) := by
  refine HomologicalComplex.isIso_iCycles _ 1 (1 + 1) (CochainComplex.next ℤ 1) ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun q => ?_)
  obtain ⟨(_ | _), hq⟩ := q <;> simp at hq

/-- The class of one cobordism at the target. -/
noncomputable def targetClass (x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
    DisCob.of T) : (khFunctor R ω 1).obj (twoTerm g) :=
  (((khChains R ω).obj (twoTerm g)).homologyπ 1).hom
    ((inv (((khChains R ω).obj (twoTerm g)).iCycles 1)).hom (targetChain g x))

/-- A class at the target vanishes exactly when its cobordism is glued from the source by the
differential. -/
theorem targetClass_eq_zero_iff (x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
    DisCob.of T) :
    targetClass g x = 0 ↔
      ∃ y : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of S, y ≫ g = x := by
  let K := (khChains R ω).obj (twoTerm g)
  have hi : (K.iCycles 1).hom ((inv (K.iCycles 1)).hom (targetChain g x)) = targetChain g x := by
    rw [← ModuleCat.comp_apply, IsIso.inv_hom_id]; rfl
  have hd : ∀ u : K.X 0, (K.d 0 1).hom u ⟨true, rfl⟩ = u ⟨false, rfl⟩ ≫ g := fun u => by
    refine (matrixAct_apply _ u _).trans ((Fintype.sum_eq_single
      (⟨false, rfl⟩ : (term S T 0 : Mat_ (DisCob R ω)).ι) ?_).trans rfl)
    rintro ⟨(_ | _), hm⟩ hne
    · exact absurd rfl hne
    · exact absurd hm zero_ne_one
  constructor
  · intro h
    have hexact := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (K.toCycles 0 1) (K.homologyπ 1) (K.toCycles_comp_homologyπ _ _))
      (K.homologyIsCokernel 0 1 (CochainComplex.prev ℤ 1))
    obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).1 hexact _ h
    refine ⟨u ⟨false, rfl⟩, ((hd u).symm.trans ?_).trans (congrFun hi ⟨true, rfl⟩)⟩
    exact congrFun ((congr($(K.toCycles_i 0 1).hom u)).symm.trans (congrArg (K.iCycles 1).hom hu))
      ⟨true, rfl⟩
  · rintro ⟨y, rfl⟩
    let u : K.X 0 := fun
      | ⟨false, _⟩ => y
      | ⟨true, h⟩ => absurd h zero_ne_one
    have hu : (K.d 0 1).hom u = targetChain g (y ≫ g) := funext fun q => by
      obtain ⟨(_ | _), hq⟩ := q
      · simp at hq
      · exact hd u
    have : (inv (K.iCycles 1)).hom (targetChain g (y ≫ g)) = (K.toCycles 0 1).hom u :=
      (ModuleCat.mono_iff_injective (K.iCycles 1)).1 inferInstance
        ((hi.trans hu.symm).trans (congr($(K.toCycles_i 0 1).hom u)).symm)
    exact (congrArg (K.homologyπ 1).hom this).trans
      (congr($(K.toCycles_comp_homologyπ 0 1).hom u))

end TwoTerm

section Gaussian

/-- The Gaussian integers act on the field with two elements. -/
local instance : Algebra GaussianInt (ZMod 2) := gaussianModTwo.toAlgebra

open ClosedValue in
/-- A dotted disc is not a disc glued under any closed combination. -/
theorem cupClass_one_ne (y : (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶
    DisCob.of DisorientedSmoothing.empty) : y ≫ cupClass 0 ≠ cupClass 1 := by
  have : (DisCob.classFunctor GaussianInt gaussianI).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor
      (relationRel gaussianI)).Full
  intro h
  obtain ⟨y', rfl⟩ := (DisCob.classFunctor GaussianInt gaussianI).map_surjective y
  let a := (DisorientedCobordism.mk (cup 0)).comp (DisorientedCobordism.mk (cap 0))
  let b := (DisorientedCobordism.mk (cup 1)).comp (DisorientedCobordism.mk (cap 0))
  have ha : cobordismValue a = 0 := by
    by_contra hne
    refine DisCob.ofCobordism_notMem_ofDegree (R := GaussianInt) gaussianI (n := 2) two_ne_zero a
      ((show ∀ v : ZMod 2, v ≠ 0 → v = 1 by decide) _ hne) ?_
    exact Submodule.subset_span ⟨_, (degree_comp _ _).trans (by rw [degree_cup, degree_cap]; rfl),
      rfl⟩
  have he : (DisCob.classFunctor GaussianInt gaussianI).map
      (y' ≫ hom (Finsupp.single a (1 : GaussianInt))) =
      (DisCob.classFunctor GaussianInt gaussianI).map (hom (Finsupp.single b (1 : GaussianInt))) := by
    rw [Functor.map_comp]
    refine (congrArg (_ ≫ ·) (DisCob.ofCobordism_comp _ _).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ DisCob.ofSurface (cap 0)) h).trans (DisCob.ofCobordism_comp _ _)
  have h0 := combinationValue_eq_zero (ω := gaussianI) ((CategoryTheory.Quotient.functor_map_eq_iff
    (relationRel gaussianI) _ _).1 he)
  rw [map_sub, sub_eq_zero, combinationValue_comp] at h0
  have e : ∀ c : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty,
      combinationValue (hom (Finsupp.single c (1 : GaussianInt))) = cobordismValue c := fun c =>
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  rw [e, e, ha, mul_zero, value_sphere (d := 1) (e := 0) rfl] at h0
  exact zero_ne_one h0

/-- Over the Gaussian integers with `ω = i`, the complex of the disc from the empty smoothing to a
circle has homology: the class of the disc dies and that of the dotted disc, in quantum degree
one below the shift of the circle, does not. -/
theorem khFunctor_twoTerm_cup :
    let g := (cupClass 0 : (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _)
    let s : ∀ r, ((twoTerm g).X r).ι → ℤ := fun _ p => cond p.1 (-1) 0
    targetClass g (cupClass 0) = 0 ∧ targetClass g (cupClass 1) ≠ 0 ∧
      targetClass g (cupClass 1) ∈ homologyPart (twoTerm g) s 1 (-2) := by
  intro g s
  refine ⟨(targetClass_eq_zero_iff g _).2 ⟨𝟙 _, Category.id_comp _⟩, fun h => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (targetClass_eq_zero_iff g _).1 h
    exact cupClass_one_ne y hy
  · refine ⟨_, ?_, rfl⟩
    show _ ∈ homogeneousChains _ _ _
    erw [← ModuleCat.comp_apply, IsIso.inv_hom_id]
    rintro ⟨(_ | _), hp⟩ -
    · simp at hp
    · show cupClass 1 ∈ DisCob.ofDegree GaussianInt gaussianI (-2 - -1) _ circle
      exact cupClass_mem (R := GaussianInt) (ω := gaussianI) 1

end Gaussian

/-- The two discs on a circle are independent over the field with two elements. -/
theorem cupClass_independent (a b : ZMod 2)
    (h : a • cupClass 0 + b • (cupClass 1 :
      (DisCob.of DisorientedSmoothing.empty : Cat) ⟶ DisCob.of circle) = 0) : a = 0 ∧ b = 0 := by
  have key : ∀ a b : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases key a b with rfl | rfl <;> rcases key b b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · rw [zero_smul, zero_add, one_smul] at h
    exact (cupClass_notMem (R := ZMod 2) (ω := 1) (d := 1) le_rfl (n := 0) (by norm_num)
      (h ▸ Submodule.zero_mem _)).elim
  · rw [one_smul, zero_smul, add_zero] at h
    exact (cupClass_notMem (R := ZMod 2) (ω := 1) (d := 0) zero_le_one (n := 0) (by norm_num)
      (h ▸ Submodule.zero_mem _)).elim
  · rw [one_smul, one_smul] at h
    refine (cupClass_notMem (R := ZMod 2) (ω := 1) (d := 0) zero_le_one (n := -1) (by norm_num)
      ?_).elim
    rw [eq_neg_of_add_eq_zero_left h]
    exact Submodule.neg_mem _ (cupClass_mem (R := ZMod 2) (ω := 1) 1)

section Diagrams

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **For every oriented diagram the homology in each height is the direct sum of its quantum
parts**, with the shifts of its states. -/
theorem isInternal_homologyPart_disorientedComplex (D : Diagram.PD) (o : D.Orientation) (r : ℤ) :
    DirectSum.IsInternal fun j => homologyPart (D.disorientedComplex o R ω).1
      (D.disorientedComplex o R ω).2 r j := by
  refine isInternal_homologyPart (map_chainsD_le_of_mem_ofDegree fun r r' p q => ?_) r
  by_cases h : r + 1 = r'
  · subst h
    have hd : (D.disorientedComplex o R ω).1.d r (r + 1) = D.cubeDifferential o R ω r :=
      CochainComplex.of_d (D.cubeObj o R ω) (D.cubeDifferential o R ω) r
    rw [hd]
    exact CubeTest.edgeMap_mem_ofDegree D o R ω p.1 q.1
  · rw [(D.disorientedComplex o R ω).1.shape r r' h]
    exact Submodule.zero_mem _

/-- A disc with at most one dot over the one circle of a smoothing without marks has degree one
less twice its dots and is not zero. -/
theorem cups_class [Algebra R (ZMod 2)] {S : DisorientedSmoothing} [IsEmpty S.Source]
    [IsEmpty S.Sink] (hS : Nat.card S.Circle = 1) {d : ℕ} (hd : d ≤ 1) :
    let u : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of S :=
      DisCob.ofSurface (DottedDiscs.cups fun _ => d)
    u ∈ DisCob.ofDegree R ω (1 - 2 * d) DisorientedSmoothing.empty S ∧ u ≠ 0 := by
  intro u
  have := Fintype.ofFinite S.Circle
  have hS' : Fintype.card S.Circle = 1 := by rwa [← Nat.card_eq_fintype_card]
  refine ⟨Submodule.subset_span ⟨_, ?_, rfl⟩, fun h => ?_⟩
  · show DisorientedSurface.eulerChar _ - 2 * ∑ᶠ _r : S.Circle, (d : ℤ) = _
    rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
    show ∑ᶠ _r : S.Circle, (1 : ℤ) - ((Nat.card PEmpty + Nat.card S.Source : ℕ) : ℤ) - _ = _
    simp [finsum_eq_sum_of_fintype, hS']
  · refine DisCob.ofCobordism_notMem_ofDegree (R := R) ω (n := 1) one_ne_zero _
      (DottedDiscs.value_product (S := S) (fun _ => d) (fun _ => 1 - d)
        fun _ => show d + (1 - d) = 1 by omega) ?_
    erw [← DisCob.ofCobordism_comp, ← DisCob.ofCobordism_comp]
    have h' : DisCob.ofCobordism (DisorientedCobordism.mk (DottedDiscs.cups fun _ => d)) =
        (0 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of S) := h
    rw [h', Limits.zero_comp, Limits.zero_comp]
    exact Submodule.zero_mem _

open Diagram.Example in
/-- The round circle has homology in height zero alone, with classes of the quantum degrees one
and minus one. -/
theorem homologyPart_unknot [Algebra R (ZMod 2)] (b : Bool) :
    let C := (unknotOriented b).1.disorientedComplex (unknotOriented b).2 R ω
    homologyPart C.1 C.2 0 1 ≠ ⊥ ∧ homologyPart C.1 C.2 0 (-1) ≠ ⊥ ∧
      ∀ r ≠ 0, Subsingleton ((khFunctor R ω r).obj C.1) := by
  intro C
  have hD : IsEmpty (unknotOriented b).1.Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have hX : ∀ r ≠ 0, IsEmpty (C.1.X r).ι := fun r hr =>
    ⟨fun s => hr (s.2.symm.trans (Finset.sum_eq_zero fun c _ => isEmptyElim c))⟩
  have hd0 : ∀ r r', chainsD C.1 r r' = 0 := fun r r' => by
    have hd : C.1.d r r' = 0 := funext fun p => funext fun q => by
      by_cases hr : r = 0
      · by_cases hr' : r' = 0
        · subst hr; subst hr'
          exact congrFun (congrFun (C.1.shape 0 0 (show (0 : ℤ) + 1 ≠ 0 by omega)) p) q
        · exact (hX r' hr').elim q
      · exact (hX r hr).elim p
    rw [show chainsD C.1 r r' = ((DisCob.sumFunctor R ω).map (C.1.d r r')).hom from rfl, hd,
      Functor.map_zero]
    rfl
  have key : ∀ d : ℕ, d ≤ 1 → homologyPart C.1 C.2 0 (1 - 2 * (d : ℤ)) ≠ ⊥ := by
    intro d hd hbot
    have hp : ∀ p : (C.1.X 0).ι,
        IsEmpty (DisCob.smoothing ((C.1.X 0).X p)).Source ∧
        IsEmpty (DisCob.smoothing ((C.1.X 0).X p)).Sink ∧
        Nat.card (DisCob.smoothing ((C.1.X 0).X p)).Circle = 1 := fun p => by
      refine ⟨⟨fun x => hD.elim x.1⟩, ⟨fun x => hD.elim x.1⟩, ?_⟩
      show Nat.card ((unknotOriented b).1.UnmarkedCircle (unknotOriented b).2 p.1) = 1
      refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ x _ => hD.elim x.1)).trans ?_
      have : IsEmpty {x : (unknotOriented b).1.Dart //
          (unknotOriented b).1.IsFirstOnCircle p.1 x} := ⟨fun x => hD.elim x.1.1⟩
      show Nat.card (_ ⊕ Fin 1) = 1
      rw [Nat.card_congr (Equiv.emptySum _ _), Nat.card_eq_fintype_card, Fintype.card_fin]
    let v : Chains C.1 0 := fun p => @DisCob.ofSurface DisorientedSmoothing.empty
      (DisCob.smoothing ((C.1.X 0).X p)) R _ ω
      (@DottedDiscs.cups _ (hp p).1 (hp p).2.1 _ fun _ => d)
    have hv : v ∈ homogeneousCycles C.1 C.2 0 (1 - 2 * (d : ℤ)) := by
      refine ⟨Submodule.mem_pi.2 fun p _ => ?_, by rw [hd0]; rfl⟩
      have := (hp p).1; have := (hp p).2.1
      have h0 : C.2 0 p = 0 := by
        show (unknotOriented b).1.stateShift (unknotOriented b).2 p.1 = 0
        exact Finset.sum_eq_zero fun c _ => hD.elim c
      rw [h0, sub_zero]
      exact (cups_class (R := R) (ω := ω) (hp p).2.2 hd).1
    have h := (map_cycleClass_eq_homologyPart C.1 C.2 0 (1 - 2 * (d : ℤ))).le
      (LinearMap.mem_range_self _ (⟨v, hv⟩ : homogeneousCycles C.1 C.2 0 (1 - 2 * (d : ℤ))))
    rw [hbot, Submodule.mem_bot] at h
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero_iff C.1 _).1 h
    rw [hd0] at hu
    let p : (C.1.X 0).ι := show (unknotOriented b).1.StateLayer (unknotOriented b).2 0 from
      ⟨fun c => hD.elim c, Finset.sum_eq_zero fun c _ => hD.elim c⟩
    have := (hp p).1; have := (hp p).2.1
    exact (cups_class (R := R) (ω := ω) (hp p).2.2 hd).2 (congrFun hu p).symm
  refine ⟨by simpa using key 0 zero_le_one, by simpa using key 1 le_rfl, fun r hr => ⟨fun x y => ?_⟩⟩
  have hsub : Subsingleton (Chains C.1 r) := ⟨fun a c => funext fun i => (hX r hr).elim i⟩
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (((khChains R ω).obj C.1).homologyπ r)).1
    inferInstance x
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (((khChains R ω).obj C.1).homologyπ r)).1
    inferInstance y
  exact congrArg _ ((ModuleCat.mono_iff_injective (((khChains R ω).obj C.1).iCycles r)).1
    inferInstance (hsub.elim _ _))

end Diagrams

end ClarkMorrisonWalker.HomologyTest
