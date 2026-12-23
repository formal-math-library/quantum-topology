/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.Checks.ReductivePoints.Connected
import Canon.Lemmas.LowDimensionalTopology.Complexification.Algebra
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.LinearAlgebraicGroup.ExpDensity

/-!
# Complex algebraic groups as groups of matrices

A linear algebraic group over the complex numbers is a subgroup of some `GL n ℂ` that is closed in
the Zariski topology. A complex algebraic group `G`, given by its Hopf algebra of functions, is the
same thing: its complex points are such a subgroup, the elements of the Hopf algebra are the
regular functions on it, and every closed subgroup arises in this way.

## Main results

* `ComplexAlgebraicGroup.exists_isClosed`: a complex algebraic group is a closed group of matrices.
* `ComplexAlgebraicGroup.isClosed_iff_exists`: the closed subgroups of `GL n ℂ` are exactly the
  subgroups that are complex algebraic groups.
-/

open LinearAlgebraicGroup HopfPoint WithConv LowDimensionalTopology.Complexification Module.GeneralLinearBasis

open scoped Topology

namespace ComplexAlgebraicGroup

/-- A complex algebraic group is a Zariski closed subgroup of some `GL n ℂ`, and the elements of
its coordinate ring are the regular functions on this subgroup. -/
theorem exists_isClosed (G : ComplexAlgebraicGroup) :
    ∃ (n : ℕ) (K : Subgroup (GL (Fin n) ℂ)) (e : WithConv G.Point ≃* K),
      IsClosed[zariskiTopology (Fin n) ℂ] (K : Set (GL (Fin n) ℂ)) ∧
        Set.BijOn (fun (a : G.functions) (g : K) ↦ (e.symm g).ofConv a) Set.univ
          {F | ∃ f ∈ regularFunctions (Fin n) ℂ, ∀ g : K, F g = f g} := by
  obtain ⟨n, c, hc, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top ℂ G.functions
  have hp : IsPointMatrix (Matrix.of c) :=
    ⟨HopfAlgebra.map_comatrix_convOne hc, HopfAlgebra.map_comatrix_convMul hc, htop⟩
  let e : WithConv G.Point ≃* hp.pointGroup := MonoidHom.ofInjective hp.pointHom_injective
  have he (g : hp.pointGroup) : hp.pointHom (e.symm g) = g :=
    congrArg Subtype.val (e.apply_symm_apply g)
  refine ⟨n, hp.pointGroup, e, hp.isClosed_pointGroup, fun a _ ↦ ?_, fun a _ b _ hab ↦ ?_, ?_⟩
  · obtain ⟨f, hf, h⟩ := hp.exists_regular a
    exact ⟨f, hf, fun g ↦ (h _).trans (congrArg f (he g))⟩
  · have : IsReduced G.functions := HopfAlgebra.isReduced_of_charZero (k := ℂ)
    have h (x : G.Point) : x (a - b) = 0 := by
      have h := congrFun hab (e (toConv x))
      simp only [MulEquiv.symm_apply_apply, ofConv_toConv] at h
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.1 (isNilpotent_of_forall_algHom_eq_zero (k := ℂ) ℂ h).eq_zero
  · rintro F ⟨f, hf, h⟩
    obtain ⟨a, ha⟩ := Checks.ReductivePoints.exists_hom_apply_eq hp hf
    exact ⟨a, trivial, funext fun g ↦ (ha (e.symm g)).trans ((congrArg f (he g)).trans (h g).symm)⟩

variable {n : ℕ}

/-- The value of a regular function at a matrix is the value of a function on `GL n` at the point
that the matrix gives. -/
theorem exists_points_symm_apply_eq {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ regularFunctions (Fin n) ℂ) :
    ∃ x : CoordRing ℂ n, ∀ g : GL (Fin n) ℂ, (points ℂ n ℂ).symm g x = f g := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, j⟩, rfl⟩ | rfl := hf
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j)), fun g ↦ by
        simp [points_symm_apply]⟩
    · refine ⟨Matrix.det (.of fun i j ↦ Ideal.Quotient.mk _ (MvPolynomial.X (true, i, j))),
        fun g ↦ ?_⟩
      rw [AlgHom.map_det, show AlgHom.mapMatrix ((points ℂ n ℂ).symm g) _ =
        ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) from Matrix.ext fun i j ↦ by
          simp [points_symm_apply], Matrix.coe_units_inv, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv']
  | algebraMap z => exact ⟨algebraMap ℂ _ z, fun g ↦ AlgHom.commutes _ z⟩
  | add f f' _ _ h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨a', ha'⟩ := h'
    exact ⟨a + a', fun g ↦ by rw [map_add, ha, ha']; rfl⟩
  | mul f f' _ _ h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨a', ha'⟩ := h'
    exact ⟨a * a', fun g ↦ by rw [map_mul, ha, ha']; rfl⟩

/-- The values of a function on `GL n` at the matrices form a regular function. -/
theorem points_symm_apply_mem_regularFunctions (x : CoordRing ℂ n) :
    (fun g : GL (Fin n) ℂ ↦ (points ℂ n ℂ).symm g x) ∈ regularFunctions (Fin n) ℂ := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [show (fun g : GL (Fin n) ℂ ↦ (points ℂ n ℂ).symm g (Ideal.Quotient.mk _ (.C z))) =
      algebraMap ℂ _ z from funext fun g ↦ AlgHom.commutes _ z]
    exact algebraMap_mem _ z
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul]
    refine mul_mem hp ?_
    obtain ⟨_ | _, i, j⟩ := i
    · simpa [points_symm_apply] using entry_mem_regularFunctions ℂ i j
    · simpa [points_symm_apply] using
        inverse_mem_regularFunctions (entry_mem_regularFunctions ℂ i j)

/-- A subgroup of `GL n ℂ` is closed in the Zariski topology exactly if it is a complex algebraic
group: it is isomorphic to the complex points of one whose coordinate ring consists of the regular
functions on the subgroup. -/
theorem isClosed_iff_exists {K : Subgroup (GL (Fin n) ℂ)} :
    IsClosed[zariskiTopology (Fin n) ℂ] (K : Set (GL (Fin n) ℂ)) ↔
      ∃ (G : ComplexAlgebraicGroup) (e : WithConv G.Point ≃* K),
        Set.BijOn (fun (a : G.functions) (g : K) ↦ (e.symm g).ofConv a) Set.univ
          {F | ∃ f ∈ regularFunctions (Fin n) ℂ, ∀ g : K, F g = f g} := by
  constructor
  · intro hK
    let ρ : K →* Matrix (Fin n) (Fin n) ℂ := (Units.coeHom _).comp K.subtype
    have hρ (g : K) (x : CoordRing ℂ n) :
        (toPoints ρ g).ofConv (closureMk ρ x) = (points ℂ n ℂ).symm g x := by
      have h : points ℂ n ℂ (glPoint ρ g).ofConv = g :=
        (pointsMulEquiv_apply ℂ n ℂ _).symm.trans
          (((pointsMulEquiv ℂ n ℂ).apply_symm_apply _).trans (Units.ext rfl))
      rw [toPoints_closureMk, ← h, Equiv.symm_apply_apply]
    have hbij : Function.Bijective (toPoints ρ) := by
      refine ⟨fun g h hgh ↦ Subtype.ext ((points ℂ n ℂ).symm.injective (AlgHom.ext fun x ↦ ?_)),
        fun f ↦ ?_⟩
      · rw [← hρ, ← hρ, hgh]
      · let φ : CoordRing ℂ n →ₐ[ℂ] ℂ := f.ofConv.comp (closureMk ρ : CoordRing ℂ n →ₐ[ℂ] _)
        obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff _ _).1 hK
        have hM : points ℂ n ℂ φ ∈ K := by
          change _ ∈ (K : Set (GL (Fin n) ℂ))
          rw [hS]
          intro s hs
          obtain ⟨x, hx⟩ := exists_points_symm_apply_eq s.2
          rw [← hx, Equiv.symm_apply_apply]
          have h0 : closureMk ρ x = 0 := eq_zero_of_forall_toPoints ρ fun g ↦ by
            rw [hρ, hx]
            exact (hS ▸ g.2 : (g : GL (Fin n) ℂ) ∈ AlgebraicSet.zeroLocus _ S) s hs
          exact (congrArg f.ofConv h0).trans (map_zero _)
        refine ⟨⟨_, hM⟩, points_ext ρ fun x ↦ ?_⟩
        rw [hρ, Equiv.symm_apply_apply]
        rfl
    refine ⟨⟨ClosureRing ρ⟩, (MulEquiv.ofBijective (toPoints ρ) hbij).symm, fun a _ ↦ ?_,
      fun a _ b _ hab ↦ eval_injective ρ hab, ?_⟩
    · obtain ⟨x, rfl⟩ := closureMk_surjective ρ a
      exact ⟨_, points_symm_apply_mem_regularFunctions x, fun g ↦ hρ g x⟩
    · rintro F ⟨f, hf, h⟩
      obtain ⟨x, hx⟩ := exists_points_symm_apply_eq hf
      exact ⟨closureMk ρ x, trivial, funext fun g ↦ (hρ g x).trans ((hx g).trans (h g).symm)⟩
  · rintro ⟨G, e, hmaps, -, hsurj⟩
    have h : (K : Set (GL (Fin n) ℂ)) =
        {M | ∀ s ∈ {s ∈ regularFunctions (Fin n) ℂ | ∀ g ∈ K, s g = 0}, s M = 0} := by
      refine Set.Subset.antisymm (fun M hM s hs ↦ hs.2 M hM) fun M hM ↦ ?_
      choose r hr hrK using fun a ↦ hmaps (Set.mem_univ a)
      have key (a : G.functions) {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ regularFunctions (Fin n) ℂ)
          (h : ∀ g : K, (e.symm g).ofConv a = f g) : r a M = f M :=
        sub_eq_zero.1 (hM (r a - f) ⟨sub_mem (hr a) hf, fun g hg ↦
          sub_eq_zero.2 ((hrK a ⟨g, hg⟩).symm.trans (h ⟨g, hg⟩))⟩)
      let φ : G.Point :=
        { toFun a := r a M
          map_one' := key 1 (one_mem _) fun g ↦ map_one _
          map_mul' a b := key _ (mul_mem (hr a) (hr b)) fun g ↦
            (map_mul _ a b).trans (congrArg₂ _ (hrK a g) (hrK b g))
          map_zero' := key 0 (zero_mem _) fun g ↦ map_zero _
          map_add' a b := key _ (add_mem (hr a) (hr b)) fun g ↦
            (map_add _ a b).trans (congrArg₂ _ (hrK a g) (hrK b g))
          commutes' z := key _ (algebraMap_mem _ z) fun g ↦ AlgHom.commutes _ z }
      suffices h : M = e (toConv φ) from h ▸ (e (toConv φ)).2
      refine Units.ext (Matrix.ext fun i j ↦ ?_)
      have hf := entry_mem_regularFunctions (n := Fin n) ℂ i j
      obtain ⟨a, -, ha⟩ := hsurj ⟨_, hf, fun g ↦ rfl⟩
      refine (key a hf (congrFun ha)).symm.trans (Eq.trans ?_ (congrFun ha (e (toConv φ))))
      simp only [MulEquiv.symm_apply_apply]
      rfl
    rw [h]
    exact isClosed_zariskiTopology_setOf ℂ _ fun s hs ↦ hs.1

end ComplexAlgebraicGroup
