/-
Isometries are implemented on Fock modules by automorphisms of a well-defined parity.
-/
import Canon.Lemmas.ComplementaryLemmas.Clifford.FockChange
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# The parity of an isometry

Let `L` be a Lagrangian subspace of a quadratic space over a field, of any dimension.  An isometry
`g` for which `L / (L ∩ g L)` has finite dimension is implemented on the Fock module of `L` by an
automorphism of the parity of this dimension.  It is unique up to a factor, so its parity is
determined by `g`.

## Main results

* `ComplementaryLemmas.exists_fockEquiv`: isometries carry Fock modules to Fock modules.
* `ComplementaryLemmas.exists_isImplementer`, `ComplementaryLemmas.IsImplementer.unique`: existence and
  uniqueness of the parity.
* `ComplementaryLemmas.IsImplementer.trans`: parities add up.
* `ComplementaryLemmas.IsImplementer.exists_of_isLagrangian`: the parity does not depend on `L`.
-/

open Module CliffordAlgebra QuadraticMap

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {Q : QuadraticForm k V} {L L' : Submodule k V}

namespace ComplementaryLemmas

/-- An isometry preserves the parity of elements of the Clifford algebra. -/
theorem equivOfIsometry_mem_evenOdd (g : Q.IsometryEquiv Q) {i : ZMod 2} {y : CliffordAlgebra Q}
    (hy : y ∈ evenOdd Q i) : equivOfIsometry g y ∈ evenOdd Q i := by
  have hr : g.toIsometry.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.2 g.toLinearEquiv.surjective
  have h : (evenOdd Q i).map (CliffordAlgebra.map g.toIsometry).toLinearMap = evenOdd Q i := by
    simp only [evenOdd, Submodule.map_iSup, Submodule.map_pow, ι_range_map_map, hr,
      Submodule.map_top]
  exact h ▸ Submodule.mem_map_of_mem hy

/-- An isometry carries the left ideal of a subspace to that of its image. -/
theorem equivOfIsometry_mem_span (g : Q.IsometryEquiv Q) {y : CliffordAlgebra Q}
    (h : ∀ x ∈ L, g x ∈ L') (hy : y ∈ Submodule.span (CliffordAlgebra Q) (ι Q '' L)) :
    equivOfIsometry g y ∈ Submodule.span (CliffordAlgebra Q) (ι Q '' L') := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    rw [equivOfIsometry_apply, map_apply_ι]
    exact Submodule.subset_span ⟨g x, h x hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ _ hy

/-- **Isometries carry Fock modules to Fock modules.**  If `L' / (L' ∩ g L)` has finite dimension,
then there is a linear isomorphism of the Fock modules of the Lagrangian subspaces `L` and `L'` that
goes with `g` and has the parity of this dimension. -/
theorem exists_fockEquiv (hL : Q.IsLagrangian L) (hL' : Q.IsLagrangian L') (g : Q.IsometryEquiv Q)
    [FiniteDimensional k (L' ⧸ (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L'.subtype)] :
    ∃ φ : FockModule Q L ≃ₗ[k] FockModule Q L',
      (∀ (v : V) (m : FockModule Q L), φ (ι Q v • m) = ι Q (g v) • φ m) ∧
      ∀ i, ∀ m ∈ fockPart Q L i, φ m ∈ fockPart Q L'
        (i + finrank k (L' ⧸ (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L'.subtype)) := by
  obtain ⟨c, hc, hcL, hcL'⟩ :=
    exists_unit_mul_mem (isLagrangian_map hL g.toLinearEquiv g.map_app) hL'
  let E : CliffordAlgebra Q ≃ₗ[k] CliffordAlgebra Q := (equivOfIsometry g).toLinearEquiv ≪≫ₗ
    LinearEquiv.ofLinearMap (LinearMap.mulRight k (c : CliffordAlgebra Q))
      (LinearMap.mulRight k ↑c⁻¹) (by ext1 x; simp) (by ext1 x; simp)
  have hE (y : CliffordAlgebra Q) : E y = equivOfIsometry g y * c := rfl
  have hJ : ((Submodule.span (CliffordAlgebra Q) (ι Q '' L)).restrictScalars k).map
      (E : CliffordAlgebra Q →ₗ[k] CliffordAlgebra Q) =
        (Submodule.span (CliffordAlgebra Q) (ι Q '' L')).restrictScalars k := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact mul_mem_span_of_forall hcL (equivOfIsometry_mem_span g (fun x hx => ⟨x, hx, rfl⟩) hy)
    · intro z hz
      refine ⟨equivOfIsometry g.symm (z * ↑c⁻¹), equivOfIsometry_mem_span g.symm ?_
        (mul_mem_span_of_forall hcL' hz), ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact (g.toLinearEquiv.symm_apply_apply x).symm ▸ hx
      · show E _ = z
        rw [hE, ← equivOfIsometry_symm, AlgEquiv.apply_symm_apply, Units.inv_mul_cancel_right]
  let φ : FockModule Q L ≃ₗ[k] FockModule Q L' :=
    (Submodule.Quotient.restrictScalarsEquiv k _).symm ≪≫ₗ Submodule.Quotient.equiv _ _ E hJ ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv k _
  have hφ (y : CliffordAlgebra Q) : φ (Submodule.Quotient.mk y) =
    Submodule.Quotient.mk (equivOfIsometry g y * c) := rfl
  refine ⟨φ, fun v m => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, hφ, hφ, ← Submodule.Quotient.mk_smul, smul_eq_mul, map_mul,
      mul_assoc, equivOfIsometry_apply, map_apply_ι]
    rfl
  · rintro i _ ⟨y, hy, rfl⟩
    exact ⟨_, SetLike.mul_mem_graded (equivOfIsometry_mem_evenOdd g hy) hc, rfl⟩

/-- **Existence.**  An isometry `g` with `L / (L ∩ g L)` of finite dimension is implemented on the
Fock module of the Lagrangian subspace `L`, with the parity of this dimension. -/
theorem exists_isImplementer (hL : Q.IsLagrangian L) (g : Q.IsometryEquiv Q)
    [FiniteDimensional k (L ⧸ (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L.subtype)] :
    ∃ φ : FockModule Q L ≃ₗ[k] FockModule Q L, IsImplementer g
      (finrank k (L ⧸ (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L.subtype) : ZMod 2) φ :=
  (exists_fockEquiv hL hL g).imp fun _ h => ⟨h.1, h.2⟩

/-- The parts of the Fock module have only zero in common. -/
theorem eq_zero_of_mem_fockPart {i j : ZMod 2} (hij : i ≠ j) {m : FockModule Q L}
    (hi : m ∈ fockPart Q L i) (hj : m ∈ fockPart Q L j) : m = 0 := by
  obtain ⟨x, hx, rfl⟩ := hi
  obtain ⟨y, hy, h⟩ := hj
  have hxy : x - y ∈ Ideal.span (ι Q '' L) := (Submodule.Quotient.eq _).1 h.symm
  have hh : (Ideal.span (ι Q '' L)).IsHomogeneous (evenOdd Q) :=
    Ideal.homogeneous_span _ _ fun _ ⟨v, _, hv⟩ => ⟨1, hv ▸ ι_mem_evenOdd_one Q v⟩
  have := hh i hxy
  rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
    DirectSum.decompose_of_mem_same _ hx, DirectSum.decompose_of_mem_ne _ hy hij.symm,
    sub_zero] at this
  exact (Submodule.Quotient.mk_eq_zero _).2 this

/-- Every vector of the Fock module is the sum of its two parts. -/
theorem exists_add_eq_of_fockPart (i : ZMod 2) (m : FockModule Q L) :
    ∃ a ∈ fockPart Q L i, ∃ b ∈ fockPart Q L (i + 1), a + b = m := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hy : y ∈ evenOdd Q i ⊔ evenOdd Q (i + 1) := by
    have h := (evenOdd_isCompl (Q := Q)).sup_eq_top
    have h' : evenOdd Q i ⊔ evenOdd Q (i + 1) = ⊤ := by
      fin_cases i
      · exact h
      · exact sup_comm (evenOdd Q 0) (evenOdd Q 1) ▸ h
    exact h' ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩

/-- The inverse of an isomorphism of Fock modules of a given parity has the same parity. -/
theorem symm_mem_fockPart {d : ZMod 2} {φ : FockModule Q L ≃ₗ[k] FockModule Q L'}
    (h : ∀ i, ∀ m ∈ fockPart Q L i, φ m ∈ fockPart Q L' (i + d)) {i : ZMod 2}
    {m : FockModule Q L'} (hm : m ∈ fockPart Q L' i) : φ.symm m ∈ fockPart Q L (i + d) := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_eq_of_fockPart (i + d) (φ.symm m)
  have h2 : d + d = 0 := CharTwo.add_self_eq_zero d
  have hφa := h _ a ha
  have hφb := h _ b hb
  rw [add_assoc, h2, add_zero] at hφa
  rw [add_right_comm, add_assoc i, h2, add_zero] at hφb
  have hb0 : φ b = 0 := eq_zero_of_mem_fockPart (i := i) (j := i + 1) (by simp) (by
    rw [show φ b = m - φ a by rw [eq_sub_iff_add_eq', ← map_add, hab, φ.apply_symm_apply]]
    exact sub_mem hm hφa) hφb
  rw [← hab, φ.map_eq_zero_iff.1 hb0, add_zero]
  exact ha

/-- **Uniqueness up to a factor.**  Two isomorphisms of Fock modules that go with the same isometry
differ by a scalar. -/
theorem exists_eq_smul_of_map_ι_smul (hL : Q.IsLagrangian L) {g : V → V}
    {φ ψ : FockModule Q L ≃ₗ[k] FockModule Q L'}
    (hφ : ∀ v m, φ (ι Q v • m) = ι Q (g v) • φ m) (hψ : ∀ v m, ψ (ι Q v • m) = ι Q (g v) • ψ m) :
    ∃ c : k, ∀ m, φ m = c • ψ m := by
  let θ := φ ≪≫ₗ ψ.symm
  have hθ (v : V) (m : FockModule Q L) : θ (ι Q v • m) = ι Q v • θ m := by
    refine ψ.injective ?_
    rw [hψ]
    simp [θ, hφ]
  have hθ' (y : CliffordAlgebra Q) (m : FockModule Q L) : θ (y • m) = y • θ m := by
    induction y using CliffordAlgebra.induction generalizing m with
    | algebraMap r => rw [algebraMap_smul, algebraMap_smul, map_smul]
    | ι v => exact hθ v m
    | mul a b ha hb => rw [mul_smul, mul_smul, ha, hb]
    | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
  obtain ⟨c, hc⟩ := mem_span_vacuum hL (θ (Submodule.Quotient.mk 1)) fun x hx => by
    have h0 : (Submodule.Quotient.mk (ι Q x) : FockModule Q L) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)
    rw [← hθ, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, h0, map_zero]
  refine ⟨c, fun m => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have h1 : (Submodule.Quotient.mk y : FockModule Q L) = y • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have h2 : θ (Submodule.Quotient.mk y) = c • Submodule.Quotient.mk y := by
    rw [h1, hθ', hc, smul_comm]
  rw [← map_smul, ← h2]
  exact (ψ.apply_symm_apply _).symm

/-- **The parity is determined** by the isometry. -/
theorem IsImplementer.unique (hL : Q.IsLagrangian L) {g : Q.IsometryEquiv Q} {i j : ZMod 2}
    {φ ψ : FockModule Q L ≃ₗ[k] FockModule Q L} (h : IsImplementer g i φ)
    (h' : IsImplementer g j ψ) : i = j := by
  by_contra hij
  obtain ⟨c, hc⟩ := exists_eq_smul_of_map_ι_smul hL h.map_ι_smul h'.map_ι_smul
  have h1 : (Submodule.Quotient.mk 1 : FockModule Q L) ∈ fockPart Q L 0 :=
    ⟨1, SetLike.one_mem_graded (evenOdd Q), rfl⟩
  refine vacuum_ne_zero hL.1 (φ.map_eq_zero_iff.1 (eq_zero_of_mem_fockPart (i := 0 + i) (j := 0 + j)
    (by simpa using hij) (h.map_part 0 _ h1) ?_))
  rw [hc]
  exact Submodule.smul_mem _ c (h'.map_part 0 _ h1)

/-- The identity implements the identity. -/
theorem IsImplementer.refl : IsImplementer (IsometryEquiv.refl Q) 0
    (LinearEquiv.refl k (FockModule Q L)) where
  map_ι_smul _ _ := rfl
  map_part i _ hm := (add_zero i).symm ▸ hm

/-- **Composites.**  Parities add up when isometries are composed. -/
theorem IsImplementer.trans {g g' : Q.IsometryEquiv Q} {i j : ZMod 2}
    {φ ψ : FockModule Q L ≃ₗ[k] FockModule Q L} (h : IsImplementer g i φ)
    (h' : IsImplementer g' j ψ) : IsImplementer (g.trans g') (i + j) (φ ≪≫ₗ ψ) where
  map_ι_smul v m := (congrArg ψ (h.map_ι_smul v m)).trans (h'.map_ι_smul (g v) (φ m))
  map_part l m hm := add_assoc l i j ▸ h'.map_part _ _ (h.map_part l m hm)

/-- The inverse implements the inverse, with the same parity. -/
theorem IsImplementer.symm {g : Q.IsometryEquiv Q} {i : ZMod 2}
    {φ : FockModule Q L ≃ₗ[k] FockModule Q L} (h : IsImplementer g i φ) :
    IsImplementer g.symm i φ.symm where
  map_ι_smul v m := φ.injective (by
    rw [h.map_ι_smul, φ.apply_symm_apply, φ.apply_symm_apply]
    exact congrArg (ι Q · • m) (g.toLinearEquiv.apply_symm_apply v).symm)
  map_part _ _ hm := symm_mem_fockPart h.map_part hm

/-- **Independence of the subspace.**  For two Lagrangian subspaces with `L / (L ∩ L')` of finite
dimension, an isometry implemented on the Fock module of `L` with some parity is implemented on that
of `L'` with the same parity. -/
theorem IsImplementer.exists_of_isLagrangian (hL : Q.IsLagrangian L) (hL' : Q.IsLagrangian L')
    [hf : FiniteDimensional k (L ⧸ L'.comap L.subtype)] {g : Q.IsometryEquiv Q} {i : ZMod 2}
    {φ : FockModule Q L ≃ₗ[k] FockModule Q L} (h : IsImplementer g i φ) :
    ∃ ψ : FockModule Q L' ≃ₗ[k] FockModule Q L', IsImplementer g i ψ := by
  have hf' : FiniteDimensional k (L ⧸ (L'.map
      ((IsometryEquiv.refl Q).toLinearEquiv : V →ₗ[k] V)).comap L.subtype) := by
    rwa [show L'.map ((IsometryEquiv.refl Q).toLinearEquiv : V →ₗ[k] V) = L' from L'.map_id]
  obtain ⟨T, hT, hT'⟩ := exists_fockEquiv hL' hL (IsometryEquiv.refl Q)
  refine ⟨T ≪≫ₗ φ ≪≫ₗ T.symm, fun v m => T.injective ?_, fun j m hm => ?_⟩
  · rw [hT]
    show T (T.symm (φ (T (ι Q v • m)))) = ι Q (g v) • T (T.symm (φ (T m)))
    rw [T.apply_symm_apply, T.apply_symm_apply, hT, h.map_ι_smul]
    rfl
  · have e (d : ZMod 2) : j + d + i + d = j + i := by
      linear_combination CharTwo.add_self_eq_zero d
    exact e _ ▸ symm_mem_fockPart hT' (h.map_part _ _ (hT' j m hm))

end ComplementaryLemmas
