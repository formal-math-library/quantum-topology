/-
The lowest weight modules of the annular Temperley–Lieb category as eigenspaces of the internal
rotation, after V. F. R. Jones, The annular structure of subfactors.
-/
import Canon.PlanarAlgebra.AnnularTL.CellModule
import Canon.PlanarAlgebra.AnnularTL.LowestWeight
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Lowest weight modules are eigenspaces of the internal rotation

The diagrams from `2 k` points span, modulo those with fewer than `2 k` curves between the circles,
a representation of the annular Temperley–Lieb category, on which the cyclic group of order `k`
acts by turning the inner circle.  The representation of Jones for a root of unity `ω` is the
`ω`-eigenspace of this internal rotation.  The library takes the quotient in which the rotation is
`ω` instead: here the two are identified, with the action of all diagrams.

## Main definitions and results

* `Checks.AnnularEigenspace.ThroughModule`: the representation spanned by the diagrams.
* `Checks.AnnularEigenspace.innerRotation`: the internal rotation.
* `Checks.AnnularEigenspace.isInternal_innerRotation`: the representation is the direct sum of the
  eigenspaces.
* `Checks.AnnularEigenspace.exists_equiv_eigenspace`: the lowest weight module is the eigenspace.
-/

open AnnularTL

namespace Checks.AnnularEigenspace

/-! ### Endomorphisms of finite order -/

section EndPow

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {R : Module.End ℂ V} {k : ℕ} {ω : ℂ}

/-- The average of `ω⁻¹ R`, `ω⁻² R²`, …: the projection to the `ω`-eigenspace. -/
noncomputable def average (R : Module.End ℂ V) (k : ℕ) (ω : ℂ) : Module.End ℂ V :=
  (k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, (ω⁻¹ • R) ^ j

/-- The average lies in the eigenspace. -/
theorem average_mem_eigenspace (hk : k ≠ 0) (hR : R ^ k = 1) (hω : ω ^ k = 1) (v : V) :
    average R k ω v ∈ R.eigenspace ω := by
  have hω0 : ω ≠ 0 := fun h => by simp [h, hk] at hω
  have h1 : (ω⁻¹ • R) * ∑ j ∈ Finset.range k, (ω⁻¹ • R) ^ j =
      ∑ j ∈ Finset.range k, (ω⁻¹ • R) ^ j := by
    rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [← pow_succ']
    rw [Finset.sum_range_sub (fun j => (ω⁻¹ • R) ^ j), smul_pow, hR, inv_pow, hω]
    simp
  rw [Module.End.mem_eigenspace_iff]
  have h2 := congrArg (fun F : Module.End ℂ V => ω • (k : ℂ)⁻¹ • F v) h1
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h2
  rw [average, LinearMap.smul_apply, map_smul, ← h2, smul_comm ω, smul_smul ω ω⁻¹,
    mul_inv_cancel₀ hω0, one_smul]

/-- The average fixes the eigenspace. -/
theorem average_eq_self (hk : k ≠ 0) (hω : ω ≠ 0) {v : V} (hv : v ∈ R.eigenspace ω) :
    average R k ω v = v := by
  have h1 : ∀ j : ℕ, ((ω⁻¹ • R) ^ j) v = v := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, Module.End.mul_apply, LinearMap.smul_apply,
        Module.End.mem_eigenspace_iff.1 hv, smul_smul, inv_mul_cancel₀ hω, one_smul, ih]
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, h1, Finset.sum_const,
    Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk), one_smul]

/-- What respects the endomorphisms respects the averages. -/
theorem average_intertwines {W : Type*} [AddCommGroup W] [Module ℂ W] {S : Module.End ℂ W}
    {F : V →ₗ[ℂ] W} (h : ∀ v, F (R v) = S (F v)) (v : V) :
    F (average R k ω v) = average S k ω (F v) := by
  have h1 : ∀ (j : ℕ) (v : V), F (((ω⁻¹ • R) ^ j) v) = ((ω⁻¹ • S) ^ j) (F v) := fun j => by
    induction j with
    | zero => exact fun v => rfl
    | succ j ih =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul, h]
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, h1]

/-- **An endomorphism whose `k`-th power is one splits the space** into its eigenspaces for the
`k`-th roots of unity. -/
theorem isInternal_eigenspace (hk : k ≠ 0) (hR : R ^ k = 1) :
    DirectSum.IsInternal fun ω : {ω : ℂ // ω ^ k = 1} => R.eigenspace ω := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (R.eigenspaces_iSupIndep.comp Subtype.val_injective) (eq_top_iff.2 fun v _ => ?_)
  have := NeZero.mk hk
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k) with hζ
  have hp : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk
  have hζ1 : ∀ i : ℕ, (ζ ^ i) ^ k = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  have h1 : v = ∑ i ∈ Finset.range k, average R k (ζ ^ i) v := by
    have h2 : ∀ i j : ℕ, (((ζ ^ i)⁻¹ • R) ^ j) v = ((ζ⁻¹ ^ j) ^ i) • (R ^ j) v := fun i j => by
      rw [smul_pow, LinearMap.smul_apply, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, h2, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rw [Finset.sum_eq_single 0]
    · simp [hk]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      have h3 : ζ⁻¹ ^ j ≠ 1 := hp.inv.pow_ne_one_of_pos_of_lt hj0 hj
      rw [geom_sum_eq h3, ← pow_mul, mul_comm, pow_mul, hp.inv.pow_eq_one, one_pow, sub_self,
        zero_div, zero_smul]
    · exact fun h => absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hk)) h
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem ⟨ζ ^ i, hζ1 i⟩
    (average_mem_eigenspace hk hR (hζ1 i) v)

end EndPow

/-! ### The representation spanned by the diagrams -/

variable {k : ℕ+} {ω δ : ℂ} {x y : ShadedObj}

/-- The combinations of diagrams from `2 k` points that vanish modulo the diagrams with fewer than
`2 k` curves joining the circles: those, and the differences of diagrams which are the same up to
whole turns of the circles. -/
noncomputable def fewerThrough (k : ℕ+) (x : ShadedObj) :
    Submodule ℂ (ShadedDiagram (.marked k) x →₀ ℂ) :=
  Submodule.span ℂ
    ({v | ∃ D D' : ShadedDiagram (.marked k) x, D.1.LooselyEquivalent D'.1 ∧
        v = Finsupp.single D' 1 - Finsupp.single D 1} ∪
      {v | ∃ D : ShadedDiagram (.marked k) x, D.1.throughCount < 2 * (k : ℕ) ∧
        v = Finsupp.single D 1})

/-- The span of the diagrams from `2 k` points to the boundary `x`, modulo those with fewer than
`2 k` curves joining the circles. -/
abbrev ThroughModule (k : ℕ+) (x : ShadedObj) : Type :=
  (ShadedDiagram (.marked k) x →₀ ℂ) ⧸ fewerThrough k x

/-- The class of a diagram. -/
noncomputable def mk (D : ShadedDiagram (.marked k) x) : ThroughModule k x :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- Diagrams that are the same up to whole turns have the same class. -/
theorem mk_eq_mk {D D' : ShadedDiagram (.marked k) x} (h : D.1.LooselyEquivalent D'.1) :
    mk D = mk D' :=
  Eq.symm ((Submodule.Quotient.eq (fewerThrough k x)).2
    (Submodule.subset_span (Or.inl ⟨D, D', h, rfl⟩)))

/-- A diagram with fewer than `2 k` curves joining the circles has class zero. -/
theorem mk_eq_zero {D : ShadedDiagram (.marked k) x} (h : D.1.throughCount < 2 * (k : ℕ)) :
    mk D = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ⟨D, h, rfl⟩))

section Lift

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The linear map with given values on the classes of diagrams. -/
noncomputable def lift (f : ShadedDiagram (.marked k) x → V)
    (h : ∀ D D', D.1.LooselyEquivalent D'.1 → f D = f D')
    (h' : ∀ D, D.1.throughCount < 2 * (k : ℕ) → f D = 0) : ThroughModule k x →ₗ[ℂ] V :=
  (fewerThrough k x).liftQ (Finsupp.linearCombination ℂ f) (Submodule.span_le.2 (by
    rintro _ (⟨D, D', hD, rfl⟩ | ⟨D, hD, rfl⟩)
    · simp [h D D' hD]
    · simp [h' D hD]))

/-- The linear map with given values on the diagrams takes these values. -/
theorem lift_mk {f : ShadedDiagram (.marked k) x → V}
    (h : ∀ D D', D.1.LooselyEquivalent D'.1 → f D = f D')
    (h' : ∀ D, D.1.throughCount < 2 * (k : ℕ) → f D = 0) (D : ShadedDiagram (.marked k) x) :
    lift f h h' (mk D) = f D :=
  (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _))

/-- Linear maps which agree on the classes of diagrams are equal. -/
theorem hom_ext {f g : ThroughModule k x →ₗ[ℂ] V} (h : ∀ D, f (mk D) = g (mk D)) (v) : f v = g v :=
  LinearMap.congr_fun (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D =>
    LinearMap.ext_ring (h D))) v

end Lift

/-- A diagram has at most `2 k` curves joining the circles. -/
theorem throughCount_lt_iff (D : Diagram (ShadedObj.size (.marked k)) x.size) :
    D.throughCount < 2 * (k : ℕ) ↔ D.throughCount ≠ 2 * (k : ℕ) :=
  lt_iff_le_and_ne.trans (and_iff_right ((Finset.card_le_univ _).trans (Fintype.card_fin _).le))

/-- A diagram `T` acts by gluing it around the others, each erased circle counting `δ`. -/
noncomputable def act (k : ℕ+) (δ : ℂ) (T : ShadedDiagram x y) :
    ThroughModule k x →ₗ[ℂ] ThroughModule k y :=
  lift (fun D => δ ^ T.1.circles D.1 • mk ⟨T.1.comp D.1, T.2.comp D.2⟩)
    (fun D D' h => by
      obtain ⟨h1, h2⟩ := (Diagram.LooselyEquivalent.refl T.1).comp h
      rw [h2, mk_eq_mk (D' := ⟨T.1.comp D'.1, T.2.comp D'.2⟩) h1])
    (fun D h => by
      rw [mk_eq_zero, smul_zero]
      exact (throughCount_lt_iff _).2 fun h' => (throughCount_lt_iff _).1 h
        (CellModule.throughCount_of_comp T.1 D.1 h'))

/-- The internal rotation: the inner circle is turned by two points. -/
noncomputable def innerRotation (k : ℕ+) (x : ShadedObj) : Module.End ℂ (ThroughModule k x) :=
  lift (fun D => mk ⟨D.1.comp (ShadedDiagram.rho k).1, D.2.comp (ShadedDiagram.rho k).2⟩)
    (fun _ _ h => mk_eq_mk (h.comp (Diagram.LooselyEquivalent.refl _)).1)
    (fun D h => mk_eq_zero ((throughCount_lt_iff _).2 fun h' => (throughCount_lt_iff _).1 h
      ((CellModule.throughCount_shiftInner_iff 2 D.1).1
        ((congrArg Diagram.throughCount (Diagram.comp_rotation D.1 2).1).symm.trans h'))))

/-- The internal rotation of a diagram. -/
theorem innerRotation_mk {D D' : ShadedDiagram (.marked k) x} (h : D'.1 = D.1.shiftInner 2) :
    innerRotation k x (mk D) = mk D' :=
  (lift_mk _ _ D).trans
    (congrArg mk (Subtype.ext ((Diagram.comp_rotation D.1 2).1.trans h.symm)))

/-- **The internal rotation commutes with the action of the diagrams.** -/
theorem act_innerRotation (T : ShadedDiagram x y) (v : ThroughModule k x) :
    act k δ T (innerRotation k x v) = innerRotation k y (act k δ T v) := by
  refine hom_ext (f := act k δ T ∘ₗ innerRotation k x) (g := innerRotation k y ∘ₗ act k δ T)
    (fun D => ?_) v
  have h1 := Diagram.circles_assoc T.1 D.1 (ShadedDiagram.rho k).1
  rw [ShadedDiagram.rho, (Diagram.comp_rotation D.1 2).2, (Diagram.comp_rotation _ 2).2, zero_add,
    add_zero] at h1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, innerRotation, innerRotation, lift_mk, act,
    lift_mk, lift_mk, map_smul, lift_mk]
  refine congrArg₂ (fun (c : ℕ) (v : ThroughModule k y) => δ ^ c • v) h1 (congrArg mk
    (Subtype.ext (Diagram.comp_assoc _ _ _).symm))

/-- **The cyclic group of order `k` acts by internal rotations.** -/
theorem innerRotation_pow (k : ℕ+) (x : ShadedObj) : innerRotation k x ^ (k : ℕ) = 1 := by
  refine LinearMap.ext (hom_ext fun D => ?_)
  have h : ∀ j : ℕ, ∃ D' : ShadedDiagram (.marked k) x, D'.1 = D.1.shiftInner (2 * j) ∧
      (innerRotation k x ^ j) (mk D) = mk D' := fun j => by
    induction j with
    | zero => exact ⟨D, by simp [Diagram.shiftInner_zero], rfl⟩
    | succ j ih =>
      obtain ⟨D', h1, h2⟩ := ih
      refine ⟨⟨D'.1.comp (ShadedDiagram.rho k).1, D'.2.comp (ShadedDiagram.rho k).2⟩, ?_, ?_⟩
      · refine (Diagram.comp_rotation D'.1 2).1.trans ?_
        rw [h1, Diagram.shiftInner_shiftInner, Nat.cast_succ, mul_add, mul_one]
      · rw [pow_succ', Module.End.mul_apply, h2]
        exact lift_mk _ _ D'
  obtain ⟨D', h1, h2⟩ := h k
  refine h2.trans (mk_eq_mk ?_).symm
  refine ⟨1, ?_⟩
  rw [h1, Diagram.twist, one_mul]
  rfl

/-- **The representation splits**: it is the direct sum of the eigenspaces of the internal rotation
for the `k`-th roots of unity. -/
theorem isInternal_innerRotation (k : ℕ+) (x : ShadedObj) :
    DirectSum.IsInternal fun ω : {ω : ℂ // ω ^ (k : ℕ) = 1} => (innerRotation k x).eigenspace ω :=
  isInternal_eigenspace k.pos.ne' (innerRotation_pow k x)

/-- **The lowest weight module of a root of unity `ω` is the `ω`-eigenspace of the internal
rotation**, with the action of all diagrams: the class of a diagram `D` is its component in the
eigenspace. -/
theorem exists_equiv_eigenspace (hω : (Invariant.rotation k ω).IsValid) :
    ∃ Φ : ∀ x, (Invariant.rotation k ω).LowestWeightModule x ≃ₗ[ℂ]
        (innerRotation k x).eigenspace ω,
      (∀ x (D : ShadedDiagram (.marked k) x), (Φ x ((Invariant.rotation k ω).classOf D) :
          ThroughModule k x) = average (innerRotation k x) k ω (mk D)) ∧
      ∀ (δ : ℂ) {x y : ShadedObj} (T : ShadedDiagram x y)
        (v : (Invariant.rotation k ω).LowestWeightModule x),
        (Φ y ((Invariant.rotation k ω).act δ T v) : ThroughModule k y) = act k δ T (Φ x v) := by
  have hω1 : ω ^ (k : ℕ) = 1 := hω
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω1
  let I := Invariant.rotation k ω
  let q : ∀ x, ThroughModule k x →ₗ[ℂ] I.LowestWeightModule x := fun x =>
    lift (fun D => I.classOf D)
      (fun D D' h => Eq.symm ((Submodule.Quotient.eq (I.relations x)).2
        (Submodule.subset_span (Or.inl ⟨D, D', h, rfl⟩))))
      (fun D h => (Submodule.Quotient.mk_eq_zero (I.relations x)).2
        (Submodule.subset_span (Or.inr (Or.inl ⟨D, h, rfl⟩))))
  have hq : ∀ x (D : ShadedDiagram (.marked k) x), q x (mk D) = I.classOf D := fun x D =>
    lift_mk _ _ D
  have hqR : ∀ x v, q x (innerRotation k x v) = (ω • (1 : Module.End ℂ _)) (q x v) := fun x v => by
    refine hom_ext (f := q x ∘ₗ innerRotation k x) (g := (ω • (1 : Module.End ℂ _)) ∘ₗ q x)
      (fun D => ?_) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, innerRotation, lift_mk, hq, hq]
    exact (Submodule.Quotient.eq (I.relations x)).2
      (Submodule.subset_span (Or.inr (Or.inr ⟨D, _, rfl, rfl⟩)))
  have hqa : ∀ x v, q x (average (innerRotation k x) k ω v) = q x v := fun x v =>
    (average_intertwines (hqR x) v).trans
      (average_eq_self k.pos.ne' hω0 (Module.End.mem_eigenspace_iff.2 rfl))
  have hqact : ∀ (δ : ℂ) {x y : ShadedObj} (T : ShadedDiagram x y) v,
      q y (act k δ T v) = I.act δ T (q x v) := fun δ x y T v => by
    refine hom_ext (f := q y ∘ₗ act k δ T) (g := I.act δ T ∘ₗ q x) (fun D => ?_) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, act, lift_mk, map_smul, hq, hq]
    exact (I.act_classOf δ T D).symm
  have hsurj : ∀ x, Function.Surjective (q x) := fun x u => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have h : Finsupp.linearCombination ℂ (fun D : ShadedDiagram (.marked k) x => I.classOf D) =
        (I.relations x).mkQ := Finsupp.lhom_ext' fun D => LinearMap.ext_ring
      ((Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _))
    exact ⟨Submodule.Quotient.mk f, LinearMap.congr_fun h f⟩
  let L : ∀ x, (ShadedDiagram (.marked k) x →₀ ℂ) →ₗ[ℂ] ThroughModule k x := fun x =>
    average (innerRotation k x) k ω ∘ₗ (fewerThrough k x).mkQ
  have hL : ∀ x (D : ShadedDiagram (.marked k) x),
      L x (Finsupp.single D 1) = average (innerRotation k x) k ω (mk D) := fun x D => rfl
  have hL' : ∀ x (D D' : ShadedDiagram (.marked k) x) (c : ℂ),
      average (innerRotation k x) k ω (mk D') = c • average (innerRotation k x) k ω (mk D) →
      L x (Finsupp.single D' 1 - c • Finsupp.single D 1) = 0 := fun x D D' c h => by
    rw [map_sub, map_smul, hL, hL, h, sub_self]
  let g : ∀ x, I.LowestWeightModule x →ₗ[ℂ] ThroughModule k x := fun x =>
    (I.relations x).liftQ (L x) (Submodule.span_le.2 (by
      rintro _ (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩ | ⟨D, D', h, rfl⟩)
      · have := hL' x D D' 1 (by rw [one_smul]; exact congrArg _ (mk_eq_mk h).symm)
        rwa [one_smul] at this
      · exact (hL x D).trans (by rw [mk_eq_zero h, map_zero])
      · refine hL' x D D' ω ?_
        rw [← innerRotation_mk (h.trans (Diagram.comp_rotation D.1 2).1),
          ← average_intertwines (F := innerRotation k x) fun _ => rfl]
        exact Module.End.mem_eigenspace_iff.1
          (average_mem_eigenspace k.pos.ne' (innerRotation_pow k x) hω1 _)))
  have hgq : ∀ x v, g x (q x v) = average (innerRotation k x) k ω v := fun x v =>
    hom_ext (f := g x ∘ₗ q x) (fun D => by rw [LinearMap.comp_apply, hq]; rfl) v
  have hE : ∀ x v, average (innerRotation k x) k ω v ∈ (innerRotation k x).eigenspace ω :=
    fun x => average_mem_eigenspace k.pos.ne' (innerRotation_pow k x) hω1
  let e : ∀ x, (innerRotation k x).eigenspace ω ≃ₗ[ℂ] I.LowestWeightModule x := fun x =>
    LinearEquiv.ofBijective (q x ∘ₗ Submodule.subtype _) ⟨fun v w h => Subtype.ext (by
      have h1 := congrArg (g x) h
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hgq] at h1
      rwa [average_eq_self k.pos.ne' hω0 v.2, average_eq_self k.pos.ne' hω0 w.2] at h1),
      fun u => by
        obtain ⟨v, rfl⟩ := hsurj x u
        exact ⟨⟨_, hE x v⟩, hqa x v⟩⟩
  refine ⟨fun x => (e x).symm, fun x D => ?_, fun δ x y T v => ?_⟩
  · rw [show I.classOf D = e x ⟨_, hE x (mk D)⟩ from ((hqa x _).trans (hq x D)).symm,
      LinearEquiv.symm_apply_apply]
  · obtain ⟨v, rfl⟩ := (e x).surjective v
    have h : act k δ T v ∈ (innerRotation k y).eigenspace ω := by
      rw [Module.End.mem_eigenspace_iff, ← act_innerRotation, Module.End.mem_eigenspace_iff.1 v.2,
        map_smul]
    rw [show I.act δ T (e x v) = e y ⟨_, h⟩ from (hqact δ T v.1).symm,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end Checks.AnnularEigenspace
