import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacterPencil
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ZeroSection
import Canon.Lemmas.ClassicalLanglands.LocalFrame.HorizontalModules
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialRingCoordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Complexes

/-!
# Pencils of characters with a horizontal coefficient at zero

Let a module on an affine space over a smooth base be transverse to the nonzero characters of a
pencil, and let horizontal elements generate its coefficient at zero. An element `x` then gives a
quotient with support in the zero section in which the class of `x` vanishes. If such quotients are
zero, the coefficients have rank at most one.

## Main result

* `DerivedGeometry.CoordinateSystem.rank_quotient_withValue_le_one`
-/

noncomputable section

universe u

open MvPolynomial CategoryTheory

namespace DerivedGeometry.CoordinateSystem

/-- Elements of `p • M` as combinations. -/
private theorem exists_eq_sum {B M ι : Type*} [Fintype ι] [CommRing B] [AddCommGroup M] [Module B M]
    {a : ι → B} {y : M} (hy : y ∈ Ideal.span (Set.range a) • (⊤ : Submodule B M)) :
    ∃ u : ι → M, y = ∑ i, a i • u i := by
  classical
  let g : (ι → M) →ₗ[B] M := LinearMap.lsum B (fun _ => M) ℕ fun i => a i • LinearMap.id
  have hg (u) : g u = ∑ i, a i • u i := by simp [g]
  have h : Ideal.span (Set.range a) • (⊤ : Submodule B M) ≤ LinearMap.range g := by
    refine Submodule.smul_le.2 fun b hb y _ => ?_
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact ⟨Pi.single i y, by simp [hg, Pi.single_apply]⟩
    | zero => simp
    | add b b' _ _ hb hb' => rw [add_smul]; exact add_mem hb hb'
    | smul b b' _ hb => rw [smul_assoc]; exact Submodule.smul_mem _ b hb
  obtain ⟨u, rfl⟩ := h hy
  exact ⟨u, hg u⟩

section Core

variable {k B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.Smooth k B] [Algebra ℚ B] {m : ℕ} (c : CoordinateSystem k B (Fin m))
  {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module B M] [Module (MvPolynomial ι B) M]
  [IsScalarTower B (MvPolynomial ι B) M]

include c in
/-- A submodule with a free quotient, whose core is stable under all derivations and contains `x` up
to the derivatives with the character `v` at the point where the functions `a` vanish. If the core
is everything, one element generates the values at this point. -/
private theorem exists_horizontal_core {δ : ι → M →ₗ[B] M}
    (hδ : ∀ j (r : MvPolynomial ι B) y, δ j (r • y) = pderiv j r • y + r • δ j y)
    {θ : Fin m → M →+ M} {d : Fin m → Derivation ℤ (MvPolynomial ι B) (MvPolynomial ι B)}
    (hd : ∀ i b, d i (C b) = C (c.deriv i b))
    (hθ : ∀ i (r : MvPolynomial ι B) y, θ i (r • y) = d i r • y + r • θ i y)
    (hθδ : ∀ i j y, θ i (δ j y) = δ j (θ i y)) {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    (hE : AddSubgroup.closure {y : M | ∃ μ : ℚ,
      ∑ j, w j • (X j : MvPolynomial ι B) • δ j y = algebraMap ℚ B μ • y} = ⊤)
    (hH : Submodule.span B {z : M | ∀ i, ∃ u : ι → M, θ i z = ∑ j, δ j (u j)} = ⊤) {n : ℕ}
    {a : Fin n → B} (ha : ∀ b : B, ∃ t : k, b - algebraMap k B t ∈ Ideal.span (Set.range a))
    (v : ι → B) (x : M) :
    ∃ (z : M) (U : Submodule B M), Module.Free B (M ⧸ U) ∧
      (∀ y : M, ∃ n : ℕ, ∀ a ∈ idealOfVars ι B ^ n, a • y ∈ core ι U) ∧
      (∀ i, ∀ y ∈ core ι U, θ i y ∈ core ι U) ∧ (∀ j, ∀ y ∈ core ι U, δ j y ∈ core ι U) ∧
      (∃ (u : Fin n → M) (w : ι → M),
        x - (∑ i, a i • u i + ∑ j, (δ j (w j) - v j • w j)) ∈ core ι U) ∧
      ((∀ y, y ∈ core ι U) → ∀ y, ∃ (t : k) (u : Fin n → M) (w : ι → M),
        y = algebraMap k B t • z + (∑ i, a i • u i + ∑ j, δ j (w j))) := by
  classical
  set p := Ideal.span (Set.range a)
  let g : (ι → M) →ₗ[B] M := LinearMap.lsum B (fun _ => M) ℕ δ
  have hg (u) : g u = ∑ j, δ j (u j) := by simp [g]
  have hδg (j y) : δ j y ∈ LinearMap.range g :=
    ⟨Pi.single j y, by rw [hg, Finset.sum_eq_single j] <;> simp +contextual⟩
  have hθg (i) : ∀ y ∈ LinearMap.range g, θ i y ∈ LinearMap.range g := by
    rintro _ ⟨u, rfl⟩
    exact ⟨fun j => θ i (u j), by simp only [hg, map_sum, hθδ]⟩
  have hθ₀ (i) (b : B) (y : M) : θ i (b • y) = c.deriv i b • y + b • θ i y := by
    have := hθ i (C b) y
    rwa [hd, ← algebraMap_eq, algebraMap_smul, algebraMap_smul, algebraMap_smul] at this
  obtain ⟨φ₀, hφ₀, -, -, -, -⟩ := exists_expValue (δ := fun j => (δ j).toAddMonoidHom) hδ hδg
    (exists_pow_smul_mem_core (δ := fun j => (δ j).toAddMonoidHom) hδ hw hE hδg) v
  -- a horizontal element with the value of `x`
  have h₁ (y : M) : ∃ z, (∀ i, θ i z ∈ LinearMap.range g) ∧ y - z ∈ p • (⊤ : Submodule B M) := by
    have hy : y ∈ Submodule.span B {z : M | ∀ i, ∃ u : ι → M, θ i z = ∑ j, δ j (u j)} :=
      hH ▸ trivial
    induction hy using Submodule.span_induction with
    | mem y hy => exact ⟨y, fun i => (hy i).imp fun u h => (hg u).trans h.symm, by simp⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨z, hz, h⟩ := hy
      obtain ⟨z', hz', h'⟩ := hy'
      exact ⟨z + z', fun i => by rw [map_add]; exact add_mem (hz i) (hz' i),
        by rw [add_sub_add_comm]; exact add_mem h h'⟩
    | smul b y _ hy =>
      obtain ⟨z, hz, h⟩ := hy
      obtain ⟨t, ht⟩ := ha b
      refine ⟨algebraMap k B t • z, fun i => ?_, ?_⟩
      · rw [hθ₀, Derivation.map_algebraMap, zero_smul, zero_add]
        exact Submodule.smul_mem _ _ (hz i)
      · have h' : b • y - algebraMap k B t • z = b • (y - z) + (b - algebraMap k B t) • z := by
          rw [smul_sub, sub_smul]; abel
        rw [h']
        exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem_smul ht trivial)
  obtain ⟨y, hy⟩ := (LinearMap.range g).mkQ_surjective (φ₀ x)
  obtain ⟨z, hz, hyz⟩ := h₁ y
  let U := LinearMap.range g ⊔ Submodule.span B {z}
  have hgU : LinearMap.range g ≤ U := le_sup_left
  have hzU : z ∈ U := Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
  have hU (j y) : δ j y ∈ U := hgU (hδg j y)
  have hθ' (i) : ∀ y ∈ U, θ i y ∈ U := fun y hy => by
    obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 ht
    rw [map_add, hθ₀]
    exact add_mem (hgU (hθg i u hu)) (add_mem (U.smul_mem _ hzU) (U.smul_mem _ (hgU (hz i))))
  have hK := exists_pow_smul_mem_core (δ := fun j => (δ j).toAddMonoidHom) hδ hw hE hU
  obtain ⟨φ, hφ, -, -, -, h₂⟩ := exists_expValue (δ := fun j => (δ j).toAddMonoidHom) hδ hU hK v
  have h₃ : φ x ∈ p • (⊤ : Submodule B (M ⧸ U)) := by
    obtain ⟨n, hn⟩ := hφ₀ x
    obtain ⟨n', hn'⟩ := hφ x
    have h₃ := hn _ (le_max_left n n')
    rw [hn' _ (le_max_right n n'), ← U.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul'']
    refine ⟨y - z, hyz, (Submodule.Quotient.eq U).2 ?_⟩
    have h₄ := (Submodule.Quotient.eq (LinearMap.range g)).1 (hy.trans h₃)
    rw [sub_right_comm]
    exact sub_mem (hgU h₄) hzU
  refine ⟨z, U, ?_, hK, fun i y => map_mem_core (d i) (hθ i) (hθ' i),
    fun j y => map_mem_core (D := (δ j).toAddMonoidHom) ((pderiv j).restrictScalars ℤ) (hδ j)
      fun y _ => hU j y, ?_, fun h y => ?_⟩
  · let θ' (i) : M ⧸ U →+ M ⧸ U :=
      QuotientAddGroup.map U.toAddSubgroup U.toAddSubgroup (θ i) (hθ' i)
    have hθ'' (i) (b : B) (y : M ⧸ U) : θ' i (b • y) = c.deriv i b • y + b • θ' i y := by
      obtain ⟨y, rfl⟩ := U.mkQ_surjective y
      exact congrArg U.mkQ (hθ₀ i b y)
    refine c.free_of_span_horizontal hθ'' ?_
    rw [← top_le_iff, ← U.range_mkQ, ← Submodule.map_top, ← hH, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨y, hy, rfl⟩ i
    obtain ⟨u, hu⟩ := hy i
    exact (Submodule.Quotient.mk_eq_zero U).2 (hgU ⟨u, (hg u).trans hu.symm⟩)
  · obtain ⟨w, h⟩ := h₂ p x h₃
    obtain ⟨s, hs, t, ht, h⟩ := Submodule.mem_sup.1 h
    obtain ⟨u, rfl⟩ := exists_eq_sum ht
    refine ⟨u, fun j => -w j, ?_⟩
    have h₄ : ∑ j, (δ j (-w j) - v j • -w j) = -∑ j, (δ j (w j) - v j • w j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_neg, smul_neg, ← neg_sub']
    have h₅ : x - (∑ i, a i • u i + ∑ j, (δ j (-w j) - v j • -w j)) = s := by
      rw [h₄, eq_sub_of_add_eq h]
      change _ = x + ∑ j, (δ j (w j) - v j • w j) - _
      abel
    exact h₅ ▸ hs
  · obtain ⟨_, ⟨w, rfl⟩, _, h, rfl⟩ := Submodule.mem_sup.1 (core_le (h y))
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 h
    obtain ⟨t, ht⟩ := ha b
    obtain ⟨u, hu⟩ := exists_eq_sum (Submodule.smul_mem_smul ht (Submodule.mem_top (x := z)))
    refine ⟨t, u, w, ?_⟩
    rw [← hu, hg, sub_smul]
    abel

end Core

open SmoothCrystals (functionsModule)

attribute [local instance] functionsModule

section Quotient

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {r : ℕ}
  {M : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin r) B))} [Module B M]
  [IsScalarTower B (MvPolynomial (Fin r) B) M] {U : Submodule B M}

/-- The elements of the quotient by the core that vanish on the zero section. -/
private theorem exists_torsion_injective [Module.Free B (M ⧸ U)]
    {N : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin r) B))} {q : M ⟶ N}
    (hq : Function.Surjective q.hom) (hN : ∀ y, q.hom y = 0 ↔ y ∈ core (Fin r) U) :
    ∃ (κ : Type u) (ψ : Submodule.torsionBySet (MvPolynomial (Fin r) B) N
          (idealOfVars (Fin r) B) →ₗ[MvPolynomial (Fin r) B]
            κ →₀ MvPolynomial (Fin r) B ⧸ idealOfVars (Fin r) B), Function.Injective ψ := by
  let χ := Module.Free.chooseBasis B (M ⧸ U)
  obtain ⟨ψ, hψ⟩ := MvPolynomial.exists_torsion_injective (ι := Fin r) χ.repr.toLinearMap
    χ.repr.injective
  let f : M →ₗ[MvPolynomial (Fin r) B] N :=
    { q.hom with map_smul' := fun a y => q.hom.map_smul (mulOperator a) y }
  have hf : core (Fin r) U = LinearMap.ker f := Submodule.ext fun y => (hN y).symm
  let e := (Submodule.quotEquivOfEq _ _ hf).trans (f.quotKerEquivOfSurjective hq)
  refine ⟨_, ψ ∘ₗ e.symm.toLinearMap.restrict fun y hy => ?_, hψ.comp fun y y' h => ?_⟩
  · rw [Submodule.mem_torsionBySet_iff] at hy ⊢
    intro a
    rw [← map_smul, hy, map_zero]
  · exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))

omit [IsScalarTower B (MvPolynomial (Fin r) B) M] in
/-- The quotient by the core over the differential operators. -/
private theorem exists_core_quotient {n : ℕ} (Φ : DifferentialFrame (MvPolynomial (Fin r) B)
      (differentialOperators k (MvPolynomial (Fin r) B)) n)
    (hΦ : ∀ a (y : M), a • y = Φ.coeff a • y)
    (hU : ∀ i, ∀ y ∈ core (Fin r) U, Φ.op i • y ∈ core (Fin r) U)
    (hK : ∀ y : M, ∃ n : ℕ, ∀ a ∈ idealOfVars (Fin r) B ^ n, a • y ∈ core (Fin r) U) :
    ∃ (N : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin r) B))) (q : M ⟶ N),
      Function.Surjective q.hom ∧ (∀ y, q.hom y = 0 ↔ y ∈ core (Fin r) U) ∧
        ∀ y : N, ∃ n : ℕ, ∀ a ∈ idealOfVars (Fin r) B ^ n, a • y = 0 := by
  let N : Submodule (differentialOperators k (MvPolynomial (Fin r) B)) M :=
    { (core (Fin r) U).toAddSubmonoid with
      smul_mem' := fun P y hy => Φ.smul_mem_of_forall (N := (core (Fin r) U).toAddSubgroup)
        (fun a y hy => hΦ a y ▸ Submodule.smul_mem _ a hy) hU P hy }
  refine ⟨.of _ (M ⧸ N), ModuleCat.ofHom N.mkQ, N.mkQ_surjective,
    fun y => Submodule.Quotient.mk_eq_zero N, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := N.mkQ_surjective y
  obtain ⟨n, hn⟩ := hK y
  exact ⟨n, fun a ha => (Submodule.Quotient.mk_eq_zero N).2 (hn a ha)⟩

end Quotient

section Polynomials

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] {m r : ℕ}
  {c : CoordinateSystem k B (Fin m)}
  {c' : CoordinateSystem k (MvPolynomial (Fin r) B) (Fin (m + r))}
  (hc : ∀ i, c'.coord (Fin.castAdd r i) = .C (c.coord i))
  (hc' : ∀ j, c'.coord (Fin.natAdd m j) = .X j)
include hc hc'

private theorem deriv_natAdd (j) (a : MvPolynomial (Fin r) B) :
    c'.deriv (Fin.natAdd m j) a = pderiv j a := by
  refine Derivation.congr_fun (c'.derivation_ext (d := c'.deriv (Fin.natAdd m j))
    (e := (pderiv (R := B) j).restrictScalars k) fun i => ?_) a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [c'.deriv_coord, if_neg (by simp [Fin.ext_iff]; omega), hc]
    exact (pderiv_C (R := B)).symm
  · rw [c'.deriv_coord, hc']
    refine Eq.trans ?_ (pderiv_X (R := B) j i).symm
    simp [Pi.single_apply, eq_comm]

omit hc' in
private theorem deriv_castAdd_C (i) (b : B) :
    c'.deriv (Fin.castAdd r i) (C b) = C (c.deriv i b) := by
  refine c.apply_algebraMap (B := MvPolynomial (Fin r) B) (fun j => ?_) b
  rw [algebraMap_eq, ← hc, c'.deriv_coord, c.deriv_coord]
  split_ifs <;> simp_all

omit hc hc' in
/-- Functions on the base are constant modulo the coordinates. -/
private theorem exists_sub_algebraMap_mem [CharZero k]
    {W : c'.differentialFrame.WeightedCoordinates k} {a : Fin m → B}
    (hW : ∀ i, W.weight (Fin.castAdd r i) = 0 ∧ W.coord (Fin.castAdd r i) = .C (a i))
    (hW' : ∀ j, 0 < W.weight (Fin.natAdd m j) ∧ W.coord (Fin.natAdd m j) = .X j) (b : B) :
    ∃ t : k, b - algebraMap k B t ∈ Ideal.span (Set.range a) := by
  obtain ⟨g, hg, hb⟩ := W.exists_sub_mem (C b)
  let ε : MvPolynomial (Fin r) B →ₐ[k] B := (aeval (R := B) 0).restrictScalars k
  have hε (j) : ε (X j) = 0 := aeval_X (R := B) 0 j
  obtain ⟨t, ht⟩ : ε g ∈ (⊥ : Subalgebra k B) := by
    refine (Algebra.adjoin_le (S := (⊥ : Subalgebra k B).comap ε) ?_) hg
    rintro _ ⟨i, hi, rfl⟩
    refine Fin.addCases (fun i hi => ?_) (fun j _ => ?_) i hi
    · exact absurd (hW i).1 hi.ne'
    · change ε (W.coord (Fin.natAdd m j)) ∈ (⊥ : Subalgebra k B)
      rw [(hW' j).2, hε]
      exact zero_mem _
  refine ⟨t, ?_⟩
  have h₁ := Ideal.mem_map_of_mem ε hb
  rw [Ideal.map_span, map_sub, ← ht] at h₁
  refine Ideal.span_le.2 ?_ (by simpa [ε] using h₁)
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) i hi
  · rw [(hW i).2]
    exact Ideal.subset_span ⟨i, by simp⟩
  · exact absurd (hW' j).1 (not_lt.2 hj)

end Polynomials

variable {k B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.Smooth k B] {m r : ℕ} (c : CoordinateSystem k B (Fin m))
  {c' : CoordinateSystem k (MvPolynomial (Fin r) B) (Fin (m + r))}
  (hc : ∀ i, c'.coord (Fin.castAdd r i) = .C (c.coord i))
  (hc' : ∀ j, c'.coord (Fin.natAdd m j) = .X j)
  (W : c'.differentialFrame.WeightedCoordinates k) {a : Fin m → B}
  (hW : ∀ i, W.weight (Fin.castAdd r i) = 0 ∧ W.coord (Fin.castAdd r i) = .C (a i))
  (hW' : ∀ j, 0 < W.weight (Fin.natAdd m j) ∧ W.coord (Fin.natAdd m j) = .X j)
  {M : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin r) B))} [Module k M]
  [IsScalarTower k (differentialOperators k (MvPolynomial (Fin r) B)) M] [Module ℚ M]
include hc hc' hW hW'

omit [IsAlgClosed k] [IsDomain B] [Algebra.Smooth k B] hc hc' [Module k M]
  [IsScalarTower k (differentialOperators k (MvPolynomial (Fin r) B)) M] [Module ℚ M] in
private theorem euler_smul (y : M) : W.euler • y = ∑ j, (W.weight (Fin.natAdd m j)).toNat •
    (X j : MvPolynomial (Fin r) B) • c'.differentialFrame.op (Fin.natAdd m j) • y := by
  rw [DifferentialFrame.WeightedCoordinates.euler, Fin.sum_univ_add]
  simp only [hW, zero_smul, Finset.sum_const_zero, zero_add, hW', Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← natCast_zsmul, Int.toNat_of_nonneg (hW' j).1.le, smul_assoc, mul_smul]
  rfl

omit [IsAlgClosed k] [IsDomain B] [Algebra.Smooth k B] hc hc' [Module k M]
  [IsScalarTower k (differentialOperators k (MvPolynomial (Fin r) B)) M] [Module ℚ M] in
private theorem sum_operator_smul (v : Fin (m + r) → k) (hv : ∀ i, W.weight i ≠ 1 → v i = 0)
    (u : Fin m → M) (w : Fin r → M) : ∑ i, (W.withValue v hv).operator i • Fin.append u w i =
      ∑ i, (C (a i) : MvPolynomial (Fin r) B) • u i +
        ∑ j, (c'.differentialFrame.op (Fin.natAdd m j) • w j -
          (C (algebraMap k B (v (Fin.natAdd m j))) : MvPolynomial (Fin r) B) • w j) := by
  rw [Fin.sum_univ_add]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · rw [Fin.append_left, (W.withValue v hv).operator_of_nonpos
      (show ¬0 < W.weight (Fin.castAdd r i) from (hW i).1 ▸ lt_irrefl _)]
    exact congrArg (c'.differentialFrame.coeff · • u i) (hW i).2
  · rw [Fin.append_right, (W.withValue v hv).operator_of_pos (hW' j).1, sub_smul,
      ← W.coeff_algebraMap]
    rfl

/-- The quotient for an element `x`. -/
private theorem exists_supported_quotient (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    (hH : AddSubgroup.closure {y : M | ∃ (b : B) (z : M), y = (.C b : MvPolynomial (Fin r) B) • z ∧
      ∀ i, ∃ u : Fin r → M, c'.differentialFrame.op (Fin.castAdd r i) • z =
        ∑ j, c'.differentialFrame.op (Fin.natAdd m j) • u j} = ⊤)
    (v : Fin (m + r) → k) (hv : ∀ i, W.weight i ≠ 1 → v i = 0) (x : M) :
    ∃ (z : M) (N : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin r) B))) (q : M ⟶ N)
      (κ : Type u) (ψ : Submodule.torsionBySet (MvPolynomial (Fin r) B) N (idealOfVars (Fin r) B)
        →ₗ[MvPolynomial (Fin r) B] κ →₀ MvPolynomial (Fin r) B ⧸ idealOfVars (Fin r) B),
      Function.Surjective q.hom ∧ (∀ y : N, ∃ n : ℕ, ∀ a ∈ idealOfVars (Fin r) B ^ n, a • y = 0) ∧
      Function.Injective ψ ∧
      (∃ u : Fin (m + r) → M, q.hom x = q.hom (∑ i, (W.withValue v hv).operator i • u i)) ∧
      (q = 0 → ∀ y, ∃ (t : k) (u : Fin (m + r) → M),
        y = t • z + ∑ i, (W.withValue 0 fun _ _ => rfl).operator i • u i) := by
  let Φ := c'.differentialFrame
  let _ : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
  let _ : Module B M := Module.compHom M (C : B →+* MvPolynomial (Fin r) B)
  have : IsScalarTower B (MvPolynomial (Fin r) B) M :=
    ⟨fun b p y => by rw [smul_eq_C_mul, mul_smul]; rfl⟩
  have hop (i) (a : MvPolynomial (Fin r) B) (y : M) :
      Φ.op i • a • y = c'.deriv i a • y + a • Φ.op i • y := by
    change Φ.op i • Φ.coeff a • y = Φ.coeff (c'.deriv i a) • y + Φ.coeff a • Φ.op i • y
    rw [smul_smul, Φ.op_coeff, add_smul, mul_smul, add_comm]
    rfl
  let δ (j : Fin r) : M →ₗ[B] M :=
    { DistribSMul.toAddMonoidHom M (Φ.op (Fin.natAdd m j)) with
      map_smul' := fun b y => by
        refine (hop _ (C b) y).trans ?_
        rw [deriv_natAdd hc hc', pderiv_C, zero_smul, zero_add]
        rfl }
  let θ (i : Fin m) : M →+ M := DistribSMul.toAddMonoidHom M (Φ.op (Fin.castAdd r i))
  have hδ (j) (a : MvPolynomial (Fin r) B) (y : M) :
      δ j (a • y) = pderiv j a • y + a • δ j y := by
    rw [← deriv_natAdd hc hc']
    exact hop _ a y
  have hθδ (i j y) : θ i (δ j y) = δ j (θ i y) := by
    change Φ.op (Fin.castAdd r i) • Φ.op (Fin.natAdd m j) • y = _
    rw [smul_smul, (Φ.op_commute _ _).eq, mul_smul]
    rfl
  have hE' : AddSubgroup.closure {y : M | ∃ μ : ℚ, ∑ j, (W.weight (Fin.natAdd m j)).toNat •
      (X j : MvPolynomial (Fin r) B) • δ j y = algebraMap ℚ B μ • y} = ⊤ := by
    refine (AddSubgroup.eq_top_iff' _).2 fun y => ?_
    have hy : y ∈ ⨆ μ, (W.eulerEnd M).eigenspace μ := hE ▸ trivial
    induction hy using Submodule.iSup_induction' with
    | mem μ y hy =>
      refine AddSubgroup.subset_closure ⟨μ, ?_⟩
      have : IsScalarTower ℚ B M := .rat
      rw [algebraMap_smul, ← Module.End.mem_eigenspace_iff.1 hy]
      exact (euler_smul W hW hW' y).symm
    | zero => exact zero_mem _
    | add y y' _ _ hy hy' => exact add_mem hy hy'
  have hH' : Submodule.span B {z : M | ∀ i, ∃ u : Fin r → M, θ i z = ∑ j, δ j (u j)} = ⊤ := by
    rw [← Submodule.toAddSubgroup_inj, Submodule.top_toAddSubgroup, ← top_le_iff, ← hH,
      AddSubgroup.closure_le]
    rintro _ ⟨b, z, rfl, hz⟩
    exact Submodule.smul_mem _ b (Submodule.subset_span hz)
  let d (i : Fin m) : Derivation ℤ (MvPolynomial (Fin r) B) (MvPolynomial (Fin r) B) :=
    (c'.deriv (Fin.castAdd r i)).restrictScalars ℤ
  have hd (i b) : d i (C b) = C (c.deriv i b) := deriv_castAdd_C hc i b
  have hθ (i) (a : MvPolynomial (Fin r) B) (y : M) : θ i (a • y) = d i a • y + a • θ i y :=
    hop _ a y
  have hw (j) : 0 < (W.weight (Fin.natAdd m j)).toNat := by
    have := (hW' j).1
    omega
  have h := c.exists_horizontal_core hδ hd hθ hθδ hw hE' hH' (exists_sub_algebraMap_mem hW hW')
    (fun j => algebraMap k B (v (Fin.natAdd m j))) x
  obtain ⟨z, U, hf, hK, hθ', hδ', ⟨u, w, hx⟩, hz⟩ := h
  have hU (i) : ∀ y ∈ core (Fin r) U, Φ.op i • y ∈ core (Fin r) U := Fin.addCases hθ' hδ' i
  obtain ⟨N, q, hq, hN, hN'⟩ := exists_core_quotient Φ (fun _ _ => rfl) hU hK
  obtain ⟨κ, ψ, hψ⟩ := exists_torsion_injective hq hN
  have h₄ (v : Fin (m + r) → k) (hv : ∀ i, W.weight i ≠ 1 → v i = 0) (u : Fin m → M)
      (w : Fin r → M) : ∑ i, (W.withValue v hv).operator i • Fin.append u w i =
        ∑ i, a i • u i + ∑ j, (δ j (w j) - algebraMap k B (v (Fin.natAdd m j)) • w j) :=
    sum_operator_smul W hW hW' v hv u w
  refine ⟨z, N, q, κ, ψ, hq, hN', hψ, ⟨Fin.append u w, ?_⟩, fun hq y => ?_⟩
  · rw [← sub_eq_zero, ← map_sub, h₄]
    exact (hN _).2 hx
  · obtain ⟨t, u, w, h⟩ := hz (fun y => (hN y).1 (by rw [hq]; rfl)) y
    refine ⟨t, Fin.append u w, ?_⟩
    have h₅ : algebraMap k B t • z = t • z := by
      rw [← algebraMap_smul (differentialOperators k (MvPolynomial (Fin r) B)) t z,
        ← W.coeff_algebraMap]
      rfl
    rw [h, h₄, h₅]
    simp

/-- **Coefficients of rank at most one**: a module is transverse to the nonzero characters of a
pencil, horizontal elements generate its coefficient at zero over `B`, and an element `x` does not
vanish in the coefficient at `v 0` of any nonzero quotient with support in the zero section. -/
theorem rank_quotient_withValue_le_one
    [Module.Finite (differentialOperators k (MvPolynomial (Fin r) B)) M]
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) (v : Fin 2 → Fin (m + r) → k)
    (hv : ∀ j i, W.weight i ≠ 1 → v j i = 0)
    (h : ∀ a : Fin 2 → k, a ≠ 0 → (W.withValue (∑ j, a j • v j) fun i hi => by
      simp [hv _ i hi]).IsTransverse M)
    (hH : AddSubgroup.closure {y : M | ∃ (b : B) (z : M), y = (.C b : MvPolynomial (Fin r) B) • z ∧
      ∀ i, ∃ u : Fin r → M, c'.differentialFrame.op (Fin.castAdd r i) • z =
        ∑ j, c'.differentialFrame.op (Fin.natAdd m j) • u j} = ⊤) (x : M)
    (hN : ∀ (N : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin r) B))) (q : M ⟶ N)
      (κ : Type u) (ψ : Submodule.torsionBySet (MvPolynomial (Fin r) B) N (idealOfVars (Fin r) B)
        →ₗ[MvPolynomial (Fin r) B] κ →₀ MvPolynomial (Fin r) B ⧸ idealOfVars (Fin r) B),
      Function.Surjective q.hom → (∀ y : N, ∃ n : ℕ, ∀ a ∈ idealOfVars (Fin r) B ^ n, a • y = 0) →
      Function.Injective ψ →
      (∃ u : Fin (m + r) → M,
        q.hom x = q.hom (∑ i, (W.withValue (v 0) (hv 0)).operator i • u i)) → q = 0) :
    Module.rank k (M ⧸ ⨆ i, LinearMap.range ((W.withValue (v 0) (hv 0)).toEnd M i)) ≤ 1 := by
  obtain ⟨z, N, q, κ, ψ, hq, hs, hψ, hx, hz⟩ := exists_supported_quotient c hc hc' W hW hW' hE hH
    (v 0) (hv 0) x
  refine (W.rank_quotient_withValue_le hE v hv h).trans ?_
  set T := ⨆ i, LinearMap.range ((W.withValue 0 fun _ _ => rfl).toEnd M i)
  have hT : Function.Surjective (LinearMap.toSpanSingleton k (M ⧸ T) (T.mkQ z)) := fun y => by
    obtain ⟨y, rfl⟩ := T.mkQ_surjective y
    obtain ⟨t, u, rfl⟩ := hz (hN N q κ ψ hq hs hψ hx) y
    refine ⟨t, ((Submodule.Quotient.eq T).2 ?_).symm⟩
    change t • z + _ - t • z ∈ T
    rw [add_sub_cancel_left]
    exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨u i, rfl⟩
  simpa using LinearMap.rank_le_of_surjective _ hT

end DerivedGeometry.CoordinateSystem

end
