/-
The Milnor torsion of a closed 3-manifold with infinite cyclic first homology.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.AlgebraicTopology.MilnorTorsion
import Canon.Lemmas.Alexander.CyclicCoverModule
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.CWComplex.CircleMilnorTorsion
import Canon.Lemmas.CWComplex.CoveringCokernelMinors
import Canon.Lemmas.CWComplex.CyclicCoveringHomology
import Canon.Lemmas.CWComplex.ThreeManifoldTopMinors
import Canon.Lemmas.CWComplex.TorsionChoices
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.Manifold.EulerClosedThree
import Canon.Lemmas.Torsion.AppendSingleMinor
import Canon.Lemmas.Torsion.BasedHomology
import Canon.Lemmas.Torsion.ThreeTermOrder

/-!
# The torsion of a homology `S¹ × S²`

Let `X` be a closed connected oriented 3-manifold with a finite cell structure whose abelianised
fundamental group is infinite cyclic, `p : E → X` a regular covering with group `G` and `ψ` a
homomorphism from `G` onto the infinite cyclic group.  The torsion `τ` of the complex of `E` with
coefficients in a field containing `ℤ[t, t⁻¹]` satisfies `τ (t - 1)² = Δ` for an Alexander
polynomial `Δ` of `X`: the first homology over `ℤ[t, t⁻¹]` is the Alexander module, and the
maximal minors of the first and of the last differential have greatest common divisor `t - 1`.

## Main results

* `Alexander.exists_isAlexanderPolynomial_torsion_mul_sq`: `τ (t - 1)² = Δ`.
* `Topology.CWComplex.IsMilnorTorsion.exists_isAlexanderPolynomial_mul_sq_eq`: every Milnor
  torsion of a closed 3-manifold with infinite cyclic first homology is `Δ / (t - 1)²` for an
  Alexander polynomial `Δ`.
* `Topology.CWComplex.IsMilnorTorsion.exists_eq_mul_normalizedAlexanderPolynomial`: it is
  `± t ^ k Δ / (t - 1)²`, `Δ` the normalised Alexander polynomial.
-/

universe u w

open CategoryTheory AlgebraicTopology Topology Topology.CWComplex
open scoped Manifold LaurentPolynomial
open LaurentPolynomial (T)

namespace Alexander

/-- A Laurent polynomial that vanishes at `1` is divisible by `T - 1`. -/
private theorem T_sub_one_dvd_of_eval {f : ℤ[T;T⁻¹]}
    (h : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 f = 0) : (T 1 - 1 : ℤ[T;T⁻¹]) ∣ f := by
  suffices hkey : (T 1 - 1 : ℤ[T;T⁻¹]) ∣
      f - LaurentPolynomial.C (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 f) by simpa [h] using hkey
  clear h
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | C_mul_T n c =>
    have h : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (LaurentPolynomial.C c * T n) = c := by simp
    rw [h, ← mul_sub_one]
    exact dvd_mul_of_dvd_right (TwistedAlexanderB.T_one_sub_one_dvd n) _

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) 1 X]
  [BoundarylessManifold (𝓡∂ 3) X] [Topology.CWComplex (Set.univ : Set X)]
  [Topology.CWComplex.Finite (Set.univ : Set X)]

omit [CompactSpace X] [ConnectedSpace X] [IsManifold (𝓡∂ 3) 1 X] [BoundarylessManifold (𝓡∂ 3) X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- The homology in degrees `0` and `1` of the complex over `ℤ[t, t⁻¹]`: the trivial module and
the Alexander module of a surjection of the fundamental group. -/
theorem exists_homology_zero_one {E : Type u} [TopologicalSpace E] [PathConnectedSpace E]
    {G : Type w} [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
    (ψ : G →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    haveI := hp.toContinuousConstSMul
    Nonempty ((ExtendScalars.complex (groupRingHom ψ)
        (coveringCellularChainComplex hp)).homology 0 ≃ₗ[ℤ[T;T⁻¹]]
          ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) ∧
      ∃ (x : X) (χ : FundamentalGroup X x →* Multiplicative ℤ) (hχ : Function.Surjective χ),
        Nonempty ((ExtendScalars.complex (groupRingHom ψ)
          (coveringCellularChainComplex hp)).homology 1 ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module χ hχ) := by
  have := hp.toContinuousConstSMul
  obtain ⟨E', tE', aE', p', hp', hE', hΦ⟩ :=
    exists_cyclicCovering_singularChain_homology_addEquiv hp ψ hψ
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ 0
  obtain ⟨Φ₁, hΦ₁⟩ := hΦ 1
  refine ⟨nonempty_linearEquiv_quotient_of_homology_zero_of_linearEquiv
    (A := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
    ⟨fun y : E' => (1 : ℤ) +ᵥ y, hp'.continuous_const_vadd 1⟩ Φ₀ hΦ₀, ?_⟩
  obtain ⟨e'⟩ := hE'.nonempty
  obtain ⟨Ψ, hΨ⟩ := exists_addEquiv_homology_vadd_of_linearEquiv
    (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv hp' e'
  obtain ⟨g, -⟩ := LaurentPolynomial.exists_linearEquiv_of_addEquiv (Φ₁.trans Ψ.symm) fun x => by
    change Ψ.symm (Φ₁ ((T 1 : ℤ[T;T⁻¹]) • x)) = (T 1 : ℤ[T;T⁻¹]) • Ψ.symm (Φ₁ x)
    apply Ψ.injective
    refine (Ψ.apply_symm_apply _).trans ((hΦ₁ x).trans ?_)
    refine Eq.trans ?_ (hΨ _).symm
    exact congrArg _ (Ψ.apply_symm_apply _).symm
  exact ⟨p' e', _, _, ⟨g⟩⟩

/-- **The torsion of a closed 3-manifold with infinite cyclic abelianised fundamental group.**
For a regular covering with group `G`, a homomorphism `ψ` of `G` onto the infinite cyclic group
and an embedding `θ` of `ℤ[t, t⁻¹]` in a field, every Reidemeister torsion `τ` for `θ ∘ ψ`
satisfies `τ (t - 1)² = Δ` for an Alexander polynomial `Δ`. -/
theorem exists_isAlexanderPolynomial_torsion_mul_sq (hor : Manifold.IsOrientableB (𝓡∂ 3) X)
    (hab : ∀ (x : X) (χ : FundamentalGroup X x →* Multiplicative ℤ), Function.Surjective χ →
      χ.ker = commutator (FundamentalGroup X x))
    {E : Type u} [TopologicalSpace E] [PathConnectedSpace E] {G : Type w} [CommGroup G]
    [Group.FG G] [MulAction G E] (p : C(E, X)) (hp : IsQuotientCoveringMap p G)
    (ψ : G →* Multiplicative ℤ) (hψ : Function.Surjective ψ) {K : Type u} [Field K]
    (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) {τ : K}
    (h : IsReidemeisterTorsion hp (θ.comp (groupRingHom ψ)) τ) :
    ∃ Δ, IsAlexanderPolynomial X Δ ∧ τ * θ (T 1 - 1) ^ 2 = θ Δ := by
  classical
  have := hp.toContinuousConstSMul
  have : RelCWComplex.FiniteDimensional (Set.univ : Set X) := inferInstance
  set φ := θ.comp (groupRingHom ψ) with hφ
  obtain ⟨f, o, N, ord, c, hc, rfl⟩ := h
  have hN : ∀ i, 3 < i → N i = 0 := fun i hi => by
    have := Topology.CWComplex.isEmpty_cell_of_three_lt (M := X) i hi
    by_contra h0
    exact IsEmpty.false (ord i ⟨0, Nat.pos_of_ne_zero h0⟩)
  choose b₀ hb₀ using fun n => RelCWComplex.exists_basis_equivariantCellularComplex ℤ hp f n
  let b : ∀ n, _root_.Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X n) := fun n => (b₀ n).reindex (ord n).symm
  have hb : ∀ n j, b n j = RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
      (fun g _ => hp.map_smul g) n (f.lift n (ord n j)) := fun n j => by
    simp only [b, _root_.Module.Basis.reindex_apply, Equiv.symm_symm, hb₀]
  -- the torsion in the bases `b`
  obtain ⟨ε, g₀, heq⟩ := RelCWComplex.exists_acyclicTorsion_extendScalars_eq_mul hp φ f f
    (fun _ _ => 1) o ord ord (fun n => ExtendScalars.basis φ (b n)) c
    (fun n j => (ExtendScalars.basis_apply φ (b n) j).trans (by rw [hb, one_smul]))
    (fun n j => by
      refine (hc n j).trans ?_
      unfold FundamentalFamily.twistedCellClass
      rfl) 3 hN
  set A := fun i => (Torsion.basisMatrix (coveringCellularChainComplex hp) b i).map
    (groupRingHom ψ) with hAdef
  have hA : ∀ i, A i * A (i + 1) = 0 := fun i => by
    rw [hAdef, ← Matrix.map_mul, Torsion.basisMatrix_mul]
    simp
  obtain ⟨-, htor⟩ := Torsion.acyclicTorsion_extendScalars_eq_matrixComplex φ
    (coveringCellularChainComplex hp) b 3 hN
  have hcongr : ∀ (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) K)
      (M' : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) K) (hM : ∀ i, M i * M (i + 1) = 0)
      (hM' : ∀ i, M' i * M' (i + 1) = 0), M = M' →
      Torsion.acyclicTorsion (Torsion.matrixComplex M hM)
          (Torsion.matrixBasis M hM fun _ => Equiv.refl _) =
        Torsion.acyclicTorsion (Torsion.matrixComplex M' hM')
          (Torsion.matrixBasis M' hM' fun _ => Equiv.refl _) := by
    intro M M' hM hM' h
    subst h
    rfl
  replace htor := htor.trans (hcongr _ (fun i => (A i).map θ) _
    (Torsion.map_mul_map_eq_zero θ hA) (funext fun i => by
      rw [hAdef, Matrix.map_map]; rfl))
  -- the minors of the first and the last differential
  obtain ⟨g₁, hg₁⟩ := hψ (Multiplicative.ofAdd 1)
  have hπ₁ : groupRingHom ψ (MonoidAlgebra.of ℤ G g₁ - 1) = T 1 - 1 := by
    rw [map_sub, map_one, groupRingHom_of, hg₁, toAdd_ofAdd]
  have hπ : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := TwistedAlexanderB.T_one_sub_one_ne_zero
  have hspan : ∀ {κ : Type} (m : κ → MonoidAlgebra ℤ G),
      MonoidAlgebra.of ℤ G g₁ - 1 ∈ Ideal.span (Set.range m) →
        (T 1 - 1 : ℤ[T;T⁻¹]) ∈ Ideal.span (Set.range fun k => groupRingHom ψ (m k)) := by
    intro κ m hm
    have h1 := Ideal.mem_map_of_mem (groupRingHom ψ) hm
    rw [hπ₁, Ideal.map_span, ← Set.range_comp] at h1
    exact h1
  have hdet : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ G)),
      groupRingHom ψ M.det = (M.map (groupRingHom ψ)).det := fun M => (groupRingHom ψ).map_det M
  obtain ⟨s₀, hs₀⟩ : ∃ s : Fin (N 0) → Fin (N 1), ((A 0).submatrix id s).det ≠ 0 := by
    by_contra hall
    have h1 := hspan _ (of_sub_one_mem_span_range_det_basisMatrix_zero hp b g₁)
    rw [Ideal.span_eq_bot.2 ?_] at h1
    · exact hπ (Ideal.mem_bot.1 h1)
    rintro _ ⟨s, rfl⟩
    refine (hdet _).trans ?_
    exact not_not.1 fun hne => hall ⟨s, hne⟩
  have h3top : (T 1 - 1 : ℤ[T;T⁻¹]) ∈ Ideal.span (Set.range fun s : Fin (N 3) → Fin (N 2) =>
      ((A 2).submatrix s id).det) := by
    have h1 := hspan _ (of_sub_one_mem_span_range_det_basisMatrix_top hp f ord b hb 2
      (Manifold.nontrivial_homology_three_of_isOrientableB hor
        ModelWithCorners.Boundaryless.boundary_eq_empty) g₁)
    simp only [hdet] at h1
    exact h1
  -- the numbers of cells
  have h01 : N 0 ≤ N 1 := by
    by_contra hlt
    exact hs₀ (Torsion.det_submatrix_id_eq_zero_of_not_injective _ s₀ fun hinj => hlt
      (by simpa using Fintype.card_le_of_injective s₀ hinj))
  have h32 : N 3 ≤ N 2 := by
    by_contra hlt
    rw [Ideal.span_eq_bot.2 ?_] at h3top
    · exact hπ (Ideal.mem_bot.1 h3top)
    rintro _ ⟨s, rfl⟩
    exact Torsion.det_submatrix_eq_zero_of_not_injective _ s fun hinj => hlt
      (by simpa using Fintype.card_le_of_injective s hinj)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h32
  have hχ : N 1 + N 3 = N 0 + N 2 := by
    have h := Manifold.finsum_neg_one_pow_card_cell_eq_zero hor (d := 2) (by simp) (by decide)
    rw [finsum_eq_sum_of_support_subset (s := Finset.range 4)] at h
    · have hcard : ∀ n, Nat.card (RelCWComplex.cell (Set.univ : Set X) n) = N n := fun n =>
        (Nat.card_congr (ord n).symm).trans (Nat.card_fin _)
      simp [Finset.sum_range_succ, hcard] at h
      omega
    · intro n hn
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn'
      refine hn ?_
      dsimp only
      rw [show Nat.card (RelCWComplex.cell (Set.univ : Set X) n) = N n from
        (Nat.card_congr (ord n).symm).trans (Nat.card_fin _), hN n (by omega)]
      simp
  have h₁ : r + N 0 = N 1 := by omega
  have h₂ : N 3 + r = N 2 := hr.symm
  have h3 : (T 1 - 1 : ℤ[T;T⁻¹]) ∈ Ideal.span (Set.range fun t : Fin r → Fin (N 2) =>
      (Torsion.appendSingleMatrix h₂ (fun a i => A 2 i a) t).det) := by
    refine (Ideal.span_le.2 ?_ : _ ≤ _) h3top
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe]
    dsimp only
    by_cases hs : Function.Injective s
    · obtain ⟨t, ε, hε⟩ :=
        Torsion.exists_det_submatrix_eq_mul_det_appendSingleMatrix h₂ (A 2) s hs
      rw [hε]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)
    · rw [Torsion.det_submatrix_eq_zero_of_not_injective _ s hs]
      exact Ideal.zero_mem _
  -- the augmented last differential has a kernel
  let ev : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  have hev : ∀ g, ev.comp (groupRingHom ψ) (MonoidAlgebra.of ℤ G g) = 1 := fun g => by
    rw [RingHom.comp_apply, groupRingHom_of]
    simp [ev]
  let _ : Fintype (RelCWComplex.cell (Set.univ : Set X) (2 + 1)) := Fintype.ofEquiv _ (ord (2 + 1))
  obtain ⟨v, hv, hv'⟩ := exists_ne_zero_forall_sum_mul_eq_zero_of_nontrivial_homology hp f 2
    b₀ hb₀ (ev.comp (groupRingHom ψ)) hev (Manifold.nontrivial_homology_three_of_isOrientableB
      hor ModelWithCorners.Boundaryless.boundary_eq_empty)
  have h3' : ∀ t : Fin r → Fin (N 2), (T 1 - 1 : ℤ[T;T⁻¹]) ∣
      (Torsion.appendSingleMatrix h₂ (fun a i => A 2 i a) t).det := by
    intro t
    apply T_sub_one_dvd_of_eval
    change ev _ = 0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Torsion.appendSingleMatrix_map]
    by_contra hne
    have hne' : (Torsion.appendSingleMatrix h₂ (fun a i => ((A 2).map ev) i a) t).det ≠ 0 := hne
    refine hv ?_
    have hinj : Function.Injective (((A 2).map ev).map (Int.castRingHom ℚ)).mulVec := by
      refine Torsion.injective_mulVec_of_det_appendSingleMatrix_ne_zero h₂ _ t ?_
      intro h0
      apply hne'
      have h1 : ((Torsion.appendSingleMatrix h₂ (fun a i => ((A 2).map ev) i a) t).map
          (Int.castRingHom ℚ)).det = 0 := by
        rw [Torsion.appendSingleMatrix_map]
        exact h0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h1
      exact Int.cast_eq_zero.1 h1
    have h0 : ((A 2).map ev).mulVec (fun i => v (ord 3 i)) = 0 := by
      funext j
      rw [Pi.zero_apply, ← hv' (ord 2 j), Matrix.mulVec, dotProduct, ← Equiv.sum_comp (ord 3)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.map_apply, hAdef, Torsion.basisMatrix, LinearMap.toMatrix_apply, b,
        _root_.Module.Basis.repr_reindex_apply, _root_.Module.Basis.reindex_apply,
        Equiv.symm_symm, RingHom.comp_apply]
    have h1 := hinj (a₁ := fun i => ((v (ord 3 i) : ℤ) : ℚ)) (a₂ := 0) (by
      funext j
      rw [Matrix.mulVec_zero, Pi.zero_apply]
      have := congrArg (Int.castRingHom ℚ) (congrFun h0 j)
      simp only [RingHom.map_mulVec, Pi.zero_apply, map_zero] at this
      exact this)
    funext i
    have h2 := congrFun h1 ((ord 3).symm i)
    simpa using h2
  -- the homology over the Laurent polynomials
  obtain ⟨⟨θ₀⟩, x, χ, hχ', ⟨g⟩⟩ := exists_homology_zero_one hp ψ hψ
  let D := ExtendScalars.complex (groupRingHom ψ) (coveringCellularChainComplex hp)
  let cD : ∀ n, _root_.Module.Basis (Fin (N n)) ℤ[T;T⁻¹] (D.X n) :=
    fun n => ExtendScalars.basis (groupRingHom ψ) (b n)
  have hAD : ∀ i, Torsion.basisMatrix D cD i = A i :=
    Torsion.basisMatrix_extendScalars (groupRingHom ψ) (coveringCellularChainComplex hp) b
  obtain ⟨i₀⟩ : Nonempty (Fin (N 0)) := (ord 0).nonempty_congr.2 (nonempty_cell_zero (X := X))
  have hgen : ∀ y : Fin (N 0) → ℤ[T;T⁻¹], ∃ a : ℤ[T;T⁻¹],
      y - a • Pi.single i₀ 1 ∈ LinearMap.range (A 0).mulVecLin := by
    intro y
    choose a ha using fun i => exists_sub_smul_mem_span_range_transpose hp f (ord 0 i₀) (b 0)
      (b 1) (Torsion.basisMatrix (coveringCellularChainComplex hp) b 0)
      (fun j k => LinearMap.toMatrix_apply (b 1) (b 0) _ j k) (Pi.single i 1)
    have he : ⇑((b 0).repr (RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
        (fun g _ => hp.map_smul g) 0 (f.lift 0 (ord 0 i₀)))) = Pi.single i₀ 1 := by
      rw [← hb, _root_.Module.Basis.repr_self, Finsupp.single_eq_pi_single]
    refine ⟨∑ i, y i * groupRingHom ψ (a i), ?_⟩
    have key : ∀ z ∈ Submodule.span (MonoidAlgebra ℤ G)
        (Set.range (Torsion.basisMatrix (coveringCellularChainComplex hp) b 0).transpose),
        (fun j => groupRingHom ψ (z j)) ∈ LinearMap.range (A 0).mulVecLin := by
      intro z hz
      obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hz
      refine ⟨fun k => groupRingHom ψ (w k), ?_⟩
      funext j
      simp [hAdef, Matrix.mulVec, dotProduct, map_sum, mul_comm]
    have hsum : y - (∑ i, y i * groupRingHom ψ (a i)) • Pi.single i₀ (1 : ℤ[T;T⁻¹]) =
        ∑ i, y i • fun j => groupRingHom ψ ((Pi.single i 1 - a i •
          Pi.single i₀ 1 : Fin (N 0) → MonoidAlgebra ℤ G) j) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, apply_ite (groupRingHom ψ), mul_sub,
        Finset.sum_sub_distrib]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (key _ ?_)
    rw [← he]
    exact ha i
  obtain ⟨B, Q, hB, hQ⟩ := Torsion.exists_det_basisMatrix_mul_eq cD (T 1 - 1) i₀
    (by rw [hAD 0]; exact hgen) θ₀
  obtain ⟨q, hq, hker⟩ := Torsion.exists_linearMap_homology_one cD
  obtain ⟨Δ, hΔ, hτ⟩ := Torsion.exists_isOrder_acyclicTorsion_mul_sq_eq
    (fun i => Torsion.basisMatrix D cD i) B θ hθ
    (fun i => by rw [hAD i, hAD (i + 1)]; exact hA i) hN h₂ _ hπ hB Q hQ
    ⟨s₀, by rw [hAD 0]; exact hs₀⟩ (by rw [hAD 2]; exact h3) (by rw [hAD 2]; exact h3')
    (g.toLinearMap.comp q) (g.surjective.comp hq)
    (fun z => (map_eq_zero_iff _ g.injective).trans (hker z)) h₁
  replace hτ := (congrArg (· * θ (T 1 - 1) ^ 2) (hcongr (fun i => (A i).map θ) _
    (Torsion.map_mul_map_eq_zero θ hA) _ (funext fun i => by rw [hAD i]))).trans hτ
  -- the change of the bases
  let ue : ℤ[T;T⁻¹]ˣ := Units.map (Int.castRingHom ℤ[T;T⁻¹] : ℤ →* ℤ[T;T⁻¹]) ε *
    (LaurentPolynomial.isUnit_T (ψ g₀).toAdd).unit
  refine ⟨(ue : ℤ[T;T⁻¹]) * Δ, ⟨hp.surjective.pathConnectedSpace hp.continuous, x, χ, hχ',
    hab x χ hχ', hΔ.of_associated (associated_unit_mul_right _ _ ue.isUnit)⟩, ?_⟩
  rw [map_mul θ, ← hτ]
  refine (congrArg (· * θ (T 1 - 1) ^ 2) (heq.trans (congrArg _ htor))).trans ?_
  rw [hφ, RingHom.comp_apply, groupRingHom_of]
  simp [ue, mul_assoc]

end Alexander

namespace Topology.CWComplex.IsMilnorTorsion

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) 1 X]
  [BoundarylessManifold (𝓡∂ 3) X] [Topology.CWComplex (Set.univ : Set X)]
  [Topology.CWComplex.Finite (Set.univ : Set X)]

/-- **The Milnor torsion of a homology `S¹ × S²`.**  Let `X` be a closed connected orientable
3-manifold whose first homology is infinite cyclic with generator `t`, with a finite cell
structure, and let `θ` be the homomorphism of `ℤ[T;T⁻¹]` to `Q(ℤ[H])` that sends `T ^ n` to the
class of `n t`.  Every Milnor torsion `τ` of `X` satisfies `τ (t - 1)² = Δ` for an Alexander
polynomial `Δ` of `X`. -/
theorem exists_isAlexanderPolynomial_mul_sq_eq (hor : Manifold.IsOrientableB (𝓡∂ 3) X)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0)
    (θ : ℤ[T;T⁻¹] →+* FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))))
    (hθ : ∀ n : ℤ, θ (T n) = algebraMap _ _
      (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (QuotientAddGroup.mk (s := AddCommGroup.torsion _)
        (n • t)))))
    {τ} (h : IsMilnorTorsion (X := X) τ) :
    ∃ Δ, Alexander.IsAlexanderPolynomial X Δ ∧ τ * (θ (T 1) - 1) ^ 2 = θ Δ := by
  classical
  let H := ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)
  -- the first homology as the integers
  let e : H ≃+ ℤ := (AddEquiv.ofBijective (zmultiplesHom H t)
    ⟨(injective_iff_map_eq_zero _).2 fun j hj => ht' j hj, fun c => by
      obtain ⟨j, hj⟩ := ht c
      exact ⟨j, hj.symm⟩⟩).symm
  have he : ∀ c : H, (e c) • t = c := fun c => e.symm_apply_apply c
  let ψ : Multiplicative H →* Multiplicative ℤ := AddMonoidHom.toMultiplicative e.toAddMonoidHom
  have hψ : Function.Surjective ψ := fun n =>
    ⟨Multiplicative.ofAdd (e.symm n.toAdd), congrArg Multiplicative.ofAdd (e.apply_symm_apply _)⟩
  have : Group.FG (Multiplicative H) := by
    refine ⟨⟨{Multiplicative.ofAdd t}, Subgroup.eq_top_iff' _ |>.2 fun c => ?_⟩⟩
    rw [Finset.coe_singleton, Subgroup.mem_closure_singleton]
    exact ⟨e c.toAdd, congrArg Multiplicative.ofAdd (he c.toAdd)⟩
  have hhom : milnorHom X = θ.comp (Alexander.groupRingHom ψ) := by
    refine RingHom.ext fun a => ?_
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [RingHom.comp_apply, Alexander.groupRingHom_of, hθ]
      refine (milnorHom_of_ofAdd g.toAdd).trans ?_
      exact congrArg (fun c : H => algebraMap _ _ (MonoidAlgebra.of ℤ _
        (Multiplicative.ofAdd (QuotientAddGroup.mk c)))) (he g.toAdd).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul z x hx => rw [map_zsmul, map_zsmul, hx]
  -- the abelianised fundamental group is infinite cyclic
  have hab : ∀ (x : X) (χ : FundamentalGroup X x →* Multiplicative ℤ), Function.Surjective χ →
      χ.ker = commutator (FundamentalGroup X x) := by
    intro x χ hχ
    have : LocallyPathConnectedSpace X :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
    have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let A : Additive (Abelianization (FundamentalGroup X x)) ≃+ ℤ :=
      (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x).trans e
    let μ : ℤ →+ ℤ := (MonoidHom.toAdditiveLeft (Abelianization.lift χ)).comp
      A.symm.toAddMonoidHom
    have hμ : Function.Surjective μ := fun c => by
      obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd c)
      refine ⟨A (Additive.ofMul (Abelianization.of g)), ?_⟩
      show (Abelianization.lift χ (A.symm (A _)).toMul).toAdd = c
      rw [AddEquiv.symm_apply_apply, toMul_ofMul, Abelianization.lift_apply_of, hg, toAdd_ofAdd]
    have hμi : Function.Injective μ :=
      OrzechProperty.injective_of_surjective_endomorphism μ.toIntLinearMap hμ
    refine le_antisymm (fun g hg => ?_) (Abelianization.commutator_subset_ker χ)
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    refine Additive.ofMul.injective (A.injective (hμi ?_))
    show (Abelianization.lift χ (A.symm (A _)).toMul).toAdd = μ (A 0)
    rw [map_zero, map_zero, AddEquiv.symm_apply_apply, toMul_ofMul, Abelianization.lift_apply_of,
      MonoidHom.mem_ker.1 hg, toAdd_one]
  have hinj : Function.Injective θ := by
    let u : ℤ →+ H ⧸ AddCommGroup.torsion H :=
      (QuotientAddGroup.mk' (AddCommGroup.torsion H)).comp (zmultiplesHom H t)
    have hu : Function.Injective u := by
      refine (injective_iff_map_eq_zero u).2 fun n hn => ?_
      obtain ⟨m, hm, hm'⟩ :=
        (isOfFinAddOrder_iff_nsmul_eq_zero).1 ((QuotientAddGroup.eq_zero_iff _).1 hn)
      rw [zmultiplesHom_apply, ← natCast_zsmul, smul_smul] at hm'
      exact (mul_eq_zero.1 (ht' _ hm')).resolve_left (by omega)
    have hθu : θ = ((algebraMap _ _).comp
        (AddMonoidAlgebra.toMultiplicative ℤ (H ⧸ AddCommGroup.torsion H)).toRingHom).comp
          (AddMonoidAlgebra.mapDomainRingHom ℤ u) := by
      refine RingHom.ext fun a => ?_
      induction a using LaurentPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | C_mul_T n c =>
        rw [show (LaurentPolynomial.C c : ℤ[T;T⁻¹]) = (c : ℤ[T;T⁻¹]) from
          map_intCast (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) c, map_mul, map_mul, map_intCast,
          map_intCast, hθ]
        congr 1
        refine congrArg (algebraMap _ _) ?_
        show _ = AddMonoidAlgebra.toMultiplicative ℤ (H ⧸ AddCommGroup.torsion H)
          (AddMonoidAlgebra.mapDomain u (AddMonoidAlgebra.single n 1))
        rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.toMultiplicative_single]
        rfl
    rw [hθu, RingHom.coe_comp, RingHom.coe_comp, Function.comp_assoc]
    refine (IsFractionRing.injective _ _).comp
      ((AddMonoidAlgebra.toMultiplicative ℤ _).injective.comp ?_)
    exact AddMonoidAlgebra.mapDomain_injective hu
  obtain ⟨E, _, _, p, hp, hτ⟩ := h
  have := hp.2.1
  rw [hhom] at hτ
  obtain ⟨Δ, hΔ, heq⟩ := Alexander.exists_isAlexanderPolynomial_torsion_mul_sq hor hab p
    hp.1.toMultiplicative ψ hψ θ hinj hτ
  exact ⟨Δ, hΔ, by rwa [← map_one θ, ← map_sub]⟩

/-- Every Milnor torsion `τ` of a homology `S¹ × S²` satisfies `τ (t - 1)² = ± t ^ k Δ` for its
normalised Alexander polynomial `Δ`. -/
theorem exists_eq_mul_normalizedAlexanderPolynomial (hor : Manifold.IsOrientableB (𝓡∂ 3) X)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0)
    (θ : ℤ[T;T⁻¹] →+* FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))))
    (hθ : ∀ n : ℤ, θ (T n) = algebraMap _ _
      (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (QuotientAddGroup.mk (s := AddCommGroup.torsion _)
        (n • t)))))
    {τ} (h : IsMilnorTorsion (X := X) τ) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial X Δ) :
    ∃ (ε : ℤˣ) (k : ℤ), τ * (θ (T 1) - 1) ^ 2 = ((ε : ℤ) : FractionRing _) * θ (T k) * θ Δ := by
  obtain ⟨Δ', hΔ', heq⟩ := h.exists_isAlexanderPolynomial_mul_sq_eq hor t ht ht' θ hθ
  obtain ⟨v, rfl⟩ : Associated Δ Δ' := (hΔ.1.associated_or hΔ').elim id fun h' => by
    have := h'.map (LaurentPolynomial.invert (R := ℤ))
    rwa [LaurentPolynomial.invert_invert, hΔ.2.1] at this
  obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.1 v.isUnit
  · refine ⟨1, k, ?_⟩
    rw [heq, map_mul, hk]
    simp [mul_comm]
  · refine ⟨-1, k, ?_⟩
    rw [heq, map_mul, hk, map_neg]
    simp [mul_comm]

end Topology.CWComplex.IsMilnorTorsion
