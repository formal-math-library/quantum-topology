import Canon.AlgebraicTopology.KTheory.Reduced
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Topology.Compactification.OnePoint.Basic

open Bundle Bundle.ComplexVectorBundle OnePoint TensorProduct Topology

namespace Bundle

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace ComplexKTheory

/-- *Reduced K-theory* `K̃(X) = Ker(K(X) → K(x₀))`, the kernel of the pullback along the
inclusion of the basepoint `x₀`, as a subgroup of `K(X)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, Remark 3.1.8; §3.3.2; Cohen, Bundles,
Homotopy, and Manifolds; Baez, The Octonions, arXiv:math/0105155.
See more: May, A concise course in algebraic topology, §2, unnumbered, prose (p. 207).
Catalogue: ht-con-reduced-external-product-in-k-theory. -/
noncomputable def reduced (x₀ : X) : AddSubgroup (ComplexKTheory X) :=
  (ComplexKTheory.pullback (ContinuousMap.const Unit x₀)).ker

/-- The *external product* `µ : K(X) ⊗ K(Y) → K(X × Y)`, `µ(a ⊗ b) = p₁^*(a) · p₂^*(b)`, `p₁, p₂`
the projections of `X × Y`, the product taken in the ring `K(X × Y)` of the tensor structure `T`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §3.1.2, after Remark 3.1.8; Cohen,
Bundles, Homotopy, and Manifolds, Definition 10.16.
See more: May, A concise course in algebraic topology, §2, unnumbered, prose (p. 206).
Catalogue: ht-con-external-product-in-k-theory. -/
noncomputable def externalProduct (T : TensorProductData (X × Y)) :
    ComplexKTheory X ⊗[ℤ] ComplexKTheory Y →ₗ[ℤ] ComplexKTheory (X × Y) :=
  letI := T.commRing
  LinearMap.mul' ℤ (ComplexKTheory (X × Y)) ∘ₗ
    TensorProduct.map (ComplexKTheory.pullback ContinuousMap.fst).toIntLinearMap
      (ComplexKTheory.pullback ContinuousMap.snd).toIntLinearMap

/-- `a ∗[T] b` is the external product `µ(a ⊗ b)` of `a ∈ K(X)` and `b ∈ K(Y)`, for the tensor
structure `T` on `X × Y` (Hatcher's `a ∗ b`; `×` is kept for the cohomology cross product).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §3.1.2.
Catalogue: ht-not-notation-a-b-for-the-k-theory-external-product-a-b. -/
scoped notation:70 a:70 " ∗[" T "] " b:71 =>
  Bundle.ComplexKTheory.externalProduct T (a ⊗ₜ[ℤ] b)

/-- The *reduced external product* `K̃(X) ⊗ K̃(Y) → K̃(X ∧ Y)`: the map `a ⊗ b ↦ a * b` whose
pullback along the quotient map `q : X × Y → X ∧ Y` is the external product `p₁^*a · p₂^*b`
(which restricts to zero on `X ∨ Y`). Its existence and uniqueness (`q^*` is injective on `K̃`)
are theorems resting on the exact sequence of `(X × Y, X ∨ Y)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, Remark 3.1.8; §3.3.2; Cohen, Bundles,
Homotopy, and Manifolds; Baez, The Octonions, arXiv:math/0105155.
See more: May, A concise course in algebraic topology, §2, unnumbered, prose (p. 207).
Catalogue: ht-con-reduced-external-product-in-k-theory. -/
structure ReducedExternalProduct (T : TensorProductData (X × Y)) (x₀ : X) (y₀ : Y) where
  /-- The map `K̃(X) ⊗ K̃(Y) → K̃(X ∧ Y)`. -/
  toLinearMap : reduced x₀ ⊗[ℤ] reduced y₀ →ₗ[ℤ] reduced (SmashProduct.base x₀ y₀)
  /-- `q^*(a * b) = p₁^*a · p₂^*b` in `K(X × Y)`. -/
  pullback_quotient (a : reduced x₀) (b : reduced y₀) :
    ComplexKTheory.pullback (⟨fun p => SmashProduct.mk x₀ y₀ p.1 p.2, continuous_quot_mk⟩ :
      C(X × Y, SmashProduct x₀ y₀)) (toLinearMap (a ⊗ₜ b) : ComplexKTheory (SmashProduct x₀ y₀)) =
      externalProduct T ((a : ComplexKTheory X) ⊗ₜ (b : ComplexKTheory Y))

end ComplexKTheory

namespace ComplexVectorBundle

/-- The affine coordinate `[1 : z] ↦ z` of `ℂP¹ = OnePoint ℂ`, extended by `1` at `∞`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, §3.2, proof of Lemma 3.2.1; Eynard,
Lectures on compact Riemann surfaces, arXiv:1805.06405.
Catalogue: ht-con-bott-map. -/
noncomputable def canonicalLineCoord : OnePoint ℂ → ℂ := fun x => OnePoint.elim x 1 id

/-- The two charts of `ℂP¹`: `U₀ = ℂ` and `U₁ = ℂP¹ ∖ {0}`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, §3.2, proof of Lemma 3.2.1; Baez, The
Octonions, arXiv:math/0105155; Looijenga, Riemann Surfaces.
Catalogue: ht-con-bott-map. -/
def canonicalLineChart : Fin 2 → Set (OnePoint ℂ)
  | 0 => Set.range ((↑) : ℂ → OnePoint ℂ)
  | 1 => {x | x ≠ ((0 : ℂ) : OnePoint ℂ)}

/-- The bundle core of the canonical line bundle `H` over `ℂP¹`: the point `λ(1, z)` of the line
over `[1 : z]` has coordinate `λ` over `U₀` and `λ z` over `U₁`, so the change from chart `i` to
chart `j` is multiplication by `z ^ (j - i)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, §3.2, proof of Lemma 3.2.1; Baez, The
Octonions, arXiv:math/0105155; Looijenga, Riemann Surfaces.
Catalogue: ht-con-bott-map. -/
noncomputable def canonicalLineCore : VectorBundleCore ℂ (OnePoint ℂ) ℂ (Fin 2) :=
  have hne : ∀ {x}, x ∈ canonicalLineChart 0 → x ∈ canonicalLineChart 1 →
      canonicalLineCoord x ≠ 0 := by
    rintro _ ⟨z, rfl⟩ h rfl
    exact h rfl
  have hc : ContinuousOn canonicalLineCoord (canonicalLineChart 0) := by
    rintro _ ⟨z, rfl⟩
    exact (isOpenEmbedding_coe.continuousAt_iff (g := canonicalLineCoord).1
      continuous_id.continuousAt).continuousWithinAt
  { baseSet := canonicalLineChart
    isOpen_baseSet
      | 0 => isOpen_range_coe
      | 1 => isOpen_ne_fun continuous_id continuous_const
    indexAt x := OnePoint.elim x 1 fun _ => 0
    mem_baseSet_at x := by
      induction x using OnePoint.rec with
      | infty => exact infty_ne_coe 0
      | coe z => exact ⟨z, rfl⟩
    coordChange i j x := (canonicalLineCoord x ^ ((j : ℤ) - i)) • ContinuousLinearMap.id ℂ ℂ
    coordChange_self i x _ v := by
      simp only [sub_self, zpow_ofNat, pow_zero, one_smul, ContinuousLinearMap.id_apply]
    continuousOn_coordChange i j := by
      refine ((continuous_id.smul continuous_const :
        Continuous fun c : ℂ => c • ContinuousLinearMap.id ℂ ℂ)).comp_continuousOn ?_
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Nat.cast_zero, Nat.cast_one, sub_self, zpow_zero]
      · exact continuousOn_const
      · simpa only [sub_zero, zpow_ofNat, pow_one, Fin.isValue] using
          hc.mono Set.inter_subset_left
      · exact (hc.mono Set.inter_subset_right).zpow₀ _ fun x hx => Or.inl (hne hx.2 hx.1)
      · exact continuousOn_const
    coordChange_comp i j k x hx v := by
      obtain ⟨⟨hi, hj⟩, hk⟩ := hx
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      congr 1
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Nat.cast_one, CharP.cast_eq_zero,
          sub_zero, zero_sub, sub_self, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, pow_zero,
          mul_one, one_mul] at hi hj hk ⊢ <;>
        first
        | rfl
        | field_simp [hne hi hj]
        | field_simp [hne hj hi] }

/-- The *canonical line bundle* `H` over `S² = ℂP¹ = OnePoint ℂ`: fibre over `[1 : z]` the line
`ℂ(1, z)`, as a complex vector bundle with model fibre `ℂ`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, §3.2, proof of Lemma 3.2.1; Baez, The
Octonions, arXiv:math/0105155; Looijenga, Riemann Surfaces.
Catalogue: ht-con-bott-map. -/
noncomputable def canonicalLine : ComplexVectorBundle (OnePoint ℂ) :=
  ofVectorBundle ℂ canonicalLineCore.Fiber

end ComplexVectorBundle

namespace ComplexKTheory

/-- The class `H − 1 ∈ K̃(S²)` (basepoint `∞`): both `H` and `1 = ε¹` have rank one at `∞`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, §3.2, proof of Lemma 3.2.1; Eynard,
Lectures on compact Riemann surfaces, arXiv:1805.06405.
Catalogue: ht-con-bott-map. -/
noncomputable def canonicalLineReduced : reduced (∞ : OnePoint ℂ) :=
  ⟨.of (Vect.mk canonicalLine) - .of (Vect.mk (trivial 1)), by
    have key (ξ : ComplexVectorBundle Unit) :
        ξ.Isomorphic (trivial (Module.finrank ℂ (ξ.E ()))) := by
      obtain ⟨F, _, _, _, U, φ, ψ, -, hU, h₁, h₂, c, c'⟩ := ξ.locallyTrivial ()
      obtain rfl : U = Set.univ := Set.eq_univ_of_forall fun _ => hU
      rw [Set.preimage_univ, continuousOn_univ] at c
      rw [Set.univ_prod_univ, continuousOn_univ] at c'
      let L : ∀ y, ξ.E y ≃ₗ[ℂ] F := fun y => LinearEquiv.ofLinearMap (φ y) (ψ y)
        (LinearMap.ext (h₂ y (Set.mem_univ y))) (LinearMap.ext (h₁ y (Set.mem_univ y)))
      let A : F ≃L[ℂ] (Fin (Module.finrank ℂ (ξ.E ())) → ℂ) := ContinuousLinearEquiv.ofFinrankEq
        (by rw [Module.finrank_fin_fun]; exact (L ()).finrank_eq.symm)
      have t : IsInducing fun p : TotalSpace ℂ (trivial (Module.finrank ℂ (ξ.E ())) :
          ComplexVectorBundle Unit).E => (p.proj, (p.snd : Fin (Module.finrank ℂ (ξ.E ())) → ℂ)) :=
        (Trivial.isInducing_toProd Unit (Fin (Module.finrank ℂ (ξ.E ())) → ℂ)).comp
          (IsInducing.induced fun p : TotalSpace ℂ (trivial (Module.finrank ℂ (ξ.E ())) :
            ComplexVectorBundle Unit).E => (⟨p.1, p.2⟩ : TotalSpace (Fin (Module.finrank ℂ
              (ξ.E ())) → ℂ) (Trivial Unit (Fin (Module.finrank ℂ (ξ.E ())) → ℂ))))
      refine ⟨fun y => (L y).trans A.toLinearEquiv, ?_, ?_⟩
      · exact t.continuous_iff.2 (((continuous_fst.comp c).prodMk
          (A.continuous.comp (continuous_snd.comp c))).congr fun _ => rfl)
      · exact (c'.comp ((continuous_fst.comp t.continuous).prodMk
          (A.symm.continuous.comp (continuous_snd.comp t.continuous)))).congr fun _ => rfl
    have hv (ξ : ComplexVectorBundle (OnePoint ℂ)) (h : Module.finrank ℂ (ξ.E ∞) = 1) :
        Vect.pullback (ContinuousMap.const Unit ∞) (Vect.mk ξ) = Vect.mk (trivial 1) := by
      have k := key (ComplexVectorBundle.pullback (ContinuousMap.const Unit ∞) ξ)
      rw [show Module.finrank ℂ
        ((ComplexVectorBundle.pullback (ContinuousMap.const Unit ∞) ξ).E ()) = 1 from h] at k
      exact Quotient.sound k
    have lo (a : Vect (OnePoint ℂ)) : ComplexKTheory.pullback (ContinuousMap.const Unit ∞)
        (.of a) = .of (Vect.pullback (ContinuousMap.const Unit ∞) a) :=
      DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) a
    show ComplexKTheory.pullback _ (_ - _) = 0
    rw [map_sub, lo, lo, sub_eq_zero, hv canonicalLine (Module.finrank_self ℂ),
      hv (trivial 1) (Module.finrank_fin_fun ℂ)]⟩

/-- The *Bott map* `β : K̃(X) → K̃(S² ∧ X)`, `β(a) = (H − 1) * a`, the reduced external product
(for `S²` based at `∞`) with the class `H − 1` of the canonical line bundle.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, §3.2, proof of Lemma 3.2.1; Eynard,
Lectures on compact Riemann surfaces, arXiv:1805.06405.
Catalogue: ht-con-bott-map. -/
noncomputable def bottMap {T : TensorProductData (OnePoint ℂ × X)} {x₀ : X}
    (μ : ReducedExternalProduct T ∞ x₀) :
    reduced x₀ →ₗ[ℤ] reduced (SmashProduct.base (∞ : OnePoint ℂ) x₀) :=
  μ.toLinearMap ∘ₗ TensorProduct.mk ℤ _ _ canonicalLineReduced

end ComplexKTheory

end Bundle
