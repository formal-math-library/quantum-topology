/-
The classes that carry the triangles from a generator to its small translate.
-/
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso

/-!
# The rigid triangles to the translate

Let a class at a generator and its small translate have multiplicity zero at points `D` off the
circles, the basepoints among them, and carry a triangle at the complex structure.  Then its
domain is non-negative, so it is the one non-negative domain of the translate, and for every
family over the triangle the rigid triangles to the translate are those of index zero in the
classes with multiplicity zero at `D`.  So odd numbers of the latter along families tending to
the constant one give, for paths near the complex structure and in every generic set, a family
with an odd count from every generator to its translate.

## Main results

* `FloerAnalysis.HS.rigidTriangles_eq_of_translate`: the equality.
* `FloerAnalysis.HS.exists_nhds_forall_odd_translate`: the odd counts.
-/

noncomputable section

open Set Filter HeegaardFloer Manifold3
open scoped Manifold Topology

namespace FloerAnalysis.HS

/-- **The rigid triangles to the translate.**  They are the triangles of index zero in the classes
that vanish where a class with a triangle at the complex structure does. -/
theorem rigidTriangles_eq_of_translate {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
    {E : Set Q.Surface} {θ'' : Q.Generator 1 3} {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    (htr : HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    {x : Q.Generator 0 1}
    {ψ₀ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1}
    {u₀ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace Q.Surface Q.d)}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀)
    {D : Set Q.Surface} (hwD : range Q.w ⊆ D)
    (hDoff : ∀ p ∈ D,
      p ∉ circleSet (Q.curve 0) ∪ circleSet (Q.curve 1) ∪ circleSet (Q.curve 3))
    (hψ₀ : ∀ p ∈ D, IsTriangleMultiplicity p ψ₀ 0)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K) :
    rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w K
        x.1 θ''.1 (e x).1 =
      {u | ∃ ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
          (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1,
        (∀ p ∈ D, IsTriangleMultiplicity p ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) ψ μ ↔
          μ = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) K ψ} := by
  have hoff : ∀ p ∈ D, ∀ {i : Fin 4}, i = 0 ∨ i = 1 ∨ i = 3 → p ∉ circleSet (Q.curve i) := by
    rintro p hp i (rfl | rfl | rfl) hm
    exacts [hDoff p hp (Or.inl (Or.inl hm)), hDoff p hp (Or.inl (Or.inr hm)),
      hDoff p hp (Or.inr hm)]
  obtain ⟨f₀, hf₀, hnn₀, hm₀⟩ := exists_nonneg_isTriangleDomain (B := univ) (V := univ)
    (Q.isCurveFamily_curve 0) (Q.isCurveFamily_curve 1) (Q.isCurveFamily_curve 3)
    isOpen_univ (subset_univ _) (fun _ _ _ _ v => rfl)
    (fun p hp => ⟨p, mem_connectedComponentIn hp, trivial⟩) hu₀
  have hzero : ∀ p ∈ D, f₀ p = 0 := fun p hp =>
    ((hm₀ p (hoff p hp (by simp)) (hoff p hp (by simp)) (hoff p hp (by simp)) 0).1
      (hψ₀ p hp)).symm
  ext u
  constructor
  · rintro ⟨ψ, hψ, hμ, hu⟩
    obtain ⟨f, hf, hfw, hnn, hm⟩ := exists_nonneg_domain_of_mem_moduli Δ hfam hψ hu
    refine ⟨ψ, fun p hp => ?_, hμ, hu⟩
    refine (hm p (hoff p hp (by simp)) (hoff p hp (by simp)) (hoff p hp (by simp)) 0).2 ?_
    rw [htr.unique x f f₀ hf hf₀ hfw (fun q hq => hzero q (hwD hq)) hnn hnn₀ p
      ⟨⟨trivial, fun h => h.elim (hoff p hp (by simp)) (hoff p hp (by simp))⟩,
        hoff p hp (by simp)⟩, hzero p hp]
  · rintro ⟨ψ, hψ, hμ, hu⟩
    refine ⟨ψ, fun i n => ⟨fun h => ?_, fun h => h ▸ hψ _ (hwD ⟨i, rfl⟩)⟩, hμ, hu⟩
    refine (existsUnique_isTriangleMultiplicity (fun k hk => ?_) (fun k hk => ?_)
      (fun k hk => ?_) ψ).unique h (hψ _ (hwD ⟨i, rfl⟩))
    all_goals exact hoff _ (hwD ⟨i, rfl⟩) (by simp) (mem_iUnion.2 ⟨k, hk⟩)

/-- **Odd counts to the translates.**  For paths near the complex structure every generic set holds
a family with an odd number of rigid triangles from each generator to its translate, as soon as
for each generator the triangles of index zero in the classes that vanish at its points are odd in
number along families that tend to the constant one. -/
theorem exists_nhds_forall_odd_translate {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
    {E : Set Q.Surface} {θ'' : Q.Generator 1 3} {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    (htr : HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    (D : Q.Generator 0 1 → Set Q.Surface) (hwD : ∀ x, range Q.w ⊆ D x)
    (hDoff : ∀ x, ∀ p ∈ D x,
      p ∉ circleSet (Q.curve 0) ∪ circleSet (Q.curve 1) ∪ circleSet (Q.curve 3))
    (hbase : ∀ x, ∃ (ψ₀ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1)
      (u₀ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace Q.Surface Q.d)),
      (∀ p ∈ D x, IsTriangleMultiplicity p ψ₀ 0) ∧
        u₀ ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀)
    (hodd : ∀ x, ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ)
        (SymmetricProductSpace Q.Surface Q.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)))) →
      ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d),
        (∀ n, IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n)) →
        Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace Q.Surface Q.d)) →
        ∀ᶠ n in atTop, Odd {u | ∃ ψ : TriangleClass (torus (range ∘ Q.curve 0))
            (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1,
          (∀ p ∈ D x, IsTriangleMultiplicity p ψ 0) ∧
          (∀ μ, IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) ψ μ ↔
            μ = 0) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (K n) ψ}.ncard) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
            (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ x, Odd (rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1)
            (range ∘ Q.curve 3) Q.w K x.1 θ''.1 (e x).1).ncard := by
  have : Finite (Q.Generator 0 1) := (Q.pair 0 1 (by decide)).finite_generator
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  refine exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 3).1 fun J hJ hlim K hK hKlim => ?_
  refine eventually_all.2 fun x => ?_
  obtain ⟨ψ₀, u₀, hψ₀, hu₀⟩ := hbase x
  filter_upwards [hodd x J hJ hlim K hK hKlim] with n hn
  rwa [rigidTriangles_eq_of_translate Δ htr hu₀ (hwD x) (hDoff x) hψ₀ (hK n)]

end FloerAnalysis.HS
