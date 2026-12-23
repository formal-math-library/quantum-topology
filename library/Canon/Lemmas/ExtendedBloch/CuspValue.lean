/-
The value of a decorated complex with ideal vertices depends only on its relative class.
-/
import Canon.Lemmas.ExtendedBloch.CuspClass

/-!
# The value of a decorated complex

Let a ball system be given, an exact augmented target complex, and an invariant map on it that
kills boundaries, such as the class in the Bloch group of a decorated simplex. For every complex
with a free action in positive degrees that is realised in the completed space and decorated in
the target, with the given decoration at ideal points, the value of a chain with boundary zero in
the coinvariants is one fixed linear map of its projected relative chain, and that map vanishes on
boundaries and on chains in the ends (`CuspChains.BallSystem.exists_value`).
`CuspChains.BallSystem.exists_value_of_chainMap` starts from a given chain map of the relative
complex.

## Main results

* `CuspChains.BallSystem.exists_value`, `CuspChains.BallSystem.exists_value_of_chainMap`.
-/

noncomputable section

open Finsupp SingularSubdivision Set Topology EquivariantChain

namespace CuspChains.BallSystem

variable {G H P M : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] (S : BallSystem G H P) (π : C(H, M))

omit [ContinuousConstSMul G H] in
/-- A point of the completed space is a small simplex. -/
theorem isSmall_zero (σ : C(Splx 0, S.Hat)) : IsSmall S.cover σ := by
  have : Subsingleton (Splx 0) := ⟨fun a b => by
    ext l
    obtain rfl : l = 0 := Fin.ext (by omega)
    have ha := stdSimplex.sum_eq_one a
    have hb := stdSimplex.sum_eq_one b
    exact (Fin.sum_univ_one _).symm.trans (ha.trans (hb.symm.trans (Fin.sum_univ_one _)))⟩
  obtain ⟨U, hU, hx⟩ := mem_iUnion₂.1
    (S.iUnion_interior_cover.symm ▸ mem_univ (σ (stdSimplex.vertex 0)))
  refine ⟨U, hU, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t (stdSimplex.vertex 0)]
  exact interior_subset hx

omit [ContinuousConstSMul G H] in
/-- The relative chain of a point of the completed space is one basis element. -/
theorem exists_toRelative_zero (σ : C(Splx 0, S.Hat)) :
    ∃ s : S.Simplex 0, S.toRelative 0 (single σ 1) = single s 1 := by
  rw [toRelative, LinearMap.comp_apply, toSmall_of_isSmall (S.isSmall_zero σ),
    linearCombination_single, one_smul]
  obtain ⟨U, hU, hσ⟩ := S.isSmall_zero σ
  rcases hU with rfl | ⟨p, rfl⟩
  · rw [reduceHat, dif_pos hσ]
    by_cases h : ∀ p, ¬ range (S.restrict σ hσ) ⊆ S.ball p
    · exact ⟨_, S.reduce_of_forall h⟩
    · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 h
      exact ⟨_, S.reduce_zero_of_subset hp⟩
  · exact ⟨_, S.reduceHat_zero_of_subset hσ⟩

omit [ContinuousConstSMul G H] in
/-- The relative chain of an ideal point. -/
theorem toRelative_ideal {σ : C(Splx 0, S.Hat)} {p : P} (h : ∀ t, σ t = S.ideal p) :
    S.toRelative 0 (single σ 1) = single (.inr ⟨p, rfl⟩) 1 := by
  rw [toRelative, LinearMap.comp_apply, toSmall_of_isSmall (S.isSmall_zero σ),
    linearCombination_single, one_smul]
  refine S.reduceHat_zero_of_subset ?_
  rintro _ ⟨t, rfl⟩
  rw [h]
  exact Or.inl rfl

/-- **The value of a given chain map depends only on the relative class.** An equivariant chain
map `Φ` of the relative complex to an exact complex gives, through an invariant map that kills
boundaries, the values of all decorations with its values at the ideal points. -/
theorem exists_value_of_chainMap (hπ : IsCoveringMap π) (hsurj : Function.Surjective π)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y)
    {T : ℕ → Type*} [∀ n, AddCommGroup (T n)] [∀ n, DistribMulAction G (T n)]
    {δ : ∀ n, T (n + 1) →+ T n} {ε : T 0 →+ ℤ}
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t)
    (hexact₀ : ∀ t, ε t = 0 → ∃ u, δ 0 u = t)
    (Φ : ∀ k, S.Simplex k → T k) (hΦ : IsChainMap (G := G) S.boundary δ Φ)
    (hΦε : ∀ s, ε (Φ 0 s) = 1)
    {A : Type*} [AddCommGroup A] {n : ℕ} (V : T (n + 1) →+ A)
    (hV : ∀ (g : G) t, V (g • t) = V t) (hVδ : ∀ t, V (δ (n + 1) t) = 0) :
    ∃ W' : SChain M (n + 1) →ₗ[ℤ] A,
      (∀ e : SChain M (n + 1), (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W' e = 0) ∧
      (∀ b : SChain M (n + 2), W' (sbdry M (n + 1) b) = 0) ∧
      (∀ z : S.Simplex (n + 1) →₀ ℤ,
        W' (S.project π (n + 1) z) = V (linearCombination ℤ (Φ (n + 1)) z)) ∧
      ∀ (K : ℕ → Type*) [∀ k, MulAction G (K k)] (d : ∀ k, K (k + 1) → K k →₀ ℤ)
        (r : ∀ k, K k → C(Splx k, S.Hat)) (ψ : ∀ k, K k → T k),
        (∀ k (g : G) s, d k (g • s) = mapDomain (g • ·) (d k s)) →
        (∀ k s, linearCombination ℤ (d k) (d (k + 1) s) = 0) →
        (∀ k (g : G) (s : K (k + 1)), g • s = s → g = 1) →
        (∀ k (g : G) s, r k (g • s) = g • r k s) →
        (∀ k s, sbdry S.Hat k (single (r (k + 1) s) 1) =
          linearCombination ℤ (fun s => single (r k s) 1) (d k s)) →
        IsChainMap (G := G) d δ ψ → (∀ s, ε (ψ 0 s) = 1) →
        (∀ s, (∀ g : G, g • s = s → g = 1) ∨
          ∃ p, (∀ t, r 0 s t = S.ideal p) ∧ ψ 0 s = Φ 0 (.inr ⟨p, rfl⟩)) →
        ∀ c : K (n + 1) →₀ ℤ,
          mapDomain (Quotient.mk'' : K n → MulAction.orbitRel.Quotient G (K n))
            (linearCombination ℤ (d n) c) = 0 →
          V (linearCombination ℤ (ψ (n + 1)) c) =
            W' (S.project π (n + 1) (S.toRelative (n + 1)
              (linearCombination ℤ (fun s => single (r (n + 1) s) 1) c))) := by
  have hW : ∀ (g : G) s, V (Φ (n + 1) (g • s)) = V (Φ (n + 1) s) := fun g s => by
    rw [hΦ.equivariant, hV]
  have hWd : ∀ s, linearCombination ℤ (fun s => V (Φ (n + 1) s)) (S.boundary (n + 1) s) = 0 :=
    fun s => by
      refine (apply_linearCombination ℤ V.toIntLinearMap (Φ (n + 1)) _).symm.trans ?_
      show V (linearCombination ℤ (Φ (n + 1)) (S.boundary (n + 1) s)) = 0
      rw [← hΦ.comm, hVδ]
  obtain ⟨W', hW'c, hW'e, hW'b⟩ :=
    S.exists_quotientValue π hπ hsurj hfib (fun s => V (Φ (n + 1) s)) hW hWd
  have hlin₀ : ∀ z : S.Simplex (n + 1) →₀ ℤ,
      W' (S.project π (n + 1) z) = V (linearCombination ℤ (Φ (n + 1)) z) := fun z =>
    (hW'c z).trans (apply_linearCombination ℤ V.toIntLinearMap (Φ (n + 1)) z).symm
  refine ⟨W', hW'e, hW'b, hlin₀, ?_⟩
  intro K _ d r ψ hd hdd hKfree hr hrd hψ hψε hagree c hc
  let f : ∀ k, K k → T k := fun k s =>
    linearCombination ℤ (Φ k) (S.toRelative k (single (r k s) 1))
  have hf : IsChainMap (G := G) d δ f := by
    refine ⟨fun k g s => ?_, fun k s => ?_⟩
    · have e : (single (r k (g • s)) 1 : SChain S.Hat k) =
          push (S.translate g) k (single (r k s) 1) := by
        rw [hr, push_single]
        rfl
      simp only [f, e, S.toRelative_smul]
      exact linearCombination_mapDomain_smul (Φ k) (hΦ.equivariant k) g _
    · have e : δ k (f (k + 1) s) = linearCombination ℤ (Φ k)
          (linearCombination ℤ (S.boundary k) (S.toRelative (k + 1) (single (r (k + 1) s) 1))) :=
        boundary_linearCombination (hΦ.comm k) _
      rw [e, S.boundary_toRelative, hrd]
      induction d k s using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single t m =>
        rw [← smul_single_one t m, map_smul, map_smul, map_smul, map_smul, linearCombination_single,
          linearCombination_single, one_smul, one_smul]
  have hfε : ∀ s, ε (f 0 s) = 1 := fun s => by
    obtain ⟨t, ht⟩ := S.exists_toRelative_zero (r 0 s)
    simp only [f, ht, linearCombination_single, one_smul, hΦε]
  have key := value_eq hd hdd hKfree hδ hexact hexact₀ hf hψ (fun s => (hψε s).trans (hfε s).symm)
    (fun s => (hagree s).symm.imp_left fun ⟨p, hp, hψp⟩ => by
      simp only [f, S.toRelative_ideal hp, linearCombination_single, one_smul, hψp])
    V hV hVδ hc
  rw [key, hW'c]
  have hlin : ∀ z : K (n + 1) →₀ ℤ, V (linearCombination ℤ (f (n + 1)) z) =
      linearCombination ℤ (fun s => V (Φ (n + 1) s)) (S.toRelative (n + 1)
        (linearCombination ℤ (fun s => single (r (n + 1) s) 1) z)) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single t m =>
      simp only [f, linearCombination_single, map_smul, map_zsmul]
      congr 1
      exact apply_linearCombination ℤ V.toIntLinearMap (Φ (n + 1)) _
  exact hlin c

omit [ContinuousConstSMul G H] in
/-- A map of the points of the relative complex of augmentation one kills the boundaries of
edges. -/
theorem augment_boundary_eq_zero {T₀ : Type*} [AddCommGroup T₀] {ε : T₀ →+ ℤ}
    (f₀ : S.Simplex 0 → T₀) (hf₀ε : ∀ s, ε (f₀ s) = 1) (s : S.Simplex 1) :
    ε (linearCombination ℤ f₀ (S.boundary 0 s)) = 0 := by
  have hε₁ : ∀ z : S.Simplex 0 →₀ ℤ,
      ε (linearCombination ℤ f₀ z) = linearCombination ℤ (fun _ => (1 : ℤ)) z := fun z => by
    rw [show ε (linearCombination ℤ f₀ z) = _ from apply_linearCombination ℤ ε.toIntLinearMap f₀ z]
    exact congrArg (fun F => linearCombination ℤ F z) (funext hf₀ε)
  rcases s with σ | p
  · rw [hε₁]
    have hone : ∀ τ : C(Splx 0, H),
        linearCombination ℤ (fun _ => (1 : ℤ)) (S.reduce 0 τ) = 1 := fun τ => by
      by_cases h : ∀ p, ¬ range τ ⊆ S.ball p
      · rw [S.reduce_of_forall h, linearCombination_single, one_smul]
      · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 h
        rw [S.reduce_zero_of_subset hp, linearCombination_single, one_smul]
    show linearCombination ℤ (fun _ => (1 : ℤ))
      (S.reduceChain 0 (sbdry H 0 (single σ.1 1))) = 0
    simp only [sbdry_single, map_sum, map_smul, reduceChain, linearCombination_single, one_smul,
      hone]
    simp [Fin.sum_univ_two]
  · exact absurd p.2 Nat.one_ne_zero

/-- **The value depends only on the relative class.** -/
theorem exists_value (hfree : ∀ (g : G) (x : H), g • x = x → g = 1) (hπ : IsCoveringMap π)
    (hsurj : Function.Surjective π) (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y)
    {T : ℕ → Type*} [∀ n, AddCommGroup (T n)] [∀ n, DistribMulAction G (T n)]
    {δ : ∀ n, T (n + 1) →+ T n} {ε : T 0 →+ ℤ}
    (hδ : ∀ n (g : G) t, δ n (g • t) = g • δ n t)
    (hexact : ∀ n t, δ n t = 0 → ∃ u, δ (n + 1) u = t)
    (hexact₀ : ∀ t, ε t = 0 → ∃ u, δ 0 u = t)
    (f₀ : S.Simplex 0 → T 0) (hf₀ : ∀ (g : G) s, f₀ (g • s) = g • f₀ s)
    (hf₀ε : ∀ s, ε (f₀ s) = 1)
    {A : Type*} [AddCommGroup A] {n : ℕ} (V : T (n + 1) →+ A)
    (hV : ∀ (g : G) t, V (g • t) = V t) (hVδ : ∀ t, V (δ (n + 1) t) = 0) :
    ∃ W' : SChain M (n + 1) →ₗ[ℤ] A,
      (∀ e : SChain M (n + 1), (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W' e = 0) ∧
      (∀ b : SChain M (n + 2), W' (sbdry M (n + 1) b) = 0) ∧
      ∀ (K : ℕ → Type*) [∀ k, MulAction G (K k)] (d : ∀ k, K (k + 1) → K k →₀ ℤ)
        (r : ∀ k, K k → C(Splx k, S.Hat)) (ψ : ∀ k, K k → T k),
        (∀ k (g : G) s, d k (g • s) = mapDomain (g • ·) (d k s)) →
        (∀ k s, linearCombination ℤ (d k) (d (k + 1) s) = 0) →
        (∀ k (g : G) (s : K (k + 1)), g • s = s → g = 1) →
        (∀ k (g : G) s, r k (g • s) = g • r k s) →
        (∀ k s, sbdry S.Hat k (single (r (k + 1) s) 1) =
          linearCombination ℤ (fun s => single (r k s) 1) (d k s)) →
        IsChainMap (G := G) d δ ψ → (∀ s, ε (ψ 0 s) = 1) →
        (∀ s, (∀ g : G, g • s = s → g = 1) ∨
          ∃ p, (∀ t, r 0 s t = S.ideal p) ∧ ψ 0 s = f₀ (.inr ⟨p, rfl⟩)) →
        ∀ c : K (n + 1) →₀ ℤ,
          mapDomain (Quotient.mk'' : K n → MulAction.orbitRel.Quotient G (K n))
            (linearCombination ℤ (d n) c) = 0 →
          V (linearCombination ℤ (ψ (n + 1)) c) =
            W' (S.project π (n + 1) (S.toRelative (n + 1)
              (linearCombination ℤ (fun s => single (r (n + 1) s) 1) c))) := by
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_chainMap (d := S.boundary) (fun k g s => S.boundary_smul g s)
    (fun k s => S.boundary_boundary s) (fun k g s => S.eq_one_of_smul_eq hfree g s) hδ hexact
    hexact₀ f₀ hf₀ (S.augment_boundary_eq_zero f₀ hf₀ε)
  obtain ⟨W', h₁, h₂, -, h₃⟩ := S.exists_value_of_chainMap π hπ hsurj hfib hδ hexact hexact₀
    Φ hΦ (fun s => by rw [hΦ0, hf₀ε]) V hV hVδ
  refine ⟨W', h₁, h₂, ?_⟩
  simpa only [hΦ0] using h₃

end CuspChains.BallSystem
