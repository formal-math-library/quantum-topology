/-
Homology and twisted homology of cyclic covers of homology circles.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Acyclic

/-!
# Cyclic covers of homology circles

Let `Y` be a compact space with the integral homology of a circle, modelled on convex sets, and
`d` an integral cocycle which is `1` on some loop.  The infinite cyclic cover of `d` has finitely
many cycles modulo every prime in every positive degree, as the deck map minus one is onto.  A
cyclic cover `X` of `Y` for `d` has the same infinite cyclic cover, so for a cocycle on `X` with
values in `ℤ/m × ℤ`, `m` a power of a prime, whose second component is that of the cover, twisted
homology in positive degrees is torsion.

## Main results

* `Knot.CassonGordon.exists_loop_apply_eq`: multiples of a value on a loop.
* `Knot.CassonGordon.exists_finset_cycles_mod_infiniteCyclicCover`: finiteness modulo a prime.
* `Knot.CassonGordon.exists_homeomorph_infiniteCyclicCover`: the two infinite cyclic covers.
* `Knot.CassonGordon.exists_smul_mem_range_twistedBoundary_of_homologyCircle`: torsion.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology Set Function
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace F]

/-- An integral cocycle takes every multiple of its value on a loop on a loop at the same
point. -/
theorem exists_loop_apply_eq {d : singularCochain Y ℤ 1} (hd : d ∈ singularCocyclesB ℤ Y ℤ 1)
    {y : Y} (γ : Path y y) (g : ℤ) : ∃ δ : Path y y, d (ofPath δ) = g * d (ofPath γ) := by
  have hd' := (singularCocycles_one_eq ℤ Y ℤ).le hd
  induction g using Int.induction_on with
  | zero => exact ⟨Path.refl y, by rw [zero_mul, SingularCochain.map_ofPath_refl hd']⟩
  | succ i ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ.trans γ, by rw [SingularCochain.map_ofPath_trans hd', hδ, add_mul, one_mul]⟩
  | pred i ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ.trans γ.symm, by
      rw [SingularCochain.map_ofPath_trans hd', hδ, SingularCochain.map_ofPath_symm hd', sub_mul,
        one_mul, sub_eq_add_neg]⟩

/-- **The infinite cyclic cover of a homology circle has finitely many cycles modulo a prime.** -/
theorem exists_finset_cycles_mod_infiniteCyclicCover {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    (hY : ∀ y : Y, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph Y C, y ∈ Φ.source)
    [T2Space Y] [CompactSpace Y] [AddAction ℤ E] {q : E → Y}
    (hq : IsAddQuotientCoveringMap q ℤ) [PathConnectedSpace E]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)) ≃+ ℤ))
    (h₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y))) (l : ℕ) [Fact l.Prime] (k : ℕ) :
    ∃ s : Finset ((singularChainComplexB ℤ E).X (k + 1)), ∀ c b, chainD E k c = l • b →
      ∃ y ∈ s, ∃ e f, c = y + chainD E (k + 1) e + l • f := by
  have hE : ∀ j, 1 ≤ j → Finite {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) // l • x = 0} ∧
      ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)), ∀ x, ∃ y ∈ s, ∃ v, x = y + l • v := by
    intro j hj
    refine (isShiftFG_top_of_convexModel hY hq j).finite_torsion_and_quotient l
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ ℤ)).mapIso
        (Alexander.deckIso hq 1)).toLinearEquiv.bijective fun x => ?_
    rcases Nat.lt_or_ge j 2 with h | h
    · obtain rfl : j = 1 := by omega
      exact CyclicCovering.exists_vadd_sub_eq_of_addEquiv_int hq h₁ x
    · exact CyclicCovering.exists_vadd_sub_eq_of_subsingleton hq j (h₂ j h) x
  have : Finite {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) // l • x = 0} := by
    rcases k.eq_zero_or_pos with rfl | hk
    · let e := singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ) E
      have hz : ∀ x : {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) // l • x = 0}, x.1 = 0 := fun x => by
        have h := congrArg e x.2
        rw [map_nsmul, map_zero] at h
        exact e.map_eq_zero_iff.1 ((smul_eq_zero.1 h).resolve_left (Fact.out : l.Prime).ne_zero)
      have : Subsingleton {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) // l • x = 0} :=
        ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
      infer_instance
    · exact (hE k hk).1
  exact _root_.CassonGordon.exists_finset_cycles_mod_of_homology k
    (hE (k + 1) (Nat.le_add_left 1 k)).2

/-- **The infinite cyclic cover of a cyclic cover is that of the base.**  The cocycle `e` of the
cover vanishes on exactly the loops on which `d` vanishes below, and paths above with ends over
one point and `d` zero are loops. -/
theorem exists_homeomorph_infiniteCyclicCover [PathConnectedSpace X] {π : C(X, Y)}
    (hπ : IsCoveringMap π) {d : singularCochain Y ℤ 1} {q : C(F, Y)} {b : F → ℤ}
    (hF : IsCocycleCover d q b) (hqc : IsCoveringMap q) [PathConnectedSpace F]
    (hd : d ∈ singularCocyclesB ℤ Y ℤ 1) {e : singularCochain X ℤ 1} {p : C(E, X)} {c : E → ℤ}
    (hE : IsCocycleCover e p c) (hpc : IsCoveringMap p) [PathConnectedSpace E]
    [LocallyPathConnectedSpace E]
    (hker : ∀ (x : X) (Γ : Path x x), e (ofPath Γ) = 0 ↔ d (ofPath (Γ.map π.continuous)) = 0)
    (hclosed : ∀ (x x' : X) (Γ : Path x x'), π x = π x' →
      d (ofPath (Γ.map π.continuous)) = 0 → x = x') :
    ∃ h : E ≃ₜ F, ∀ z, q (h z) = π (p z) := by
  obtain ⟨z₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  let f : C(E, Y) := π.comp p
  obtain ⟨κ, hκ⟩ := exists_primitive_of_forall_loop (a := fun σ => d (singularSimplexMap 1 f σ))
    (singularCocycleMap ℤ ℤ 1 f ⟨d, hd⟩).2 z₀ fun Γ => by
    have h0 : e (ofPath (Γ.map p.continuous)) = 0 := by
      simpa using hE.value_add Γ
    refine Eq.trans (congrArg d (ext_toMap fun s => ?_)) ((hker _ _).1 h0)
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
    rfl
  obtain ⟨h, hh, hhb⟩ := hF.exists_lift hqc.isLocalHomeomorph f κ hκ
  have hloc : IsLocalHomeomorph h := by
    have hf : IsLocalHomeomorph (q ∘ h) := by
      rw [show q ∘ h = π ∘ p from funext hh]
      exact hπ.isLocalHomeomorph.comp hpc.isLocalHomeomorph
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (hf.isLocalHomeomorphOn.of_comp_left
      hqc.isLocalHomeomorph.isLocalHomeomorphOn fun x _ => h.continuous.continuousAt)
  have hinj : Injective h := fun z z' hzz' => by
    have hfib : π (p z) = π (p z') := (hh z).symm.trans ((congrArg q hzz').trans (hh z'))
    let Γ := PathConnectedSpace.somePath z z'
    have hd0 : d (ofPath ((Γ.map p.continuous).map π.continuous)) = 0 := by
      have h1 := hF.value_add (Γ.map h.continuous)
      replace h1 := add_eq_left.1 (h1.trans (congrArg b hzz'.symm))
      refine (congrArg d (ext_toMap fun s => ?_)).trans h1
      rw [toMap_ofPath, toMap_ofPath]
      exact (hh _).symm
    have hpz : p z = p z' := hclosed _ _ _ hfib hd0
    refine hE.eq_of_eq hpz ?_
    have h1 := hE.value_add Γ
    rw [← h1, left_eq_add, show ofPath (Γ.map p.continuous) =
      ofPath ((Γ.map p.continuous).cast rfl hpz) from rfl]
    exact (hker _ _).2 hd0
  have hsurj : Surjective h := fun y => by
    obtain ⟨β, hβ, hβ0⟩ : ∃ β : C(unitInterval, X), π ∘ β = q ∘ PathConnectedSpace.somePath (h z₀) y
        ∧ β 0 = p z₀ :=
      hπ.exists_path_lifts (q.comp (PathConnectedSpace.somePath (h z₀) y).toContinuousMap) (p z₀)
        (by simp [hh, f])
    obtain ⟨Γ, hΓ, hΓ0⟩ : ∃ Γ : C(unitInterval, E), p ∘ Γ = β ∧ Γ 0 = z₀ :=
      hpc.exists_path_lifts β z₀ hβ0
    refine ⟨Γ 1, (congrFun (hqc.eq_of_comp_eq (h.comp Γ).continuous
      (PathConnectedSpace.somePath (h z₀) y).continuous (funext fun t => ?_) 0 (by simp [hΓ0])) 1).trans
      (PathConnectedSpace.somePath (h z₀) y).target⟩
    exact (hh _).trans ((congrArg π (congrFun hΓ t)).trans (congrFun hβ t))
  exact ⟨(Equiv.ofBijective h ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen h.continuous hloc.isOpenMap,
    hh⟩

/-- **Twisted homology of a cyclic cover of a homology circle is torsion.** -/
theorem exists_smul_mem_range_twistedBoundary_of_homologyCircle {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    (hY : ∀ y : Y, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph Y C, y ∈ Φ.source)
    [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y] [T2Space X] [CompactSpace X]
    [PathConnectedSpace X]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)) ≃+ ℤ))
    (h₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)))
    {d : singularCochain Y ℤ 1} (hd : d ∈ singularCocyclesB ℤ Y ℤ 1) {y₀ : Y} {γ₀ : Path y₀ y₀}
    (hd₁ : d (ofPath γ₀) = 1) {π : C(X, Y)} (hπ : IsCoveringMap π) {m : ℕ}
    {a : singularCochain X (ZMod m × ℤ) 1} (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    {x₀ : X} {Γ₀ : Path x₀ x₀} (ha₁ : (a (ofPath Γ₀)).2 = 1)
    (hker : ∀ (x : X) (Γ : Path x x),
      (a (ofPath Γ)).2 = 0 ↔ d (ofPath (Γ.map π.continuous)) = 0)
    (hclosed : ∀ (x x' : X) (Γ : Path x x'), π x = π x' →
      d (ofPath (Γ.map π.continuous)) = 0 → x = x')
    {l α : ℕ} (hl : l.Prime) (hm : m = l ^ α) (k : ℕ) :
    ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier a) (k + 1) c = 0 →
        r • c ∈ LinearMap.range (twistedBoundary (multiplier a) (k + 2)) := by
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero m := ⟨hm ▸ pow_ne_zero _ hl.ne_zero⟩
  have hX := convexModel_of_isLocalHomeomorph hY hπ.isLocalHomeomorph
  have := locallyPathConnectedSpace_of_convexModel hY
  have := locallyPathConnectedSpace_of_convexModel hX
  -- the infinite cyclic cover of the base
  obtain ⟨F, tF, actF, qF, bF, hqF, hF, -⟩ := exists_isCocycleCover hd (exists_primitive_near hY hd)
  have hqFc : IsCoveringMap qF := hqF.isCoveringMap
  have : PathConnectedSpace F := hF.pathConnectedSpace hqFc hd y₀ fun g =>
    (exists_loop_apply_eq hd γ₀ g).imp fun δ hδ => by rw [hδ, hd₁, mul_one]
  -- that of the cover
  have hsnd := comp_mem_singularCocycles ha (AddMonoidHom.snd (ZMod m) ℤ)
  obtain ⟨E, tE, actE, p, c, hp, hE, -⟩ :=
    exists_isCocycleCover hsnd (exists_primitive_near hX hsnd)
  have hpc : IsCoveringMap p := hp.isCoveringMap
  have : PathConnectedSpace E := hE.pathConnectedSpace hpc hsnd x₀ fun g =>
    (exists_loop_apply_eq hsnd Γ₀ g).imp fun δ hδ => hδ.trans (by
      show g * (a (ofPath Γ₀)).2 = g
      rw [ha₁, mul_one])
  have hEm := convexModel_of_isLocalHomeomorph hX hpc.isLocalHomeomorph
  have := locallyPathConnectedSpace_of_convexModel hEm
  obtain ⟨h, -⟩ := exists_homeomorph_infiniteCyclicCover hπ hF hqFc hd hE hpc hker hclosed
  -- its cover of prime power degree
  have hfst : (fun σ => (a (singularSimplexMap 1 p σ)).1) ∈ singularCocyclesB ℤ E (ZMod m) 1 :=
    (singularCocycleMap ℤ (ZMod m) 1 p
      ⟨_, comp_mem_singularCocycles ha (AddMonoidHom.fst (ZMod m) ℤ)⟩).2
  obtain ⟨E', tE', actE', r, b', hr, hE', hb'⟩ :=
    exists_isCocycleCover hfst (exists_primitive_near hEm hfst)
  have hrc : IsCoveringMap r := hr.isCoveringMap
  have := locallyPathConnectedSpace_of_convexModel
    (convexModel_of_isLocalHomeomorph hEm hrc.isLocalHomeomorph)
  let G : E' ≃ₜ E' :=
    { toFun := fun y => (1 : ZMod m) +ᵥ y
      invFun := fun y => (-1 : ZMod m) +ᵥ y
      left_inv := fun y => neg_vadd_vadd 1 y
      right_inv := fun y => vadd_neg_vadd 1 y
      continuous_toFun := hr.continuous_const_vadd 1
      continuous_invFun := hr.continuous_const_vadd (-1) }
  have hG : ∀ (i : ℕ) y, (G ^ i) y = (i : ZMod m) +ᵥ y := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih =>
      intro y
      rw [pow_succ', Homeomorph.mul_apply, ih, Nat.cast_succ, add_comm, add_vadd]
      rfl
  refine exists_smul_mem_range_of_finset_cycles hX ha k (p' := p.comp r)
    (b' := fun z => (b' z, c (r z))) ((IsCocycleCover.prod
      (a := fun σ => ((a σ).2, (a σ).1)) hE hE').map_addEquiv AddEquiv.prodComm)
    (hpc.isLocalHomeomorph.comp hrc.isLocalHomeomorph)
    (exists_finset_cycles_of_decomposition hl.ne_zero k
      (_root_.CassonGordon.exists_finset_cycles_mod_of_covering (π := (h : C(E, F)).comp r) G
        (hrc.homeomorph_comp h) (h.surjective.comp hr.toIsQuotientMap.surjective)
        (fun y => congrArg h (hr.apply_eq_iff_mem_orbit.2 ⟨1, rfl⟩)) (fun y z hyz => ?_) (a := α)
        ?_ ?_ k (exists_finset_cycles_mod_infiniteCyclicCover hY hqF h₁ h₂ l k)))
  · obtain ⟨g, hg⟩ := hr.apply_eq_iff_mem_orbit.1 (h.injective hyz).symm
    exact ⟨g.val, by rw [hG, ZMod.natCast_zmod_val]; exact hg.symm⟩
  · refine Homeomorph.ext fun y => ?_
    rw [← hm, hG, ZMod.natCast_self, zero_vadd]
    rfl
  · intro y i hi him heq
    have h0 := congrArg b' heq
    rw [hG, hb', add_eq_right, ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hi h0) (hm ▸ him).not_ge

end Knot.CassonGordon
