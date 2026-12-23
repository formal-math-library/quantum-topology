/-
The covering of a character seen at the end, with a lift of the sphere over the end.
-/
import Canon.Lemmas.CassonGordon.SliceCover.EndCharacter
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.Duality.OrientationPullback

/-!
# The covering of a character seen at the end

For a simply connected `S` covering `M` with deck generator `ρ` and a map `i : M → U` seen in
the finite first homology of `U` there are a prime `p` dividing the order of `ρ`, a connected
cyclic covering `q : B → U` of degree `p ^ (a + 1)` and a lift `s : S → B` of `i ∘ π` on which
`ρ` acts as a deck transformation of order `p`.  A four-manifold with first homology of odd order
is orientable, and deck transformations keep the pulled back orientation.

## Main results

* `CassonGordon.exists_characterCover`.
* `CassonGordon.exists_isOrientation_of_odd_zsmul_eq_zero`.
* `CassonGordon.mapsOrientation_smul_pullback`.
-/

open CategoryTheory AlgebraicTopology Topology Set MulOpposite

noncomputable section

namespace CassonGordon

variable {U S M : Type} [TopologicalSpace U] [PathConnectedSpace U] [TopologicalSpace S]
  [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] [TopologicalSpace M]

/-- **The covering of the character seen at the end.** -/
theorem exists_characterCover [LocallyPathConnectedSpace U] (hU : SemilocallySimplyConnected U)
    {π : C(S, M)} (hπ : IsCoveringMap π) (hπs : Function.Surjective π)
    {ρ : C(S, S)} (hρ : ∀ y, π (ρ y) = π y) {d : ℕ} (hρd : ∀ y, ρ^[d] y = y)
    (hfib : ∀ x y, π x = π y → ∃ j : ℕ, ρ^[j] x = y) (i : C(M, U))
    [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of U))]
    (ha : ∃ a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M), (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom i)).hom a ≠ 0) :
    ∃ (p a : ℕ) (_ : p.Prime) (B : Type) (_ : TopologicalSpace B)
      (_ : MulAction (Multiplicative (ZMod (p ^ (a + 1)))) B) (q : C(B, U)) (s : C(S, B))
      (k₀ : Multiplicative (ZMod (p ^ (a + 1)))),
      p ∣ d ∧ IsQuotientCoveringMap q (Multiplicative (ZMod (p ^ (a + 1)))) ∧
        PathConnectedSpace B ∧ orderOf k₀ = p ∧ (∀ y, q (s y) = i (π y)) ∧
        ∀ y, s (ρ y) = k₀ • s y := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨p, a, hp, β, γ, hpd, hβ, hord⟩ := exists_endCharacter hπ hπs hρ hρd hfib i y₀ ha
  let G := Multiplicative (ZMod (p ^ (a + 1)))
  let β' : FundamentalGroup U (i (π y₀)) →* Gᵐᵒᵖ :=
    MonoidHom.mk' (fun g => op (β g)) fun g h => by rw [map_mul, ← op_mul, mul_comm]
  obtain ⟨B, tB, aB, q, hq, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (β := β') hU
  have hB : PathConnectedSpace B := hq.pathConnectedSpace_of_surjective e (by
    rw [he]
    exact fun g => (hβ g.unop).imp fun x hx => by
      show op (β x) = g
      rw [hx, MulOpposite.op_unop])
  let f : C(S, U) := i.comp π
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ :=
    hq.isCoveringMap.existsUnique_continuousMap_lifts f y₀ e.1 e.2
  set δ : FundamentalGroup U (i (π y₀)) := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk
      ((γ.map f.continuous).cast rfl (congrArg i (hρ y₀)).symm)) with hδ
  have hsmul : ∀ (g : G) (b : B), q (g • b) = q b := fun g b =>
    hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have hρ₀ : s (ρ y₀) = β δ • e.1 := by
    have hfib₀ : q (s (ρ y₀)) = i (π y₀) := (congrFun hs _).trans (congrArg i (hρ y₀))
    have hm : hq.isCoveringMap.monodromy δ e = ⟨s (ρ y₀), hfib₀⟩ := by
      refine hq.isCoveringMap.monodromy_eq_of_map_eq
        (Path.Homotopic.Quotient.mk ((γ.map s.continuous).cast hs₀.symm rfl)) ?_
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      exact congrFun hs (γ t)
    have h1 := hq.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := δ)
    rw [he, hm] at h1
    exact h1.symm
  refine ⟨p, a, hp, B, tB, aB, ⟨q, hq.continuous⟩, s, β δ, hpd, hq, hB, hord, congrFun hs,
    fun y => ?_⟩
  have := hq.toContinuousConstSMul
  have huniq := (hq.isCoveringMap.existsUnique_continuousMap_lifts f y₀ (β δ • e.1)
    ((hsmul _ _).trans e.2)).unique (y₁ := s.comp ρ)
      (y₂ := ⟨fun y => β δ • s y, s.continuous.const_smul _⟩) ⟨hρ₀, funext fun y => ?_⟩
      ⟨show β δ • s y₀ = β δ • e.1 by rw [hs₀],
        funext fun y => (hsmul _ _).trans (congrFun hs y)⟩
  · exact congrArg (fun F : C(S, B) => F y) huniq
  · exact (congrFun hs (ρ y)).trans (congrArg i (hρ y))

omit [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] [TopologicalSpace S]
  [TopologicalSpace M] in
/-- A manifold with first homology killed by an odd number is orientable. -/
theorem exists_isOrientation_of_odd_zsmul_eq_zero [T2Space U] {n : ℕ} (hn : n ≠ 0)
    (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {m : ℤ} (hm : Odd m)
    (h : ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of U), m • c = 0) :
    ∃ O : singularChain U n → U → Prop, IsOrientation O := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty U)
  refine exists_isOrientation_of_forall_monoidHom_eq_one hn hU (x₀ := x₀) fun χ => ?_
  ext g
  have h1 : χ (g ^ m) = χ 1 := monoidHom_apply_eq_of_loopClass_eq χ (by
    rw [ofMul_zpow, map_zsmul, h, ofMul_one, map_zero])
  rw [map_zpow, map_one] at h1
  obtain ⟨t, rfl⟩ := hm
  have hsq : χ g ^ (2 : ℤ) = 1 := by
    generalize χ g = z
    revert z
    decide
  rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one] at h1
  exact h1

omit [PathConnectedSpace U] [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
  [TopologicalSpace S] [TopologicalSpace M] in
/-- Deck transformations keep a pulled back orientation. -/
theorem mapsOrientation_smul_pullback {B G : Type} [TopologicalSpace B] [Group G] [MulAction G B]
    [ContinuousConstSMul G B] {q : C(B, U)} (hq : IsQuotientCoveringMap q G) {n : ℕ}
    (O : singularChain U n → U → Prop) (g : G) :
    MapsOrientation ((Homeomorph.smul g : B ≃ₜ B) : C(B, B)) (pullbackOrientation q O)
      (pullbackOrientation q O) :=
  mapsOrientation_pullbackOrientation_of_comp_eq (Homeomorph.smul g).injective
    (Homeomorph.smul g).isOpenMap fun _ => hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩

end CassonGordon

end
