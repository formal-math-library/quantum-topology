/-
A locally trivial map to the circle presents its source as the mapping torus of the first return
to a component of the fibre.
-/
import Canon.Lemmas.CircleFibration.Boundary
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Lemmas.Covering.QuotientPullback
import Canon.Lemmas.Topology.CircleFibre
import Canon.Lemmas.Topology.MappingTorus.Presentation
import Mathlib.GroupTheory.Archimedean

/-!
# A bundle over the circle as a mapping torus

Let `f : N → S¹` be locally trivial, `F` its fibre through `x₀`.  The unwrapped space of `f` is
`ℝ × F` and covers `N`, so `N` is the mapping torus of the monodromy `h` of `F`.  If `N` is
compact, connected and locally connected, the components of `F` are open, finitely many and
permuted transitively by `h`, and `N` is also the mapping torus of the first return of `h` to the
component of `x₀`.

## Main results

* `MappingTorusB.IsPresentation.eq_univ_of_isClopen`: in a connected mapping torus the only
  nonempty closed and open invariant subset of the fibre is the fibre.
* `MappingTorusB.IsPresentation.exists_isPresentation_firstReturn`: the mapping torus of `φ` is
  the mapping torus of `φ ^ d` on an open set `U` that meets every orbit and to which exactly
  the powers `φ ^ (d k)` return.
* `Topology.CircleBundle.IsUnwrapping.isPresentation`: an unwrapping presents `N` as the mapping
  torus of the monodromy.
* `Topology.CircleBundle.exists_isPresentation`: `N` is presented as the mapping torus of a
  homeomorphism of the component of `x₀` in its fibre.
-/

open Set Bundle Topology Real

namespace Homeomorph

variable {F : Type*} [TopologicalSpace F]

/-- The powers of a homeomorphism map the component of a point into the component of its
image. -/
theorem zpow_apply_mem_connectedComponent (g : F ≃ₜ F) (n : ℤ) {x y : F}
    (hx : x ∈ connectedComponent y) : (g ^ n) x ∈ connectedComponent ((g ^ n) y) :=
  (g ^ n).continuous.image_connectedComponent_subset y ⟨x, hx, rfl⟩

/-- **The first return to a component.**  On a space with finitely many components, the powers
of a homeomorphism `g` that map the component of `y₀` to itself are the powers `g ^ (d k)`, for
an integer `d ≠ 0`. -/
theorem exists_ne_zero_forall_zpow_apply_mem_connectedComponent_iff_dvd
    [Finite (ConnectedComponents F)] (g : F ≃ₜ F) (y₀ : F) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (n : ℤ), ∀ x ∈ connectedComponent y₀,
      (g ^ n) x ∈ connectedComponent y₀ ↔ d ∣ n := by
  have key : ∀ (n : ℤ), ∀ x ∈ connectedComponent y₀,
      (g ^ n) x ∈ connectedComponent y₀ ↔ (g ^ n) y₀ ∈ connectedComponent y₀ := by
    intro n x hx
    have h1 := connectedComponent_eq (g.zpow_apply_mem_connectedComponent n hx)
    constructor
    · intro h2
      rw [connectedComponent_eq h2, ← h1]
      exact mem_connectedComponent
    · intro h2
      rw [connectedComponent_eq h2, h1]
      exact mem_connectedComponent
  let S : AddSubgroup ℤ :=
    { carrier := {n | (g ^ n) y₀ ∈ connectedComponent y₀}
      zero_mem' := by
        change (g ^ (0 : ℤ)) y₀ ∈ connectedComponent y₀
        rw [zpow_zero, Homeomorph.one_apply]
        exact mem_connectedComponent
      add_mem' := fun {a b} ha hb => by
        change (g ^ (a + b)) y₀ ∈ connectedComponent y₀
        rw [zpow_add, Homeomorph.mul_apply]
        exact (key a _ hb).2 ha
      neg_mem' := fun {a} ha => by
        change (g ^ (-a)) y₀ ∈ connectedComponent y₀
        have h1 : y₀ ∈ connectedComponent ((g ^ a) y₀) := by
          rw [← connectedComponent_eq ha]
          exact mem_connectedComponent
        have h2 := g.zpow_apply_mem_connectedComponent (-a) h1
        rwa [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          Homeomorph.one_apply] at h2 }
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic S
  have hS : ∀ n : ℤ, (g ^ n) y₀ ∈ connectedComponent y₀ ↔ d ∣ n := fun n => by
    change n ∈ S ↔ d ∣ n
    rw [hd, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  refine ⟨d, ?_, fun n x hx => (key n x hx).trans (hS n)⟩
  rintro rfl
  obtain ⟨n, m, hnm, hne⟩ : ∃ n m : ℤ,
      (((g ^ n) y₀ : F) : ConnectedComponents F) = ((g ^ m) y₀ : F) ∧ n ≠ m := by
    have := not_injective_infinite_finite fun n : ℤ => (((g ^ n) y₀ : F) : ConnectedComponents F)
    simpa [Function.Injective] using this
  have h1 : (g ^ n) y₀ ∈ connectedComponent ((g ^ m) y₀) := ConnectedComponents.coe_eq_coe'.1 hnm
  have h2 := g.zpow_apply_mem_connectedComponent (-m) h1
  rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add, neg_add_cancel,
    zpow_zero, Homeomorph.one_apply, hS, zero_dvd_iff] at h2
  exact hne (by omega)

end Homeomorph

namespace MappingTorusB

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

/-- A set that a homeomorphism maps onto itself is mapped onto itself by all its powers. -/
theorem zpow_apply_mem_iff {V : Set X} (hV : ∀ x, φ x ∈ V ↔ x ∈ V) (n : ℤ) (x : X) :
    (φ ^ n) x ∈ V ↔ x ∈ V := by
  induction n using Int.induction_on generalizing x with
  | zero => rw [zpow_zero, Homeomorph.one_apply]
  | succ k ih => rw [zpow_add_one, Homeomorph.mul_apply, ih, hV]
  | pred k ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, ← hV (φ⁻¹ x), Homeomorph.inv_apply,
      Homeomorph.apply_symm_apply]

namespace IsPresentation

/-- In a connected mapping torus of `φ`, a nonempty subset of the fibre that is closed, open and
mapped onto itself by `φ` is the whole fibre. -/
theorem eq_univ_of_isClopen [PreconnectedSpace M] (h : IsPresentation φ q) {V : Set X}
    (hV : IsClopen V) (hinv : ∀ x, φ x ∈ V ↔ x ∈ V) (hne : V.Nonempty) : V = univ := by
  have hpow := zpow_apply_mem_iff hinv
  have hcompl : (q '' (V ×ˢ (univ : Set ℝ)))ᶜ = q '' (Vᶜ ×ˢ (univ : Set ℝ)) := by
    ext m
    constructor
    · intro hm
      obtain ⟨a, rfl⟩ := h.surjective m
      exact ⟨a, ⟨fun ha => hm ⟨a, ⟨ha, mem_univ _⟩, rfl⟩, mem_univ _⟩, rfl⟩
    · rintro ⟨a, ⟨ha, -⟩, rfl⟩ ⟨b, ⟨hb, -⟩, hba⟩
      obtain ⟨n, hn⟩ := h.apply_eq_iff.1 hba
      refine ha ?_
      rw [hn]
      exact (hpow n b.1).2 hb
  have hclopen : IsClopen (q '' (V ×ˢ (univ : Set ℝ))) := by
    refine ⟨?_, h.isOpenMap _ (hV.isOpen.prod isOpen_univ)⟩
    rw [← isOpen_compl_iff, hcompl]
    exact h.isOpenMap _ (hV.compl.isOpen.prod isOpen_univ)
  obtain ⟨v, hv⟩ := hne
  have huniv := hclopen.eq_univ ⟨q (v, 0), (v, 0), ⟨hv, mem_univ _⟩, rfl⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨b, ⟨hb, -⟩, hbx⟩ : q (x, 0) ∈ q '' (V ×ˢ (univ : Set ℝ)) := huniv ▸ mem_univ _
  obtain ⟨n, hn⟩ := h.apply_eq_iff.1 hbx
  have hx : x = (φ ^ n) b.1 := congrArg Prod.fst hn
  rw [hx]
  exact (hpow n b.1).2 hb

/-- In a connected mapping torus of a homeomorphism `φ` of a locally connected space, the powers
of `φ` permute the components of the fibre transitively. -/
theorem exists_zpow_apply_mem_connectedComponent [PreconnectedSpace M] [LocallyConnectedSpace X]
    (h : IsPresentation φ q) (x₀ x : X) : ∃ n : ℤ, (φ ^ n) x ∈ connectedComponent x₀ := by
  have hV : {y : X | ∃ n : ℤ, (φ ^ n) y ∈ connectedComponent x₀} = univ := by
    refine h.eq_univ_of_isClopen ⟨?_, ?_⟩ (fun y => ⟨?_, ?_⟩) ⟨x₀, 0, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      refine fun y hy => ⟨connectedComponent y, fun y' hy' hmem => hy ?_,
        isOpen_connectedComponent, mem_connectedComponent⟩
      obtain ⟨n, hn⟩ := hmem
      refine ⟨n, ?_⟩
      rw [connectedComponent_eq hn, ← connectedComponent_eq
        (φ.zpow_apply_mem_connectedComponent n hy')]
      exact mem_connectedComponent
    · have : {y : X | ∃ n : ℤ, (φ ^ n) y ∈ connectedComponent x₀} =
          ⋃ n : ℤ, (φ ^ n) ⁻¹' connectedComponent x₀ := by
        ext y
        simp
      rw [this]
      exact isOpen_iUnion fun n => isOpen_connectedComponent.preimage (φ ^ n).continuous
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by rwa [zpow_add_one, Homeomorph.mul_apply]⟩
    · rintro ⟨n, hn⟩
      refine ⟨n - 1, ?_⟩
      rwa [zpow_sub_one, Homeomorph.mul_apply, ← Homeomorph.mul_apply φ⁻¹, inv_mul_cancel,
        Homeomorph.one_apply]
    · rw [zpow_zero, Homeomorph.one_apply]
      exact mem_connectedComponent
  exact (hV ▸ mem_univ x : x ∈ {y : X | ∃ n : ℤ, (φ ^ n) y ∈ connectedComponent x₀})

/-- **The mapping torus of the first return.**  Let `U` be an open subset of `X` that meets
every orbit of `φ` and to which a point of `U` returns exactly under the powers `φ ^ (d k)`, for
an integer `d ≠ 0`.  Then the mapping torus of `φ` is also the mapping torus of the homeomorphism
of `U` induced by `φ ^ d`, presented by `(x, t) ↦ q (x, d t)`. -/
theorem exists_isPresentation_firstReturn (h : IsPresentation φ q) {U : Set X} (hU : IsOpen U)
    {d : ℤ} (hd : d ≠ 0) (hret : ∀ (n : ℤ), ∀ x ∈ U, (φ ^ n) x ∈ U ↔ d ∣ n)
    (hcov : ∀ x : X, ∃ n : ℤ, (φ ^ n) x ∈ U) :
    ∃ ψ : U ≃ₜ U, (∀ x : U, (ψ x : X) = (φ ^ d) x) ∧
      IsPresentation ψ fun a : U × ℝ => q (a.1, d * a.2) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hiff : ∀ x : X, x ∈ U ↔ (φ ^ d) x ∈ U := fun x => by
    refine ⟨fun hx => (hret d x hx).2 dvd_rfl, fun hx => ?_⟩
    have h1 := (hret (-d) _ hx).2 (dvd_neg.2 dvd_rfl)
    rwa [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Homeomorph.one_apply] at h1
  let ψ : U ≃ₜ U := (φ ^ d).subtype hiff
  have hψ : ∀ x : U, (ψ x : X) = (φ ^ d) x := fun x => rfl
  have hψinv : ∀ x : U, (ψ⁻¹ x : X) = (φ ^ (-d)) x := fun x => by
    have h1 : (φ ^ d) (ψ⁻¹ x : X) = x := by
      rw [← hψ, ← Homeomorph.mul_apply, mul_inv_cancel, Homeomorph.one_apply]
    rw [← h1, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Homeomorph.one_apply]
  have hψpow : ∀ (m : ℤ) (x : U), ((ψ ^ m) x : X) = (φ ^ (d * m)) x := fun m => by
    induction m using Int.induction_on with
    | zero => intro x; rw [mul_zero, zpow_zero, zpow_zero, Homeomorph.one_apply,
        Homeomorph.one_apply]
    | succ k ih =>
      intro x
      rw [zpow_add_one, Homeomorph.mul_apply, ih, hψ, ← Homeomorph.mul_apply, ← zpow_add,
        mul_add, mul_one]
    | pred k ih =>
      intro x
      rw [zpow_sub_one, Homeomorph.mul_apply, ih, hψinv, ← Homeomorph.mul_apply, ← zpow_add,
        mul_sub, mul_one, sub_eq_add_neg]
  refine ⟨ψ, hψ, IsPresentation.of_isOpenMap (h.continuous.comp (by fun_prop)) ?_ ?_ ?_⟩
  · have hι : IsOpenEmbedding fun a : U × ℝ => ((a.1 : X), (d : ℝ) * a.2) :=
      hU.isOpenEmbedding_subtypeVal.prodMap (Homeomorph.mulLeft₀ (d : ℝ) hd').isOpenEmbedding
    exact h.isOpenMap.comp hι.isOpenMap
  · intro m
    obtain ⟨⟨y, s⟩, rfl⟩ := h.surjective m
    obtain ⟨n, hn⟩ := hcov y
    refine ⟨(⟨(φ ^ n) y, hn⟩, (s + n) / d), ?_⟩
    change q ((φ ^ n) y, d * ((s + n) / d)) = q (y, s)
    rw [mul_div_cancel₀ _ hd']
    exact h.apply_shift n (y, s)
  · intro a b
    rw [h.apply_eq_iff]
    constructor
    · rintro ⟨n, hn⟩
      have h1 : (b.1 : X) = (φ ^ n) a.1 := congrArg Prod.fst hn
      have h2 : (d : ℝ) * b.2 = d * a.2 + n := congrArg Prod.snd hn
      obtain ⟨m, rfl⟩ := (hret n a.1 a.1.2).1 (h1 ▸ b.1.2)
      refine ⟨m, Prod.ext (Subtype.ext ?_) ?_⟩
      · change (b.1 : X) = ((ψ ^ m) a.1 : X)
        rw [hψpow, h1]
      · change b.2 = a.2 + m
        have h3 : (d : ℝ) * b.2 = d * (a.2 + m) := by
          rw [h2]
          push_cast
          ring
        exact mul_left_cancel₀ hd' h3
    · rintro ⟨m, hm⟩
      have h1 : b.1 = (ψ ^ m) a.1 := congrArg Prod.fst hm
      have h2 : b.2 = a.2 + m := congrArg Prod.snd hm
      refine ⟨d * m, Prod.ext ?_ ?_⟩
      · change (b.1 : X) = (φ ^ (d * m)) a.1
        rw [h1, hψpow]
      · change (d : ℝ) * b.2 = d * a.2 + ((d * m : ℤ) : ℝ)
        rw [h2]
        push_cast
        ring

end IsPresentation

end MappingTorusB

namespace Topology.CircleBundle

variable {N : Type*} [TopologicalSpace N] {f : C(N, Circle)} {x₀ : N}
  {Φ : Unwrapped f ≃ₜ ℝ × ↥(f ⁻¹' {f x₀})} {h : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀})}

/-- An unwrapping carries the shift of the unwrapped space by `n` periods to the shift of the
line by `n` periods together with the `n`-th power of the monodromy. -/
theorem IsUnwrapping.apply_of_snd_eq_add_int_mul (hΦ : IsUnwrapping f x₀ Φ h) (n : ℤ)
    (p q : Unwrapped f) (hx : q.1.1 = p.1.1) (hs : q.1.2 = p.1.2 + n * (2 * π)) :
    Φ q = ((Φ p).1 + n * (2 * π), (h ^ n) (Φ p).2) := by
  have hmem : ∀ k : ℤ, f p.1.1 = Circle.exp (p.1.2 + k * (2 * π)) := fun k => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact p.2
  induction n using Int.induction_on generalizing q with
  | zero =>
    have hq : q = p := Subtype.ext (Prod.ext hx (by simpa using hs))
    rw [hq, Int.cast_zero, zero_mul, add_zero, zpow_zero, Homeomorph.one_apply]
  | succ k ih =>
    have h1 := ih ⟨(p.1.1, p.1.2 + k * (2 * π)), hmem k⟩ rfl rfl
    have h2 := hΦ.shift ⟨(p.1.1, p.1.2 + k * (2 * π)), hmem k⟩ q hx (by
      rw [hs]
      push_cast
      ring)
    rw [h2, h1, add_comm (k : ℤ) 1, zpow_one_add, Homeomorph.mul_apply, Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    push_cast
    ring
  | pred k ih =>
    have h1 := ih ⟨(p.1.1, p.1.2 + (-k : ℤ) * (2 * π)), hmem (-k)⟩ rfl rfl
    have h2 := hΦ.shift q ⟨(p.1.1, p.1.2 + (-k : ℤ) * (2 * π)), hmem (-k)⟩ hx.symm (by
      rw [hs]
      push_cast
      ring)
    rw [h1] at h2
    have h3 : (Φ p).1 + ((-k : ℤ) : ℝ) * (2 * π) = (Φ q).1 + 2 * π := congrArg Prod.fst h2
    have h4 : (h ^ (-k : ℤ)) (Φ p).2 = h (Φ q).2 := congrArg Prod.snd h2
    refine Prod.ext ?_ ?_
    · change (Φ q).1 = (Φ p).1 + ((-k - 1 : ℤ) : ℝ) * (2 * π)
      push_cast at h3 ⊢
      linarith
    · change (Φ q).2 = (h ^ (-(k : ℤ) - 1)) (Φ p).2
      rw [show (-(k : ℤ) - 1) = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply, h4, ← Homeomorph.mul_apply, inv_mul_cancel, Homeomorph.one_apply]

/-- **An unwrapping presents the source as the mapping torus of the monodromy**: the map
`(y, t) ↦ Φ⁻¹ (arg (f x₀) + 2πt, y)`, followed by the projection of the unwrapped space, is a
quotient map from `F × ℝ` whose fibres are the orbits of `(y, t) ↦ (h y, t + 1)`. -/
theorem IsUnwrapping.isPresentation (hΦ : IsUnwrapping f x₀ Φ h) :
    MappingTorusB.IsPresentation h fun a : ↥(f ⁻¹' {f x₀}) × ℝ =>
      (Φ.symm (Complex.arg (f x₀ : ℂ) + 2 * π * a.2, a.1)).1.1 := by
  have hopen : IsOpenMap fun p : Unwrapped f => p.1.1 := by
    let _ := Circle.isAddQuotientCoveringMap_exp.pullbackAddAction f
    exact (Circle.isAddQuotientCoveringMap_exp.pullback f.continuous).isOpenQuotientMap.isOpenMap
  have hsnd : ∀ a : ↥(f ⁻¹' {f x₀}) × ℝ,
      (Φ.symm (Complex.arg (f x₀ : ℂ) + 2 * π * a.2, a.1)).1.2 =
        Complex.arg (f x₀ : ℂ) + 2 * π * a.2 := fun a => by
    rw [← hΦ.fst_apply, Φ.apply_symm_apply]
  refine MappingTorusB.IsPresentation.of_isOpenMap (by fun_prop) ?_ ?_ ?_
  · let Θ : ↥(f ⁻¹' {f x₀}) × ℝ ≃ₜ ℝ × ↥(f ⁻¹' {f x₀}) :=
      (Homeomorph.prodComm _ _).trans
        (((Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne').trans
          (Homeomorph.addLeft (Complex.arg (f x₀ : ℂ)))).prodCongr (Homeomorph.refl _))
    exact hopen.comp (Φ.symm.isOpenMap.comp Θ.isOpenMap)
  · intro x
    set p : Unwrapped f := ⟨(x, Complex.arg (f x : ℂ)), (Circle.exp_arg _).symm⟩ with hp
    refine ⟨((Φ p).2, ((Φ p).1 - Complex.arg (f x₀ : ℂ)) / (2 * π)), ?_⟩
    change (Φ.symm (Complex.arg (f x₀ : ℂ) +
      2 * π * (((Φ p).1 - Complex.arg (f x₀ : ℂ)) / (2 * π)), (Φ p).2)).1.1 = x
    rw [mul_div_cancel₀ _ two_pi_pos.ne', add_sub_cancel, Prod.mk.eta, Φ.symm_apply_apply]
  · intro a b
    constructor
    · intro hab
      have h1 : Circle.exp (Complex.arg (f x₀ : ℂ) + 2 * π * b.2) =
          Circle.exp (Complex.arg (f x₀ : ℂ) + 2 * π * a.2) := by
        rw [← hsnd b, ← hsnd a, ← (Φ.symm (_, b.1)).2, ← (Φ.symm (_, a.1)).2]
        exact congrArg f hab.symm
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
      have h2 := hΦ.apply_of_snd_eq_add_int_mul n _ _ hab.symm (by rw [hsnd b, hsnd a, hn])
      rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at h2
      refine ⟨n, Prod.ext (congrArg Prod.snd h2) ?_⟩
      change b.2 = a.2 + n
      have h3 : 2 * π * b.2 = 2 * π * (a.2 + n) := by linarith
      exact mul_left_cancel₀ two_pi_pos.ne' h3
    · rintro ⟨n, rfl⟩
      set P : Unwrapped f := Φ.symm (Complex.arg (f x₀ : ℂ) + 2 * π * a.2, a.1) with hP
      have hmem : f P.1.1 = Circle.exp (P.1.2 + n * (2 * π)) := by
        rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
        exact P.2
      have h2 := hΦ.apply_of_snd_eq_add_int_mul n P ⟨(P.1.1, P.1.2 + n * (2 * π)), hmem⟩ rfl rfl
      have hΦP : Φ P = (Complex.arg (f x₀ : ℂ) + 2 * π * a.2, a.1) := Φ.apply_symm_apply _
      rw [hΦP, ← Φ.eq_symm_apply] at h2
      change P.1.1 = (Φ.symm (Complex.arg (f x₀ : ℂ) + 2 * π * (a.2 + n), (h ^ n) a.1)).1.1
      have h3 : Complex.arg (f x₀ : ℂ) + 2 * π * (a.2 + n) =
          Complex.arg (f x₀ : ℂ) + 2 * π * a.2 + n * (2 * π) := by ring
      rw [h3, ← h2]

variable (f) in
/-- **A bundle over the circle is the mapping torus of the first return to a component of its
fibre.**  Let `f : N → S¹` be locally trivial on a compact, connected and locally connected
space, and `X` the component of `x₀` in its fibre.  Then `N` is presented as the mapping torus of
a homeomorphism of `X`: the monodromy permutes the finitely many components of the fibre
transitively, and the homeomorphism is the first power of it that maps `X` to itself. -/
theorem exists_isPresentation [CompactSpace N] [ConnectedSpace N] [LocallyConnectedSpace N]
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) :
    ∃ (φ : ↥(connectedComponent (⟨x₀, rfl⟩ : ↥(f ⁻¹' {f x₀}))) ≃ₜ
        ↥(connectedComponent (⟨x₀, rfl⟩ : ↥(f ⁻¹' {f x₀}))))
      (q : ↥(connectedComponent (⟨x₀, rfl⟩ : ↥(f ⁻¹' {f x₀}))) × ℝ → N),
      MappingTorusB.IsPresentation φ q := by
  obtain ⟨Φ, h, hΦ⟩ := exists_isUnwrapping f hf x₀
  obtain ⟨e, he⟩ := hf (f x₀)
  have h1 : LocallyConnectedSpace ↥(f ⁻¹' {f x₀}) := e.locallyConnectedSpace_fiber he
  have h2 : CompactSpace ↥(f ⁻¹' {f x₀}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage f.continuous).isCompact
  obtain ⟨d, hd, hret⟩ :=
    h.exists_ne_zero_forall_zpow_apply_mem_connectedComponent_iff_dvd ⟨x₀, rfl⟩
  obtain ⟨ψ, -, hψ⟩ := hΦ.isPresentation.exists_isPresentation_firstReturn
    isOpen_connectedComponent hd hret
    (hΦ.isPresentation.exists_zpow_apply_mem_connectedComponent ⟨x₀, rfl⟩)
  exact ⟨ψ, _, hψ⟩

end Topology.CircleBundle
