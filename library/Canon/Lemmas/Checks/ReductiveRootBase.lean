/-
The bases of roots of a reductive Lie algebra are those of its semisimple quotient.
-/
import Canon.Lemmas.Links2.Lie.SplitReductive
import Canon.Lie.Root

/-!
# Bases of roots of a reductive Lie algebra

The root system of a reductive Lie algebra `g` with a splitting Cartan subalgebra `h` is that of the
semisimple Lie algebra `ad g`, the quotient of `g` by its centre, with respect to the image of `h`.
So a system of simple roots of `g` is one of `ad g`, read on `h`.

## Main results

* `Published2.IsSplitReductive.isRootBase_iff`
-/

open LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.IsSplitReductive

variable {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g] {h : LieSubalgebra k g}

variable (h) in
/-- The map of a subalgebra to the inner derivations that it gives. -/
def toAd : h →ₗ[k] h.map (ad k g).rangeRestrict where
  toFun x := ⟨(ad k g).rangeRestrict x, x, x.2, rfl⟩
  map_add' x y := Subtype.ext (map_add (ad k g).rangeRestrict (x : g) (y : g))
  map_smul' c x := Subtype.ext (map_smul (ad k g).rangeRestrict c (x : g))

/-- Every element of the image comes from the subalgebra. -/
theorem toAd_surjective : Function.Surjective (toAd h) := by
  rintro ⟨-, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

variable [CharZero k]

/-- **The roots of a reductive Lie algebra** are the roots of the semisimple Lie algebra `ad g`. -/
theorem isRootOf_iff (S : IsSplitReductive h) {β : Module.Dual k h} :
    h.IsRootOf ⊤ β ↔ ∃ γ : Module.Dual k (h.map (ad k g).rangeRestrict),
      (h.map (ad k g).rangeRestrict).IsRootOf ⊤ γ ∧ β = γ ∘ₗ toAd h := by
  have hc {y : g} (hy : (ad k g).rangeRestrict y = 0) (z : g) : ⁅z, y⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule k g g y).1 ((rangeRestrict_ad_eq_zero_iff y).1 hy) z
  constructor
  · rintro ⟨h0, x, -, hx0, hx⟩
    obtain ⟨γ, rfl⟩ : β ∈ LinearMap.range (toAd h).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro y hy
      have h1 : β y • x = 0 := by
        rw [← hx, ← lie_skew, hc (congrArg Subtype.val hy), neg_zero]
      exact (smul_eq_zero.1 h1).resolve_right hx0
    refine ⟨γ, ⟨?_, (ad k g).rangeRestrict x, trivial, fun h1 => h0 ?_, ?_⟩, rfl⟩
    · rintro rfl
      exact h0 (map_zero _)
    · exact LinearMap.ext fun y => (smul_eq_zero.1 ((hx y).symm.trans (hc h1 _))).resolve_right hx0
    · intro y
      obtain ⟨y, rfl⟩ := toAd_surjective y
      exact (LieHom.map_lie _ _ _).symm.trans ((congrArg _ (hx y)).trans (map_smul _ _ _))
  · rintro ⟨γ, ⟨h0, x, -, hx0, hx⟩, rfl⟩
    obtain ⟨x, rfl⟩ := (ad k g).surjective_rangeRestrict x
    obtain ⟨y, hy⟩ : ∃ y, γ (toAd h y) ≠ 0 := by
      by_contra! h1
      exact h0 (LinearMap.ext fun y => (toAd_surjective y).elim fun z hz => hz ▸ h1 z)
    have h1 (z : h) :
        (ad k g).rangeRestrict ⁅(z : g), x⁆ = γ (toAd h z) • (ad k g).rangeRestrict x :=
      (LieHom.map_lie _ _ _).trans (hx (toAd h z))
    refine ⟨fun h2 => hy (LinearMap.congr_fun h2 y), ⁅(y : g), x⁆, trivial, fun h2 => ?_,
      fun z => ?_⟩
    · have h3 := h1 y
      rw [h2, map_zero] at h3
      exact (smul_ne_zero hy hx0) h3.symm
    · have h2 : (ad k g).rangeRestrict (⁅(z : g), x⁆ - γ (toAd h z) • x) = 0 := by
        rw [map_sub, map_smul, h1, sub_self]
      have h3 := hc h2 y
      rw [lie_sub, lie_smul, sub_eq_zero] at h3
      rw [leibniz_lie, S.lie_eq_zero z.2 y.2, zero_lie, zero_add, h3]
      rfl

/-- **The bases of roots of a reductive Lie algebra** with a splitting Cartan subalgebra are the
bases of roots of the semisimple Lie algebra `ad g`, read on the Cartan subalgebra. -/
theorem isRootBase_iff (S : IsSplitReductive h) {ι : Type*} [Fintype ι] {α : ι → Module.Dual k h} :
    h.IsRootBase α ↔ ∃ γ : ι → Module.Dual k (h.map (ad k g).rangeRestrict),
      (h.map (ad k g).rangeRestrict).IsRootBase γ ∧ ∀ i, α i = γ i ∘ₗ toAd h := by
  have hinj : Function.Injective (toAd h).dualMap :=
    LinearMap.dualMap_injective_of_surjective toAd_surjective
  have hsum {γ : ι → Module.Dual k (h.map (ad k g).rangeRestrict)} (c : ι → ℤ) :
      ∑ i, c i • (toAd h).dualMap (γ i) = (toAd h).dualMap (∑ i, c i • γ i) := by
    simp [map_sum]
  constructor
  · rintro ⟨-, hα, hli, hsp⟩
    choose γ hγ e using fun i => S.isRootOf_iff.1 (hα i)
    obtain rfl : α = (toAd h).dualMap ∘ γ := funext e
    refine ⟨γ, ⟨isCartanSubalgebra_map_ad S.isCartanSubalgebra, hγ, hli.of_comp _, fun β hβ => ?_⟩,
      e⟩
    obtain ⟨c, hc, h1⟩ := hsp _ (S.isRootOf_iff.2 ⟨β, hβ, rfl⟩)
    exact ⟨c, hc, hinj (h1.trans (hsum c))⟩
  · rintro ⟨γ, ⟨-, hγ, hli, hsp⟩, e⟩
    obtain rfl : α = (toAd h).dualMap ∘ γ := funext e
    refine ⟨S.isCartanSubalgebra, fun i => S.isRootOf_iff.2 ⟨_, hγ i, rfl⟩,
      hli.map' _ (LinearMap.ker_eq_bot.2 hinj), fun β hβ => ?_⟩
    obtain ⟨β, hβ', rfl⟩ := S.isRootOf_iff.1 hβ
    obtain ⟨c, hc, rfl⟩ := hsp β hβ'
    exact ⟨c, hc, (hsum c).symm⟩

end Published2.IsSplitReductive
