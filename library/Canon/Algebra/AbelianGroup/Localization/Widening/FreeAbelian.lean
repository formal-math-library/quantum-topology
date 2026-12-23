import Canon.Algebra.AbelianGroup.Localization
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace FreeAbelianAgreement

/-- `ℤ₊{L} = L →₀ ℕ`: every element `x` is the finite formal sum `∑ₗ nₗ • {l}` of the generators
`{l} = Finsupp.single l 1`, with one and only one coefficient function `n : L →₀ ℕ`; and
`L →₀ ℕ` is the free commutative monoid on these generators: a map `f : L → M` into a
commutative monoid extends to exactly one additive map `g` with `g {l} = f l`.

See more: Fock–Goncharov, Cluster ensembles, quantization and the dilogarithm, §4, unnumbered
(Background), pdf p. 39.
Catalogue: qt-con-free-abelian-monoid-z-l-and-free-abelian-group-z-l-on-a-set. -/
theorem finsupp_nat_agreement {L M : Type*} [AddCommMonoid M] (f : L → M) :
    (∀ x : L →₀ ℕ, ∃! n : L →₀ ℕ, (n.sum fun l k => k • Finsupp.single l 1) = x) ∧
      ∃! g : (L →₀ ℕ) →+ M, ∀ l, g (Finsupp.single l 1) = f l := by
  have hsum : ∀ n : L →₀ ℕ, (n.sum fun l k => k • Finsupp.single l 1) = n := fun n => by
    simp only [Finsupp.smul_single_one]
    exact Finsupp.sum_single n
  refine ⟨fun x => ⟨x, hsum x, fun n hn => (hsum n).symm.trans hn⟩, ?_⟩
  refine ⟨Finsupp.liftAddHom fun l => multiplesHom M (f l), fun l => by simp, ?_⟩
  intro g hg
  refine Finsupp.addHom_ext' fun l => AddMonoidHom.ext_nat ?_
  simp [hg]

/-- For a one-element set `L = {l}`, `ℤ₊{L}` is the additive monoid `ℕ`, the generator
`{l}` going to `1`.

See more: Fock–Goncharov, Cluster ensembles, quantization and the dilogarithm, §4, unnumbered
(Background), pdf p. 39.
Catalogue: qt-con-free-abelian-monoid-z-l-and-free-abelian-group-z-l-on-a-set. -/
theorem finsupp_nat_unique_test {L : Type*} [Unique L] :
    ∃ e : (L →₀ ℕ) ≃+ ℕ, e (Finsupp.single default 1) = 1 :=
  ⟨Finsupp.uniqueAddEquiv default, by simp⟩

/-- The coefficients of `ℤ₊{L}` are `≥ 0`: no generator `{l}` has a negative, so `L →₀ ℕ` is not
the free abelian group (a reading of `ℤ₊{L}` as `ℤ{L}` fails here).

See more: Fock–Goncharov, Cluster ensembles, quantization and the dilogarithm, §4, unnumbered
(Background), pdf p. 39.
Catalogue: qt-con-free-abelian-monoid-z-l-and-free-abelian-group-z-l-on-a-set. -/
theorem finsupp_nat_single_not_neg {L : Type*} (l : L) :
    ¬ ∃ x : L →₀ ℕ, x + Finsupp.single l 1 = 0 := by
  rintro ⟨x, hx⟩
  have h := DFunLike.congr_fun hx l
  simp at h

/-- `ℤ{L} = FreeAbelianGroup L`: there is exactly one additive isomorphism
`FreeAbelianGroup L ≃+ (L →₀ ℤ)` sending each generator `{l} = FreeAbelianGroup.of l` to
`Finsupp.single l 1`; every element is a finite formal sum `∑ₗ nₗ • {l}` with one and only one
coefficient function `n : L →₀ ℤ`; and `FreeAbelianGroup L` is the free abelian group on these
generators: a map `f : L → G` into an abelian group extends to exactly one additive map.

See more: Fock–Goncharov, Cluster ensembles, quantization and the dilogarithm, §4, unnumbered
(Background), pdf p. 39.
Catalogue: qt-con-free-abelian-monoid-z-l-and-free-abelian-group-z-l-on-a-set. -/
theorem freeAbelianGroup_agreement {L G : Type*} [AddCommGroup G] (f : L → G) :
    (∃! e : FreeAbelianGroup L ≃+ (L →₀ ℤ),
        ∀ l, e (FreeAbelianGroup.of l) = Finsupp.single l 1) ∧
      (∀ x : FreeAbelianGroup L,
        ∃! n : L →₀ ℤ, (n.sum fun l k => k • FreeAbelianGroup.of l) = x) ∧
      ∃! g : FreeAbelianGroup L →+ G, ∀ l, g (FreeAbelianGroup.of l) = f l := by
  have hsum : ∀ n : L →₀ ℤ,
      (n.sum fun l k => k • FreeAbelianGroup.of l) = Finsupp.toFreeAbelianGroup n := fun n => by
    simp only [Finsupp.toFreeAbelianGroup, Finsupp.liftAddHom_apply]
    rfl
  refine ⟨⟨FreeAbelianGroup.equivFinsupp L, fun l => by simp, fun e he => ?_⟩,
    fun x => ⟨FreeAbelianGroup.toFinsupp x, ?_, fun n hn => ?_⟩,
    ⟨FreeAbelianGroup.lift f, FreeAbelianGroup.lift_apply_of f, fun g hg => ?_⟩⟩
  · have h := FreeAbelianGroup.lift_ext e.toAddMonoidHom
      (FreeAbelianGroup.equivFinsupp L).toAddMonoidHom fun l => by simp [he]
    exact AddEquiv.ext fun x => DFunLike.congr_fun h x
  · dsimp only
    rw [hsum, Finsupp.toFreeAbelianGroup_toFinsupp]
  · dsimp only at hn
    rw [hsum] at hn
    rw [← hn, FreeAbelianGroup.toFinsupp_toFreeAbelianGroup]
  · exact FreeAbelianGroup.lift_ext _ _ fun l => by rw [hg, FreeAbelianGroup.lift_apply_of]

/-- For a one-element set `L = {l}`, `ℤ{L}` is the additive group `ℤ`, the generator
`{l}` going to `1`.

See more: Fock–Goncharov, Cluster ensembles, quantization and the dilogarithm, §4, unnumbered
(Background), pdf p. 39.
Catalogue: qt-con-free-abelian-monoid-z-l-and-free-abelian-group-z-l-on-a-set. -/
theorem freeAbelianGroup_unique_test {L : Type*} [Unique L] :
    ∃ e : FreeAbelianGroup L ≃+ ℤ, e (FreeAbelianGroup.of default) = 1 := by
  obtain ⟨⟨e, he, -⟩, -⟩ := freeAbelianGroup_agreement (L := L) (G := ℤ) fun _ => 0
  exact ⟨e.trans (Finsupp.uniqueAddEquiv default), by simp [he]⟩

/-- `ℤ₊{L}` embeds in `ℤ{L}` (image not characterised here): the additive map
`L →₀ ℕ → FreeAbelianGroup L` sending each generator to the generator is injective.

See more: Fock–Goncharov, Cluster ensembles, quantization and the dilogarithm, §4, unnumbered
(Background), pdf p. 39.
Catalogue: qt-con-free-abelian-monoid-z-l-and-free-abelian-group-z-l-on-a-set. -/
theorem finsupp_nat_embeds (L : Type*) :
    ∃ ι : (L →₀ ℕ) →+ FreeAbelianGroup L,
      Function.Injective ι ∧ ∀ l, ι (Finsupp.single l 1) = FreeAbelianGroup.of l := by
  refine ⟨(FreeAbelianGroup.equivFinsupp L).symm.toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)), fun x y hxy => ?_, fun l => ?_⟩
  · have h := (FreeAbelianGroup.equivFinsupp L).symm.injective hxy
    ext l
    simpa using DFunLike.congr_fun h l
  · simp

end FreeAbelianAgreement
