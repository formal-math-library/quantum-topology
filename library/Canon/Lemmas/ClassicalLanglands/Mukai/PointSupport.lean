import Canon.Lemmas.ClassicalLanglands.Mukai.NullHomotopy
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nakayama

/-!
# Complexes with acyclic fibres away from a point

A bounded above complex of finite projective modules whose reduction modulo a maximal ideal `q` is
exact becomes exact after multiplication by some element outside `q`. Over a Jacobson ring, if
this holds for all maximal ideals but one, `m`, then powers of every element of `m` kill the
cohomology. For the derived push-forward of the Poincaré bundle this turns the vanishing of the
cohomology of non-trivial bundles in `Pic⁰` into the hypothesis of the acyclicity lemma.

## Main results

* `CochainFamily.exists_smul_mem_range_of_exact_mod`: exactness near a point of exact fibre.
* `CochainFamily.exists_pow_smul_mem_range_of_exact_mod`: torsion cohomology.
-/

universe u v

namespace CochainFamily

variable {R : Type u} [CommRing R] {C : ℤ → Type v} [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)] [∀ i, Module.Finite R (C i)] [∀ i, Module.Projective R (C i)]
  (d : ∀ i j, C i →ₗ[R] C j) (hd : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, d j k (d i j x) = 0)
  {t : ℤ} (ht : ∀ i, t < i → Subsingleton (C i))

include hd ht in
/-- If the reduction modulo the maximal ideal `q` is exact, some element outside `q` carries all
cocycles of a given degree to coboundaries. -/
theorem exists_smul_mem_range_of_exact_mod (q : Ideal R) [q.IsMaximal]
    (hex : ∀ i j k, i + 1 = j → j + 1 = k → ∀ z, d j k z ∈ q • (⊤ : Submodule R (C k)) →
      z ∈ LinearMap.range (d i j) ⊔ q • (⊤ : Submodule R (C j)))
    {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) :
    ∃ s ∉ q, ∀ z, d j k z = 0 → s • z ∈ LinearMap.range (d i j) := by
  suffices ∀ (n : ℕ) (i j k : ℤ), i + 1 = j → j + 1 = k → t - n < j →
      ∃ s ∉ q, (∀ z, d j k z = 0 → s • z ∈ LinearMap.range (d i j)) ∧
        ∃ (c : R) (π : C j →ₗ[R] C j), c ∉ q ∧ (∀ x, d j k (π x) = 0) ∧
          ∀ z, d j k z = 0 → π z = c • z by
    obtain ⟨s, hs, h, -⟩ := this (t - j + 1).toNat i j k hij hjk (by omega)
    exact ⟨s, hs, h⟩
  intro n
  induction n with
  | zero =>
    intro i j k hij hjk hj
    have := ht j (by omega)
    exact ⟨1, q.primeCompl.one_mem, fun z _ => ⟨0, Subsingleton.elim _ _⟩, 1, LinearMap.id,
      q.primeCompl.one_mem, fun x => by simp [Subsingleton.elim x 0], fun z _ => (one_smul R z).symm⟩
  | succ n ih =>
    intro i j k hij hjk hj
    obtain ⟨s, hs, hB, c, π', hc, hπ', hfix⟩ := ih j k (k + 1) hjk rfl (by omega)
    obtain ⟨l, hl⟩ := Module.projective_lifting_property (d j k).rangeRestrict
      ((s • π').codRestrict (LinearMap.range (d j k)) fun x => hB _ (hπ' x))
      (d j k).surjective_rangeRestrict
    have hl' : ∀ x, d j k (l x) = s • π' x := fun x =>
      congrArg Subtype.val (LinearMap.congr_fun hl x)
    let π : C j →ₗ[R] C j := (s * c) • LinearMap.id - l ∘ₗ d j k
    have hπ : ∀ x, d j k (π x) = 0 := fun x => by
      simp [π, hl', hfix _ (hd j k (k + 1) hjk rfl x), mul_smul]
    have hπz : ∀ z, d j k z = 0 → π z = (s * c) • z := fun z hz => by simp [π, hz]
    have hsc : s * c ∉ q := q.primeCompl.mul_mem hs hc
    -- Nakayama for the cocycles modulo coboundaries
    let M := (LinearMap.range π).map (LinearMap.range (d i j)).mkQ
    have hM : M.FG :=
      Submodule.FG.map _ (by rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map π)
    have hle : M ≤ q • M := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨u, v, hv, huv⟩ := (‹q.IsMaximal›).exists_inv hsc
      obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.1
        (hex i j k hij hjk (π x) (by rw [hπ]; exact zero_mem _))
      have h1 : (LinearMap.range (d i j)).mkQ (π (π x)) ∈ q • M := by
        rw [← hbw, map_add, map_add]
        refine Submodule.add_mem _ ?_ ?_
        · obtain ⟨e, rfl⟩ := hb
          rw [hπz _ (hd i j k hij hjk e), map_smul]
          rw [show (LinearMap.range (d i j)).mkQ (d i j e) = 0 from
            (Submodule.Quotient.mk_eq_zero _).2 ⟨e, rfl⟩, smul_zero]
          exact zero_mem _
        · have := Submodule.mem_map_of_mem (f := (LinearMap.range (d i j)).mkQ ∘ₗ π) hw
          rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_comp] at this
          exact this
      rw [hπz _ (hπ x), map_smul] at h1
      have h2 := Submodule.smul_mem _ u h1
      rw [smul_smul] at h2
      have h3 : v • (LinearMap.range (d i j)).mkQ (π x) ∈ q • M :=
        Submodule.smul_mem_smul hv ⟨π x, ⟨x, rfl⟩, rfl⟩
      have h4 := Submodule.add_mem _ h2 h3
      rwa [← add_smul, huv, one_smul] at h4
    obtain ⟨r, hr, hrM⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul q M hM hle
    have hrq : r ∉ q := fun h => (‹q.IsMaximal›).ne_top ((Ideal.eq_top_iff_one q).2
      (by simpa using q.sub_mem h hr))
    refine ⟨r * (s * c), q.primeCompl.mul_mem hrq hsc, fun z hz => ?_, s * c, π, hsc, hπ, hπz⟩
    rw [mul_smul, ← hπz z hz, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hrM _ ⟨π z, ⟨z, rfl⟩, rfl⟩

include hd ht in
/-- Over a Jacobson ring, if the reductions modulo all maximal ideals other than `m` are exact then
powers of the elements of `m` kill the cohomology. -/
theorem exists_pow_smul_mem_range_of_exact_mod [IsJacobsonRing R] (m : Ideal R) [m.IsMaximal]
    (hex : ∀ q : Ideal R, q.IsMaximal → q ≠ m → ∀ i j k, i + 1 = j → j + 1 = k →
      ∀ z, d j k z ∈ q • (⊤ : Submodule R (C k)) →
        z ∈ LinearMap.range (d i j) ⊔ q • (⊤ : Submodule R (C j)))
    {r : R} (hr : r ∈ m) {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) {z : C j}
    (hz : d j k z = 0) : ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (d i j) := by
  let A : Ideal R := (LinearMap.range (d i j)).comap (LinearMap.toSpanSingleton R (C j) z)
  suffices r ∈ A.radical from this.imp fun n hn => hn
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hAp, hp⟩
  have hjac := IsJacobsonRing.out ‹IsJacobsonRing R› hp.isRadical
  rw [← hjac, Ideal.jacobson, Submodule.mem_sInf]
  rintro q ⟨hpq, hq⟩
  by_contra hrq
  have hne : q ≠ m := fun h => hrq (h ▸ hr)
  obtain ⟨s, hs, h⟩ := exists_smul_mem_range_of_exact_mod d hd ht q (hex q hq hne) hij hjk
  exact hs (hpq (hAp (h z hz)))

end CochainFamily
