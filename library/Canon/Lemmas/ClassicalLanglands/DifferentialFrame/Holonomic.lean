import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Inequality
import Canon.Lemmas.RingTheory.LengthMinimalPrime
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Support

/-!
# Dimension of the characteristic variety, extensions and finite length

For a ring with a differential frame over an algebra of finite type over a field, the bound “the
characteristic variety has dimension at most `d`” does not depend on the good filtration and
passes to submodules, quotients and extensions. With a coordinate frame and `d = n` the modules
with this bound have finite length: along a strict inclusion of submodules the lengths of the
graded modules at the generic points of the characteristic variety increase strictly, by
Bernstein's inequality.
-/

noncomputable section

open MvPolynomial

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}
variable {Φ : DifferentialFrame R D n}
variable {M N L : Type*} [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]
  [AddCommGroup L] [Module D L]

namespace Filtration

/-- Every prime containing the annihilator of the graded module has a quotient of dimension at
most `d`. -/
def DimLE (G : Φ.Filtration M) (d : ℕ) : Prop :=
  ∀ P : Ideal (MvPolynomial (Fin n) R), P.IsPrime →
    Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P →
      ringKrullDim (MvPolynomial (Fin n) R ⧸ P) ≤ d

@[ext]
theorem ext {G H : Φ.Filtration M} (h : ∀ j, G.level j = H.level j) : G = H := by
  obtain ⟨lG, _, _, _, _⟩ := G
  obtain ⟨lH, _, _, _, _⟩ := H
  obtain rfl : lG = lH := funext h
  rfl

theorem comap_comap (G : Φ.Filtration M) (g : N →ₗ[D] M) (hg : Function.Injective g)
    (f : L →ₗ[D] N) (hf : Function.Injective f) :
    (G.comap g hg).comap f hf = G.comap (g ∘ₗ f) (hg.comp hf) := by
  ext j x
  simp only [mem_comap_level, LinearMap.comp_apply]

theorem annihilator_le_comap (G : Φ.Filtration M) (f : N →ₗ[D] M) (hf : Function.Injective f) :
    Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤
      Module.annihilator (MvPolynomial (Fin n) R) (G.comap f hf).Gr :=
  (G.grComap f hf).annihilator_le_of_injective (G.grComap_injective f hf)

theorem annihilator_le_map (G : Φ.Filtration M) (f : M →ₗ[D] N) (hf : Function.Surjective f) :
    Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤
      Module.annihilator (MvPolynomial (Fin n) R) (G.map f hf).Gr :=
  (G.grPush f hf).annihilator_le_of_surjective (G.grPush_surjective f hf)

theorem annihilator_mul_le (G : Φ.Filtration M) (f : N →ₗ[D] M) (hf : Function.Injective f)
    (g : M →ₗ[D] L) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Module.annihilator (MvPolynomial (Fin n) R) (G.comap f hf).Gr *
        Module.annihilator (MvPolynomial (Fin n) R) (G.map g hg).Gr ≤
      Module.annihilator (MvPolynomial (Fin n) R) G.Gr := by
  rw [Ideal.mul_le]
  intro s hs t ht
  rw [Module.mem_annihilator] at hs ht ⊢
  intro y
  obtain ⟨x, hx⟩ := (G.grComap_grPush_exact f hf g hg hfg (t • y)).1 (by rw [map_smul, ht])
  rw [mul_smul, ← hx, ← map_smul, hs, map_zero]

theorem DimLE.comap {G : Φ.Filtration M} {d : ℕ} (h : G.DimLE d) (f : N →ₗ[D] M)
    (hf : Function.Injective f) : (G.comap f hf).DimLE d :=
  fun P hP hle => h P hP ((G.annihilator_le_comap f hf).trans hle)

theorem DimLE.map {G : Φ.Filtration M} {d : ℕ} (h : G.DimLE d) (f : M →ₗ[D] N)
    (hf : Function.Surjective f) : (G.map f hf).DimLE d :=
  fun P hP hle => h P hP ((G.annihilator_le_map f hf).trans hle)

theorem IsGood.dimLE {G H : Φ.Filtration M} (hG : G.IsGood) (hH : H.IsGood) {d : ℕ}
    (h : G.DimLE d) : H.DimLE d :=
  fun P hP hle => h P hP (Ideal.le_radical.trans ((hG.radical_annihilator_eq hH).le.trans
    ((Ideal.IsPrime.radical_le_iff hP).2 hle)))

end Filtration

variable (Φ) in
/-- A finitely generated module whose characteristic variety has dimension at most `d`. -/
def HasCharDimLE (M : Type*) [AddCommGroup M] [Module D M] (d : ℕ) : Prop :=
  Module.Finite D M ∧ ∀ G : Φ.Filtration M, G.IsGood → G.DimLE d

theorem hasCharDimLE_of_isGood {G : Φ.Filtration M} (hG : G.IsGood) {d : ℕ} (h : G.DimLE d) :
    Φ.HasCharDimLE M d :=
  ⟨hG.finite, fun _ hH => hG.dimLE hH h⟩

theorem HasCharDimLE.exists_isGood {d : ℕ} (h : Φ.HasCharDimLE M d) :
    ∃ G : Φ.Filtration M, G.IsGood ∧ G.DimLE d := by
  have := h.1
  obtain ⟨G, hG⟩ := DifferentialFrame.exists_isGood Φ M
  exact ⟨G, hG, h.2 G hG⟩

theorem HasCharDimLE.of_injective [IsNoetherianRing R] {d : ℕ} (h : Φ.HasCharDimLE M d)
    (f : N →ₗ[D] M) (hf : Function.Injective f) : Φ.HasCharDimLE N d := by
  obtain ⟨G, hG, hd⟩ := h.exists_isGood
  exact hasCharDimLE_of_isGood (hG.comap f hf) (hd.comap f hf)

theorem HasCharDimLE.of_surjective {d : ℕ} (h : Φ.HasCharDimLE M d) (f : M →ₗ[D] N)
    (hf : Function.Surjective f) : Φ.HasCharDimLE N d := by
  obtain ⟨G, hG, hd⟩ := h.exists_isGood
  exact hasCharDimLE_of_isGood (hG.map f hf) (hd.map f hf)

theorem HasCharDimLE.of_exact [IsNoetherianRing R] {d : ℕ} (hN : Φ.HasCharDimLE N d)
    (hL : Φ.HasCharDimLE L d) (f : N →ₗ[D] M) (hf : Function.Injective f) (g : M →ₗ[D] L)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) : Φ.HasCharDimLE M d := by
  have := hN.1
  have := hL.1
  have hrange : Module.Finite D (LinearMap.range f) :=
    Module.Finite.equiv (LinearEquiv.ofInjective f hf)
  have hquot : Module.Finite D (M ⧸ LinearMap.range f) :=
    Module.Finite.equiv ((Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.1 hfg).symm).trans
      (g.quotKerEquivOfSurjective hg)).symm
  have hM : Module.Finite D M := Module.Finite.of_submodule_quotient (LinearMap.range f)
  obtain ⟨G, hG⟩ := DifferentialFrame.exists_isGood Φ M
  refine hasCharDimLE_of_isGood hG fun P hP hle => ?_
  rcases hP.mul_le.1 ((G.annihilator_mul_le f hf g hg hfg).trans hle) with h | h
  · exact hN.2 _ (hG.comap f hf) P hP h
  · exact hL.2 _ (hG.map g hg) P hP h

variable {k : Type*} [Field k] [CharZero k] [Algebra k R]

omit [CharZero k] in
/-- A prime over `P` with a quotient of no smaller dimension is equal to `P`. -/
theorem eq_of_le_of_ringKrullDim_le {S : Type*} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) {d : ℕ}
    (hP : ringKrullDim (S ⧸ P) ≤ d) (hQ : (d : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Q)) : P = Q := by
  refine le_antisymm hPQ fun x hx => ?_
  by_contra hxP
  have hnzd : Ideal.Quotient.mk P x ∈ nonZeroDivisors (S ⧸ P) :=
    mem_nonZeroDivisors_of_ne_zero fun h => hxP (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hsucc := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
  have hle : ringKrullDim (S ⧸ Q) ≤ ringKrullDim ((S ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P x}) := by
    have hspan : Ideal.span {Ideal.Quotient.mk P x} = (Ideal.span {x}).map (Ideal.Quotient.mk P) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hspan]
    exact ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift _ (Ideal.Quotient.factor hPQ) fun y hy => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨w, hw, hwz⟩ := (Ideal.mem_map_iff_of_surjective _
          Ideal.Quotient.mk_surjective).1 hy
        rw [← hwz, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact (Ideal.span_singleton_le_iff_mem Q).2 hx hw)
      (Ideal.Quotient.lift_surjective_of_surjective _ _
        (Ideal.Quotient.factor_surjective hPQ))
  have h := (add_le_add_left (hQ.trans hle) 1).trans (hsucc.trans hP)
  exact absurd (Nat.cast_le.1 (show ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (d : ℕ) by exact_mod_cast h))
    (Nat.not_succ_le_self d)

namespace HasCharDimLE

/-- A module whose characteristic variety has dimension at most `n` has finite length. -/
theorem isFiniteLength [Algebra.FiniteType k R] (hΦ : Φ.IsCoordinate k)
    (h : Φ.HasCharDimLE M n) : IsFiniteLength D M := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : Algebra.FiniteType k (MvPolynomial (Fin n) R) := .trans ‹_› inferInstance
  obtain ⟨G, hG, hd⟩ := h.exists_isGood
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  set J := Module.annihilator (MvPolynomial (Fin n) R) G.Gr with hJ
  set T := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).toFinset with hTdef
  have hT : ∀ P ∈ T, P ∈ J.minimalPrimes := fun P hP => (Set.Finite.mem_toFinset _).1 hP
  let len (K : Submodule D M) (P : Ideal (MvPolynomial (Fin n) R)) : ℕ∞ :=
    if hP : P.IsPrime then Module.length (Localization.AtPrime P)
      (LocalizedModule P.primeCompl (G.comap K.subtype K.injective_subtype).Gr) else 0
  have hlen (K : Submodule D M) : ∀ P ∈ T, len K P ≠ ⊤ := by
    intro P hP
    have hPp : P.IsPrime := (hT P hP).1.1
    have : Module.Finite (MvPolynomial (Fin n) R) (G.comap K.subtype K.injective_subtype).Gr :=
      hG.comap _ _
    simp only [len, dif_pos hPp]
    exact Module.length_localizedModule_ne_top_of_mem_minimalPrimes
      (G.annihilator_le_comap _ _) (hT P hP)
  let ℓ (K : Submodule D M) : ℕ := ∑ P ∈ T, (len K P).toNat
  have hℓ : StrictMono ℓ := by
    intro K K' hK
    let f : K →ₗ[D] K' := Submodule.inclusion hK.le
    have hf : Function.Injective f := Submodule.inclusion_injective hK.le
    set G' := G.comap K'.subtype K'.injective_subtype with hG'
    have hGK : G'.comap f hf = G.comap K.subtype K.injective_subtype := by
      rw [hG', Filtration.comap_comap]
      rfl
    set g := (LinearMap.range f).mkQ with hg
    have hgs : Function.Surjective g := Submodule.mkQ_surjective _
    have hfg : Function.Exact f g := LinearMap.exact_iff.2 (Submodule.ker_mkQ _)
    have hG'good : G'.IsGood := hG.comap _ _
    have hne : Nontrivial (K' ⧸ LinearMap.range f) := by
      obtain ⟨x, hxK', hxK⟩ := SetLike.exists_of_lt hK
      refine ⟨g ⟨x, hxK'⟩, 0, fun h0 => hxK ?_⟩
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
      rw [← show (y : M) = x from congrArg Subtype.val hy]
      exact y.2
    obtain ⟨P', hP', hannP', hdimP'⟩ :=
      Φ.exists_prime_annihilator_le_dim hΦ (hG'good.map g hgs)
    have hJP' : J ≤ P' :=
      (G.annihilator_le_comap _ _).trans ((G'.annihilator_le_map g hgs).trans hannP')
    obtain ⟨P, hP, hPP'⟩ := Ideal.exists_minimalPrimes_le hJP'
    have := hP.1.1
    obtain rfl : P = P' := eq_of_le_of_ringKrullDim_le (k := k) hPP' (hd P this hP.1.2) hdimP'
    have key : ∀ Q ∈ T, (len K Q).toNat ≤ (len K' Q).toNat ∧
        (Q = P → (len K Q).toNat < (len K' Q).toNat) := by
      intro Q hQ
      have hQp : Q.IsPrime := (hT Q hQ).1.1
      have : Module.Finite (MvPolynomial (Fin n) R) (G'.map g hgs).Gr := hG'good.map g hgs
      have hadd := Module.length_eq_add_of_exact
        (LocalizedModule.map Q.primeCompl (G'.grComap f hf))
        (LocalizedModule.map Q.primeCompl (G'.grPush g hgs))
        (LocalizedModule.map_injective _ _ (G'.grComap_injective f hf))
        (LocalizedModule.map_surjective _ _ (G'.grPush_surjective g hgs))
        (LocalizedModule.map_exact _ _ _ (G'.grComap_grPush_exact f hf g hgs hfg))
      rw [hGK] at hadd
      have hK' : len K' Q = len K Q + Module.length (Localization.AtPrime Q)
          (LocalizedModule Q.primeCompl (G'.map g hgs).Gr) := by
        simp only [len, dif_pos hQp]
        exact hadd
      have hfin := hlen K' Q hQ
      have hfinK := hlen K Q hQ
      rw [hK'] at hfin ⊢
      have hfin' := (WithTop.add_ne_top.1 hfin).2
      rw [ENat.toNat_add hfinK hfin']
      refine ⟨Nat.le_add_right _ _, fun hQP => Nat.lt_add_of_pos_right ?_⟩
      subst hQP
      have hsupp : ⟨Q, hQp⟩ ∈ Module.support (MvPolynomial (Fin n) R) (G'.map g hgs).Gr :=
        Module.mem_support_iff_of_finite.2 hannP'
      have := Module.mem_support_iff.1 hsupp
      exact ENat.toNat_pos Module.length_pos.ne' hfin'
    refine Finset.sum_lt_sum (fun Q hQ => (key Q hQ).1)
      ⟨P, (Set.Finite.mem_toFinset _).2 hP, (key P ((Set.Finite.mem_toFinset _).2 hP)).2 rfl⟩
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  refine ⟨?_, ?_⟩
  · have := h.1
    exact isNoetherian_of_finite (Φ := Φ) M
  · exact StrictMono.wellFoundedLT hℓ

end HasCharDimLE

end DifferentialFrame
