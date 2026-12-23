import Canon.Algebra.QuadraticForm.GaussSum.Widening.WittEquivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic


universe u v

namespace GaussSumWitt

open QuadraticMap

variable {k : Type v} [Field k]

theorem trivial_isHyperbolic : (MetricGroup.trivial.{u} : MetricGroup kˣ).form.IsHyperbolic :=
  show QuadraticMap.IsHyperbolic (0 : QuadraticMap ℤ PUnit.{u + 1} (Additive kˣ)) from
    ⟨⊥, fun x hx => by rw [(Submodule.mem_bot ℤ).mp hx, QuadraticMap.map_zero],
      Submodule.ext fun x => by
        rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)⟩

theorem isHyperbolic_prod_neg_subquotient (G : MetricGroup.{u} kˣ)
    (I : Submodule ℤ G.carrier) (hI : ∀ x ∈ I, G.form x = 0) :
    (G.form.prod (-(G.subquotient I hI).form)).IsHyperbolic := by
  show (G.form.prod (-(G.form.subquotientForm I hI))).IsHyperbolic
  let P := I.orthogonalBilin G.form.polarBilin
  let J := I.comap P.subtype
  let f : P →ₗ[ℤ] G.carrier × (P ⧸ J) := LinearMap.prod P.subtype J.mkQ
  have hiso : ∀ z ∈ LinearMap.range f,
      (G.form.prod (-(G.form.subquotientForm I hI))) z = 0 := by
    rintro _ ⟨x, rfl⟩
    show G.form x + -(G.form.subquotientForm I hI) (J.mkQ x) = 0
    exact add_neg_cancel _
  refine ⟨LinearMap.range f, hiso, le_antisymm ?_ (le_orthogonal_of_isotropic _ hiso)⟩
  rintro ⟨g, a⟩ hz
  obtain ⟨y, rfl⟩ := J.mkQ_surjective a
  have hperp : g - (y : G.carrier) ∈ G.form.orthogonal (G.form.orthogonal I) := by
    intro x (hx : x ∈ P)
    have h : (G.form.prod (-(G.form.subquotientForm I hI))).polarBilin (f ⟨x, hx⟩)
        (g, J.mkQ y) = 0 := hz (f ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩
    have hq := subquotientForm_polarBilin G.form I hI ⟨x, hx⟩ y
    rw [polarBilin_apply_apply, polarBilin_apply_apply] at hq
    rw [polarBilin_apply_apply, polar_prod] at h
    change polar G.form x g + polar (-(G.form.subquotientForm I hI))
      (Submodule.Quotient.mk ⟨x, hx⟩) (Submodule.Quotient.mk y) = 0 at h
    rw [FunLike.coe_neg, polar_neg, hq, ← sub_eq_add_neg, ← polar_sub_right] at h
    rw [polarBilin_apply_apply]
    exact h
  rw [orthogonal_orthogonal] at hperp
  have hg : g ∈ P := by
    have h := P.add_mem y.2 (le_orthogonal_of_isotropic G.form hI hperp)
    rwa [add_sub_cancel] at h
  refine ⟨⟨g, hg⟩, Prod.ext rfl ?_⟩
  show J.mkQ ⟨g, hg⟩ = J.mkQ y
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact hperp

theorem stableEquiv_subquotient (G : MetricGroup.{u} kˣ) (I : Submodule ℤ G.carrier)
    (hI : ∀ x ∈ I, G.form x = 0) :
    G.StableEquiv { toPreMetricGroup := G.subquotient I hI
                    polarNondegenerate := subquotient_polarNondegenerate G I hI } := by
  let A : MetricGroup.{u} kˣ :=
    { toPreMetricGroup := G.subquotient I hI
      polarNondegenerate := subquotient_polarNondegenerate G I hI }
  have h0 : Quotient.mk (MetricGroup.stableSetoid.{u} kˣ) (G.prod A.neg) =
      Quotient.mk (MetricGroup.stableSetoid.{u} kˣ) MetricGroup.trivial :=
    Quotient.sound (show MetricGroup.StableEquiv (G.prod A.neg) MetricGroup.trivial from
      ⟨MetricGroup.trivial, _, trivial_isHyperbolic,
        isHyperbolic_prod_neg_subquotient G I hI,
        ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩⟩)
  have hsub : ∀ a b : WittGroup.{u} kˣ, a + -b = 0 → a = b := fun _ _ h => add_neg_eq_zero.mp h
  exact Quotient.exact (s := MetricGroup.stableSetoid.{u} kˣ)
    (hsub (Quotient.mk _ G) (Quotient.mk _ A) h0)

theorem stableEquiv_of_wittEquiv {G H : MetricGroup.{u} kˣ} (h : G.WittEquiv H) :
    G.StableEquiv H := by
  obtain ⟨e⟩ := h
  obtain ⟨I, hGI⟩ := exists_eq_subquotient G
  obtain ⟨J, hHJ⟩ := exists_eq_subquotient H
  rw [hGI, hHJ] at e
  have s := (MetricGroup.stableSetoid.{u} kˣ).iseqv
  exact s.trans (stableEquiv_subquotient G I.1 I.2.1)
    (s.trans ⟨MetricGroup.trivial, MetricGroup.trivial, trivial_isHyperbolic,
      trivial_isHyperbolic, ⟨e.prod (QuadraticMap.IsometryEquiv.refl _)⟩⟩
      (s.symm (stableEquiv_subquotient H J.1 J.2.1)))

theorem isHyperbolic_prod {G₁ G₂ : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
    {Q₁ : QuadraticMap ℤ G₁ (Additive kˣ)} {Q₂ : QuadraticMap ℤ G₂ (Additive kˣ)}
    (h₁ : Q₁.IsHyperbolic) (h₂ : Q₂.IsHyperbolic) : (Q₁.prod Q₂).IsHyperbolic := by
  obtain ⟨L₁, hL₁, hL₁'⟩ := h₁
  obtain ⟨L₂, hL₂, hL₂'⟩ := h₂
  refine ⟨L₁.prod L₂, fun x hx => ?_, le_antisymm ?_ ?_⟩
  · rw [prod_apply, hL₁ _ hx.1, hL₂ _ hx.2, add_zero]
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [← hL₁']
      intro n hn
      have h := hx (n, 0) ⟨hn, zero_mem _⟩
      rwa [polarBilin_apply_apply, polar_prod, polar_zero_left, add_zero,
        ← polarBilin_apply_apply] at h
    · rw [← hL₂']
      intro n hn
      have h := hx (0, n) ⟨zero_mem _, hn⟩
      rwa [polarBilin_apply_apply, polar_prod, polar_zero_left, zero_add,
        ← polarBilin_apply_apply] at h
  · intro x hx n hn
    have h₁ : x.1 ∈ Q₁.orthogonal L₁ := hL₁'.symm ▸ hx.1
    have h₂ : x.2 ∈ Q₂.orthogonal L₂ := hL₂'.symm ▸ hx.2
    rw [polarBilin_apply_apply, polar_prod, ← polarBilin_apply_apply,
      ← polarBilin_apply_apply, h₁ _ hn.1, h₂ _ hn.2, add_zero]

theorem isHyperbolic_of_isometryEquiv {G₁ G₂ : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
    {Q₁ : QuadraticMap ℤ G₁ (Additive kˣ)} {Q₂ : QuadraticMap ℤ G₂ (Additive kˣ)}
    (e : Q₁.IsometryEquiv Q₂) (h : Q₂.IsHyperbolic) : Q₁.IsHyperbolic := by
  obtain ⟨L, hiso, hL⟩ := h
  let φ := e.toLinearEquiv
  have hφ : ∀ x, Q₂ (φ x) = Q₁ x := e.map_app
  have hpolar : ∀ x y, polar Q₁ x y = polar Q₂ (φ x) (φ y) := fun x y => by
    rw [polar, polar, ← map_add, hφ, hφ, hφ]
  refine ⟨L.comap (φ : G₁ →ₗ[ℤ] G₂), fun x hx => ?_, ?_⟩
  · rw [← hφ]
    exact hiso _ hx
  · ext y
    show y ∈ Q₁.orthogonal (L.comap (φ : G₁ →ₗ[ℤ] G₂)) ↔ φ y ∈ L
    rw [show φ y ∈ L ↔ φ y ∈ Q₂.orthogonal L by rw [hL]]
    constructor
    · intro hy m hm
      have h1 : Q₁.polarBilin (φ.symm m) y = 0 :=
        hy (φ.symm m) (show φ (φ.symm m) ∈ L by rwa [φ.apply_symm_apply])
      rw [polarBilin_apply_apply, hpolar, φ.apply_symm_apply] at h1
      show Q₂.polarBilin m (φ y) = 0
      rw [polarBilin_apply_apply]
      exact h1
    · intro hy n hn
      have h1 : Q₂.polarBilin (φ n) (φ y) = 0 := hy (φ n) hn
      show Q₁.polarBilin n y = 0
      rw [polarBilin_apply_apply, hpolar, ← polarBilin_apply_apply]
      exact h1

theorem subquotientForm_anisotropic_of_maximal (G : MetricGroup.{u} kˣ)
    {H₀ : Submodule ℤ G.carrier}
    (h₀ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H₀) :
    (G.form.subquotientForm H₀ h₀.1).Anisotropic := by
  intro p hp
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ p
  have hx : G.form x = 0 := hp
  have hiso : ∀ z ∈ H₀ ⊔ Submodule.span ℤ {(x : G.carrier)}, G.form z = 0 := by
    intro z hz
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.mp hc
    have hb : G.form.polarBilin a x = 0 := x.2 a ha
    rw [polarBilin_apply_apply] at hb
    have hac : QuadraticMap.polar G.form a (n • (x : G.carrier)) = 0 := by
      rw [polar_smul_right, hb, smul_zero]
    rw [QuadraticMap.map_add G.form, h₀.1 a ha, QuadraticMap.map_smul, hx, smul_zero, hac,
      add_zero, add_zero]
  have hmem : (x : G.carrier) ∈ H₀ :=
    h₀.2 hiso le_sup_left (le_sup_right (a := H₀) (Submodule.mem_span_singleton_self _))
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hmem

theorem isHyperbolic_of_isHyperbolic_prod (X K : MetricGroup.{u} kˣ)
    (hK : K.form.IsHyperbolic) (h : (X.form.prod K.form).IsHyperbolic) :
    X.form.IsHyperbolic := by
  obtain ⟨N, hNiso, hN⟩ := hK
  obtain ⟨Λ, hΛiso, hΛ⟩ := h
  let T : Submodule ℤ (X.carrier × K.carrier) := (⊤ : Submodule ℤ X.carrier).prod N
  let Λ' := (Λ ⊓ T).map (LinearMap.fst ℤ X.carrier K.carrier)
  have hiso' : ∀ x ∈ Λ', X.form x = 0 := by
    rintro _ ⟨z, ⟨hzΛ, hzT⟩, rfl⟩
    have h1 : X.form z.1 + K.form z.2 = 0 := hΛiso z hzΛ
    rwa [hNiso z.2 (Submodule.mem_prod.mp hzT).2, add_zero] at h1
  refine ⟨Λ', hiso', le_antisymm ?_ (le_orthogonal_of_isotropic _ hiso')⟩
  intro y hy
  have h1 : ((y, 0) : X.carrier × K.carrier) ∈ (X.form.prod K.form).orthogonal (Λ ⊓ T) := by
    intro z hz
    have h2 : X.form.polarBilin z.1 y = 0 := hy z.1 ⟨z, hz, rfl⟩
    show (X.form.prod K.form).polarBilin z (y, 0) = 0
    rw [polarBilin_apply_apply, polar_prod, polar_zero_right, add_zero,
      ← polarBilin_apply_apply]
    exact h2
  have hoo : ∀ S : Submodule ℤ (X.carrier × K.carrier),
      (X.form.prod K.form).orthogonal ((X.form.prod K.form).orthogonal S) = S :=
    fun S => orthogonal_orthogonal (X.prod K) S
  have h3 : (X.form.prod K.form).orthogonal (Λ ⊓ T) =
      Λ ⊔ (X.form.prod K.form).orthogonal T := by
    have h4 : Λ ⊓ T =
        (X.form.prod K.form).orthogonal (Λ ⊔ (X.form.prod K.form).orthogonal T) := by
      rw [orthogonal_sup, hoo, hΛ]
    rw [h4, hoo]
  rw [h3] at h1
  obtain ⟨l, hl, t, ht, hlt⟩ := Submodule.mem_sup.mp h1
  have ht1 : t.1 = 0 := by
    refine X.polarNondegenerate.1 (LinearMap.ext fun x => ?_)
    have h5 : (X.form.prod K.form).polarBilin (x, 0) t = 0 :=
      ht (x, 0) (Submodule.mem_prod.mpr ⟨Submodule.mem_top, N.zero_mem⟩)
    rw [polarBilin_apply_apply, polar_prod, polar_zero_left, add_zero] at h5
    rw [map_zero, LinearMap.zero_apply, polarBilin_apply_apply, polar_comm]
    exact h5
  have ht2 : t.2 ∈ N := by
    rw [← hN]
    intro n hn
    have h5 : (X.form.prod K.form).polarBilin (0, n) t = 0 :=
      ht (0, n) (Submodule.mem_prod.mpr ⟨Submodule.mem_top, hn⟩)
    rw [polarBilin_apply_apply, polar_prod, polar_zero_left, zero_add] at h5
    show K.form.polarBilin n t.2 = 0
    rw [polarBilin_apply_apply]
    exact h5
  have hl2 : l.2 = -t.2 := eq_neg_of_add_eq_zero_left (congrArg Prod.snd hlt)
  have hl1 : l.1 = y := by
    have h6 := congrArg Prod.fst hlt
    rwa [Prod.fst_add, ht1, add_zero] at h6
  refine ⟨l, ⟨hl, Submodule.mem_prod.mpr ⟨Submodule.mem_top, ?_⟩⟩, hl1⟩
  rw [hl2]
  exact N.neg_mem ht2

theorem nonempty_isometryEquiv_of_isHyperbolic (A B : MetricGroup.{u} kˣ)
    (hA : A.form.Anisotropic) (hB : B.form.Anisotropic)
    (h : (A.form.prod (-B.form)).IsHyperbolic) : Nonempty (A.form.IsometryEquiv B.form) := by
  obtain ⟨Λ, hiso, hΛ⟩ := h
  have hcard := card_mul_card_orthogonal (A.prod B.neg) Λ
  change Nat.card Λ * Nat.card ((A.form.prod (-B.form)).orthogonal Λ) =
    Nat.card (A.carrier × B.carrier) at hcard
  rw [hΛ, Nat.card_prod] at hcard
  have hz : ∀ z : Λ, A.form (z : A.carrier × B.carrier).1 =
      B.form (z : A.carrier × B.carrier).2 := fun z => by
    have h1 : A.form (z : A.carrier × B.carrier).1 + -B.form (z : A.carrier × B.carrier).2 = 0 :=
      hiso z z.2
    exact add_neg_eq_zero.mp h1
  let f₁ : Λ →ₗ[ℤ] A.carrier := (LinearMap.fst ℤ A.carrier B.carrier).comp Λ.subtype
  let f₂ : Λ →ₗ[ℤ] B.carrier := (LinearMap.snd ℤ A.carrier B.carrier).comp Λ.subtype
  have i₁ : Function.Injective f₁ := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz0 => ?_
    have h1 : (z : A.carrier × B.carrier).1 = 0 := hz0
    have h2 : (z : A.carrier × B.carrier).2 = 0 :=
      hB _ ((hz z).symm.trans (by rw [h1, QuadraticMap.map_zero]))
    exact Subtype.ext (Prod.ext h1 h2)
  have i₂ : Function.Injective f₂ := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz0 => ?_
    have h2 : (z : A.carrier × B.carrier).2 = 0 := hz0
    have h1 : (z : A.carrier × B.carrier).1 = 0 :=
      hA _ ((hz z).trans (by rw [h2, QuadraticMap.map_zero]))
    exact Subtype.ext (Prod.ext h1 h2)
  have c₁ := Nat.card_le_card_of_injective f₁ i₁
  have c₂ := Nat.card_le_card_of_injective f₂ i₂
  have hpA : 0 < Nat.card A.carrier := Nat.card_pos
  have hpB : 0 < Nat.card B.carrier := Nat.card_pos
  have e₁ : Nat.card A.carrier ≤ Nat.card Λ := by
    have h1 : Nat.card A.carrier * Nat.card B.carrier ≤ Nat.card Λ * Nat.card B.carrier := by
      rw [← hcard]
      exact Nat.mul_le_mul_left _ c₂
    exact Nat.le_of_mul_le_mul_right h1 hpB
  have e₂ : Nat.card B.carrier ≤ Nat.card Λ := by
    have h1 : Nat.card A.carrier * Nat.card B.carrier ≤ Nat.card A.carrier * Nat.card Λ := by
      rw [← hcard]
      exact Nat.mul_le_mul_right _ c₁
    exact Nat.le_of_mul_le_mul_left h1 hpA
  let g₁ := LinearEquiv.ofBijective f₁ (i₁.bijective_of_nat_card_le e₁)
  let g₂ := LinearEquiv.ofBijective f₂ (i₂.bijective_of_nat_card_le e₂)
  exact ⟨{ toLinearEquiv := g₁.symm.trans g₂
           map_app' := fun a => by
             have h1 := hz (g₁.symm a)
             have h2 : ((g₁.symm a : Λ) : A.carrier × B.carrier).1 = a := g₁.apply_symm_apply a
             show B.form ((g₁.symm a : Λ) : A.carrier × B.carrier).2 = A.form a
             rw [← h1, h2] }⟩

theorem wittEquiv_of_stableEquiv {G H : MetricGroup.{u} kˣ} (h : G.StableEquiv H) :
    G.WittEquiv H := by
  obtain ⟨I, hGI⟩ := exists_eq_subquotient G
  obtain ⟨J, hHJ⟩ := exists_eq_subquotient H
  show Nonempty (G.anisotropicSubquotient.form.IsometryEquiv H.anisotropicSubquotient.form)
  rw [hGI, hHJ]
  let A : MetricGroup.{u} kˣ :=
    { toPreMetricGroup := G.subquotient I.1 I.2.1
      polarNondegenerate := subquotient_polarNondegenerate G I.1 I.2.1 }
  let B : MetricGroup.{u} kˣ :=
    { toPreMetricGroup := H.subquotient J.1 J.2.1
      polarNondegenerate := subquotient_polarNondegenerate H J.1 J.2.1 }
  have s := (MetricGroup.stableSetoid.{u} kˣ).iseqv
  have hAB : A.StableEquiv B := s.trans (s.symm (stableEquiv_subquotient G I.1 I.2.1))
    (s.trans h (stableEquiv_subquotient H J.1 J.2.1))
  have h0 : Quotient.mk (MetricGroup.stableSetoid.{u} kˣ) A =
      Quotient.mk (MetricGroup.stableSetoid.{u} kˣ) B := Quotient.sound hAB
  have hsub : ∀ a b : WittGroup.{u} kˣ, a = b → a + -b = 0 := fun _ _ h => add_neg_eq_zero.mpr h
  have h1 : Quotient.mk (MetricGroup.stableSetoid.{u} kˣ) (A.prod B.neg) =
      Quotient.mk (MetricGroup.stableSetoid.{u} kˣ) MetricGroup.trivial :=
    hsub (Quotient.mk _ A) (Quotient.mk _ B) h0
  obtain ⟨K, L, hK, hL, ⟨e⟩⟩ := Quotient.exact h1
  have h2 := isHyperbolic_of_isometryEquiv e (isHyperbolic_prod trivial_isHyperbolic hL)
  have h3 := isHyperbolic_of_isHyperbolic_prod (A.prod B.neg) K hK h2
  exact nonempty_isometryEquiv_of_isHyperbolic A B (subquotientForm_anisotropic_of_maximal G I.2)
    (subquotientForm_anisotropic_of_maximal H J.2) h3

theorem stableEquiv_iff_wittEquiv [IsAlgClosed k] [CharZero k] (G H : MetricGroup.{u} kˣ) :
    MetricGroup.StableEquiv G H ↔ MetricGroup.WittEquiv G H :=
  ⟨wittEquiv_of_stableEquiv, stableEquiv_of_wittEquiv⟩

end GaussSumWitt
