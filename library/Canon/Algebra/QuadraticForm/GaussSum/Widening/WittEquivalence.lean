import Canon.Algebra.QuadraticForm.GaussSum.Widening.OrthogonalCount
import Mathlib.Algebra.Field.ZMod


universe u v

namespace GaussSumWitt

open QuadraticMap

variable {k : Type v} [Field k]

theorem le_orthogonal_of_isotropic {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) {H : Submodule ℤ G} (hH : ∀ x ∈ H, Q x = 0) :
    H ≤ Q.orthogonal H := fun x hx y hy => by
  rw [polarBilin_apply_apply, polar, hH _ (H.add_mem hy hx), hH y hy, hH x hx, sub_zero,
    sub_zero]

theorem inf_orthogonal_le_of_maximal {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) {H₁ H₂ : Submodule ℤ G}
    (h₁ : Maximal (fun K : Submodule ℤ G => ∀ x ∈ K, Q x = 0) H₁)
    (h₂ : ∀ x ∈ H₂, Q x = 0) : H₂ ⊓ Q.orthogonal H₁ ≤ H₁ := by
  have hiso : ∀ x ∈ H₁ ⊔ (H₂ ⊓ Q.orthogonal H₁), Q x = 0 := by
    intro x hx
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    have hac : QuadraticMap.polar Q a c = 0 := by
      rw [← polarBilin_apply_apply]; exact hc.2 a ha
    rw [QuadraticMap.map_add Q, h₁.1 a ha, h₂ c hc.1, hac, add_zero, add_zero]
  exact le_trans le_sup_right (h₁.2 hiso le_sup_left)

theorem sup_orthogonal_inf_eq (G : MetricGroup.{u} kˣ) {H₁ H₂ : Submodule ℤ G.carrier}
    (h₁ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H₁)
    (h₂ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H₂) :
    H₁ ⊔ (G.form.orthogonal H₁ ⊓ G.form.orthogonal H₂) = G.form.orthogonal H₁ := by
  have hle : H₁ ≤ G.form.orthogonal H₁ := le_orthogonal_of_isotropic G.form h₁.1
  have hperp : G.form.orthogonal (H₁ ⊔ (G.form.orthogonal H₁ ⊓ G.form.orthogonal H₂)) = H₁ := by
    rw [orthogonal_sup, ← orthogonal_sup G.form H₁ H₂, orthogonal_orthogonal, inf_comm,
      sup_inf_assoc_of_le H₂ hle]
    exact sup_eq_left.mpr (inf_orthogonal_le_of_maximal G.form h₁ h₂.1)
  have h := congrArg G.form.orthogonal hperp
  rwa [orthogonal_orthogonal] at h

noncomputable def toSubquotient (G : MetricGroup.{u} kˣ) (H X : Submodule ℤ G.carrier)
    (hX : X ≤ H.orthogonalBilin G.form.polarBilin) :
    X →ₗ[ℤ] (H.orthogonalBilin G.form.polarBilin ⧸
      H.comap (H.orthogonalBilin G.form.polarBilin).subtype) :=
  (H.comap (H.orthogonalBilin G.form.polarBilin).subtype).mkQ ∘ₗ Submodule.inclusion hX

theorem ker_toSubquotient (G : MetricGroup.{u} kˣ) (H X : Submodule ℤ G.carrier)
    (hX : X ≤ H.orthogonalBilin G.form.polarBilin) :
    LinearMap.ker (toSubquotient G H X hX) = H.comap X.subtype := by
  ext x
  rw [LinearMap.mem_ker, toSubquotient, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

theorem toSubquotient_surjective (G : MetricGroup.{u} kˣ) (H X : Submodule ℤ G.carrier)
    (hX : X ≤ H.orthogonalBilin G.form.polarBilin) (hsup : H ⊔ X = G.form.orthogonal H) :
    Function.Surjective (toSubquotient G H X hX) := by
  intro p
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ p
  have hy : (y : G.carrier) ∈ H ⊔ X := by
    rw [hsup]; exact y.2
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hy
  refine ⟨⟨c, hc⟩, ?_⟩
  rw [toSubquotient, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  show c - (y : G.carrier) ∈ H
  rw [← hac, show c - (a + c) = -a by abel]
  exact H.neg_mem ha

theorem subquotient_isometric_of_maximal (G : MetricGroup.{u} kˣ)
    {H₁ H₂ : Submodule ℤ G.carrier}
    (h₁ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H₁)
    (h₂ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H₂) :
    Nonempty ((G.subquotient H₁ h₁.1).form.IsometryEquiv (G.subquotient H₂ h₂.1).form) := by
  have hX₁ : H₁.orthogonalBilin G.form.polarBilin ⊓ H₂.orthogonalBilin G.form.polarBilin ≤
      H₁.orthogonalBilin G.form.polarBilin := fun _ hx => hx.1
  have hX₂ : H₁.orthogonalBilin G.form.polarBilin ⊓ H₂.orthogonalBilin G.form.polarBilin ≤
      H₂.orthogonalBilin G.form.polarBilin := fun _ hx => hx.2
  have s₁ := toSubquotient_surjective G H₁ _ hX₁ (sup_orthogonal_inf_eq G h₁ h₂)
  have s₂ := toSubquotient_surjective G H₂ _ hX₂
    ((congrArg (H₂ ⊔ ·) (inf_comm (H₁.orthogonalBilin G.form.polarBilin)
      (H₂.orthogonalBilin G.form.polarBilin))).trans (sup_orthogonal_inf_eq G h₂ h₁))
  have hker : LinearMap.ker (toSubquotient G H₁ _ hX₁) =
      LinearMap.ker (toSubquotient G H₂ _ hX₂) := by
    rw [ker_toSubquotient, ker_toSubquotient]
    ext x
    constructor
    · intro hx
      exact inf_orthogonal_le_of_maximal G.form h₂ h₁.1 ⟨hx, x.2.2⟩
    · intro hx
      exact inf_orthogonal_le_of_maximal G.form h₁ h₂.1 ⟨hx, x.2.1⟩
  let e := ((toSubquotient G H₁ _ hX₁).quotKerEquivOfSurjective s₁).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
      (toSubquotient G H₂ _ hX₂).quotKerEquivOfSurjective s₂)
  have he : ∀ x, e (toSubquotient G H₁ _ hX₁ x) = toSubquotient G H₂ _ hX₂ x := fun x => by
    simp only [e, LinearEquiv.trans_apply]
    rw [(LinearEquiv.symm_apply_eq _).mpr
      (LinearMap.quotKerEquivOfSurjective_apply_mk _ s₁ x).symm, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  let f : (G.form.subquotientForm H₁ h₁.1).IsometryEquiv (G.form.subquotientForm H₂ h₂.1) :=
    { e with
      map_app' := fun p => by
        obtain ⟨x, rfl⟩ := s₁ p
        have hx := congrArg (G.form.subquotientForm H₂ h₂.1) (he x)
        exact hx.trans rfl }
  exact ⟨f⟩

theorem exists_eq_subquotient (G : MetricGroup.{u} kˣ) :
    ∃ H₀ : {H : Submodule ℤ G.carrier //
        Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H},
      G.anisotropicSubquotient.toPreMetricGroup = G.subquotient H₀.1 H₀.2.1 :=
  ⟨_, rfl⟩

theorem subquotient_isometric_anisotropicSubquotient (G : MetricGroup.{u} kˣ)
    {H₁ : Submodule ℤ G.carrier}
    (h₁ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H₁) :
    Nonempty ((G.subquotient H₁ h₁.1).form.IsometryEquiv G.anisotropicSubquotient.form) := by
  obtain ⟨H₀, hH₀⟩ := exists_eq_subquotient G
  rw [hH₀]
  exact subquotient_isometric_of_maximal G h₁ H₀.2

theorem exists_isAnisotropicSubquotientOf (G : MetricGroup.{u} kˣ) :
    ∃ A : MetricGroup.{u} kˣ, A.IsAnisotropicSubquotientOf G := by
  obtain ⟨H₀, -⟩ := exists_eq_subquotient G
  exact ⟨{ toPreMetricGroup := G.subquotient H₀.1 H₀.2.1
           polarNondegenerate := subquotient_polarNondegenerate G H₀.1 H₀.2.1 },
    H₀.1, H₀.2, ⟨QuadraticMap.IsometryEquiv.refl _⟩⟩

theorem wittEquiv_iff_of_isAnisotropicSubquotientOf {G H A B : MetricGroup.{u} kˣ}
    (hA : A.IsAnisotropicSubquotientOf G) (hB : B.IsAnisotropicSubquotientOf H) :
    G.WittEquiv H ↔ Nonempty (A.form.IsometryEquiv B.form) := by
  obtain ⟨H₁, h₁, ⟨eA⟩⟩ := hA
  obtain ⟨H₂, h₂, ⟨eB⟩⟩ := hB
  obtain ⟨fA⟩ := subquotient_isometric_anisotropicSubquotient G h₁
  obtain ⟨fB⟩ := subquotient_isometric_anisotropicSubquotient H h₂
  constructor
  · rintro ⟨e⟩
    exact Nonempty.intro ((eA.trans fA).trans (e.trans (eB.trans fB).symm))
  · rintro ⟨e⟩
    exact Nonempty.intro ((eA.trans fA).symm.trans (e.trans (eB.trans fB)))

theorem wittEquiv_iff_exists {G H : MetricGroup.{u} kˣ} :
    G.WittEquiv H ↔ ∃ A B : MetricGroup.{u} kˣ, A.IsAnisotropicSubquotientOf G ∧
      B.IsAnisotropicSubquotientOf H ∧ Nonempty (A.form.IsometryEquiv B.form) := by
  obtain ⟨A, hA⟩ := exists_isAnisotropicSubquotientOf G
  obtain ⟨B, hB⟩ := exists_isAnisotropicSubquotientOf H
  constructor
  · intro h
    exact ⟨A, B, hA, hB, (wittEquiv_iff_of_isAnisotropicSubquotientOf hA hB).mp h⟩
  · rintro ⟨A', B', hA', hB', e⟩
    exact (wittEquiv_iff_of_isAnisotropicSubquotientOf hA' hB').mpr e

theorem wittEquiv_iff (G H : MetricGroup.{u} kˣ) :
    (G.WittEquiv H ↔ ∃ A B : MetricGroup.{u} kˣ, A.IsAnisotropicSubquotientOf G ∧
      B.IsAnisotropicSubquotientOf H ∧ Nonempty (A.form.IsometryEquiv B.form)) ∧
    ∀ A B : MetricGroup.{u} kˣ, A.IsAnisotropicSubquotientOf G →
      B.IsAnisotropicSubquotientOf H → (G.WittEquiv H ↔ Nonempty (A.form.IsometryEquiv B.form)) :=
  ⟨wittEquiv_iff_exists, fun _ _ hA hB => wittEquiv_iff_of_isAnisotropicSubquotientOf hA hB⟩

theorem hyperbolicPlane_neg : ∀ g : ZMod 2 × ZMod 2,
    (-1 : (ZMod 3)ˣ) ^ ((-g).1.val * (-g).2.val) = (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val) := by
  decide

theorem hyperbolicPlane_bimul : ∀ g₁ g₂ h : ZMod 2 × ZMod 2,
    (-1 : (ZMod 3)ˣ) ^ ((g₁ + g₂ + h).1.val * (g₁ + g₂ + h).2.val) /
      ((-1 : (ZMod 3)ˣ) ^ ((g₁ + g₂).1.val * (g₁ + g₂).2.val) *
        (-1 : (ZMod 3)ˣ) ^ (h.1.val * h.2.val)) =
    (-1 : (ZMod 3)ˣ) ^ ((g₁ + h).1.val * (g₁ + h).2.val) /
      ((-1 : (ZMod 3)ˣ) ^ (g₁.1.val * g₁.2.val) * (-1 : (ZMod 3)ˣ) ^ (h.1.val * h.2.val)) *
    ((-1 : (ZMod 3)ˣ) ^ ((g₂ + h).1.val * (g₂ + h).2.val) /
      ((-1 : (ZMod 3)ˣ) ^ (g₂.1.val * g₂.2.val) * (-1 : (ZMod 3)ˣ) ^ (h.1.val * h.2.val))) := by
  decide

theorem hyperbolicPlane_polar_eq_zero : ∀ x : ZMod 2 × ZMod 2,
    polar (QuadraticMap.ofMul (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
      hyperbolicPlane_neg hyperbolicPlane_bimul) x (1, 0) = 0 →
    polar (QuadraticMap.ofMul (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
      hyperbolicPlane_neg hyperbolicPlane_bimul) x (0, 1) = 0 → x = 0 := by
  decide

theorem hyperbolicPlane_isotropic : (∀ x : ZMod 2 × ZMod 2, x.2 = 0 →
    QuadraticMap.ofMul (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
      hyperbolicPlane_neg hyperbolicPlane_bimul x = 0) ∧
    (∀ x : ZMod 2 × ZMod 2, x.1 = 0 →
    QuadraticMap.ofMul (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
      hyperbolicPlane_neg hyperbolicPlane_bimul x = 0) ∧
    (∀ x : ZMod 2 × ZMod 2,
    QuadraticMap.ofMul (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
      hyperbolicPlane_neg hyperbolicPlane_bimul x = 0 →
    QuadraticMap.ofMul (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
      hyperbolicPlane_neg hyperbolicPlane_bimul (x + (1, 0)) = 0 → x.2 = 0) ∧
    (∀ x : ZMod 2 × ZMod 2,
    QuadraticMap.ofMul (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
      hyperbolicPlane_neg hyperbolicPlane_bimul x = 0 →
    QuadraticMap.ofMul (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
      hyperbolicPlane_neg hyperbolicPlane_bimul (x + (0, 1)) = 0 → x.1 = 0) := by
  decide

theorem subquotient_isometric_of_maximal_nonvacuous :
    ∃ G : MetricGroup.{0} (ZMod 3)ˣ, ∃ H₁ H₂ : Submodule ℤ G.carrier,
      ∃ h₁ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H₁,
      ∃ h₂ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) H₂,
      H₁ ≠ H₂ ∧
        Nonempty ((G.subquotient H₁ h₁.1).form.IsometryEquiv (G.subquotient H₂ h₂.1).form) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hi₁, hi₂, hm₁, hm₂⟩ := hyperbolicPlane_isotropic
  have hinj : Function.Injective (QuadraticMap.ofMul
      (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
      hyperbolicPlane_neg hyperbolicPlane_bimul).polarBilin := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h1 := LinearMap.congr_fun hx (1, 0)
    have h2 := LinearMap.congr_fun hx (0, 1)
    rw [polarBilin_apply_apply, LinearMap.zero_apply] at h1 h2
    exact hyperbolicPlane_polar_eq_zero x h1 h2
  have := finite_hom (ZMod 2 × ZMod 2) (ZMod 3)
  let G : MetricGroup.{0} (ZMod 3)ˣ :=
    { carrier := ZMod 2 × ZMod 2
      form := QuadraticMap.ofMul
        (fun g : ZMod 2 × ZMod 2 => (-1 : (ZMod 3)ˣ) ^ (g.1.val * g.2.val))
        hyperbolicPlane_neg hyperbolicPlane_bimul
      polarNondegenerate := hinj.bijective_of_nat_card_le (card_hom_le _ _) }
  have h₁ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0)
      (LinearMap.ker (LinearMap.snd ℤ (ZMod 2) (ZMod 2))) := by
    refine ⟨fun x hx => hi₁ x (LinearMap.mem_ker.mp hx), fun K hK hle x hx => ?_⟩
    have h10 : ((1, 0) : ZMod 2 × ZMod 2) ∈ K := hle (LinearMap.mem_ker.mpr rfl)
    exact LinearMap.mem_ker.mpr (hm₁ x (hK x hx) (hK _ (K.add_mem hx h10)))
  have h₂ : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0)
      (LinearMap.ker (LinearMap.fst ℤ (ZMod 2) (ZMod 2))) := by
    refine ⟨fun x hx => hi₂ x (LinearMap.mem_ker.mp hx), fun K hK hle x hx => ?_⟩
    have h01 : ((0, 1) : ZMod 2 × ZMod 2) ∈ K := hle (LinearMap.mem_ker.mpr rfl)
    exact LinearMap.mem_ker.mpr (hm₂ x (hK x hx) (hK _ (K.add_mem hx h01)))
  refine ⟨G, _, _, h₁, h₂, fun h => ?_, subquotient_isometric_of_maximal G h₁ h₂⟩
  have h10 : ((1, 0) : ZMod 2 × ZMod 2) ∈ LinearMap.ker (LinearMap.snd ℤ (ZMod 2) (ZMod 2)) :=
    LinearMap.mem_ker.mpr rfl
  rw [h] at h10
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (LinearMap.mem_ker.mp h10)

end GaussSumWitt
