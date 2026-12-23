import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.RingTheory.Artinian.Module

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

section Endomorphisms

theorem isUnit_or_isNilpotent_of_isIdempotentElem (k : Type w) [Field k] {A : Type u} [Ring A]
    [Algebra k A] [FiniteDimensional k A] (h : ∀ b : A, IsIdempotentElem b → b = 0 ∨ b = 1)
    (e : A) : IsUnit e ∨ IsNilpotent e := by
  obtain ⟨n, hn, hpos⟩ :=
    ((LinearMap.mulLeft k e).eventually_isCompl_ker_pow_range_pow.and
      (Filter.eventually_gt_atTop 0)).exists
  rw [LinearMap.pow_mulLeft] at hn
  have h1 : (1 : A) ∈ LinearMap.ker (LinearMap.mulLeft k (e ^ n)) ⊔
      LinearMap.range (LinearMap.mulLeft k (e ^ n)) := by
    rw [hn.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, ⟨c, hc⟩, hab⟩ := Submodule.mem_sup.1 h1
  have ha' : e ^ n * a = 0 := ha
  have hc' : e ^ n * c = b := hc
  have hab0 : a * b = 0 := by
    have hk : a * b ∈ LinearMap.ker (LinearMap.mulLeft k (e ^ n)) := by
      change e ^ n * (a * b) = 0
      rw [← mul_assoc, ha', zero_mul]
    have hr : a * b ∈ LinearMap.range (LinearMap.mulLeft k (e ^ n)) := by
      refine ⟨c - c * b, ?_⟩
      change e ^ n * (c - c * b) = a * b
      have : a = 1 - b := by rw [← hab]; abel
      rw [mul_sub, hc', ← mul_assoc, hc', this, sub_mul, one_mul]
    have := hn.disjoint.le_bot ⟨hk, hr⟩
    simpa using this
  have hb : IsIdempotentElem b := by
    change b * b = b
    have : b = 1 - a := by rw [← hab]; abel
    calc b * b = (1 - a) * b := by rw [← this]
      _ = b := by rw [sub_mul, one_mul, hab0, sub_zero]
  rcases h b hb with h0 | h0
  · right
    refine ⟨n, ?_⟩
    rw [h0, add_zero] at hab
    rw [← mul_one (e ^ n), ← hab, ha']
  · left
    rw [h0] at hc'
    have hinj : Function.Injective (LinearMap.mulLeft k c) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      change c * x = 0 at hx
      rw [← one_mul x, ← hc', mul_assoc, hx, mul_zero]
    obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
    change c * d = 1 at hd
    have hdn : d = e ^ n := by
      rw [← one_mul d, ← hc', mul_assoc, hd, mul_one]
    rw [hdn] at hd
    have hu : IsUnit (e ^ n) := ⟨⟨e ^ n, c, hc', hd⟩, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hr : e * (e ^ m * ↑hu.unit⁻¹) = 1 := by
      rw [← mul_assoc, ← pow_succ', IsUnit.mul_val_inv]
    have hl : ↑hu.unit⁻¹ * e ^ m * e = 1 := by
      rw [mul_assoc, ← pow_succ, IsUnit.val_inv_mul]
    have hlr : ↑hu.unit⁻¹ * e ^ m = e ^ m * ↑hu.unit⁻¹ := by
      calc ↑hu.unit⁻¹ * e ^ m = ↑hu.unit⁻¹ * e ^ m * (e * (e ^ m * ↑hu.unit⁻¹)) := by
            rw [hr, mul_one]
        _ = e ^ m * ↑hu.unit⁻¹ := by
            rw [← mul_assoc, hl, one_mul]
    exact ⟨⟨e, e ^ m * ↑hu.unit⁻¹, hr, by rw [← hlr, hl]⟩, rfl⟩

theorem isIso_of_epi_of_finiteDimensional_end (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] {P : C} [FiniteDimensional k (P ⟶ P)]
    (f : P ⟶ P) [Epi f] : IsIso f := by
  have hinj : Function.Injective (Linear.leftComp k P f) := fun g g' h => (cancel_epi f).1 h
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.1 hinj) (𝟙 P)
  have : IsSplitMono f := IsSplitMono.mk' ⟨g, hg⟩
  exact isIso_of_epi_of_isSplitMono f

theorem exists_retract_finrank_lt_of_idempotent (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] {P : C} [FiniteDimensional k (P ⟶ P)]
    (b : P ⟶ P) (hb : b ≫ b = b) (hb1 : b ≠ 𝟙 P) :
    ∃ (Q : C) (ι : Q ⟶ P) (r : P ⟶ Q), ι ≫ r = 𝟙 Q ∧ r ≫ ι = b ∧
      Module.finrank k (Q ⟶ Q) < Module.finrank k (P ⟶ P) := by
  have hz : b ≫ (𝟙 P - b) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, hb, sub_self]
  let ι := kernel.ι (𝟙 P - b)
  let r : P ⟶ kernel (𝟙 P - b) := kernel.lift _ b hz
  have hrι : r ≫ ι = b := kernel.lift_ι _ _ _
  have hιb : ι ≫ b = ι := by
    have h0 := kernel.condition (𝟙 P - b)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h0
    exact h0.symm
  have hιr : ι ≫ r = 𝟙 _ := by
    rw [← cancel_mono ι, Category.assoc, hrι, hιb, Category.id_comp]
  refine ⟨kernel (𝟙 P - b), ι, r, hιr, hrι, ?_⟩
  let L : (kernel (𝟙 P - b) ⟶ kernel (𝟙 P - b)) →ₗ[k] (P ⟶ P) :=
    Linear.leftComp k P r ∘ₗ Linear.rightComp k _ ι
  have hL : ∀ x, L x = r ≫ x ≫ ι := fun _ => rfl
  have key : ∀ z, ι ≫ (r ≫ z ≫ ι) ≫ r = z := fun z => by
    simp only [Category.assoc]
    rw [reassoc_of% hιr, hιr, Category.comp_id]
  have hinj : Function.Injective L := fun x y hxy => by
    rw [hL, hL] at hxy
    rw [← key x, hxy, key y]
  have hbr : b ≫ r = r := by
    calc b ≫ r = (r ≫ ι) ≫ r := by rw [hrι]
      _ = r := by rw [Category.assoc, hιr, Category.comp_id]
  have hne : LinearMap.range L ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx⟩ := (LinearMap.range_eq_top.1 htop) (𝟙 P - b)
    rw [hL] at hx
    have h2 : b ≫ (r ≫ x ≫ ι) = r ≫ x ≫ ι := by rw [reassoc_of% hbr]
    rw [hx, hz] at h2
    exact hb1 (sub_eq_zero.1 h2.symm).symm
  rw [← LinearMap.finrank_range_of_inj hinj]
  exact Submodule.finrank_lt hne

theorem finrank_hom_lt_of_retract (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] {P Q : C} [FiniteDimensional k (P ⟶ P)]
    (ι : Q ⟶ P) (r : P ⟶ Q) (hιr : ι ≫ r = 𝟙 Q) (hne : r ≫ ι ≠ 𝟙 P) :
    Module.finrank k (Q ⟶ P) < Module.finrank k (P ⟶ P) := by
  let L : (Q ⟶ P) →ₗ[k] (P ⟶ P) := Linear.leftComp k P r
  have hinj : Function.Injective L := fun x y hxy => by
    have := congrArg (fun z => ι ≫ z) hxy
    simpa [L, reassoc_of% hιr] using this
  have hrng : LinearMap.range L ≠ ⊤ := by
    intro htop
    obtain ⟨z, hz⟩ := (LinearMap.range_eq_top.1 htop) (𝟙 P - r ≫ ι)
    change r ≫ z = 𝟙 P - r ≫ ι at hz
    have h1 : (r ≫ ι) ≫ (r ≫ z) = r ≫ z := by
      rw [Category.assoc, reassoc_of% hιr]
    rw [hz, Preadditive.comp_sub, Category.comp_id, Category.assoc, reassoc_of% hιr,
      sub_self] at h1
    exact hne (sub_eq_zero.1 h1.symm).symm
  rw [← LinearMap.finrank_range_of_inj hinj]
  exact Submodule.finrank_lt hrng

end Endomorphisms

section Covers

theorem IsUniversalProjectiveCover.nonempty_iso (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] {P P' X : C} [FiniteDimensional k (P ⟶ P)]
    {p : P ⟶ X} {p' : P' ⟶ X} (hp : IsUniversalProjectiveCover p)
    (hp' : IsUniversalProjectiveCover p') : ∃ e : P ≅ P', e.hom ≫ p' = p := by
  obtain ⟨h, hh, hw⟩ := hp'.exists_epi_fac p hp.projective hp.epi
  obtain ⟨h', hh', -⟩ := hp.exists_epi_fac p' hp'.projective hp'.epi
  have : IsIso (h ≫ h') := isIso_of_epi_of_finiteDimensional_end k (h ≫ h')
  have : IsSplitMono h :=
    IsSplitMono.mk' ⟨h' ≫ inv (h ≫ h'), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : IsIso h := isIso_of_epi_of_isSplitMono h
  exact ⟨asIso h, hw⟩

theorem exists_isUniversalProjectiveCover_of_simple (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [IsFiniteAbelian k C] (S : C) [Simple S] :
    ∃ (P : C) (p : P ⟶ S), IsUniversalProjectiveCover p := by
  classical
  have : EnoughProjectives C := IsFiniteAbelian.enoughProjectives k
  have hex : ∃ n : ℕ, ∃ (P : C) (p : P ⟶ S), Projective P ∧ Epi p ∧
      Module.finrank k (P ⟶ P) = n :=
    ⟨_, Projective.over S, Projective.π S, inferInstance, inferInstance, rfl⟩
  obtain ⟨P, p, hP, hp, hn⟩ := Nat.find_spec hex
  have hmin : ∀ (Q : C) (q : Q ⟶ S), Projective Q → Epi q →
      Module.finrank k (P ⟶ P) ≤ Module.finrank k (Q ⟶ Q) := fun Q q hQ hq => by
    rw [hn]; exact Nat.find_min' hex ⟨Q, q, hQ, hq, rfl⟩
  have : FiniteDimensional k (P ⟶ P) := IsFiniteAbelian.finiteDimensional_hom P P
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0] at hp
    exact Simple.not_isZero S (IsZero.of_epi_zero P S)
  have hsmall : ∀ b : P ⟶ P, b ≫ b = b → b ≠ 𝟙 P → b ≫ p ≠ 0 → False := by
    intro b hb hb1 hbp
    obtain ⟨Q, ι, r, hιr, hrι, hlt⟩ := exists_retract_finrank_lt_of_idempotent k b hb hb1
    have hQ : Projective Q := Retract.projective ⟨ι, r, hιr⟩
    have hq0 : ι ≫ p ≠ 0 := fun h0 => hbp (by rw [← hrι, Category.assoc, h0, comp_zero])
    have : Epi (ι ≫ p) := epi_of_nonzero_to_simple hq0
    exact absurd (hmin Q (ι ≫ p) hQ this) (not_le.2 hlt)
  have hidem : ∀ b : P ⟶ P, b ≫ b = b → b = 0 ∨ b = 𝟙 P := by
    intro b hb'
    by_cases hb1 : b = 𝟙 P
    · exact Or.inr hb1
    by_cases hb0 : b = 0
    · exact Or.inl hb0
    exfalso
    have hc : (𝟙 P - b) ≫ (𝟙 P - b) = 𝟙 P - b := by
      simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
        Category.id_comp, hb', sub_self, sub_zero]
    have hc1 : 𝟙 P - b ≠ 𝟙 P := fun h => hb0 (by
      have := congrArg (fun z => 𝟙 P - z) h
      simpa using this)
    by_cases hbp : b ≫ p = 0
    · refine hsmall (𝟙 P - b) hc hc1 ?_
      rw [Preadditive.sub_comp, hbp, Category.id_comp, sub_zero]
      exact hp0
    · exact hsmall b hb' hb1 hbp
  refine ⟨P, p, ⟨hP, hp, fun {Q} g hQ hg => ?_⟩⟩
  let h : Q ⟶ P := Projective.factorThru g p
  have hh : h ≫ p = g := Projective.factorThru_comp g p
  let h' : P ⟶ Q := Projective.factorThru p g
  have hh' : h' ≫ g = p := Projective.factorThru_comp p g
  have : FiniteDimensional k (End P) := IsFiniteAbelian.finiteDimensional_hom P P
  have hidem' : ∀ b : End P, IsIdempotentElem b → b = 0 ∨ b = 1 := fun b hb => hidem b hb
  let e : End P := h' ≫ h
  rcases isUnit_or_isNilpotent_of_isIdempotentElem k hidem' e with hu | ⟨m, hm⟩
  · have : IsIso (h' ≫ h) := (isUnit_iff_isIso e).1 hu
    have : IsSplitEpi h := IsSplitEpi.mk' ⟨inv (h' ≫ h) ≫ h', by simp⟩
    exact ⟨h, inferInstance, hh⟩
  · exfalso
    have hpow : ∀ j : ℕ, (e ^ j) ≫ p = p := by
      intro j
      induction j with
      | zero => exact Category.id_comp p
      | succ j ih =>
        rw [pow_succ, End.mul_def, Category.assoc, ih, Category.assoc, hh, hh']
    have := hpow m
    rw [hm, zero_comp] at this
    exact hp0 this.symm

theorem IsUniversalProjectiveCover.isUnit_or_isNilpotent (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [IsFiniteAbelian k C] {P S : C} [Simple S]
    {p : P ⟶ S} (hp : IsUniversalProjectiveCover p) (e : End P) : IsUnit e ∨ IsNilpotent e := by
  have : FiniteDimensional k (P ⟶ P) := IsFiniteAbelian.finiteDimensional_hom P P
  have hp0 : p ≠ 0 := fun h0 => by
    have := hp.epi
    rw [h0] at this
    exact Simple.not_isZero S (IsZero.of_epi_zero P S)
  have hsmall : ∀ b : P ⟶ P, b ≫ b = b → b ≠ 𝟙 P → b ≫ p ≠ 0 → False := by
    intro b hb hb1 hbp
    obtain ⟨Q, ι, r, hιr, hrι, -⟩ := exists_retract_finrank_lt_of_idempotent k b hb hb1
    have : FiniteDimensional k (Q ⟶ P) := IsFiniteAbelian.finiteDimensional_hom Q P
    have := hp.projective
    have hQ : Projective Q := Retract.projective ⟨ι, r, hιr⟩
    have hq0 : ι ≫ p ≠ 0 := fun h0 => hbp (by rw [← hrι, Category.assoc, h0, comp_zero])
    have : Epi (ι ≫ p) := epi_of_nonzero_to_simple hq0
    obtain ⟨h, hh, -⟩ := hp.exists_epi_fac (ι ≫ p) hQ this
    have hle : Module.finrank k (P ⟶ P) ≤ Module.finrank k (Q ⟶ P) :=
      LinearMap.finrank_le_finrank_of_injective (f := Linear.leftComp k P h)
        fun x y hxy => (cancel_epi h).1 hxy
    exact absurd hle (not_le.2 (finrank_hom_lt_of_retract k ι r hιr (hrι ▸ hb1)))
  have hidem : ∀ b : P ⟶ P, b ≫ b = b → b = 0 ∨ b = 𝟙 P := by
    intro b hb'
    by_cases hb1 : b = 𝟙 P
    · exact Or.inr hb1
    by_cases hb0 : b = 0
    · exact Or.inl hb0
    exfalso
    have hc : (𝟙 P - b) ≫ (𝟙 P - b) = 𝟙 P - b := by
      simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
        Category.id_comp, hb', sub_self, sub_zero]
    have hc1 : 𝟙 P - b ≠ 𝟙 P := fun h => hb0 (by
      have := congrArg (fun z => 𝟙 P - z) h
      simpa using this)
    by_cases hbp : b ≫ p = 0
    · refine hsmall (𝟙 P - b) hc hc1 ?_
      rw [Preadditive.sub_comp, hbp, Category.id_comp, sub_zero]
      exact hp0
    · exact hsmall b hb' hb1 hbp
  have : FiniteDimensional k (End P) := IsFiniteAbelian.finiteDimensional_hom P P
  have hidem' : ∀ b : End P, IsIdempotentElem b → b = 0 ∨ b = 1 := fun b hb => hidem b hb
  exact isUnit_or_isNilpotent_of_isIdempotentElem k hidem' e

theorem exists_simple_mono_forall_factor_of_injective {C : Type u} [Category.{v} C] [Abelian C]
    {I : C} [Injective I] [IsArtinianObject I] (hI : ¬ IsZero I)
    (hloc : ∀ e : End I, IsUnit e ∨ IsNilpotent e) :
    ∃ (Y : C) (i : Y ⟶ I), Simple Y ∧ Mono i ∧
      ∀ (S : C) (j : S ⟶ I), Simple S → Mono j → ∃ f : S ⟶ Y, f ≫ i = j := by
  obtain ⟨Y0, hY0⟩ := exists_simple_subobject hI
  refine ⟨(Y0 : C), Y0.arrow, hY0, inferInstance, fun S j hS hj => ?_⟩
  have hi0 : Y0.arrow ≠ 0 := fun h0 => by
    have hm : Mono Y0.arrow := inferInstance
    rw [h0] at hm
    exact Simple.not_isZero (Y0 : C) (IsZero.of_mono_zero _ I)
  have hj0 : j ≠ 0 := fun h0 => by
    rw [h0] at hj
    exact Simple.not_isZero S (IsZero.of_mono_zero S I)
  let φ : (Y0 : C) ⊞ S ⟶ I := biprod.desc Y0.arrow j
  by_cases hφ : kernel.ι φ = 0
  · exfalso
    have : Mono φ := Preadditive.mono_of_kernel_zero hφ
    let g : I ⟶ I := Injective.factorThru (biprod.fst ≫ Y0.arrow) φ
    have hg : φ ≫ g = biprod.fst ≫ Y0.arrow := Injective.comp_factorThru _ _
    have hig : Y0.arrow ≫ g = Y0.arrow := by
      have := congrArg (biprod.inl ≫ ·) hg
      simpa [φ] using this
    have hjg : j ≫ g = 0 := by
      have := congrArg (biprod.inr ≫ ·) hg
      simpa [φ] using this
    rcases hloc g with hu | ⟨n, hn⟩
    · have : IsIso g := (isUnit_iff_isIso g).1 hu
      exact hj0 (by rw [← cancel_mono g, hjg, zero_comp])
    · let g' : End I := g
      have hpow : ∀ m : ℕ, Y0.arrow ≫ (g' ^ m) = Y0.arrow := by
        intro m
        induction m with
        | zero => exact Category.comp_id _
        | succ m ih => rw [pow_succ, End.mul_def, ← Category.assoc, hig, ih]
      have := hpow n
      rw [hn, comp_zero] at this
      exact hi0 this.symm
  · let κ := kernel.ι φ
    have hκφ : κ ≫ φ = 0 := kernel.condition φ
    have hac : (κ ≫ biprod.fst) ≫ Y0.arrow + (κ ≫ biprod.snd) ≫ j = 0 := by
      rw [← hκφ]
      simp only [φ, biprod.desc_eq, Preadditive.comp_add, Category.assoc]
    have hc0 : κ ≫ biprod.snd ≠ 0 := fun h0 => hφ (by
      rw [h0, zero_comp, add_zero] at hac
      have ha : κ ≫ biprod.fst = 0 := (cancel_mono Y0.arrow).1 (by rw [hac, zero_comp])
      exact biprod.hom_ext _ _ (by rw [ha, zero_comp]) (by rw [h0, zero_comp]))
    have : Epi (κ ≫ biprod.snd) := epi_of_nonzero_to_simple hc0
    have hker : kernel.ι (κ ≫ biprod.snd) ≫ (κ ≫ biprod.fst) = 0 := by
      rw [← cancel_mono Y0.arrow, zero_comp, Category.assoc, eq_neg_of_add_eq_zero_left hac,
        Preadditive.comp_neg, ← Category.assoc, kernel.condition, zero_comp, neg_zero]
    refine ⟨-Abelian.epiDesc (κ ≫ biprod.snd) (κ ≫ biprod.fst) hker, ?_⟩
    rw [← cancel_epi (κ ≫ biprod.snd), Preadditive.neg_comp, Preadditive.comp_neg,
      Abelian.comp_epiDesc_assoc, eq_neg_of_add_eq_zero_left hac, neg_neg]

end Covers

section QuasiFrobenius

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

theorem IsFiniteTensorCategory.projective_tensor_of_exactPairing [IsFiniteTensorCategory k C]
    (P X X' : C) [Projective P] [ExactPairing X' X] : Projective (X ⊗ P) := by
  let : HasLeftDual X' := (IsFiniteTensorCategory.nonempty_hasLeftDual (k := k) X').some
  have := (tensorLeftAdjunction (ᘁX') X').isLeftAdjoint
  exact (tensorLeftAdjunction X' X).map_projective P inferInstance

theorem IsFiniteTensorCategory.projective_of_exactPairing [IsFiniteTensorCategory k C]
    (P P' : C) [Projective P] [ExactPairing P' P] : Projective P' := by
  refine Projective.of_iso (λ_ P') ⟨fun {E Z} f e _ => ?_⟩
  let adj := tensorRightAdjunction P' P
  let : HasLeftDual Z := (IsFiniteTensorCategory.nonempty_hasLeftDual (k := k) Z).some
  have : Projective (Z ⊗ P) :=
    IsFiniteTensorCategory.projective_tensor_of_exactPairing k P Z (ᘁZ)
  let : HasRightDual P := (IsFiniteTensorCategory.nonempty_hasRightDual (k := k) P).some
  have := (tensorRightAdjunction P Pᘁ).isLeftAdjoint
  have : Epi (e ▷ P) := (tensorRight P).map_epi e
  obtain ⟨s, hs⟩ := Projective.factors (P := Z ⊗ P) (𝟙 (Z ⊗ P)) (e ▷ P)
  refine ⟨(adj.homEquiv _ _).symm (adj.homEquiv _ _ f ≫ s), ?_⟩
  rw [← adj.homEquiv_naturality_right_symm, Category.assoc]
  erw [hs]
  erw [Category.comp_id, Equiv.symm_apply_apply]

theorem IsFiniteTensorCategory.epi_leftAdjointMate_of_mono [IsFiniteTensorCategory k C]
    {Z Z' : C} [HasLeftDual Z] [HasLeftDual Z'] (m : Z ⟶ Z') [Mono m] : Epi (ᘁm) := by
  constructor
  intro W u v huv
  let : HasRightDual W := (IsFiniteTensorCategory.nonempty_hasRightDual (k := k) W).some
  have := (tensorLeftAdjunction W Wᘁ).isRightAdjoint
  have key : ∀ w : (ᘁZ) ⟶ W,
      (η_ (ᘁZ) Z ≫ w ▷ Z) ≫ W ◁ m = η_ (ᘁZ') Z' ≫ ((ᘁm) ≫ w) ▷ Z' := by
    intro w
    rw [Category.assoc, ← whisker_exchange, ← Category.assoc,
      ← coevaluation_comp_leftAdjointMate, Category.assoc, comp_whiskerRight]
  have h : η_ (ᘁZ) Z ≫ u ▷ Z = η_ (ᘁZ) Z ≫ v ▷ Z := by
    rw [← cancel_mono ((tensorLeft W).map m)]
    exact (key u).trans ((congrArg _ (congrArg (· ▷ Z') huv)).trans (key v).symm)
  apply_fun (tensorRightHomEquiv _ (ᘁZ) Z _).symm at h
  simpa using h

omit [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem whiskerRight_comp_tensorLeftHomEquiv_symm_of_mate {L Z Z' W : C} [HasLeftDual Z]
    [HasLeftDual Z'] (m : Z ⟶ Z') (b : L ⟶ (ᘁZ') ⊗ W) :
    m ▷ L ≫ (tensorLeftHomEquiv L (ᘁZ') Z' W).symm b =
      (tensorLeftHomEquiv L (ᘁZ) Z W).symm (b ≫ (ᘁm) ▷ W) := by
  have := leftAdjointMate_comp_evaluation m
  dsimp [tensorLeftHomEquiv]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← this, MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    comp_whiskerRight_assoc]

theorem IsFiniteTensorCategory.injective_of_projective [IsFiniteTensorCategory k C] (P : C)
    [Projective P] : Injective P := by
  let : HasLeftDual P := (IsFiniteTensorCategory.nonempty_hasLeftDual (k := k) P).some
  have hL : Projective (ᘁP) := IsFiniteTensorCategory.projective_of_exactPairing k P (ᘁP)
  refine Injective.of_iso (λ_ P) ⟨fun {Z Z'} f m _ => ?_⟩
  let : HasLeftDual Z := (IsFiniteTensorCategory.nonempty_hasLeftDual (k := k) Z).some
  let : HasLeftDual Z' := (IsFiniteTensorCategory.nonempty_hasLeftDual (k := k) Z').some
  have : Epi (ᘁm) := IsFiniteTensorCategory.epi_leftAdjointMate_of_mono k m
  let : HasRightDual (𝟙_ C) := (IsFiniteTensorCategory.nonempty_hasRightDual (k := k) _).some
  have := (tensorRightAdjunction (𝟙_ C) (𝟙_ C)ᘁ).isLeftAdjoint
  have : Epi ((ᘁm) ▷ 𝟙_ C) := (tensorRight (𝟙_ C)).map_epi (ᘁm)
  obtain ⟨b, hb⟩ := Projective.factors
    (tensorLeftHomEquiv (ᘁP) (ᘁZ) Z (𝟙_ C) ((tensorRightHomEquiv Z (ᘁP) P (𝟙_ C)).symm f))
    ((ᘁm) ▷ 𝟙_ C)
  refine ⟨tensorRightHomEquiv Z' (ᘁP) P (𝟙_ C)
    ((tensorLeftHomEquiv (ᘁP) (ᘁZ') Z' (𝟙_ C)).symm b), ?_⟩
  apply (tensorRightHomEquiv Z (ᘁP) P (𝟙_ C)).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply,
    whiskerRight_comp_tensorLeftHomEquiv_symm_of_mate, hb, Equiv.symm_apply_apply]

end QuasiFrobenius

section Invariance

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

theorem IsDistinguishedInvertibleObject.of_iso {X X' : C} (hX : IsDistinguishedInvertibleObject X)
    (e : X ≅ X') : IsDistinguishedInvertibleObject X' := by
  obtain ⟨P, p, hp, Y, hY, i, hs, hi, hsoc⟩ := hX
  exact ⟨P, p, hp, Y, @exactPairingCongrRight _ _ _ Y X' X hY e.symm, i, hs, hi, hsoc⟩

end Invariance

theorem IsDistinguishedInvertibleObject.nonempty_iso (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsFiniteTensorCategory k C] {X X' : C}
    (hX : IsDistinguishedInvertibleObject X) (hX' : IsDistinguishedInvertibleObject X') :
    Nonempty (X ≅ X') := by
  obtain ⟨P, p, hp, Y, hY, i, hYs, hi, -⟩ := hX
  obtain ⟨P', p', hp', Y', hY', i', hY's, hi', hsoc'⟩ := hX'
  have : FiniteDimensional k (P ⟶ P) := IsFiniteAbelian.finiteDimensional_hom P P
  obtain ⟨e, -⟩ := hp.nonempty_iso k hp'
  obtain ⟨f, hf⟩ := hsoc' Y (i ≫ e.hom) hYs inferInstance
  have : Mono f := by
    have : Mono (f ≫ i') := by rw [hf]; infer_instance
    exact mono_of_mono f i'
  have hf0 : f ≠ 0 := by
    intro h0
    have hm : Mono f := inferInstance
    rw [h0] at hm
    exact Simple.not_isZero Y (IsZero.of_mono_zero Y Y')
  have : IsIso f := isIso_of_mono_of_nonzero hf0
  exact ⟨rightDualIso hY (@exactPairingCongrLeft _ _ _ Y Y' X' hY' (asIso f))⟩

theorem IsDistinguishedInvertibleObject.iff_nonempty_iso (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsFiniteTensorCategory k C] {X : C}
    (hX : IsDistinguishedInvertibleObject X) (X' : C) :
    IsDistinguishedInvertibleObject X' ↔ Nonempty (X ≅ X') :=
  ⟨fun hX' => hX.nonempty_iso k hX', fun ⟨e⟩ => hX.of_iso e⟩

theorem exists_isDistinguishedInvertibleObject (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] :
    ∃ X : C, IsDistinguishedInvertibleObject X := by
  obtain ⟨P, p, hp⟩ := exists_isUniversalProjectiveCover_of_simple k (𝟙_ C)
  have := hp.projective
  have : Injective P := IsFiniteTensorCategory.injective_of_projective k P
  have : IsArtinianObject P :=
    (IsFiniteAbelian.isFiniteLengthObject (k := k) P).isArtinianObject
  have hP0 : ¬ IsZero P := fun h => by
    have hpe := hp.epi
    rw [h.eq_of_src p 0] at hpe
    exact Simple.not_isZero (𝟙_ C) (IsZero.of_epi_zero P (𝟙_ C))
  obtain ⟨Y, i, hY, hi, hsoc⟩ :=
    exists_simple_mono_forall_factor_of_injective hP0 (hp.isUnit_or_isNilpotent k)
  let : HasRightDual Y := (IsFiniteTensorCategory.nonempty_hasRightDual (k := k) Y).some
  exact ⟨Yᘁ, P, p, hp, Y, inferInstance, i, hY, hi, fun S j hS hj => hsoc S j hS hj⟩

end CategoryTheory
