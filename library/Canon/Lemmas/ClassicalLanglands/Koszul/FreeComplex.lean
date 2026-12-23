import Canon.Lemmas.ClassicalLanglands.Koszul.LeftInverse
import Canon.Lemmas.ClassicalLanglands.Koszul.Total
import Canon.Lemmas.Homology.ProjectiveSplice
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.SumMaps
import Mathlib.CategoryTheory.Abelian.Projective.Extend

/-!
# The Koszul resolution over a ring

Let commuting elements of a ring have the property that right multiplications with them have left
inverses, each of which commutes with the other multiplications.  Then the Koszul complex of these
multiplications, a complex of free modules, resolves the quotient of the ring by the left ideal of
the elements.  The maps from this complex to a module are the cochains with values in the module.

So the total complex of the elements on a complex computes the arrows from the quotient to the
translates of this complex.

## Main definitions and results

* `Koszul.pairing_deriv`: the differentials of cochains are adjoint.
* `Koszul.freeComplex`, `Koszul.exists_projectiveResolution`: the resolution.
* `Koszul.bijective_toFamily`: the maps out of it are cochains.
* `Koszul.forall_eq_zero_iff_total`: the arrows of one degree from the quotient to a complex.
* `Koszul.isTotallyExact_of_forall_eq_zero`: complexes without arrows from the quotient.
-/

noncomputable section

universe w u

open CategoryTheory CochainComplex

namespace Koszul

variable {n : ℕ} {D : Type*} [Ring D] {M : Type*} [AddCommGroup M] [Module D M]

/-- The sign of a set against its complement. -/
def complSign (t : Finset (Fin n)) : ℤ :=
  ∏ j ∈ t, (-1) ^ (j : ℕ)

theorem complSign_mul_self (t : Finset (Fin n)) : complSign t * complSign t = 1 := by
  rw [complSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem complSign_mul_koszulSign_compl {t : Finset (Fin n)} {i : Fin n} (hi : i ∉ t) :
    complSign t * koszulSign tᶜ i = complSign (insert i t) * koszulSign (insert i t) i := by
  have h : (t.filter (· < i)).card + (tᶜ.filter (· < i)).card = i := by
    rw [← Fin.card_Iio i, ← Finset.card_filter_add_card_filter_not (s := .Iio i) (· ∈ t)]
    congr 2 <;> ext <;> simp [and_comm]
  have h' : (insert i t).filter (· < i) = t.filter (· < i) := by
    rw [Finset.filter_insert, if_neg (lt_irrefl i)]
  rw [complSign, complSign, Finset.prod_insert hi, koszulSign, koszulSign, h', ← h, pow_add]
  have h2 : ((-1 : ℤ) ^ (t.filter (· < i)).card) * (-1) ^ (t.filter (· < i)).card = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-(∏ j ∈ t, (-1 : ℤ) ^ (j : ℕ)) * (-1) ^ (tᶜ.filter (· < i)).card) * h2

/-- The pairing of cochains with values in a module and in the free module. -/
def pairing (a : Finset (Fin n) → M) : (Finset (Fin n) → D) →ₗ[D] M :=
  Fintype.linearCombination D fun t => complSign t • a tᶜ

theorem pairing_apply (a : Finset (Fin n) → M) (c : Finset (Fin n) → D) :
    pairing a c = ∑ t, complSign t • c t • a tᶜ := by
  rw [pairing, Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun t _ => smul_comm _ _ _

theorem pairing_add (a b : Finset (Fin n) → M) (c : Finset (Fin n) → D) :
    pairing (a + b) c = pairing a c + pairing b c := by
  simp only [pairing_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem pairing_single (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
    pairing a (Pi.single tᶜ (1 : D)) = complSign tᶜ • a t := by
  rw [pairing, Fintype.linearCombination_apply_single, one_smul, compl_compl]

variable (w : Fin n → D)

/-- **The differentials are adjoint.** -/
theorem pairing_deriv (a : Finset (Fin n) → M) (c : Finset (Fin n) → D) :
    pairing (deriv (fun i => Module.toModuleEnd ℤ M (w i)) a) c =
      pairing a (deriv (fun i => LinearMap.toSpanSingleton D D (w i)) c) := by
  simp only [pairing_apply, deriv_apply, Finset.smul_sum, Finset.sum_smul, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨insert x.2 x.1, x.2⟩) (fun x => ⟨x.1.erase x.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · rintro ⟨t, i⟩ h
    have h : i ∉ t := by simpa using h
    simp [h]
  · rintro ⟨t, i⟩ h
    have h : i ∈ t := by simpa using h
    simp [h]
  · rintro ⟨t, i⟩ h
    have h : i ∉ t := by simpa using h
    have h' := complSign_mul_koszulSign_compl h
    simp only [Finset.erase_insert h, Finset.compl_insert]
    rw [smul_comm (c t) (koszulSign tᶜ i), smul_smul, h', ← smul_smul, smul_assoc]
    simp [smul_smul]

section Resolution

variable (D n) in
/-- The cochains with values in the free module which live on the sets that leave out `p`
elements. -/
def chains (p : ℕ) : Submodule D (Finset (Fin n) → D) :=
  Submodule.pi {t | t.card + p ≠ n} fun _ => ⊥

theorem mem_chains {p : ℕ} {c : Finset (Fin n) → D} :
    c ∈ chains n D p ↔ ∀ t : Finset (Fin n), t.card + p ≠ n → c t = 0 :=
  Iff.rfl

variable (D n) in
/-- The part of a cochain on the sets that leave out `p` elements. -/
def toChains (p : ℕ) : (Finset (Fin n) → D) →ₗ[D] chains n D p :=
  (LinearMap.pi fun t => if t.card + p = n then LinearMap.proj t else 0).codRestrict _ fun c =>
    mem_chains.2 fun t ht => by simp [ht]

theorem toChains_apply {p : ℕ} (c : Finset (Fin n) → D) (t : Finset (Fin n)) :
    (toChains n D p c : Finset (Fin n) → D) t = if t.card + p = n then c t else 0 := by
  change (if t.card + p = n then LinearMap.proj t else 0 : (Finset (Fin n) → D) →ₗ[D] D) c = _
  split_ifs <;> rfl

theorem toChains_coe {p : ℕ} (c : chains n D p) : toChains n D p c = c :=
  Subtype.ext (funext fun t => by
    rw [toChains_apply, ite_eq_left_iff]
    exact fun h => (mem_chains.1 c.2 t h).symm)

instance (p : ℕ) : Module.Finite D (chains n D p) :=
  .of_surjective (toChains n D p) fun c => ⟨c, toChains_coe c⟩

instance (p : ℕ) : Module.Projective D (chains n D p) :=
  .of_split (chains n D p).subtype (toChains n D p) (LinearMap.ext toChains_coe)

/-- The differential of the cochains with values in the free module. -/
abbrev freeDeriv : Module.End D (Finset (Fin n) → D) :=
  deriv fun i => LinearMap.toSpanSingleton D D (w i)

theorem freeDeriv_toChains {p : ℕ} (c : Finset (Fin n) → D) :
    freeDeriv w (toChains n D (p + 1) c) = toChains n D p (freeDeriv w c) := by
  funext t
  rw [toChains_apply, deriv_apply, deriv_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.card_erase_add_one hi
    rw [toChains_apply, if_pos (by omega)]
  · refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.card_erase_add_one hi
    rw [toChains_apply, if_neg (by omega), map_zero, smul_zero]

variable {A : Type u} [Ring A] (v : Fin n → A) (hv : ∀ i j, Commute (v i) (v j))

include hv in
theorem freeDeriv_freeDeriv (c : Finset (Fin n) → A) : freeDeriv v (freeDeriv v c) = 0 :=
  deriv_deriv (fun i j => LinearMap.ext fun x => by
    simp [Module.End.mul_apply, mul_assoc, (hv i j).eq]) c

/-- The differential of the complex. -/
def chainsD (p : ℕ) : ModuleCat.of A (chains n A (p + 1)) ⟶ ModuleCat.of A (chains n A p) :=
  ModuleCat.ofHom ((toChains n A p ∘ₗ freeDeriv v) ∘ₗ (chains n A (p + 1)).subtype)

theorem chainsD_apply {p : ℕ} (c : chains n A (p + 1)) :
    ((chainsD v p).hom c : Finset (Fin n) → A) = freeDeriv v c := by
  change (toChains n A p (freeDeriv v c) : Finset (Fin n) → A) = _
  rw [← freeDeriv_toChains, toChains_coe]

/-- The Koszul complex of right multiplications with commuting elements, as a chain complex of free
modules. -/
def freeComplex : ChainComplex (ModuleCat.{u} A) ℕ :=
  .of (fun p => ModuleCat.of A (chains n A p)) (chainsD v) fun p =>
    ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (by
      refine (chainsD_apply v ((chainsD v (p + 1)).hom c)).trans ?_
      rw [chainsD_apply, freeDeriv_freeDeriv v hv]
      rfl))

theorem freeComplex_d (p : ℕ) : (freeComplex v hv).d (p + 1) p = chainsD v p :=
  ChainComplex.of_d (fun p => ModuleCat.of A (chains n A p)) (chainsD v) p

section Total

variable {K : ModuleCat.{u} A} (s : K ⟶ K)

open SatakeTheory.CoarseFunctor.Spencer

/-- The maps from the terms of the complex that a cochain gives. -/
def toFamily (a : Finset (Fin n) → K) (p : ℕ) : (freeComplex v hv).X p ⟶ K :=
  ModuleCat.ofHom (pairing a ∘ₗ (chains n A p).subtype)

theorem toFamily_apply (a : Finset (Fin n) → K) {p : ℕ} (c : chains n A p) :
    (toFamily v hv a p).hom c = pairing a c.1 :=
  rfl

theorem toFamily_zero : toFamily v hv (0 : Finset (Fin n) → K) = 0 :=
  funext fun p => ModuleCat.hom_ext (LinearMap.ext fun (c : chains n A p) =>
    (toFamily_apply v hv 0 c).trans ((pairing_apply 0 c.1).trans (by simp; rfl)))

/-- The total differentials agree. -/
theorem familyDiff_toFamily (a : Finset (Fin n) → K) :
    familyDiff (freeComplex v hv) s (toFamily v hv a) =
      toFamily v hv (total s.hom.toAddMonoidHom.toIntLinearMap
        (fun i => Module.toModuleEnd ℤ K (v i)) a) := by
  funext p
  have h0 (c : chains n A p) : pairing (fun t => (-1 : ℤ) ^ t.card • s.hom (a t)) c.1 =
      (-1 : ℤ) ^ p • s.hom (pairing a c.1) := by
    simp only [pairing_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.card + p = n
    · have h1 : tᶜ.card = p := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      rw [h1, map_zsmul, map_smul, smul_comm (c.1 t), smul_comm (complSign t)]
    · rw [mem_chains.1 c.2 t ht, zero_smul, zero_smul, map_zsmul, map_zero, smul_zero, smul_zero]
  refine ModuleCat.hom_ext (LinearMap.ext fun (c : chains n A p) => ?_)
  have h1 : toFamily v hv (total s.hom.toAddMonoidHom.toIntLinearMap
      (fun i => Module.toModuleEnd ℤ K (v i)) a) p c =
        pairing a (freeDeriv v c) + (-1 : ℤ) ^ p • s.hom (pairing a c.1) := by
    rw [← h0, ← pairing_deriv, ← pairing_add]
    exact congrArg (fun b => pairing b c.1) (funext fun t => total_apply _ _ _ _)
  refine Eq.trans ?_ h1.symm
  rcases p with _ | p
  · have h2 : freeDeriv v c.1 = 0 := funext fun t => by
      rw [deriv_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      have h3 := Finset.card_erase_add_one hi
      have h4 := t.card_le_univ
      rw [Fintype.card_fin] at h4
      rw [mem_chains.1 c.2 _ (by omega), map_zero, smul_zero]
    rw [familyDiff_zero, h2, map_zero, zero_add, pow_zero, one_smul]
    rfl
  · rw [familyDiff_succ, freeComplex_d, ← chainsD_apply]
    rfl

theorem bijective_toFamily : Function.Bijective (toFamily v hv (K := K)) := by
  have hc (t : Finset (Fin n)) : tᶜ.card + t.card = n := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  constructor
  · intro a b h
    funext t
    have h1 : Pi.single tᶜ (1 : A) ∈ chains n A t.card := mem_chains.2 fun u hu =>
      Pi.single_eq_of_ne (fun h => hu (by rw [h, hc t])) _
    have h2 : pairing a (Pi.single tᶜ (1 : A)) = pairing b (Pi.single tᶜ (1 : A)) :=
      congr(($(congrFun h t.card)).hom ⟨_, h1⟩)
    rw [pairing_single, pairing_single] at h2
    simpa [smul_smul, complSign_mul_self] using congrArg (complSign tᶜ • ·) h2
  · intro f
    let F (p : ℕ) : (Finset (Fin n) → A) →ₗ[A] K :=
      (show chains n A p →ₗ[A] K from (f p).hom) ∘ₗ toChains n A p
    refine ⟨fun t => complSign tᶜ • F t.card (Pi.single tᶜ 1),
      funext fun p => ModuleCat.hom_ext (LinearMap.ext fun (c : chains n A p) => ?_)⟩
    have h1 : F p c.1 = (f p).hom c := congrArg (f p).hom (toChains_coe c)
    refine (toFamily_apply v hv _ c).trans (Eq.trans ?_ h1)
    conv_rhs => rw [← Finset.univ_sum_single c.1, map_sum]
    rw [pairing_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [compl_compl, smul_comm (c.1 t), smul_smul, complSign_mul_self, one_smul]
    by_cases ht : t.card + p = n
    · have h2 := hc t
      rw [show tᶜ.card = p by omega, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    · rw [mem_chains.1 c.2 t ht, zero_smul, Pi.single_zero, map_zero]

open SatakeTheory.CoarseFunctor.Detect in
/-- Cochains of one degree give the families of this degree. -/
theorem toFamily_mem_range_iff {K : CochainComplex (ModuleCat.{u} A) ℤ} {m : ℤ}
    {a : Finset (Fin n) → sumObj K} :
    toFamily v hv a ∈ Set.range (ofCochain (freeComplex v hv) K m) ↔
      ∀ t, a t ∈ LinearMap.range (sumι K (m - t.card)).hom := by
  rw [mem_range_ofCochain]
  constructor
  · intro h t
    have h1 : Pi.single tᶜ (1 : A) ∈ chains n A t.card := mem_chains.2 fun u hu =>
      Pi.single_eq_of_ne (fun h => hu (by rw [h, Finset.card_compl_add_card, Fintype.card_fin])) _
    have h2 : pairing a (Pi.single tᶜ (1 : A)) ∈ LinearMap.range (sumι K (m - t.card)).hom :=
      h t.card (⟨_, h1⟩ : chains n A t.card)
    rw [pairing_single] at h2
    simpa [smul_smul, complSign_mul_self] using zsmul_mem h2 (complSign tᶜ)
  · intro h p (c : chains n A p)
    rw [toFamily_apply, pairing_apply]
    refine sum_mem fun t _ => zsmul_mem ?_ _
    by_cases ht : t.card + p = n
    · have h1 : tᶜ.card = p := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      exact Submodule.smul_mem _ _ (h1 ▸ h tᶜ)
    · rw [mem_chains.1 c.2 t ht, zero_smul]
      exact zero_mem _

end Total

instance (p : ℕ) : Projective ((freeComplex v hv).X p) :=
  (IsProjective.iff_projective (R := A) (chains n A p)).1 inferInstance

instance (p : ℕ) : Module.Finite A ((freeComplex v hv).X p) :=
  inferInstanceAs (Module.Finite A (chains n A p))

section Exact

variable {q : Fin n → A →+ A} (hq : ∀ i x, q i (x * v i) = x)
  (hqv : ∀ i, ∀ j ≠ i, ∀ x, q i (x * v j) = q i x * v j)

include hv hq hqv in
/-- The complex is exact in positive degrees. -/
theorem exactAt_freeComplex (p : ℕ) : (freeComplex v hv).ExactAt (p + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (p + 1 + 1) (p + 1) p (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro (c : chains n A (p + 1)) hc
  change ((freeComplex v hv).d (p + 1) p).hom c = 0 at hc
  rw [freeComplex_d] at hc
  obtain ⟨b, hb⟩ := exists_deriv_eq_of_leftInverse (a := c.1)
    (f := fun i => LinearMap.toSpanSingleton A A (v i)) (q := q)
    (fun i j => LinearMap.ext fun x => by simp [Module.End.mul_apply, mul_assoc, (hv i j).eq])
    (by simpa using hq) (by simpa using hqv)
    ((chainsD_apply v c).symm.trans (congrArg Subtype.val hc))
    (mem_chains.1 c.2 _ (by rw [Finset.card_univ, Fintype.card_fin]; omega))
  refine ⟨toChains n A (p + 1 + 1) b, ?_⟩
  change ((freeComplex v hv).d (p + 1 + 1) (p + 1)).hom _ = _
  rw [freeComplex_d]
  refine Subtype.ext ((chainsD_apply v _).trans ?_)
  rw [freeDeriv_toChains, hb, toChains_coe]

variable {E : ModuleCat.{u} A} {g : E} (hg : ∀ x : E, ∃ P : A, P • g = x)
  (hvg : ∀ i, v i • g = 0) (hP : ∀ P : A, P • g = 0 → ∃ b : Fin n → A, P = ∑ i, b i * v i)

include hq hqv hg hvg hP in
/-- **The complex resolves the quotient** of the free module by the elements. -/
theorem exists_projectiveResolution :
    ∃ P : ProjectiveResolution E, P.complex = freeComplex v hv := by
  let ε : (freeComplex v hv).X 0 ⟶ E := ModuleCat.ofHom
    ((LinearMap.toSpanSingleton A E g ∘ₗ LinearMap.proj .univ) ∘ₗ (chains n A 0).subtype)
  have hε (c : chains n A 0) : ε.hom c = c.1 .univ • g := rfl
  have : Epi ε := (ModuleCat.epi_iff_surjective _).2 fun x => by
    obtain ⟨P, hP⟩ := hg x
    refine ⟨toChains n A 0 fun _ => P, (hε _).trans ?_⟩
    rw [toChains_apply, if_pos (by simp), hP]
  have w : (freeComplex v hv).d 1 0 ≫ ε = 0 := by
    rw [freeComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (c : chains n A 1) => (hε _).trans
      ((congrArg (· • g) (congrFun (chainsD_apply v c) .univ)).trans ?_))
    rw [deriv_apply, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.toSpanSingleton_apply, smul_assoc, smul_eq_mul, mul_smul, hvg, smul_zero,
      smul_zero]
  refine ⟨.ofExact _ ε w ((ShortComplex.moduleCat_exact_iff _).2 fun (c : chains n A 0) hc => ?_)
    (exactAt_freeComplex v hv hq hqv), rfl⟩
  obtain ⟨b, hb⟩ := hP _ ((hε c).symm.trans hc)
  obtain ⟨b, hb'⟩ := exists_deriv_univ_eq (fun i => LinearMap.toSpanSingleton A A (v i)) b
  refine ⟨toChains n A 1 b, ?_⟩
  change ((freeComplex v hv).d 1 0).hom _ = _
  rw [freeComplex_d]
  refine Subtype.ext ((chainsD_apply v _).trans (funext fun t => ?_))
  rw [freeDeriv_toChains, toChains_apply]
  split_ifs with ht
  · obtain rfl : t = .univ := (Finset.card_eq_iff_eq_univ t).1 (by simpa using ht)
    exact hb'.trans hb.symm
  · exact (mem_chains.1 c.2 t ht).symm

section Arrows

open DerivedCategory SatakeTheory.CoarseFunctor.Detect SatakeTheory.CoarseFunctor.Spencer

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] {K : CochainComplex (ModuleCat.{u} A) ℤ}

include hv hq hqv hg hvg hP

/-- The complex computes the arrows from the quotient. -/
theorem forall_eq_zero_iff_freeComplex (Y : DerivedCategory (ModuleCat.{u} A)) :
    (∀ φ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj E ⟶ Y, φ = 0) ↔
      ∀ φ : Q.obj ((freeComplex v hv).extend ComplexShape.embeddingDownNat) ⟶ Y, φ = 0 := by
  obtain ⟨P, hP⟩ := exists_projectiveResolution v hv hq hqv hg hvg hP
  have : IsIso (Q.map P.π') :=
    (isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} A) _).2 inferInstance
  rw [← hP]
  exact ⟨fun h φ => (cancel_epi (inv (Q.map P.π'))).1 ((h _).trans Limits.comp_zero.symm),
    fun h φ => (cancel_epi (Q.map P.π')).1 ((h _).trans Limits.comp_zero.symm)⟩

/-- **Arrows of one degree from the quotient to a complex** vanish exactly if the total complex of
the elements is exact in this degree. -/
theorem forall_eq_zero_iff_total (m : ℤ) :
    (∀ φ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj E ⟶ (Q.obj K)⟦m⟧, φ = 0) ↔
      ∀ b : Finset (Fin n) → sumObj K, (∀ t, b t ∈ LinearMap.range (sumι K (m - t.card)).hom) →
        (∀ t, total (sumDiff K).hom.toAddMonoidHom.toIntLinearMap
          (fun i => Module.toModuleEnd ℤ (sumObj K) (v i)) b t = 0) →
        ∃ c : Finset (Fin n) → sumObj K,
          (∀ t, c t ∈ LinearMap.range (sumι K (m - 1 - t.card)).hom) ∧
          ∀ t, total (sumDiff K).hom.toAddMonoidHom.toIntLinearMap
            (fun i => Module.toModuleEnd ℤ (sumObj K) (v i)) c t = b t := by
  have hb := bijective_toFamily v hv (K := sumObj K)
  rw [forall_eq_zero_iff_freeComplex v hv hq hqv hg hvg hP,
    forall_eq_zero_iff_familyDiff (sub_add_cancel m 1)]
  simp only [← toFamily_mem_range_iff v hv, ← funext_iff, ← Pi.zero_def]
  constructor
  · rintro h b ⟨z, hz⟩ hb0
    obtain ⟨y, hy⟩ := h z (by rw [hz, familyDiff_toFamily, hb0, toFamily_zero])
    obtain ⟨c, hc⟩ := hb.2 (ofCochain _ K (m - 1) y)
    exact ⟨c, ⟨y, hc.symm⟩, hb.1 (by rw [← familyDiff_toFamily, hc, hy, hz])⟩
  · intro h z hz
    obtain ⟨b, hb'⟩ := hb.2 (ofCochain _ K m z)
    obtain ⟨c, ⟨y, hy⟩, hcb⟩ := h b ⟨z, hb'.symm⟩ (hb.1 (by
      rw [← familyDiff_toFamily, hb', hz, toFamily_zero]))
    exact ⟨y, by rw [hy, familyDiff_toFamily, hcb, hb']⟩

/-- **No arrows from the quotient to a complex**: the total complex of the elements is exact. -/
theorem isTotallyExact_of_forall_eq_zero
    (hK : ∀ (m : ℤ) (φ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj E ⟶
      (Q.obj K)⟦m⟧), φ = 0) :
    IsTotallyExact (sumDiff K).hom.toAddMonoidHom.toIntLinearMap
      (fun i => Module.toModuleEnd ℤ (sumObj K) (v i)) .univ := by
  have h1 := (familyDiff_exact_iff K (X := freeComplex v hv) (r := n) fun p hp => by
    have : Subsingleton (chains n A p) := subsingleton_of_forall_eq 0 fun c =>
      Subtype.ext (funext fun t => mem_chains.1 c.2 t (by omega))
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of A (chains n A p))).2 fun m =>
      (forall_eq_zero_iff_freeComplex v hv hq hqv hg hvg hP _).1 (hK m)
  intro a ha
  obtain ⟨f, hf⟩ := h1 (toFamily v hv a) (by
    rw [familyDiff_toFamily, show total _ _ a = 0 from funext fun t => ha t t.subset_univ,
      toFamily_zero])
  obtain ⟨c, rfl⟩ := (bijective_toFamily v hv).2 f
  exact ⟨c, fun t _ => congrFun ((bijective_toFamily v hv).1
    ((familyDiff_toFamily v hv _ c).symm.trans hf)) t⟩

end Arrows

end Exact

end Resolution

end Koszul
