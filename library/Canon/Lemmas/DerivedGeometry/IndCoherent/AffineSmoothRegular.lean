import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineSmoothComplex
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.RingTheory.RegularLocal.SerreCriterion
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension

/-!
# Perfect coherent modules force a classical regular algebra

Let `R` be a connective algebra with Noetherian `H₀` and finitely generated homology.  The
quotient of `H₀` by a prime has a resolution with finitely many generators in each degree; it is
coherent.  If every coherent semifree module with cyclic homology in degree zero alone is a
retract of a finite one and the homology of `R` is bounded, `R` is discrete, and then the base
change of the resolution is a finite projective resolution of the quotient, so `H₀` is regular by
Serre's criterion.

## Main results

* `DerivedGeometry.homologyVanishes_self_of_forall_isRetractOfFinite`: discreteness.
* `DerivedGeometry.isRegularRing_of_forall_isRetractOfFinite`: regularity.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open CommDGAlgCat SemifreeModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0)
  (hfinH : ∀ n, (DGModule.self R.obj).HasFiniteHomology n)

include hR hfinH in
/-- The quotient of `H₀` by an ideal has a coherent resolution with finitely many generators in
each degree, none negative. -/
theorem exists_resolution_quotient [IsNoetherianRing R.zeroHomology]
    (I : Ideal R.zeroHomology) :
    ∃ F : SemifreeModule R.obj, (∀ q, {i | F.degree i = q}.Finite) ∧ (∀ i, 0 ≤ F.degree i) ∧
      F.toDGModule.IsCoherent ∧ (∀ q, q ≠ 0 → F.toDGModule.HomologyVanishes q) ∧
      (∃ x₀ ∈ F.toDGModule.cycles 0,
        F.toDGModule.cycles 0 ≤ F.toDGModule.zeroSpan {x₀} ⊔ F.toDGModule.boundaries 0) ∧
      (∃ x₀ : F.basis →₀ R.obj.carrier, x₀ ∈ F.toDGModule.cycles 0 ∧
        ∀ a ∈ R.obj.deg 0, coeffClass hR a ∉ I → a • x₀ ∉ F.toDGModule.boundaries 0) ∧
      ∃ Φ : (F.basis →₀ R.zeroHomology) →ₗ[R.zeroHomology] R.zeroHomology ⧸ I,
        (∀ y, ∃ v ∈ F.classPiece 0, Φ v = y) ∧
        ∀ v ∈ F.classPiece 0, Φ v = 0 ↔ ∃ u ∈ F.classPiece 1, F.classD hR u = v := by
  have hA : ∀ e < 0, R.obj.deg e = ⊥ := fun e he => eq_bot_iff.2 fun x hx => hR e he x hx
  let V := R.zeroHomology ⧸ I
  let M := DGModule.ofZeroHomology hA V
  have hdeg : ∀ {n : ℤ}, n ≠ 0 → ∀ {v : M.carrier}, v ∈ M.deg n → v = 0 :=
    fun {n} hn {v} hv =>
    DGModule.eq_zero_of_mem_zeroDeg V hn hv
  have hsmul : ∀ (a : R.obj.carrier) (v : V),
      (a • (show M.carrier from v) : M.carrier) = (coeffClass hR a • v : V) := fun _ _ => rfl
  have hbd : ∀ {n : ℤ} {v : M.carrier}, v ∈ M.boundaries n → v = 0 := by
    rintro n v ⟨w, -, e⟩
    exact e.symm
  let one : M.carrier := (Submodule.Quotient.mk (1 : R.zeroHomology) : V)
  have hone : one ∈ M.cycles 0 := ⟨DGModule.mem_zeroDeg_zero V _, rfl⟩
  have hgen : ∀ v : M.carrier, ∃ a ∈ R.obj.deg 0, R.obj.d a = 0 ∧ a • one = v := fun v => by
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective I (show V from v)
    obtain ⟨a, ha, rfl⟩ := exists_coeffClass_eq hR r
    refine ⟨a, ha, d_eq_zero_of_mem_zero hR ha, (hsmul a _).trans ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, hr]
  obtain ⟨F, hcells, hlow, f, hf, hiso⟩ := DGModule.exists_finiteCells_resolution hA hfinH M
    (a := 0) (fun n hn v hv => by rw [hdeg (by omega) hv.1]; exact zero_mem _) fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · refine ⟨{one}, by simpa using hone, fun v _ => AddSubgroup.mem_sup_left ?_⟩
        obtain ⟨a, ha, hda, e⟩ := hgen v
        exact AddSubgroup.subset_closure ⟨a, ha, hda, one, Finset.mem_singleton_self _, e⟩
      · exact ⟨∅, by simp, fun v hv => by rw [hdeg hn hv.1]; exact zero_mem _⟩
  let f' : (F.basis →₀ R.obj.carrier) →+ M.carrier := f
  have hfsmul : ∀ {a : R.obj.carrier}, a ∈ R.obj.deg 0 → ∀ x : F.basis →₀ R.obj.carrier,
      f' (a • x) = a • f' x := fun {a} ha x => by
    refine (hf.1.2 ha x).trans ?_
    simp [f']
    rfl
  have hfcyc : ∀ {n : ℤ} {x}, x ∈ F.toDGModule.cycles n → f x ∈ M.cycles n := fun {n x} hx => by
    simpa using DGModule.apply_mem_cycles ⟨f, hf⟩ hx
  have hvan : ∀ {n : ℤ}, n ≠ 0 → F.toDGModule.HomologyVanishes n := fun {n} hn x hx =>
    (hiso n).2 x hx (by rw [hdeg hn (hfcyc hx).1]; exact zero_mem _)
  obtain ⟨(x₀ : F.basis →₀ R.obj.carrier), hx₀, hx₀f⟩ := (hiso 0).1 one hone
  have hfx₀ : f' x₀ = one := sub_eq_zero.1 (hbd (QuotientAddGroup.eq_iff_sub_mem.1 hx₀f))
  have hcyclic : F.toDGModule.cycles 0 ≤
      F.toDGModule.zeroSpan {x₀} ⊔ F.toDGModule.boundaries 0 := by
    intro (x : F.basis →₀ R.obj.carrier) hx
    obtain ⟨a, ha, hda, e⟩ := hgen (f' x)
    have hax : a • x₀ ∈ F.toDGModule.cycles 0 :=
      DGModule.smul_mem_cycles ha hda hx₀
    rw [← sub_add_cancel x (a • x₀)]
    refine add_mem (AddSubgroup.mem_sup_right ((hiso 0).2 _ (sub_mem hx hax) ?_))
      (AddSubgroup.mem_sup_left
        (AddSubgroup.subset_closure ⟨a, ha, hda, x₀, Finset.mem_singleton_self _, rfl⟩))
    change f' (x - a • x₀) ∈ _
    rw [map_sub, hfsmul ha, hfx₀, e, sub_self]
    exact zero_mem _
  refine ⟨F, hcells, hlow, ⟨⟨0, 0, fun n hn => hvan (by omega)⟩, fun n => ?_⟩,
    fun q hq => hvan hq, ⟨x₀, hx₀, hcyclic⟩, ⟨x₀, hx₀, fun a ha hap hb => hap ?_⟩, ?_⟩
  · classical
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨{x₀}, fun z hz => ((Finset.mem_singleton.1 hz).symm ▸ hx₀ : z ∈ _), hcyclic⟩
    · exact ⟨∅, by simp, fun x hx => AddSubgroup.mem_sup_right (hvan hn hx)⟩
  · have h0 := hbd (n := 0) (v := f' (a • x₀)) (by
      have h := DGModule.apply_mem_boundaries ⟨f, hf⟩ hb
      rw [add_zero] at h
      exact h)
    rw [hfsmul ha, hfx₀] at h0
    refine (Submodule.Quotient.mk_eq_zero I).1 ?_
    rw [← mul_one (coeffClass hR a)]
    exact ((Submodule.Quotient.mk_smul I _ _).trans (hsmul a _).symm).trans h0
  · let Φ : (F.basis →₀ R.zeroHomology) →ₗ[R.zeroHomology] V :=
      Finsupp.linearCombination R.zeroHomology
        (fun i => (show V from f' (Finsupp.single i 1)))
    have hΦ : ∀ x : F.basis →₀ R.obj.carrier, x ∈ F.degSubgroup 0 →
        Φ (F.classMap hR x) = (show V from f' x) := fun x hx => by
      rw [← x.sum_single, Finsupp.sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [classMap_single, Finsupp.linearCombination_single]
      have hxi := hx i
      rcases eq_or_ne (F.degree i) 0 with h | h
      · rw [h, sub_zero] at hxi
        rw [← Finsupp.smul_single_one i (x i), hfsmul hxi]
        exact (hsmul _ _).symm
      · rw [show x i = 0 from hR _ (by have := hlow i; omega) _ hxi, map_zero,
          Finsupp.single_zero, map_zero, zero_smul]
        rfl
    refine ⟨Φ, fun y => ?_, fun v hv => ?_⟩
    · obtain ⟨a, ha, hda, e⟩ := hgen y
      have hax : a • x₀ ∈ F.toDGModule.cycles 0 := DGModule.smul_mem_cycles ha hda hx₀
      refine ⟨F.classMap hR (a • x₀), classMap_mem hR F hax.1, ?_⟩
      rw [hΦ _ hax.1, hfsmul ha, hfx₀, e]
    obtain ⟨x, hx, -, rfl⟩ := exists_classMap_eq hR F hv
    have hxc : x ∈ F.toDGModule.cycles 0 := ⟨hx, by
      refine Finsupp.ext fun i => ?_
      exact hR _ (by have := hlow i; omega) _ (F.extendD_mem hx i)⟩
    rw [hΦ x hx]
    constructor
    · intro h0
      obtain ⟨(y : F.basis →₀ R.obj.carrier), hy, e⟩ := (hiso 0).2 x hxc (by
        change f' x ∈ _
        rw [show f' x = 0 from h0]
        exact zero_mem _)
      refine ⟨F.classMap hR y, classMap_mem hR F hy, ?_⟩
      rw [← classMap_d]
      exact congrArg _ e
    · rintro ⟨u, hu, e⟩
      obtain ⟨y, hy, -, rfl⟩ := exists_classMap_eq hR F hu
      rw [← classMap_d] at e
      rw [← hΦ x hx, ← e, hΦ _ (by simpa using F.extendD_mem hy)]
      exact hbd (n := 0) (by
        have h := DGModule.apply_mem_boundaries ⟨f, hf⟩
          (show extendD R.obj F.differential y ∈ F.toDGModule.boundaries 0 from
            ⟨y, show y ∈ F.degSubgroup (0 + 1) by simpa using hy, rfl⟩)
        rw [add_zero] at h
        exact h)

variable [IsNoetherianRing R.zeroHomology]
  (hperf : ∀ F : SemifreeModule R.obj, F.toDGModule.IsCoherent →
    (∀ n : ℤ, n ≠ 0 → F.toDGModule.HomologyVanishes n) →
    (∃ x₀ ∈ F.toDGModule.cycles 0,
      F.toDGModule.cycles 0 ≤ F.toDGModule.zeroSpan {x₀} ⊔ F.toDGModule.boundaries 0) →
    F.IsRetractOfFinite)

include hR hfinH hperf in
/-- **Discreteness.** If the coherent modules with cyclic homology in degree zero alone are perfect
and the homology of the algebra is bounded, the algebra is discrete. -/
theorem homologyVanishes_self_of_forall_isRetractOfFinite {b : ℕ}
    (hb : ∀ n : ℤ, b < n → (DGModule.self R.obj).HomologyVanishes n) :
    ∀ n : ℤ, n ≠ 0 → (DGModule.self R.obj).HomologyVanishes n := by
  intro n hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · intro x hx
    rw [show x = 0 from hR n hn x hx.1]
    exact zero_mem _
  by_contra hvan
  let P : ℕ → Prop := fun t => 0 < t ∧ ¬ (DGModule.self R.obj).HomologyVanishes t
  have hn' : P n.toNat := ⟨by omega, by rwa [Int.toNat_of_nonneg hn.le]⟩
  classical
  let s := Nat.findGreatest P b
  have hsP : P s := Nat.findGreatest_spec (P := P) (m := n.toNat)
    (by by_contra h; exact hn'.2 (hb _ (by omega))) hn'
  have hH : ∀ t : ℤ, s < t → (DGModule.self R.obj).HomologyVanishes t := fun t ht => by
    by_contra h
    have hle := Nat.le_findGreatest (P := P) (m := t.toNat) (n := b)
      (by by_contra h'; exact h (hb t (by omega)))
      ⟨by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩
    omega
  let Q := (DGModule.self R.obj).homology s
  have : Nontrivial Q := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hsP.2 fun x hx => AddSubgroup.mem_addSubgroupOf.1
      ((QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : (DGModule.self R.obj).cycles s)).1
        (Subsingleton.elim _ _))
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R.zeroHomology Q
  obtain ⟨hprime, σ, hσ⟩ := isAssociatedPrime_iff.1 hp
  obtain ⟨F, hfin, ha, hcoh, hF, hcyc, ⟨x₀, hx₀, hx₀p⟩, -⟩ :=
    exists_resolution_quotient hR hfinH p
  refine false_of_isRetractOfFinite (hperf F hcoh hF hcyc) hfin ha (fun q hq => hF q (by omega))
    hx₀ hx₀p hsP.1 hH σ fun r => ?_
  rw [hσ, Submodule.mem_colon_singleton, Submodule.mem_bot]

include hR hfinH hperf in
/-- The quotients of `H₀` by ideals have finite projective dimension when the algebra is discrete
and every coherent module is perfect. -/
theorem exists_hasProjectiveDimensionLE_quotient
    (hdisc : ∀ t : ℤ, 1 ≤ t → (DGModule.self R.obj).HomologyVanishes t)
    (I : Ideal R.zeroHomology) :
    ∃ d : ℕ, HasProjectiveDimensionLE (ModuleCat.of R.zeroHomology (R.zeroHomology ⧸ I)) d := by
  let A := R.zeroHomology
  obtain ⟨F, hfin, ha, hcoh, hF', hcyc, -, Φ, hsurj, hker⟩ := exists_resolution_quotient hR hfinH I
  obtain ⟨D, H, hH₁, hH₂⟩ := (hperf F hcoh hF' hcyc).exists_homotopy_classD (hR := hR)
  have hF : ∀ q, 0 < q → F.toDGModule.HomologyVanishes q := fun q hq => hF' q (by omega)
  let im : ℤ → Submodule A (F.basis →₀ A) := fun q => (F.classPiece (q + 1)).map (F.classD hR)
  have him : ∀ q, im q ≤ F.classPiece q := fun q => Submodule.map_le_iff_le_comap.2 fun x hx => by
    simpa using F.classD_mem hR hx
  have hfree : ∀ q, Module.Projective A (F.classPiece q) := fun q =>
    Module.Projective.of_equiv (Finsupp.supportedEquivFinsupp {i | F.degree i = q}).symm
  have hPproj : ∀ q, Projective (ModuleCat.of A (F.classPiece q)) := fun q =>
    (IsProjective.iff_projective (R := A) (F.classPiece q)).1 (hfree q)
  have hmain : ∀ (m : ℕ) (q : ℤ), 0 ≤ q → D ≤ q + m →
      HasProjectiveDimensionLE (ModuleCat.of A (im q)) m := by
    intro m
    induction m with
    | zero =>
      intro q hq hD
      let i : im q →ₗ[A] F.classPiece (q + 1) :=
        LinearMap.codRestrict _ (H ∘ₗ (im q).subtype) fun y => hH₁ q _ (him q y.2)
      let π : F.classPiece (q + 1) →ₗ[A] im q :=
        LinearMap.codRestrict _ (F.classD hR ∘ₗ (F.classPiece (q + 1)).subtype) fun x =>
          ⟨x.1, x.2, rfl⟩
      have := hfree (q + 1)
      have : Module.Projective A (im q) := Module.Projective.of_split i π <| by
        refine LinearMap.ext fun y => Subtype.ext ?_
        obtain ⟨x, hx, e⟩ := y.2
        change F.classD hR (H y.1) = y.1
        rw [← e]
        have h := congrArg (F.classD hR) (hH₂ (q + 1) (by omega) x hx)
        rw [map_add, F.classD_classD hR, zero_add] at h
        exact h.symm
      exact (projective_iff_hasProjectiveDimensionLE_zero _).1
        ((IsProjective.iff_projective (R := A) (im q)).1 this)
    | succ m ih =>
      intro q hq hD
      let α : im (q + 1) →ₗ[A] F.classPiece (q + 1) := Submodule.inclusion (him (q + 1))
      let β : F.classPiece (q + 1) →ₗ[A] im q :=
        LinearMap.codRestrict _ (F.classD hR ∘ₗ (F.classPiece (q + 1)).subtype) fun x =>
          ⟨x.1, x.2, rfl⟩
      have hαβ : Function.Exact α β := fun x => by
        refine ⟨fun h => ?_, ?_⟩
        · obtain ⟨u, hu, e⟩ := exists_classD_eq ha hdisc (hF (q + 1) (by omega)) x.2
            (congrArg Subtype.val h)
          exact ⟨⟨x.1, u, hu, e⟩, rfl⟩
        · rintro ⟨⟨_, u, -, rfl⟩, rfl⟩
          exact Subtype.ext (F.classD_classD hR u)
      exact ((ModuleCat.shortComplex_shortExact
        (ModuleCat.shortComplexOfCompEqZero α β hαβ.linearMap_comp_eq_zero) hαβ
        (Submodule.inclusion_injective (him (q + 1))) (by
          rintro ⟨_, x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩)).hasProjectiveDimensionLT_X₃_iff m (hPproj (q + 1))).2
        (ih (q + 1) (by omega) (by push_cast at hD; omega))
  refine ⟨D.toNat + 1, ?_⟩
  let α : im 0 →ₗ[A] F.classPiece 0 := Submodule.inclusion (him 0)
  let β : F.classPiece 0 →ₗ[A] A ⧸ I := Φ ∘ₗ (F.classPiece 0).subtype
  have hαβ : Function.Exact α β := fun x => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u, hu, e⟩ := (hker x.1 x.2).1 h
      exact ⟨⟨x.1, u, show u ∈ F.classPiece (0 + 1) by simpa using hu, e⟩, rfl⟩
    · rintro ⟨⟨v, u, hu, e⟩, rfl⟩
      exact (hker v (him 0 ⟨u, hu, e⟩)).2 ⟨u, by simpa using hu, e⟩
  exact ((ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero α β hαβ.linearMap_comp_eq_zero) hαβ
    (Submodule.inclusion_injective (him 0)) (fun y => by
      obtain ⟨v, hv, e⟩ := hsurj y
      exact ⟨⟨v, hv⟩, e⟩)).hasProjectiveDimensionLT_X₃_iff D.toNat (hPproj 0)).2
    (hmain D.toNat 0 le_rfl (by omega))

include hR hfinH hperf in
/-- **Regularity.** If the algebra is discrete and every coherent module is perfect, `H₀` is
regular. -/
theorem isRegularRing_of_forall_isRetractOfFinite
    (hdisc : ∀ t : ℤ, 1 ≤ t → (DGModule.self R.obj).HomologyVanishes t) :
    IsRegularRing R.zeroHomology where
  isRegularLocalRing_localization p hp := by
    obtain ⟨d, hd⟩ := exists_hasProjectiveDimensionLE_quotient hR hfinH hperf hdisc p
    let A := R.zeroHomology
    let L := Localization.AtPrime p
    let M := ModuleCat.of A (A ⧸ p)
    have := M.localizedModule_hasProjectiveDimensionLE d p.primeCompl
    let g := M.localizedModuleMkLinearMap p.primeCompl
    have : IsLocalizedModule p.primeCompl g := M.localizedModule_isLocalizedModule p.primeCompl
    let π : L →ₗ[L] M.localizedModule p.primeCompl :=
      LinearMap.toSpanSingleton L _ (g (Submodule.Quotient.mk (1 : A)))
    have hπA : ∀ r : A, π (algebraMap A L r) = g (Submodule.Quotient.mk r) := fun r => by
      rw [LinearMap.toSpanSingleton_apply, algebraMap_smul, ← map_smul]
      refine congrArg g ((Submodule.Quotient.mk_smul p r (1 : A)).symm.trans ?_)
      rw [smul_eq_mul, mul_one]
    have hπs : ∀ (r : A) (s : p.primeCompl),
        (s : A) • π (IsLocalization.mk' L r s) = g (Submodule.Quotient.mk r) := fun r s => by
      rw [← LinearMap.map_smul_of_tower, Algebra.smul_def, IsLocalization.mk'_spec', hπA]
    have hu : ∀ s : p.primeCompl, Function.Injective fun y : M.localizedModule p.primeCompl =>
        (s : A) • y := fun s =>
      ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units g s)).1
    have hπ : Function.Surjective π := fun y => by
      obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj p.primeCompl g y
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective p m
      exact ⟨IsLocalization.mk' L r s, hu s ((hπs r s).trans hms.symm)⟩
    have hker : LinearMap.ker π = IsLocalRing.maximalIdeal L := by
      ext x
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
      rw [LinearMap.mem_ker, IsLocalization.AtPrime.mk'_mem_maximal_iff L p r s]
      refine ⟨fun h => ?_, fun h => hu s ((hπs r s).trans ?_)⟩
      · have hr : g (Submodule.Quotient.mk r) = g 0 := by rw [← hπs r s, h, smul_zero, map_zero]
        obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := p.primeCompl) hr
        rw [smul_zero, Submonoid.smul_def, ← Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_eq_zero] at ht
        exact (hp.mem_or_mem ht).resolve_left t.2
      · rw [(Submodule.Quotient.mk_eq_zero p).2 h, map_zero]
        exact (smul_zero _).symm
    let e : (M.localizedModule p.primeCompl) ≃ₗ[L] IsLocalRing.ResidueField L :=
      (LinearMap.quotKerEquivOfSurjective π hπ).symm.trans (Submodule.quotEquivOfEq _ _ hker)
    have : HasProjectiveDimensionLE (ModuleCat.of L (IsLocalRing.ResidueField L)) d :=
      hasProjectiveDimensionLT_of_iso e.toModuleIso (d + 1)
    exact IsRegularLocalRing.of_hasProjectiveDimensionLE_residueField L d this

end DerivedGeometry
