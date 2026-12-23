import Canon.AlgebraicGeometry.FarguesFontaine.RelativeCurve
import Canon.Lemmas.AdicSpace.LocusQuotient

/-!
# Invariant sections on the quotient of a locus

An invariant section takes equivalent values along an orbit, so the valuation of an orbit may be
read at any of its points, and the invariant sections are the compatible families that the
translations fix.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology StalkValuation

universe u v

namespace Spa.LocusAutomorphism

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A} {u : A}
  (g : LocusAutomorphism P u)

/-- An invariant section takes equivalent values at `x` and at `φ(x)`. -/
theorem evalAt_translate_le_iff {W : Set g.OrbitSpace} (p : g.Index W) {x : Spa P}
    (hx : x ∈ rationalOpen P (g.translate p.1).T (g.translate p.1).s)
    (hp : g.pullback x ∈ rationalOpen P p.1.T p.1.s) (f h : g.invariantSections W) :
    vK x (g.evalAt (g.translateIndex p) hx f) ≤ vK x (g.evalAt (g.translateIndex p) hx h) ↔
      vK (g.pullback x) (g.evalAt p hp f) ≤ vK (g.pullback x) (g.evalAt p hp h) := by
  let q := g.translateIndex p
  have hsx := H_isUnit_s_holds x q.1 hx
  have hcx := H_psi_continuous_holds x q.1 hx hsx
  have hsy := H_isUnit_s_holds (g.pullback x) p.1 hp
  have hcy := H_psi_continuous_holds (g.pullback x) p.1 hp hsy
  have hinv : ∀ e : g.invariantSections W, g.translateMap p.1 (e.1 p) = e.1 q := fun e =>
    e.2 p q (g.translateMap p.1) (g.continuous_translateMap p.1)
      (Or.inr ⟨Set.image_subset_iff.2 (g.rationalOpen_translate p.1).le, g.translateMap_comp p.1⟩)
  show vK x (psiHat x q.1 hsx hcx (f.1 q)) ≤ vK x (psiHat x q.1 hsx hcx (h.1 q)) ↔
    vK (g.pullback x) (psiHat _ p.1 hsy hcy (f.1 p)) ≤
      vK (g.pullback x) (psiHat _ p.1 hsy hcy (h.1 p))
  rw [← hinv f, ← hinv h]
  have c₁ : Continuous (psiHat x q.1 hsx hcx) := UniformSpace.Completion.continuous_extension
  have c₂ : Continuous (psiHat (g.pullback x) p.1 hsy hcy) :=
    UniformSpace.Completion.continuous_extension
  refine Valued.le_iff_of_denseRange (j := UniformSpace.Completion.coeRingHom)
    (h₁ := (psiHat x q.1 hsx hcx).comp (g.translateMap p.1))
    (h₂ := psiHat (g.pullback x) p.1 hsy hcy) UniformSpace.Completion.denseRange_coe
    (by exact c₁.comp (g.continuous_translateMap p.1)) (by exact c₂) (fun a b => ?_) (f.1 p) (h.1 p)
  have e₁ : ∀ c : p.1.AwayRing, (psiHat x q.1 hsx hcx).comp (g.translateMap p.1)
      (UniformSpace.Completion.coeRingHom c) = psi x q.1 hsx (g.translateLift p.1 c) := fun c =>
    (congrArg (psiHat x q.1 hsx hcx) (g.translateMap_coe p.1 c)).trans
      (UniformSpace.Completion.extensionHom_coe _ _ _)
  have e₂ : ∀ c : p.1.AwayRing, psiHat (g.pullback x) p.1 hsy hcy
      (UniformSpace.Completion.coeRingHom c) = psi (g.pullback x) p.1 hsy c := fun c =>
    UniformSpace.Completion.extensionHom_coe _ _ _
  rw [e₁, e₁, e₂, e₂]
  have r₁ : ∀ d : A, psi x q.1 hsx (g.translateLift p.1 (algebraMap A p.1.AwayRing d)) =
      toK x (g.toRingEquiv d) := fun d => by
    rw [g.translateLift_algebraMap]
    exact RingHom.congr_fun (psi_comp_algebraMap x q.1 hsx) _
  have r₂ : ∀ d : A, psi (g.pullback x) p.1 hsy (algebraMap A p.1.AwayRing d) =
      toK (g.pullback x) d := RingHom.congr_fun (psi_comp_algebraMap (g.pullback x) p.1 hsy)
  obtain ⟨⟨n, a'⟩, ha⟩ := IsLocalization.surj (Submonoid.powers p.1.s)
    (show Localization.Away p.1.s from a)
  obtain ⟨⟨m, b'⟩, hb⟩ := IsLocalization.surj (Submonoid.powers p.1.s)
    (show Localization.Away p.1.s from b)
  have hs0 : ∀ c : Submonoid.powers p.1.s,
      vK (g.pullback x) (toK (g.pullback x) (c : A)) ≠ 0 ∧
      vK x (toK x (g.toRingEquiv (c : A))) ≠ 0 := by
    rintro ⟨_, k, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [map_pow, map_pow]
      exact pow_ne_zero _ ((vK _).ne_zero_iff.2 hsy.ne_zero)
    · rw [map_pow, map_pow, map_pow]
      exact pow_ne_zero _ ((vK _).ne_zero_iff.2 hsx.ne_zero)
  have main : ∀ {K : Type u} [Field K] {Γ : Type u} [LinearOrderedCommGroupWithZero Γ]
      (v : Valuation K Γ) (ψ : p.1.AwayRing →+* K) (τ : A → K)
      (hτ : ∀ d, ψ (algebraMap A p.1.AwayRing d) = τ d) (ha0 : v (τ a'.1) ≠ 0)
      (hb0 : v (τ b'.1) ≠ 0),
      v (ψ a) ≤ v (ψ b) ↔ v (τ n) * v (τ b'.1) ≤ v (τ m) * v (τ a'.1) := by
    intro K _ Γ _ v ψ τ hτ ha0 hb0
    have hn : ψ a * τ a'.1 = τ n := by
      rw [← hτ, ← hτ, ← map_mul]; exact congrArg ψ ha
    have hm : ψ b * τ b'.1 = τ m := by
      rw [← hτ, ← hτ, ← map_mul]; exact congrArg ψ hb
    rw [← hn, ← hm, map_mul, map_mul, mul_right_comm (v (ψ b)),
      mul_le_mul_iff_left₀ (zero_lt_iff.2 hb0), mul_le_mul_iff_left₀ (zero_lt_iff.2 ha0)]
  refine (main (K := K x) (vK x) ((psi x q.1 hsx).comp (g.translateLift p.1)) _ r₁
    (hs0 a').2 (hs0 b').2).trans (Iff.trans ?_ (main (K := K (g.pullback x)) (vK (g.pullback x))
      (psi (g.pullback x) p.1 hsy) _ r₂ (hs0 a').1 (hs0 b').1).symm)
  simp only [← map_mul, vK_toK_le_iff]
  exact Iff.rfl

/-- An invariant section takes equivalent values at two points of one orbit, whatever the
neighbourhoods used. -/
theorem evalOn_le_iff_of_proj_eq {W : Set g.OrbitSpace} (hW : IsOpen W)
    {y z : {x : Spa P // ¬ x.1.vle u 0}} (hyz : g.proj y = g.proj z) (hy : y.1 ∈ g.preimage W)
    (hz : z.1 ∈ g.preimage W) (f h : g.invariantSections W) :
    vK y.1 (g.evalOn hW hy f) ≤ vK y.1 (g.evalOn hW hy h) ↔
      vK z.1 (g.evalOn hW hz f) ≤ vK z.1 (g.evalOn hW hz h) := by
  have step : ∀ (w : {x : Spa P // ¬ x.1.vle u 0}) (h₁ : w.1 ∈ g.preimage W)
      (h₂ : (g.homeomorph w).1 ∈ g.preimage W),
      vK w.1 (g.evalOn hW h₁ f) ≤ vK w.1 (g.evalOn hW h₁ h) ↔
        vK (g.homeomorph w).1 (g.evalOn hW h₂ f) ≤ vK (g.homeomorph w).1 (g.evalOn hW h₂ h) := by
    intro w h₁ h₂
    let p := (g.exists_index hW h₂).choose
    have hp : g.pullback w.1 ∈ rationalOpen P p.1.T p.1.s := (g.exists_index hW h₂).choose_spec
    have hq : w.1 ∈ rationalOpen P (g.translate p.1).T (g.translate p.1).s := by
      rw [g.rationalOpen_translate]; exact hp
    have e : ∀ k : g.invariantSections W,
        g.evalOn hW h₁ k = g.evalAt (g.translateIndex p) hq k := fun k =>
      g.evalAt_restrict subset_rfl (g.translateIndex p) _ hq (g.exists_index hW h₁).choose_spec k
    rw [e, e]
    exact g.evalAt_translate_le_iff p hq hp f h
  obtain ⟨⟨σ, hσ⟩, hσy⟩ := Quotient.exact hyz
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hσ
  let e : Equiv.Perm {x : Spa P // ¬ x.1.vle u 0} := g.homeomorph.toEquiv
  have hmem : ∀ i : ℤ, ((e ^ i) z).1 ∈ g.preimage W := fun i => by
    obtain ⟨w, hw, hwz⟩ := hz
    have hwz' : w = z := Subtype.ext hwz
    subst hwz'
    have hp : g.proj ((e ^ i) w) = g.proj w :=
      Quotient.sound ⟨⟨e ^ i, i, rfl⟩, rfl⟩
    exact ⟨_, show g.proj _ ∈ W from hp.symm ▸ hw, rfl⟩
  let R : {x : Spa P // ¬ x.1.vle u 0} → Prop := fun w => ∀ hw : w.1 ∈ g.preimage W,
    (vK w.1 (g.evalOn hW hw f) ≤ vK w.1 (g.evalOn hW hw h) ↔
      vK z.1 (g.evalOn hW hz f) ≤ vK z.1 (g.evalOn hW hz h))
  have hR : ∀ j : ℤ, R ((e ^ j) z) := by
    intro j
    induction j using Int.induction_on with
    | zero => exact fun _ => Iff.rfl
    | succ i ih =>
      intro hw
      have he : (e ^ ((i : ℤ) + 1)) z = g.homeomorph ((e ^ (i : ℤ)) z) := by
        rw [add_comm, zpow_add, zpow_one]; rfl
      revert hw
      rw [he]
      exact fun hw => (step _ (hmem i) hw).symm.trans (ih (hmem i))
    | pred i ih =>
      intro hw
      have he : (e ^ (-(i : ℤ))) z = g.homeomorph ((e ^ (-(i : ℤ) - 1)) z) := by
        conv_lhs => rw [show -(i : ℤ) = 1 + (-(i : ℤ) - 1) by ring, zpow_add, zpow_one]
        rfl
      have hb : R (g.homeomorph ((e ^ (-(i : ℤ) - 1)) z)) := he ▸ ih
      exact (step _ hw (he ▸ hmem _)).trans (hb _)
  revert hy
  rw [show y = (e ^ k) z from hσy.symm]
  exact hR k

/-- `stalkEval` on the germ of a section is its value. -/
theorem stalkEval_germ {W : Opens g.OrbitSpace} (z : g.OrbitSpace)
    (y : {x : Spa P // ¬ x.1.vle u 0}) (h : g.proj y = z) (hz : z ∈ W)
    (hy : y.1 ∈ g.preimage W) (f : g.invariantSections W) :
    g.stalkEval z y h (TopCat.Presheaf.germ (C := CommRingCat)
      (g.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) W z hz f) = g.evalOn W.isOpen hy f := by
  rw [stalkEval]
  exact ConcreteCategory.congr_hom (Limits.colimit.ι_desc (F := (OpenNhds.inclusion _).op ⋙
    (g.presheaf ⋙ forget₂ TopCommRingCat CommRingCat)) _ (op ⟨W, hz⟩)) f

/-- The valuation of an orbit on germs of sections may be read at any of its points. -/
theorem valuation_germ_iff {W : Opens g.OrbitSpace} (y : {x : Spa P // ¬ x.1.vle u 0})
    (hy : g.proj y ∈ W) (f h : g.invariantSections W) :
    (g.valuation (g.proj y)).vle
      (TopCat.Presheaf.germ (C := CommRingCat)
        (g.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) W (g.proj y) hy f)
      (TopCat.Presheaf.germ (C := CommRingCat)
        (g.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) W (g.proj y) hy h) ↔
      vK y.1 (g.evalOn W.isOpen ⟨y, hy, rfl⟩ f) ≤ vK y.1 (g.evalOn W.isOpen ⟨y, hy, rfl⟩ h) := by
  have hout : g.proj (g.proj y).out = g.proj y := Quotient.out_eq _
  have hmem : (g.proj y).out.1 ∈ g.preimage W :=
    ⟨_, show g.proj _ ∈ W by rwa [hout], rfl⟩
  refine Iff.trans ?_ (g.evalOn_le_iff_of_proj_eq W.isOpen hout hmem ⟨y, hy, rfl⟩ f h)
  rw [← g.stalkEval_germ _ _ hout hy hmem f, ← g.stalkEval_germ _ _ hout hy hmem h]
  unfold valuation
  exact Iff.rfl

/-- The structure map takes an element of `O` to the values of its image in `A`. -/
theorem evalAt_structureMap {O E : Type*} [CommRing O] [Field E] [Algebra O E]
    [IsFractionRing O E] (ι : O →+* A)
    (hι : ∀ a ∈ nonZeroDivisors O, u ∈ (Ideal.span {ι a}).radical)
    (hfix : ∀ a, g.toRingEquiv (ι a) = ι a) {W : Set g.OrbitSpace} (p : g.Index W) {x : Spa P}
    (hx : x ∈ rationalOpen P p.1.T p.1.s) (a : O) :
    g.evalAt p hx (g.structureMap ι hι hfix W (algebraMap O E a)) = toK x (ι a) := by
  show psiHat x p.1 (H_isUnit_s_holds x p.1 hx)
    (H_psi_continuous_holds x p.1 hx (H_isUnit_s_holds x p.1 hx)) (g.componentMap ι hι p (algebraMap O E a)) = _
  rw [componentMap, IsLocalization.lift_eq]
  exact (UniformSpace.Completion.extensionHom_coe _ _ _).trans
    (RingHom.congr_fun (psi_comp_algebraMap x p.1 (H_isUnit_s_holds x p.1 hx)) _)

/-- The valuation of an orbit on the image of `O` is that of each of its points. -/
theorem valuation_structureMap_iff {O E : Type*} [CommRing O] [Field E] [Algebra O E]
    [IsFractionRing O E] (ι : O →+* A)
    (hι : ∀ a ∈ nonZeroDivisors O, u ∈ (Ideal.span {ι a}).radical)
    (hfix : ∀ a, g.toRingEquiv (ι a) = ι a) (y : {x : Spa P // ¬ x.1.vle u 0}) (a b : O) :
    (g.valuation (g.proj y)).vle
      (TopCat.Presheaf.germ (C := CommRingCat)
        (g.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) ⊤ (g.proj y) trivial
        (g.structureMap ι hι hfix (⊤ : Opens g.OrbitSpace) (algebraMap O E a)))
      (TopCat.Presheaf.germ (C := CommRingCat)
        (g.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) ⊤ (g.proj y) trivial
        (g.structureMap ι hι hfix (⊤ : Opens g.OrbitSpace) (algebraMap O E b))) ↔
      y.1.1.vle (ι a) (ι b) := by
  refine (g.valuation_germ_iff (W := ⊤) y trivial
    (g.structureMap ι hι hfix (⊤ : Opens g.OrbitSpace) (algebraMap O E a))
    (g.structureMap ι hι hfix (⊤ : Opens g.OrbitSpace) (algebraMap O E b))).trans ?_
  unfold evalOn
  rw [evalAt_structureMap, evalAt_structureMap, vK_toK_le_iff]

/-- A family over the adapted presentations is an invariant section exactly when it is compatible
along inclusions and fixed by the semilinear maps of the translates. -/
theorem mem_invariantSections_iff {W : Set g.OrbitSpace}
    (f : ∀ p : g.Index W, p.1.CompletedRing) :
    f ∈ g.invariantSections W ↔
      (∀ (p q : g.Index W) (ψ : p.1.CompletedRing →+* q.1.CompletedRing), Continuous ψ →
        rationalOpen P q.1.T q.1.s ⊆ rationalOpen P p.1.T p.1.s →
        ψ.comp p.1.toCompletedRing = q.1.toCompletedRing → ψ (f p) = f q) ∧
      ∀ p : g.Index W, g.translateMap p.1 (f p) = f (g.translateIndex p) := by
  refine ⟨fun h => ⟨fun p q ψ hψ hU hA => h p q ψ hψ (Or.inl ⟨hU, hA⟩), fun p =>
    h p (g.translateIndex p) (g.translateMap p.1) (g.continuous_translateMap p.1)
      (Or.inr ⟨Set.image_subset_iff.2 (g.rationalOpen_translate p.1).le,
        g.translateMap_comp p.1⟩)⟩, ?_⟩
  rintro ⟨hA, hT⟩ p q ψ hψ (⟨hU, hc⟩ | ⟨hU, hc⟩)
  · exact hA p q ψ hψ hU hc
  let r₀ : (g.translate p.1).AwayRing →+* q.1.CompletedRing :=
    (ψ.comp UniformSpace.Completion.coeRingHom).comp (g.translateBack p.1)
  have hr₀ : Continuous r₀ :=
    (hψ.comp (UniformSpace.Completion.continuous_coe _)).comp (g.continuous_translateBack p.1)
  let r := UniformSpace.Completion.extensionHom r₀ hr₀
  have hr : Continuous r := UniformSpace.Completion.continuous_extension
  have hrA : r.comp (g.translate p.1).toCompletedRing = q.1.toCompletedRing := by
    ext a
    refine (UniformSpace.Completion.extensionHom_coe r₀ hr₀ _).trans ?_
    show ψ ((g.translateBack p.1 (algebraMap A (g.translate p.1).AwayRing a) : p.1.AwayRing) :
      p.1.CompletedRing) = _
    rw [g.translateBack_algebraMap]
    refine (RingHom.congr_fun hc (g.toRingEquiv.symm a)).trans ?_
    exact congrArg q.1.toCompletedRing (g.toRingEquiv.apply_symm_apply a)
  have hback : ∀ a : p.1.AwayRing, g.translateBack p.1 (g.translateLift p.1 a) = a := by
    intro a
    have h : (g.translateBack p.1).comp (g.translateLift p.1) = RingHom.id _ :=
      IsLocalization.ringHom_ext (S := Localization.Away p.1.s) (Submonoid.powers p.1.s)
        (RingHom.ext fun b => by
          show g.translateBack p.1 (g.translateLift p.1 (algebraMap A p.1.AwayRing b)) =
            algebraMap A p.1.AwayRing b
          rw [g.translateLift_algebraMap, g.translateBack_algebraMap, RingEquiv.symm_apply_apply])
    exact RingHom.congr_fun h a
  have hcomp : ∀ z : p.1.CompletedRing, r (g.translateMap p.1 z) = ψ z := fun z =>
    congrFun (UniformSpace.Completion.denseRange_coe.equalizer (hr.comp
      (g.continuous_translateMap p.1)) hψ (funext fun a => by
        show r (g.translateMap p.1 (a : p.1.CompletedRing)) = ψ a
        rw [g.translateMap_coe]
        refine (UniformSpace.Completion.extensionHom_coe r₀ hr₀ _).trans ?_
        show ψ ((g.translateBack p.1 (g.translateLift p.1 a) : p.1.AwayRing) :
          p.1.CompletedRing) = ψ a
        rw [hback])) z
  rw [← hcomp (f p), hT p]
  refine hA (g.translateIndex p) q r hr ?_ hrA
  show rationalOpen P q.1.T q.1.s ⊆ rationalOpen P (g.translate p.1).T (g.translate p.1).s
  rw [g.rationalOpen_translate]
  exact Set.image_subset_iff.1 hU

/-- The structure map takes topologically nilpotent elements of `O` to topologically nilpotent
sections. -/
theorem tendsto_structureMap_pow {O E : Type*} [CommRing O] [Field E] [Algebra O E]
    [IsFractionRing O E] (ι : O →+* A)
    (hι : ∀ a ∈ nonZeroDivisors O, u ∈ (Ideal.span {ι a}).radical)
    (hfix : ∀ a, g.toRingEquiv (ι a) = ι a) (W : Set g.OrbitSpace) {a : O}
    (h : Filter.Tendsto (fun n : ℕ => ι a ^ n) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n : ℕ => g.structureMap ι hι hfix W (algebraMap O E a) ^ n) Filter.atTop
      (𝓝 0) := by
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun q => ?_)
  obtain ⟨-, hc, -⟩ := H_topology_mem_holds q.1
  have ht := (((UniformSpace.Completion.continuous_coe q.1.AwayRing).comp hc).tendsto 0).comp h
  simp only [Function.comp_def, map_zero, UniformSpace.Completion.coe_zero] at ht
  refine ht.congr fun n => ?_
  show q.1.toCompletedRing (ι a ^ n) = g.componentMap ι hι q (algebraMap O E a) ^ n
  rw [componentMap, IsLocalization.lift_eq, map_pow]
  rfl

/-- If the constant family of `a` is an invariant section, then at every point of an orbit in the
set `a` is at most `Φ(a)`. -/
theorem vle_of_toCompletedRing_mem {W : Set g.OrbitSpace} (hW : IsOpen W)
    (y : {x : Spa P // ¬ x.1.vle u 0}) (hy : g.proj y ∈ W) (a : A)
    (h : (fun q : g.Index W => q.1.toCompletedRing a) ∈ g.invariantSections W) :
    y.1.1.vle a (g.toRingEquiv a) := by
  obtain ⟨q, hq⟩ := g.exists_index hW ((g.pullback_mem_preimage y).2 hy)
  have hx : y.1 ∈ rationalOpen P (g.translate q.1).T (g.translate q.1).s := by
    rw [g.rationalOpen_translate]; exact hq
  have h₁ := (RingHom.congr_fun (g.translateMap_comp q.1) a).symm.trans
    (((g.mem_invariantSections_iff _).1 h).2 q)
  have hsx := H_isUnit_s_holds y.1 (g.translate q.1) hx
  have hcx := H_psi_continuous_holds y.1 (g.translate q.1) hx hsx
  have e : ∀ b, psiHat y.1 (g.translate q.1) hsx hcx ((g.translate q.1).toCompletedRing b) =
      toK y.1 b := fun b =>
    (UniformSpace.Completion.extensionHom_coe _ _ _).trans
      (RingHom.congr_fun (psi_comp_algebraMap y.1 _ hsx) b)
  have h₂ : toK y.1 (g.toRingEquiv a) = toK y.1 a :=
    (e _).symm.trans ((congrArg (psiHat y.1 (g.translate q.1) hsx hcx) h₁).trans (e a))
  exact (vK_toK_le_iff y.1 a (g.toRingEquiv a)).1 (congrArg (vK y.1) h₂).ge

/-- The trivial valuation at a point of an orbit is largest at a nonvanishing element of `O`. -/
theorem one_stalkEval_structureMap {O E : Type*} [CommRing O] [Field E] [Algebra O E]
    [IsFractionRing O E] (ι : O →+* A)
    (hι : ∀ a ∈ nonZeroDivisors O, u ∈ (Ideal.span {ι a}).radical)
    (hfix : ∀ a, g.toRingEquiv (ι a) = ι a) (z : g.OrbitSpace)
    (y : {x : Spa P // ¬ x.1.vle u 0}) (h : g.proj y = z) (c : O) (hc : ¬ y.1.1.vle (ι c) 0)
    [DecidablePred fun k : K y.1 => k = 0] :
    (1 : Valuation (K y.1) NNReal)
      (g.stalkEval z y h (TopCat.Presheaf.germ (C := CommRingCat)
        (g.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) ⊤ z trivial
        (g.structureMap ι hι hfix (⊤ : Opens g.OrbitSpace) (algebraMap O E c)))) = 1 := by
  have hy : y.1 ∈ g.preimage ((⊤ : Opens g.OrbitSpace) : Set g.OrbitSpace) := ⟨y, trivial, rfl⟩
  rw [g.stalkEval_germ (W := ⊤) z y h trivial hy
    (g.structureMap ι hι hfix (⊤ : Opens g.OrbitSpace) (algebraMap O E c))]
  unfold evalOn
  rw [evalAt_structureMap]
  refine Valuation.one_apply_of_ne_zero fun h0 => hc ((vK_toK_le_iff y.1 _ 0).1 ?_)
  rw [h0, map_zero (toK y.1)]

end Spa.LocusAutomorphism
