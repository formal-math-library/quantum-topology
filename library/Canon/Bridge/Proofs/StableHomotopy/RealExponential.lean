import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory
import Canon.Bridge.Proofs.StableHomotopy.AndersonDual
import Canon.Bridge.Proofs.StableHomotopy.SpanEquivalence
import Canon.Lemmas.StableHomotopy.EquivariantLoop
import Canon.Lemmas.StableHomotopy.SignTwistPeriod
import Canon.Other.Proofs.Lemmas.StableHomotopy.RealExponential

/-!
# Existence of real exponential sequences

A spectrum `J` that is `Iℤ(1)` maps, after a weak equivalence of its source, to `Hℂ` by a map
that is the inclusion of the periods on `π_0`. The `d`-fold suspension of this map and the sum of
`Σᵈ Hℂ` and its twist give an equivariant inclusion from a spectrum equivalent to `Σᵈ J^γ`; a
mapping cone moves it to `Σᵈ J^γ` itself, and its fibre gives the exponential sequence.

## Main results

* `GSpectrum.exists_map_of_borelWeakEquivalences`: a map moves along a weak equivalence of its
  source, after a weak equivalence of its target and up to sign on homotopy groups.
* `SequentialSpectrum.IsAndersonDual.nonempty_realExponentialSequence`: every `Iℤ(1)` has a real
  exponential sequence in every degree.
-/

noncomputable section

open CategoryTheory

/-- The complex numbers are, as an additive group, two copies of themselves with the second one
negated by conjugation, in a way that fixes the periods in the second copy. -/
theorem Complex.exists_addEquiv_prod_conj : ∃ e : ℂ × ℂ ≃+ ℂ,
    (∀ a b, e (a, -b) = (starRingEnd ℂ) (e (a, b))) ∧
      ∀ z, Complex.exp z = 1 → e (0, z) = z := by
  let L : ℂ ≃+ ℝ := (LinearEquiv.ofRankEq (R := ℚ) ℂ ℝ
    (Complex.rank_rat_complex.trans Real.rank_rat_real.symm)).toAddEquiv
  set ω : ℂ := 2 * Real.pi * Complex.I with hω
  have hL : L ω ≠ 0 := fun h => Complex.two_pi_I_ne_zero (L.map_eq_zero_iff.1 h)
  let c : ℝ := ω.im / L ω
  have hc : c ≠ 0 := div_ne_zero (by simp [hω]) hL
  refine ⟨{ toFun := fun p => ⟨L p.1, c * L p.2⟩
            invFun := fun z => (L.symm z.re, L.symm (z.im / c))
            left_inv := fun p => by simp [hc]
            right_inv := fun z => Complex.ext (by simp) (by simp [mul_div_cancel₀ _ hc])
            map_add' := fun p q => Complex.ext (by simp) (by simp [mul_add]) },
    fun a b => Complex.ext (by simp) (by simp), fun z hz => ?_⟩
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 hz
  refine Complex.ext (by simp) ?_
  show c * L (n * ω) = (n * ω).im
  rw [← zsmul_eq_mul, map_zsmul, Complex.smul_im, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm,
    div_mul_cancel₀ _ hL]

namespace GSpectrum

open Canon.StableHomotopy (borelCofibre borelCofibreInclusion borelProdLift
  bijective_inclusion_cofibre_prodLift)
open Canon.StableHomotopy.StableSymmetryType.Splitting (trivialBorelMap)
open Canon.StableHomotopy.Spectrum (stableHomotopyMap)

/-- An equivariant map moves along a weak equivalence of its source: after a weak equivalence of
its target it becomes, up to sign on homotopy groups, a map out of the other spectrum. -/
theorem exists_map_of_borelWeakEquivalences {A A' B : GSpectrum.{0} ℤˣ} (s : A ⟶ A')
    (hs : borelWeakEquivalences ℤˣ s) (i : A ⟶ B) :
    ∃ (C : GSpectrum.{0} ℤˣ) (i' : A' ⟶ C) (j : B ⟶ C), borelWeakEquivalences ℤˣ j ∧
      ∀ k x, i'.hom.homotopyGroupMap k (s.hom.homotopyGroupMap k x) =
        (j.hom.homotopyGroupMap k (i.hom.homotopyGroupMap k x))⁻¹ := by
  let φ := borelProdLift (toTwoBorel.map s) (toTwoBorel.map i)
  let j₁ := borelProdLift (𝟙 (toTwoBorel.obj A'))
    (trivialBorelMap _ (toTwoBorel.obj B)) ≫ borelCofibreInclusion φ
  let j₂ := borelProdLift (trivialBorelMap _ (toTwoBorel.obj A'))
    (𝟙 (toTwoBorel.obj B)) ≫ borelCofibreInclusion φ
  have hcone := fun k => bijective_inclusion_cofibre_prodLift
    ((SequentialSpectrum.stableEquivalences_toOther_iff s.hom).2 hs)
    (toTwoBorel.map i).hom k
  let i' : A' ⟶ ofTwoBorel.obj (borelCofibre φ) :=
    toTwoBorelOfTwoBorelIso.inv.app A' ≫ ofTwoBorel.map j₁
  let j : B ⟶ ofTwoBorel.obj (borelCofibre φ) :=
    toTwoBorelOfTwoBorelIso.inv.app B ≫ ofTwoBorel.map j₂
  have hi : i'.hom = SequentialSpectrum.ofOther.map j₁.hom := rfl
  have hj : j.hom = SequentialSpectrum.ofOther.map j₂.hom := rfl
  refine ⟨_, i', j, (SequentialSpectrum.stableEquivalences_toOther_iff j.hom).1 ?_, fun k x => ?_⟩
  · rw [hj]
    exact fun k => (hcone k).1
  rw [hi, hj]
  generalize hy : s.hom.homotopyGroupMap k x = y
  generalize hz : i.hom.homotopyGroupMap k x = z
  have e₁ := SequentialSpectrum.homotopyGroupEquivOther_map k s.hom x
  have e₂ := SequentialSpectrum.homotopyGroupEquivOther_map k i.hom x
  rw [hy] at e₁
  rw [hz] at e₂
  have h := (hcone k).2 (A.toSequentialSpectrum.homotopyGroupToOther k x)
  refine SequentialSpectrum.homotopyGroupToOther_injective _ k ?_
  have e₃ := SequentialSpectrum.homotopyGroupEquivOther_map k
    (SequentialSpectrum.ofOther.map j₁.hom) y
  have e₄ := SequentialSpectrum.homotopyGroupEquivOther_map k
    (SequentialSpectrum.ofOther.map j₂.hom) z
  have e₅ := congrArg Multiplicative.toAdd (map_inv
    ((SequentialSpectrum.ofOther.obj (borelCofibre φ).V).homotopyGroupEquivOther k)
    (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.ofOther.map j₂.hom) k z))
  refine (e₃.trans ?_).trans (e₅.trans (congrArg Neg.neg e₄)).symm
  exact (congrArg (stableHomotopyMap j₁.hom k) e₁).trans
    (h.trans (congrArg (fun c => -stableHomotopyMap j₂.hom k c) e₂.symm))

end GSpectrum

namespace SequentialSpectrum.IsAndersonDual

variable {J : SequentialSpectrum.{0}}

/-- After a weak equivalence of its source, the suspension `Σᵈ Iℤ(1)` maps to `Σᵈ Hℂ` by a map
that is the inclusion of the periods in degree `d`. -/
theorem exists_suspended_periodMap (hJ : J.IsAndersonDual 0) (d : ℕ) :
    ∃ (H X : SequentialSpectrum.{0}) (θ : H.homotopyGroup d →* Multiplicative ℂ)
      (s : X ⟶ suspension^[d] J) (p : X ⟶ H),
      Function.Bijective θ ∧ (∀ k : ℤ, k ≠ d → Subsingleton (H.homotopyGroup k)) ∧
        weakEquivalences s ∧ Function.Injective (θ.comp (p.homotopyGroupMap d)) ∧
          Set.range (θ.comp (p.homotopyGroupMap d)) =
            {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} := by
  induction d with
  | zero =>
    obtain ⟨H, X, ι, s, f, hH, hs, hinj, hr⟩ := hJ.toOther.exists_periodMap
    let θ : (ofOther.obj H).homotopyGroup 0 →* Multiplicative ℂ := MonoidHom.mk'
      (fun x => Multiplicative.ofAdd (ι ((ofOther.obj H).homotopyGroupToOther 0 x))) fun x y =>
        congrArg Multiplicative.ofAdd ((congrArg ι
            ((ofOther.obj H).homotopyGroupToOther_mul 0 x y)).trans
          (hH.1.map_add _ _))
    have key : ⇑(θ.comp (Hom.homotopyGroupMap (ofOther.map f) 0)) = Multiplicative.ofAdd ∘
        (ι ∘ Canon.StableHomotopy.Spectrum.stableHomotopyMap f 0) ∘
          (ofOther.obj X).homotopyGroupToOther 0 :=
      funext fun x => congrArg (fun c => Multiplicative.ofAdd (ι c))
        (homotopyGroupEquivOther_map 0 (ofOther.map f) x)
    refine ⟨ofOther.obj H, ofOther.obj X, θ, ofOther.map s, ofOther.map f,
      Multiplicative.ofAdd.bijective.comp (hH.2.1.comp
        ⟨homotopyGroupToOther_injective _ 0, homotopyGroupToOther_surjective _ 0⟩),
      fun k hk => (subsingleton_toOther_iff k).1 (hH.2.2 k hk),
      (stableEquivalences_toOther_iff (ofOther.map s)).1 hs, ?_, ?_⟩
    · refine key.symm ▸ ?_
      exact Multiplicative.ofAdd.injective.comp
        (hinj.comp (homotopyGroupToOther_injective _ 0))
    · refine (congrArg Set.range key).trans ?_
      rw [Set.range_comp]
      refine (congrArg _
          (((ofOther.obj X).homotopyGroupToOther_surjective 0).range_comp _)).trans ?_
      refine (congrArg _ hr).trans ?_
      refine Set.ext fun ζ => ⟨?_, fun h => ⟨Multiplicative.toAdd ζ, ?_, rfl⟩⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
        exact Complex.exp_eq_one_iff.2 ⟨l, zsmul_eq_mul _ _⟩
      · obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 h
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨l, (zsmul_eq_mul _ _).trans hl.symm⟩
  | succ d ih =>
    obtain ⟨H, X, θ, s, p, hθ, hH, hs, hinj, hr⟩ := ih
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    let e := H.suspensionHomotopyGroupEquiv d
    let c := X.suspensionHomotopyGroupEquiv d
    have key : ⇑((θ.comp e.symm.toMonoidHom).comp
        ((suspensionMap p).homotopyGroupMap (d + 1))) = ⇑(θ.comp
            (p.homotopyGroupMap d)) ∘ c.symm := by
      funext x
      obtain ⟨y, rfl⟩ := c.surjective x
      show θ (e.symm _) = θ (p.homotopyGroupMap d (c.symm (c y)))
      rw [c.symm_apply_apply, Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv]
      exact congrArg θ (e.symm_apply_apply _)
    refine ⟨H.suspension, X.suspension, θ.comp e.symm.toMonoidHom, suspensionMap s,
      suspensionMap p, hθ.comp e.symm.bijective, fun k hk => ?_,
      weakEquivalences_suspensionMap s hs, ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j : ℤ, k = j + 1 := ⟨k - 1, by ring⟩
      have := hH j fun h => hk (by rw [h])
      exact (H.suspensionHomotopyGroupEquiv j).symm.toEquiv.subsingleton
    · rw [key]
      exact hinj.comp c.symm.injective
    · rw [key, c.symm.surjective.range_comp, hr]

/-- Every `Iℤ(1)` has a real exponential inclusion in every degree. -/
theorem exists_isRealExponentialInclusion (hJ : J.IsAndersonDual 0) (d : ℕ) :
    ∃ (C : GSpectrum.{0} ℤˣ)
      (i : GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj (suspension^[d] J)) ⟶ C),
      GSpectrum.IsRealExponentialInclusion J d i := by
  obtain ⟨H, X, θ, s, p, hθ, hH, hs, hinj, hr⟩ := hJ.exists_suspended_periodMap d
  let A : GSpectrum.{0} ℤˣ := (GSpectrum.trivial ℤˣ).obj H
  let B : GSpectrum.{0} ℤˣ := GSpectrum.gammaTwist A
  let P : GSpectrum.{0} ℤˣ := GSpectrum.prod A B
  let T : GSpectrum.{0} ℤˣ := GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj X)
  let a : T ⟶ GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj (suspension^[d] J)) :=
    GSpectrum.signLoopMap (GSpectrum.suspensionMap ((GSpectrum.trivial ℤˣ).map s))
  let b : T ⟶ B :=
    GSpectrum.signLoopMap (GSpectrum.suspensionMap ((GSpectrum.trivial ℤˣ).map p))
  let m : T ⟶ P := GSpectrum.prodLift 0 b
  have ha : weakEquivalences a.hom :=
    (weakEquivalences_loopMap_iff _).2 (weakEquivalences_suspensionMap s hs)
  obtain ⟨C, i, j, hj, hij⟩ := GSpectrum.exists_map_of_borelWeakEquivalences a ha m
  refine ⟨C, i, hJ, fun k hk => ?_, ?_⟩
  · have := hH k hk
    have hB : Subsingleton (B.toSequentialSpectrum.homotopyGroup k) :=
      (Equiv.ofBijective _ (H.weakEquivalences_loopUnit k)).symm.subsingleton
    have hP : Subsingleton (P.toSequentialSpectrum.homotopyGroup k) :=
      ⟨fun z w => homotopyGroupMap_prod_injective k
        ((hH k hk).elim _ _) (hB.elim _ _)⟩
    exact @Function.Surjective.subsingleton _ _ _ hP (hj k).2
  let eB : H.homotopyGroup d ≃* B.toSequentialSpectrum.homotopyGroup d :=
    MulEquiv.ofBijective _ (H.weakEquivalences_loopUnit d)
  let pA : P.toSequentialSpectrum.homotopyGroup d →* H.homotopyGroup d :=
    (prodFst H B.toSequentialSpectrum).homotopyGroupMap d
  let pB : P.toSequentialSpectrum.homotopyGroup d →* B.toSequentialSpectrum.homotopyGroup d :=
    (prodSnd H B.toSequentialSpectrum).homotopyGroupMap d
  have hpair : Function.Bijective fun z => (pA z, pB z) := by
    refine ⟨fun z w h => homotopyGroupMap_prod_injective _ (Prod.ext_iff.1 h).1
        (Prod.ext_iff.1 h).2,
      fun uv => ⟨Hom.homotopyGroupMap (prodLift (𝟙 H)
          (0 : H ⟶ B.toSequentialSpectrum)) d uv.1 *
        Hom.homotopyGroupMap (prodLift (0 : B.toSequentialSpectrum ⟶ H)
          (𝟙 B.toSequentialSpectrum)) d uv.2, Prod.ext ?_ ?_⟩⟩
    · refine (pA.map_mul _ _).trans (Eq.trans (congrArg₂ (· * ·)
        ((Hom.homotopyGroupMap_comp _ _ _ uv.1).symm.trans (Hom.homotopyGroupMap_id _ _))
        ((Hom.homotopyGroupMap_comp _ _ _ uv.2).symm.trans
          (homotopyGroupMap_zero_apply _ _))) (mul_one _))
    · refine (pB.map_mul _ _).trans (Eq.trans (congrArg₂ (· * ·)
        ((Hom.homotopyGroupMap_comp _ _ _ uv.1).symm.trans (homotopyGroupMap_zero_apply _ _))
        ((Hom.homotopyGroupMap_comp _ _ _ uv.2).symm.trans (Hom.homotopyGroupMap_id _ _)))
          (one_mul _))
  obtain ⟨e, hconj, hper⟩ := Complex.exists_addEquiv_prod_conj
  let π₁ := θ.comp pA
  let π₂ := (θ.comp eB.symm.toMonoidHom).comp pB
  let ι : P.toSequentialSpectrum.homotopyGroup d →* Multiplicative ℂ := MonoidHom.mk'
    (fun z => Multiplicative.ofAdd
      (e (Multiplicative.toAdd (π₁ z), Multiplicative.toAdd (π₂ z)))) fun z w => by
      rw [π₁.map_mul, π₂.map_mul, toAdd_mul, toAdd_mul, ← Prod.mk_add_mk, map_add, ofAdd_add]
  have hι : ∀ z, ι z = Multiplicative.ofAdd
      (e (Multiplicative.toAdd (π₁ z), Multiplicative.toAdd (π₂ z))) := fun z => rfl
  have hιbij : Function.Bijective ι := by
    rw [funext hι]
    exact Multiplicative.ofAdd.bijective.comp (e.bijective.comp
      (((Multiplicative.toAdd.bijective.comp hθ).prodMap
        (Multiplicative.toAdd.bijective.comp (hθ.comp eB.symm.bijective))).comp hpair))
  let ej := MulEquiv.ofBijective (Hom.homotopyGroupMap j.hom (d : ℤ)) (hj d)
  let η : C.toSequentialSpectrum.homotopyGroup d →* Multiplicative ℂ :=
    (ι.comp ej.symm.toMonoidHom)⁻¹
  have hη : ∀ z, η (j.hom.homotopyGroupMap d z) = (ι z)⁻¹ := fun z =>
    congrArg (fun w => (ι w)⁻¹) (ej.symm_apply_apply z)
  have hu : Function.Bijective (Hom.homotopyGroupMap
      (Y := T.toSequentialSpectrum) X.loopUnit (d : ℤ)) := X.weakEquivalences_loopUnit d
  have key : ∀ x, η (i.hom.homotopyGroupMap d (a.hom.homotopyGroupMap d
      (Hom.homotopyGroupMap (Y := T.toSequentialSpectrum) X.loopUnit d x))) =
        θ (p.homotopyGroupMap d x) := by
    intro x
    let w := Hom.homotopyGroupMap (Y := T.toSequentialSpectrum) X.loopUnit d x
    have h₁ : pA (m.hom.homotopyGroupMap d w) = 1 :=
      (Hom.homotopyGroupMap_comp m.hom (prodFst _ _) _ w).symm.trans
        (homotopyGroupMap_zero_apply (d : ℤ) w)
    have h₂ : eB.symm (pB (m.hom.homotopyGroupMap d w)) = p.homotopyGroupMap d x := by
      refine eB.symm_apply_eq.2 ?_
      refine ((Hom.homotopyGroupMap_comp m.hom (prodSnd _ _) _ w).symm.trans
        (Hom.homotopyGroupMap_comp X.loopUnit b.hom _ x).symm).trans ?_
      exact Hom.homotopyGroupMap_comp p H.loopUnit _ x
    rw [hij, map_inv, hη, inv_inv, hι]
    show Multiplicative.ofAdd (e (Multiplicative.toAdd (θ (pA _)),
      Multiplicative.toAdd (θ (eB.symm (pB _))))) = _
    rw [h₁, h₂, map_one, toAdd_one]
    exact congrArg Multiplicative.ofAdd (hper _ ((Set.ext_iff.1 hr _).1 ⟨x, rfl⟩))
  refine ⟨η, ?_, fun c => ?_, ?_, ?_⟩
  · exact (Equiv.inv (Multiplicative ℂ)).bijective.comp (hιbij.comp ej.symm.bijective)
  · obtain ⟨z, rfl⟩ := (hj d).2 c
    have hact : j.hom ≫ C.actMap (-1) = P.actMap (-1) ≫ j.hom :=
      SequentialSpectrum.hom_ext fun n x => (j.hom_act n (-1) x).symm
    show Multiplicative.toAdd (η (Hom.homotopyGroupMap (C.actMap (-1)) d
        (Hom.homotopyGroupMap j.hom d z))) = (starRingEnd ℂ) (Multiplicative.toAdd (η
          (Hom.homotopyGroupMap j.hom d z)))
    rw [show Hom.homotopyGroupMap (C.actMap (-1)) d (Hom.homotopyGroupMap j.hom d z) =
      Hom.homotopyGroupMap j.hom d (Hom.homotopyGroupMap (P.actMap (-1)) d z) from
        (Hom.homotopyGroupMap_comp _ _ _ z).symm.trans ((congrArg
          (fun f => Hom.homotopyGroupMap f (d : ℤ) z) hact).trans
            (Hom.homotopyGroupMap_comp _ _ _ z)), hη]
    refine Eq.trans ?_ (congrArg (fun v => (starRingEnd ℂ) (Multiplicative.toAdd v)) (hη z)).symm
    show Multiplicative.toAdd (Multiplicative.ofAdd (e (_, _)))⁻¹ =
      (starRingEnd ℂ) (Multiplicative.toAdd (Multiplicative.ofAdd (e (_, _)))⁻¹)
    rw [toAdd_inv,
      toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, map_neg]
    have h₁ : π₁ (Hom.homotopyGroupMap (P.actMap (-1)) d z) = π₁ z :=
      congrArg θ ((Hom.homotopyGroupMap_comp _ _ _ z).symm.trans rfl)
    have h₂ : π₂ (Hom.homotopyGroupMap (P.actMap (-1)) d z) = (π₂ z)⁻¹ := by
      refine Eq.trans (congrArg (θ.comp eB.symm.toMonoidHom) ?_) (map_inv _ (pB z))
      refine Eq.trans ?_ (SequentialSpectrum.homotopyGroupMap_eq_inv_of_loopUnit_comp H
        (B.actMap (-1)) rfl (d : ℤ) (pB z))
      exact (Hom.homotopyGroupMap_comp _ _ _ z).symm.trans
        ((congrArg (fun f => Hom.homotopyGroupMap f (d : ℤ) z)
          (show _ = prodSnd H B.toSequentialSpectrum ≫ B.actMap (-1) from
            SequentialSpectrum.hom_ext fun _ _ => rfl)).trans
            (Hom.homotopyGroupMap_comp (prodSnd H B.toSequentialSpectrum) (B.actMap (-1)) _ z))
    rw [h₁, h₂, toAdd_inv, hconj]
  · intro c c' h
    obtain ⟨w, rfl⟩ := (ha d).2 c
    obtain ⟨w', rfl⟩ := (ha d).2 c'
    obtain ⟨x, rfl⟩ := hu.2 w
    obtain ⟨x', rfl⟩ := hu.2 w'
    have h' := congrArg η h
    rw [key, key] at h'
    exact congrArg _ (congrArg _ (hinj h'))
  · rw [← hr]
    refine ((hu.2.range_comp _).trans ((ha d).2.range_comp _)).symm.trans ?_
    exact congrArg Set.range (funext key)

/-- Every `Iℤ(1)` has a real exponential sequence in every degree. -/
theorem nonempty_realExponentialSequence (hJ : J.IsAndersonDual 0) (d : ℕ) :
    Nonempty (GSpectrum.RealExponentialSequence J d) := by
  obtain ⟨C, i, hi⟩ := hJ.exists_isRealExponentialInclusion d
  exact ⟨⟨GSpectrum.fiber i,
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map (GSpectrum.fiberProjection i),
    C, i, hi, Iso.refl _, (Category.id_comp _).symm⟩⟩

end SequentialSpectrum.IsAndersonDual
