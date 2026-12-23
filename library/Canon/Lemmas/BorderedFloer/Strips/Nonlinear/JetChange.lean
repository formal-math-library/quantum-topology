/-
The pulled back equation at the weak jets of two readings of one map.
-/
import Canon.Lemmas.BorderedFloer.Strips.Linear.Transfer
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ValueFactor

/-!
# Jets under changes of coordinates

Sections of class `W^{1,p}` have jets almost everywhere only.  If on an open set one section is
the transfer of another, so are their jets, and at a single jet the pulled back equations of two
fibre coordinates are compared on an affine representative.

## Main results

* `BorderedFloer.Strips.Linear.Transfer.ae_jet_eq_jetField`: the jets of related sections.
* `BorderedFloer.Strips.jetExpr_jetField`: the change of the equation at a jet.
* `BorderedFloer.Strips.fderiv_jetExpr`: the equation at a jet in the coordinates of the target.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

namespace Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A section that vanishes on an open set has vanishing jets there. -/
theorem ae_jet_eq_zero (ξ : TR.StripSections d p) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOs : O ⊆ strip) (h : EqOn (CR.rep ξ) 0 O) :
    ∀ᵐ x ∂volume.restrict O, CR.jet ξ x = 0 := by
  have hle : (volume : Measure (ℝ × ℝ)).restrict O ≤ volume.restrict strip :=
    Measure.restrict_mono hOs le_rfl
  have hval : (fun x => (CR.jet ξ x).1) =ᵐ[volume.restrict O] fun _ => (0 : Fin d → ℂ) :=
    ((CR.rep_ae_eq ξ).filter_mono (ae_mono hle)).trans
      ((ae_restrict_mem hO.measurableSet).mono fun x hx => h hx)
  have hzero : ∀ e : ℝ × ℝ, HasWeakPartial O e (fun _ => (0 : Fin d → ℂ)) fun _ => 0 := fun e =>
    hasWeakPartial_zero O e
  let P₁ := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  let P₂ := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  have e₁ := ((ξ.2.1.1.mono hOs).congr hval EventuallyEq.rfl).ae_eq (hzero (1, 0))
    ((P₁.comp_memLp' (Lp.memLp (CR.jet ξ))).mono_measure hle) (MemLp.zero (p := p))
  have e₂ := ((ξ.2.1.2.mono hOs).congr hval EventuallyEq.rfl).ae_eq (hzero (0, 1))
    ((P₂.comp_memLp' (Lp.memLp (CR.jet ξ))).mono_measure hle) (MemLp.zero (p := p))
  rw [hO.interior_eq] at e₁ e₂
  filter_upwards [hval, e₁, e₂] with x h₀ h₁ h₂
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

/-- **The jets of related sections.**  Where one section is the transfer of another, so are
their jets. -/
theorem Transfer.ae_jet_eq_jetField (τ : Transfer d) (hp : p ≠ ⊤) {ξ ζ : TR.StripSections d p}
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOs : O ⊆ strip)
    (h : ∀ x ∈ O, CR.rep ζ x = τ.mult x (CR.rep ξ (holoMap τ.map x))) :
    ∀ᵐ x ∂volume.restrict O, CR.jet ζ x = τ.jetField x (CR.jet ξ (holoMap τ.map x)) := by
  have hle : (volume : Measure (ℝ × ℝ)).restrict O ≤ volume.restrict strip :=
    Measure.restrict_mono hOs le_rfl
  filter_upwards [ae_jet_eq_zero (ζ - τ.pullSection p ξ) hO hOs fun x hx => by
      rw [map_sub, Pi.sub_apply, h x hx, τ.rep_pullSection hp ξ (hOs hx), sub_self]
      rfl,
    ae_mono hle (τ.jet_pullSection hp ξ),
    ae_mono hle (Lp.coeFn_sub (CR.jet ζ) (CR.jet (τ.pullSection p ξ)))] with x h₀ h₁ h₂
  refine (sub_eq_zero.1 ?_).trans h₁
  exact h₂.symm.trans h₀

end Linear

/-- The derivative of a change on pairs in the two coordinate directions. -/
private theorem planeMul_basis (c : ℂ) :
    planeMul c (1, 0) = (c.re, c.im) ∧ planeMul c (0, 1) = (-c.im, c.re) := by
  simp [planeMul_apply]

open Linear in
/-- **The change at a jet.**  If near a point the field of a transfer takes one fibre coordinate
to the other up to the map `g` of the target, the pulled back equations at a jet and at its
transfer differ by the factor. -/
theorem jetExpr_jetField (τ : Transfer 1) {Qi Qk : Type*} [NormedAddCommGroup Qi]
    [NormedSpace ℝ Qi] [NormedAddCommGroup Qk] [NormedSpace ℝ Qk] {Si Sk : Set (ℝ × ℝ)}
    (hSi : IsOpen Si) (hSk : IsOpen Sk) {Bi Bk : Set (Fin 1 → ℂ)} (hBi : IsOpen Bi)
    (hBk : IsOpen Bk) {Pi Pk : ℝ × ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ)}
    (hPi : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => Pi q.1 q.2) (Si ×ˢ Bi))
    (hPk : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => Pk q.1 q.2) (Sk ×ˢ Bk))
    (hPi' : ∀ x ∈ Si, ∀ v ∈ Bi, (fderiv ℝ (Pi x) v).IsInvertible)
    (hPk' : ∀ x ∈ Sk, ∀ v ∈ Bk, (fderiv ℝ (Pk x) v).IsInvertible)
    {ji : TR.LeadCoeff 1 Qi} {jk : TR.LeadCoeff 1 Qk} {bi : Qi} {bk : Qk} {x : ℝ × ℝ}
    (hx : x ∈ Sk) (hxs : toC x ∈ τ.map.source) (hc : deriv τ.map (toC x) ≠ 0)
    (hTx : holoMap τ.map x ∈ Si) {j : TR.Jet 1} (hv : j.1 ∈ Bi) (hw : τ.mult x j.1 ∈ Bk)
    {g : ℂ → ℂ} {G : ℂ →L[ℝ] ℂ}
    (hg : HasFDerivAt g G (scalarEquiv (Pi (holoMap τ.map x) j.1)))
    (hrel : ∀ᶠ q in 𝓝 (x, j.1), scalarEquiv (Pk q.1 (τ.mult q.1 q.2)) =
      g (scalarEquiv (Pi (holoMap τ.map q.1) q.2)))
    {A A' S S' : ℂ →L[ℝ] ℂ}
    (hji : ji (holoMap τ.map x) (bi, Pi (holoMap τ.map x) j.1) = scalarMap (deformedLead A S))
    (hjk : jk x (bk, Pk x (τ.mult x j.1)) = scalarMap (deformedLead A' S'))
    (hA : ∀ v, A (A v) = -v) (hA' : ∀ v, A' (A' v) = -v) (hS : ∀ v, S (S v) = -v)
    (hSc : ∀ v, deriv τ.map (toC x) * S' v = S (deriv τ.map (toC x) * v))
    (hG : ∀ v, A' (G v) = G (A v)) :
    TR.jetExpr (pullLead Pk jk) (pullZero Sk Pk jk) x (bk, τ.jetField x j) =
      pulledFactor (fderiv ℝ (Pi (holoMap τ.map x)) j.1) (fderiv ℝ (Pk x) (τ.mult x j.1))
        (valueFactor A S (deriv τ.map (toC x)) G)
        (TR.jetExpr (pullLead Pi ji) (pullZero Si Pi ji) (holoMap τ.map x) (bi, j)) := by
  set c := deriv τ.map (toC x)
  set y := holoMap τ.map x
  set L : ℝ × ℝ →L[ℝ] (Fin 1 → ℂ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight j.2.1 +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight j.2.2
  set ηi : ℝ × ℝ → (Fin 1 → ℂ) := fun z => j.1 + L (z - y)
  set ηk : ℝ × ℝ → (Fin 1 → ℂ) := fun z => τ.mult z (ηi (holoMap τ.map z))
  have hT : HasDerivAt τ.map c (toC x) :=
    ((τ.differentiableOn _ hxs).differentiableAt (τ.map.open_source.mem_nhds hxs)).hasDerivAt
  have hT' : HasFDerivAt (holoMap τ.map) (planeMul c) x := hasFDerivAt_holoMap hT
  have hLi : HasFDerivAt ηi L y :=
    (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)).const_add j.1
  have hiy : ηi y = j.1 := by simp [ηi]
  have hmult : HasFDerivAt τ.mult (fderiv ℝ τ.mult x) x :=
    (τ.smooth.differentiable (by simp) x).hasFDerivAt
  have hLk := hmult.clm_apply (hLi.comp x hT')
  have hky : ηk x = τ.mult x j.1 := by simp only [ηk, ← hiy]; rfl
  -- small open sets about the point and its image
  set N := Si ∩ ηi ⁻¹' Bi
  have hN : IsOpen N := hSi.inter (hBi.preimage (by fun_prop))
  have hyN : y ∈ N := ⟨hTx, by simpa [hiy] using hv⟩
  have hTc : ContinuousAt (holoMap τ.map) x := hT'.continuousAt
  have hkc : ContinuousAt ηk x := hLk.continuousAt
  have hev : ∀ᶠ z in 𝓝 x, z ∈ Sk ∧ holoMap τ.map z ∈ N ∧ ηk z ∈ Bk ∧
      scalarEquiv (Pk z (ηk z)) = g (scalarEquiv
        (Pi (holoMap τ.map z) (ηi (holoMap τ.map z)))) := by
    refine (hSk.eventually_mem hx).and ((hTc.eventually_mem (hN.mem_nhds hyN)).and
      ((hkc.eventually_mem (hBk.mem_nhds (by rw [hky]; exact hw))).and ?_))
    have hpair : Tendsto (fun z => (z, ηi (holoMap τ.map z))) (𝓝 x) (𝓝 (x, j.1)) := by
      rw [← hiy]
      exact tendsto_id.prodMk_nhds (hLi.continuousAt.tendsto.comp hTc.tendsto)
    exact hpair.eventually hrel
  obtain ⟨M, hM, hMo, hxM⟩ := eventually_nhds_iff.1 hev
  have key := jetExpr_change (ji := ji) (jk := jk) (bi := bi) (bk := bk) hN.uniqueDiffOn
    hMo.uniqueDiffOn hBi hBk (hPi.mono (prod_mono inter_subset_left Subset.rfl))
    (hPk.mono (prod_mono (fun z hz => (hM z hz).1) Subset.rfl))
    (fun z hz => hPi' z hz.1) (fun z hz => hPk' z (hM z hz).1) (ηi := ηi) (ηk := ηk) hxM hT hc
    (eventually_nhdsWithin_of_forall fun z hz => (hM z hz).2.1)
    (fun z hz => hz.2) (fun z hz => (hM z hz).2.2.1) hLi.differentiableAt.differentiableWithinAt
    hLk.differentiableAt.differentiableWithinAt (by rw [hiy]; exact hg)
    (eventually_nhdsWithin_of_forall fun z hz => (hM z hz).2.2.2)
    (by rw [hiy]; exact hji) (by rw [hky]; exact hjk) hA hA' hS hSc hG
  have hi0 : fderivWithin ℝ ηi N y = L := by
    rw [fderivWithin_of_isOpen hN hyN, hLi.fderiv]
  have hk0 : ∀ e, fderivWithin ℝ ηk M x e =
      τ.mult x (L (planeMul c e)) + fderiv ℝ τ.mult x e j.1 := fun e => by
    rw [fderivWithin_of_isOpen hMo hxM, show fderiv ℝ ηk x = _ from hLk.fderiv]
    simp [hiy, ContinuousLinearMap.flip_apply, y]
  obtain ⟨h10, h01⟩ := planeMul_basis c
  have hzk : ∀ z, pullZero M Pk jk x z = pullZero Sk Pk jk x z := fun z => by
    simp only [pullZero, fderivWithin_of_isOpen hMo hxM, fderivWithin_of_isOpen hSk hx]
  have hzi : ∀ z, pullZero N Pi ji y z = pullZero Si Pi ji y z := fun z => by
    simp only [pullZero, fderivWithin_of_isOpen hN hyN, fderivWithin_of_isOpen hSi hTx]
  have hj : τ.jetField x j = (τ.mult x j.1,
      τ.mult x (c.re • j.2.1 + c.im • j.2.2) + fderiv ℝ τ.mult x (1, 0) j.1,
      τ.mult x ((-c.im) • j.2.1 + c.re • j.2.2) + fderiv ℝ τ.mult x (0, 1) j.1) :=
    τ.jetField_apply x j
  rw [show holoMap τ.map x = y from rfl, hiy, hky, hi0, hk0, hk0, h10, h01] at key
  simp only [TR.jetExpr, hzk, hzi, hj] at key ⊢
  simpa [L] using key

variable {d : ℕ} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- **The equation at a jet** in the coordinates of the target is the fibre derivative of the
pulled back one. -/
theorem fderiv_jetExpr {S : Set (ℝ × ℝ)} (hS : IsOpen S) {B : Set (Fin d → ℂ)} (hB : IsOpen B)
    {P : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ)}
    (hP : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (S ×ˢ B))
    (hinv : ∀ x ∈ S, ∀ v ∈ B, (fderiv ℝ (P x) v).IsInvertible) (jl : TR.LeadCoeff d Q) {x : ℝ × ℝ}
    (hx : x ∈ S) {j : TR.Jet d} (hv : j.1 ∈ B) (c : Q) :
    fderiv ℝ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (x, j.1) ((1, 0), j.2.1) +
        jl x (c, P x j.1)
          (fderiv ℝ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (x, j.1) ((0, 1), j.2.2)) =
      fderiv ℝ (P x) j.1 (TR.jetExpr (pullLead P jl) (pullZero S P jl) x (c, j)) := by
  obtain ⟨h2, h1⟩ := fibre_deriv_eq hS.uniqueDiffOn hB hP hx hv
  rw [fderivWithin_of_isOpen (hS.prod hB) (show (x, j.1) ∈ S ×ˢ B from ⟨hx, hv⟩)] at h1 h2
  set D := fderiv ℝ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (x, j.1)
  have hD : ∀ (e : ℝ × ℝ) (a : Fin d → ℂ), D (e, a) =
      fderivWithin ℝ (fun y => P y j.1) S x e + fderiv ℝ (P x) j.1 a := fun e a => by
    rw [h1, h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ← map_add]
    simp
  simp only [hD, TR.jetExpr, pullLead, pullZero, map_add, ContinuousLinearMap.comp_apply,
    (hinv x hx _ hv).self_apply_inverse]
  abel

end BorderedFloer.Strips
