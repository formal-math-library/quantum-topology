/-
A saddle that splits off a circle without crossings pulls one back to the variable of its component.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.IntegralValue
import Canon.Bridge.Proofs.LevineZemke.Assembly
import Canon.Bridge.Proofs.LevineZemke.Concordance
import Canon.Bridge.Proofs.LevineZemke.FreeCircle
import Canon.Bridge.Proofs.LevineZemke.Pruning
import Canon.Bridge.Proofs.LevineZemke.PullbackClosure
import Canon.Bridge.Proofs.LevineZemke.SaddleStep
import Canon.Lemmas.Combinatorics.SaddleGraphSquares

/-!
# Splitting off a circle without crossings

Let a cobordism without births and deaths of Euler characteristic `-1` join each component of the
lower link to one of the upper link, and one of them also to a further upper component without
crossings.  Going down and up again the maps give a linear form in the upper dots, and on homology
the variables of the circles of one piece of the surface have one product with it.  At the circle
without crossings this leaves in the linear form of going up and down the dot of the component
that splits alone.

## Main results

* `Canon.LinkHomology.eqOnHomology_pullback_pullback_one`: down and up twice.
* `Canon.LinkHomology.coeff_eq_zero_of_free`: the other coefficients vanish.
* `Knot.exists_pullback_one_eq_smul_X`: for chain maps that pull dots back.
* `Knot.exists_pullback_eq_smul_X_of_split`: from the cobordism.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

attribute [local instance] Mat_.linear

namespace SaddleGraph

/-- Pulling back is additive. -/
theorem pullback_add {ι κ : Type*} (g : SaddleGraph ι κ) (p q : MvPolynomial κ ℤ) :
    g.pullback (p + q) = g.pullback p + g.pullback q := by
  rw [pullback, map_add, mul_add, bornCoeff_add]
  rfl

/-- Pulling back commutes with integral multiples. -/
theorem pullback_zsmul {ι κ : Type*} (g : SaddleGraph ι κ) (n : ℤ) (p : MvPolynomial κ ℤ) :
    g.pullback (n • p) = n • g.pullback p :=
  map_zsmul (AddMonoidHom.mk' g.pullback g.pullback_add) n p

end SaddleGraph

namespace Knot

open Canon Canon.ClarkMorrisonWalker Canon.LinkHomology
open Canon.VirtualTangleDiagram (gaussianClass)
open MvPolynomial (X)

variable {Z W : Σ P : Diagram.PD, P.Orientation} {F : Frame Z} {G : Frame W}
  {S : LinkCobordism F.link G.link}

/-- A labelled cobordism has in one component of its graph the ends of a connected piece. -/
theorem component_eq_of_isPreconnected {g : SaddleGraph (Fin F.n) (Fin G.n)}
    (h : S.IsLabelledBy g) {C : Set Canon.SpaceTime} (hC : C ⊆ S.surface) (hCc : IsPreconnected C)
    {i : Fin F.n} {a : ℝ} (ha : (F.link i a, (0 : ℝ)) ∈ C) {j : Fin G.n} {b : ℝ}
    (hb : (G.link j b, (1 : ℝ)) ∈ C) : g.component (.inl i) = g.component (g.root j) := by
  obtain ⟨f, hf, -, hbot, htop⟩ := h
  have hpre : IsPreconnected (Subtype.val ⁻¹' C : Set S.surface) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.1 (by
      rwa [Subtype.image_preimage_coe, Set.inter_eq_right.2 hC])
  rw [← hbot ⟨_, hC ha⟩ i a rfl, ← htop ⟨_, hC hb⟩ j b rfl]
  exact hf.apply_eq_of_isPreconnected hpre ha hb

end Knot

namespace Canon.LinkHomology

open MvPolynomial (X)

/-- **Down and up twice.**  Let chain maps `Φ` and `Φ'` between two drawn links pull dots back along
`g` one way round, and along `g'`, up to the sign `ε`, the other way round.  Then the action of the
form of going up and down, pulled back, is that sign times the square of that of going down and
up. -/
theorem eqOnHomology_pullback_pullback_one {V Y : DrawnDiagram}
    {Φ : Chains GaussianInt V.diagram →ₗ[GaussianInt] Chains GaussianInt Y.diagram}
    {Φ' : Chains GaussianInt Y.diagram →ₗ[GaussianInt] Chains GaussianInt V.diagram}
    (hΦ : khovanovDifferential GaussianInt Y.diagram ∘ₗ Φ =
      Φ ∘ₗ khovanovDifferential GaussianInt V.diagram)
    (hΦ' : khovanovDifferential GaussianInt V.diagram ∘ₗ Φ' =
      Φ' ∘ₗ khovanovDifferential GaussianInt Y.diagram)
    {g : SaddleGraph (Fin V.link.numComponents) (Fin Y.link.numComponents)}
    {g' : SaddleGraph (Fin Y.link.numComponents) (Fin V.link.numComponents)} {ε : ℤˣ}
    (hV : ∀ q, EqOnHomology GaussianInt (Φ' ∘ₗ componentAction GaussianInt Y q ∘ₗ Φ)
      (componentAction GaussianInt V (g.pullback q)))
    (hY : ∀ q, EqOnHomology GaussianInt (Φ ∘ₗ componentAction GaussianInt V q ∘ₗ Φ')
      ((ε : ℤ) • componentAction GaussianInt Y (g'.pullback q))) :
    EqOnHomology GaussianInt
      ((ε : ℤ) • componentAction GaussianInt Y (g'.pullback (g.pullback 1)))
      (componentAction GaussianInt Y (g'.pullback 1 * g'.pullback 1)) := by
  let actV := componentAction GaussianInt V
  let actY := componentAction GaussianInt Y
  have hΦ'Φ : EqOnHomology GaussianInt (Φ' ∘ₗ Φ) (actV (g.pullback 1)) := by
    refine (EqOnHomology.of_eq ?_).trans (hV 1)
    rw [map_one]
    rfl
  have hΦΦ' : EqOnHomology GaussianInt (Φ ∘ₗ Φ') ((ε : ℤ) • actY (g'.pullback 1)) := by
    refine (EqOnHomology.of_eq ?_).trans (hY 1)
    rw [map_one]
    rfl
  refine (hY (g.pullback 1)).symm.trans (((hΦ'Φ.symm.comp_right hΦ').comp_left hΦ).trans ?_)
  show EqOnHomology GaussianInt ((Φ ∘ₗ Φ') ∘ₗ (Φ ∘ₗ Φ')) _
  have hsq : ((ε : ℤ) • actY (g'.pullback 1)) ∘ₗ ((ε : ℤ) • actY (g'.pullback 1)) =
      actY (g'.pullback 1 * g'.pullback 1) := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]
    exact (map_mul actY _ _).symm
  refine EqOnHomology.trans ?_ (EqOnHomology.of_eq hsq)
  refine (hΦΦ'.comp_right (k := Φ ∘ₗ Φ') ?_).trans (hΦΦ'.comp_left ?_)
  · rw [← LinearMap.comp_assoc, hΦ, LinearMap.comp_assoc, hΦ', LinearMap.comp_assoc]
  · rw [LinearMap.comp_smul, LinearMap.smul_comp,
      khovanovDifferential_comp_componentAction GaussianInt Y _]

/-- **The linear form of going up and down is one variable.**  In `g'` each lower circle `m` is
joined to the vertex `k m` and `i` also to `l`, a component without crossings, and pulling back
the form gives the square of the form of `1`. -/
theorem coeff_eq_zero_of_free (Y : DrawnDiagram) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g' : SaddleGraph (Fin Y.link.numComponents) ι) {c : ι → ℤ}
    {d : Fin Y.link.numComponents → ℤ} (hd : g'.pullback 1 = ∑ j, d j • X j) (hd0 : d ≠ 0)
    {k : ι → Fin Y.link.numComponents} (hk : Function.Injective k)
    {l : Fin Y.link.numComponents} (hkl : ∀ m, k m ≠ l)
    (hfree : ∀ x, (Y.drawing.strand x).1 ≠ l) {i : ι}
    (hcomp : ∀ m, g'.component (.inl (k m)) = g'.component (g'.root m))
    (hl : g'.component (.inl l) = g'.component (g'.root i))
    (hsq : EqOnHomology GaussianInt (componentAction GaussianInt Y (g'.pullback (∑ m, c m • X m)))
      (componentAction GaussianInt Y (g'.pullback 1 * g'.pullback 1)))
    {m : ι} (hm : m ≠ i) : c m = 0 := by
  classical
  let actG := componentAction GaussianInt Y
  -- the variables of one piece
  let L' : MvPolynomial (Fin Y.link.numComponents) ℤ := g'.pullback 1
  have hX : ∀ (m : ι) (j : Fin Y.link.numComponents),
      g'.component (.inl j) = g'.component (g'.root m) →
        actG (g'.pullback (X m)) = actG (X j * L') := fun m j h =>
    g'.map_pullback_X_of_component_eq (ψ := actG.toLinearMap.toAddMonoidHom)
      (fun j q => componentAction_sq_mul _ j q) h
  -- at the circle without crossings
  let u : Fin Y.link.numComponents → ℤ := Pi.single (k i) 1 - Pi.single l 1
  have hu : ∀ j ≠ l, u l * d j + d l * u j = 0 := fun j hj => by
    refine mul_add_mul_eq_zero_of_free Y hfree u d ?_ hj
    refine EqOnHomology.of_eq ?_
    show actG ((∑ j, u j • X j) * ∑ j, d j • X j) = 0
    rw [← hd, show ∑ j, u j • (X j : MvPolynomial (Fin Y.link.numComponents) ℤ) = X (k i) - X l by
      simp [u, sub_smul, Finset.sum_sub_distrib, Pi.single_apply], sub_mul, map_sub,
      ← hX i _ (hcomp i), ← hX i _ hl, sub_self]
  have hdj : ∀ j ≠ l, j ≠ k i → d j = 0 := fun j hj hji => by
    have h := hu j hj
    simpa [u, Pi.single_apply, hj, hji, Ne.symm hj, Ne.symm (hkl i)] using h
  have hdl : d l ≠ 0 := fun h0 => hd0 (funext fun j => by
    rcases eq_or_ne j l with rfl | hj
    · exact h0
    rcases eq_or_ne j (k i) with rfl | hji
    · have h := hu _ hj
      simpa [u, Pi.single_apply, hj, Ne.symm hj, h0] using h
    · exact hdj j hj hji)
  let e : Fin Y.link.numComponents → ℤ := Function.extend k c 0
  have he : ∑ j, e j • (X j : MvPolynomial (Fin Y.link.numComponents) ℤ) = ∑ m, c m • X (k m) := by
    refine (Fintype.sum_of_injective k hk _ _ (fun j hj => ?_) fun m => ?_).symm
    · rw [show e j = 0 from Function.extend_apply' _ _ _ fun ⟨m, h⟩ => hj ⟨m, h⟩, zero_smul]
    · rw [show e (k m) = c m from hk.extend_apply _ _ _]
  have hfin := mul_add_mul_eq_zero_of_free Y hfree (e - d) d (j := k m) ?_ (hkl m)
  · have h1 : e l = 0 := Function.extend_apply' _ _ _ fun ⟨m, h⟩ => hkl m h
    have h2 : e (k m) = c m := hk.extend_apply _ _ _
    have h3 : d (k m) = 0 := hdj _ (hkl m) (hk.ne hm)
    simpa [h1, h2, h3, hdl] using hfin
  intro z hz
  show actG ((∑ j, (e - d) j • X j) * ∑ j, d j • X j) z - 0 ∈ _
  have hlin : actG (g'.pullback (∑ m, c m • X m)) = actG ((∑ j, e j • X j) * L') := by
    rw [he, Finset.sum_mul, map_sum]
    let p : MvPolynomial ι ℤ →+ Module.End GaussianInt
        (Chains GaussianInt Y.diagram) :=
      AddMonoidHom.mk' (fun q => actG (g'.pullback q)) fun q r => by
        rw [SaddleGraph.pullback_add, map_add]
    show p (∑ m, c m • X m) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_zsmul p, smul_mul_assoc, map_zsmul actG]
    exact congrArg (c m • ·) (hX m _ (hcomp m))
  have := hsq z hz
  rw [show componentAction GaussianInt Y = actG from rfl, hlin, ← LinearMap.sub_apply, ← map_sub,
    show g'.pullback 1 = L' from rfl, ← sub_mul] at this
  simpa [sub_smul, Finset.sum_sub_distrib, L', hd] using this

end Canon.LinkHomology

namespace Knot

open Canon Canon.ClarkMorrisonWalker Canon.LinkHomology
open Canon.VirtualTangleDiagram (gaussianClass)
open MvPolynomial (X)

variable {Z W : Σ P : Diagram.PD, P.Orientation} {F : Frame Z} {G : Frame W}
  {S : LinkCobordism F.link G.link}

/-- **The form of going down and up is one variable** for a cobordism that splits off a circle
without crossings, where chain maps pull dots back along its graph and, up to the sign `ε`, along
that of its reverse. -/
theorem exists_pullback_one_eq_smul_X (hbot : S.MeetsBottom) (hbot' : S.reverse.MeetsBottom)
    (hχ : AlgebraicTopology.eulerCharacteristic S.surface = -1)
    {k : Fin F.n → Fin G.n} (hk : Function.Injective k) {l : Fin G.n} (hkl : ∀ m, k m ≠ l)
    (hfree : ∀ x, (G.drawnDiagram.drawing.strand x).1 ≠ l) {i : Fin F.n}
    (hcon : ∀ m, ∃ C ⊆ S.surface, IsPreconnected C ∧ (∃ a, (F.link m a, (0 : ℝ)) ∈ C) ∧
      ∃ b, (G.link (k m) b, (1 : ℝ)) ∈ C)
    (hconl : ∃ C ⊆ S.surface, IsPreconnected C ∧ (∃ a, (F.link i a, (0 : ℝ)) ∈ C) ∧
      ∃ b, (G.link l b, (1 : ℝ)) ∈ C)
    {g : SaddleGraph (Fin F.n) (Fin G.n)} {g' : SaddleGraph (Fin G.n) (Fin F.n)}
    (hg : S.IsLabelledBy g) (he : AlgebraicTopology.eulerCharacteristic S.surface = g.euler)
    (hg' : S.reverse.IsLabelledBy g')
    (he' : AlgebraicTopology.eulerCharacteristic S.reverse.surface = g'.euler)
    {Φ : Chains GaussianInt F.drawnDiagram.diagram →ₗ[GaussianInt]
      Chains GaussianInt G.drawnDiagram.diagram}
    {Φ' : Chains GaussianInt G.drawnDiagram.diagram →ₗ[GaussianInt]
      Chains GaussianInt F.drawnDiagram.diagram}
    (hΦ : khovanovDifferential GaussianInt _ ∘ₗ Φ = Φ ∘ₗ khovanovDifferential GaussianInt _)
    (hΦ' : khovanovDifferential GaussianInt _ ∘ₗ Φ' = Φ' ∘ₗ khovanovDifferential GaussianInt _)
    {ε : ℤˣ}
    (hF : ∀ q, EqOnHomology GaussianInt (Φ' ∘ₗ componentAction GaussianInt G.drawnDiagram q ∘ₗ Φ)
      (componentAction GaussianInt F.drawnDiagram (g.pullback q)))
    (hG : ∀ q, EqOnHomology GaussianInt (Φ ∘ₗ componentAction GaussianInt F.drawnDiagram q ∘ₗ Φ')
      ((ε : ℤ) • componentAction GaussianInt G.drawnDiagram (g'.pullback q))) :
    ∃ c : ℤ, c ≠ 0 ∧ g.pullback 1 = c • X i := by
  classical
  obtain ⟨c, hc0, hc⟩ := g.exists_pullback_one_eq_sum (hg.isRooted hbot) (he.symm.trans hχ)
  obtain ⟨d, hd0, hd⟩ := g'.exists_pullback_one_eq_sum (hg'.isRooted hbot')
    (he'.symm.trans ((LinkCobordism.eulerCharacteristic_reverse S).trans hχ))
  have key : ∀ {m : Fin F.n} {j : Fin G.n}, (∃ C ⊆ S.surface, IsPreconnected C ∧
      (∃ a, (F.link m a, (0 : ℝ)) ∈ C) ∧ ∃ b, (G.link j b, (1 : ℝ)) ∈ C) →
      g'.component (.inl j) = g'.component (g'.root m) := by
    rintro m j ⟨C, hC, hCc, ⟨a, ha⟩, b, hb⟩
    refine component_eq_of_isPreconnected hg' (C := timeFlip '' C)
      (by rw [LinkCobordism.reverse_surface]; exact Set.image_mono hC)
      (hCc.image _ timeFlip.continuous.continuousOn) (a := b) (b := a) ⟨_, hb, ?_⟩ ⟨_, ha, ?_⟩
    · simp [timeFlip_apply]
    · simp [timeFlip_apply]
  have hsq : EqOnHomology GaussianInt
      (componentAction GaussianInt G.drawnDiagram (g'.pullback (∑ m, ((ε : ℤ) * c m) • X m)))
      (componentAction GaussianInt G.drawnDiagram (g'.pullback 1 * g'.pullback 1)) := by
    refine (EqOnHomology.of_eq ?_).trans (eqOnHomology_pullback_pullback_one hΦ hΦ' hF hG)
    have e : ∑ m, ((ε : ℤ) * c m) • (X m : MvPolynomial (Fin F.n) ℤ) = (ε : ℤ) • g.pullback 1 := by
      simp only [hc, mul_smul, Finset.smul_sum]
    exact (congrArg (componentAction GaussianInt G.drawnDiagram)
      ((congrArg g'.pullback e).trans (g'.pullback_zsmul ε _))).trans (map_zsmul _ (ε : ℤ) _)
  have hz : ∀ m, m ≠ i → c m = 0 := fun m hm => (mul_eq_zero.1 (coeff_eq_zero_of_free
    G.drawnDiagram g' hd hd0 hk hkl hfree (fun m => key (hcon m)) (key hconl) hsq hm)).resolve_left
      (Units.ne_zero ε)
  refine ⟨c i, fun h0 => hc0 (funext fun m => ?_), ?_⟩
  · rcases eq_or_ne m i with rfl | hm
    exacts [h0, hz m hm]
  · rw [hc, Finset.sum_eq_single i (fun m _ hm => by rw [hz m hm, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h)]

/-- **A split of a circle without crossings pulls one back to the variable of its component**,
with a coefficient that is not zero. -/
theorem exists_pullback_eq_smul_X_of_split (hS : S.HasRibbonHeight) (hbot : S.MeetsBottom)
    (hS' : S.reverse.HasRibbonHeight) (hbot' : S.reverse.MeetsBottom)
    (hχ : AlgebraicTopology.eulerCharacteristic S.surface = -1)
    {k : Fin F.n → Fin G.n} (hk : Function.Injective k) {l : Fin G.n} (hkl : ∀ m, k m ≠ l)
    (hfree : ∀ x, (G.drawnDiagram.drawing.strand x).1 ≠ l) {i : Fin F.n}
    (hcon : ∀ m, ∃ C ⊆ S.surface, IsPreconnected C ∧ (∃ a, (F.link m a, (0 : ℝ)) ∈ C) ∧
      ∃ b, (G.link (k m) b, (1 : ℝ)) ∈ C)
    (hconl : ∃ C ⊆ S.surface, IsPreconnected C ∧ (∃ a, (F.link i a, (0 : ℝ)) ∈ C) ∧
      ∃ b, (G.link l b, (1 : ℝ)) ∈ C) :
    ∃ (g : SaddleGraph (Fin F.n) (Fin G.n)) (c : ℤ), c ≠ 0 ∧
      HasPullback ClarkMorrisonWalker.comparison F G S g ∧ g.pullback 1 = c • X i := by
  let κ := ClarkMorrisonWalker.comparison
  have hκ := Canon.ClarkMorrisonWalker.exists_drawnComparison.choose_spec
  have hP := isMovieClosed_isPruned (κ := κ) hκ fun hk h => IsSaddleStep.isPruned hκ hk h
  obtain ⟨g, hlab, he, hpull⟩ := hP.of_isotopicB_of_forall_hessian_pos
    (LinkCobordism.IsotopicB.refl S) fun V φ h q hq h0 => (hS V φ h q hq h0).2
  obtain ⟨g', hlab', he', hpull'⟩ := hP.of_isotopicB_of_forall_hessian_pos
    (LinkCobordism.IsotopicB.refl S.reverse) fun V φ h q hq h0 => (hS' V φ h q hq h0).2
  have hpull₀ := hpull
  obtain ⟨φ, φ', a, a', hv, hv', hq⟩ := hpull
  obtain ⟨ψ, ψ', b, b', hw, hw', hr⟩ := hpull'
  rw [LinkCobordism.reverse_reverse] at hw'
  have eΦ := (κ F.drawnDiagram).eqOnHomology_of_liftClass_eq (κ G.drawnDiagram)
    (isPlanar_diagram _) (isPlanar_diagram _) (hv.eq hw')
  have eΦ' := (κ G.drawnDiagram).eqOnHomology_of_liftClass_eq (κ F.drawnDiagram)
    (isPlanar_diagram _) (isPlanar_diagram _) (hv'.eq hw)
  have hsc : ∀ {V V' : Canon.DrawnDiagram}
      (χ : Canon.LinkCobordism.drawnBracket V ⟶ Canon.LinkCobordism.drawnBracket V')
      (u : GaussianInt), khovanovDifferential GaussianInt V'.diagram ∘ₗ
        (u • formalChains GaussianInt χ) = (u • formalChains GaussianInt χ) ∘ₗ
          khovanovDifferential GaussianInt V.diagram := fun χ u => by
    rw [LinearMap.comp_smul, LinearMap.smul_comp, khovanovDifferential_comp_formalChains]
  obtain ⟨c, hc, h⟩ := exists_pullback_one_eq_smul_X hbot hbot' hχ hk hkl hfree hcon hconl hlab he
    hlab' he' (hsc φ a) (hsc φ' a') (ε := 1) (fun q => (EqOnHomology.of_eq (by
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul])).trans (hq q)) fun q => by
    have hcF := khovanovDifferential_comp_componentAction GaussianInt F.drawnDiagram q
    have e₁ := eΦ'.comp_left (k := (a • formalChains GaussianInt φ) ∘ₗ
      componentAction GaussianInt F.drawnDiagram q) (by
        rw [← LinearMap.comp_assoc, hsc, LinearMap.comp_assoc, hcF, LinearMap.comp_assoc])
    have e₂ := eΦ.comp_right (k := componentAction GaussianInt F.drawnDiagram q ∘ₗ
      (b • formalChains GaussianInt ψ)) (by
        rw [← LinearMap.comp_assoc, hcF, LinearMap.comp_assoc, hsc, LinearMap.comp_assoc])
    refine ((EqOnHomology.of_eq (LinearMap.comp_assoc _ _ _).symm).trans e₁).trans
      (((EqOnHomology.of_eq (LinearMap.comp_assoc _ _ _)).trans e₂).trans ?_)
    rw [Units.val_one, one_smul]
    refine (EqOnHomology.of_eq ?_).trans (hr q)
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  exact ⟨g, c, hc, hpull₀, h⟩

end Knot

end
