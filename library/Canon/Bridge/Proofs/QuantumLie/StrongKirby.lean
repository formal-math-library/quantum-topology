/-
Strong Kirby levels from the roots of the other part of the library.
-/
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Bridge.Proofs.Kirby.HandleSlideOriented
import Canon.Bridge.Proofs.QuantumLie.ClosureValue
import Canon.Bridge.Proofs.QuantumLie.IsotopicVia
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant
import Canon.Lemmas.QuantumInvariant.LevelOneSimple

/-!
# Strong Kirby levels in the two parts of the library

At a root of unity at which `Ω_g(ζ)` is a strong Kirby colour of the other part of the library, the colour
`Ω(ζ)` is a strong Kirby colour here: the handle slides of this library are, up to isotopy,
oriented band slides of the other one.

## Main statements

* `WRT.Lie.exists_isLinkColourValue_colouredValue`,
  `WRT.Lie.exists_isLinkColourValue_slideColour`: framed closures with coloured components.
* `WRT.Lie.isStrongKirbyLevel_of_isWRTRoot`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric QuantumGroup QuantumInvariant Function Real Set

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂˣ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I} {n : ℕ} {w : List (Fin (n - 1) × Bool)} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {e : Fin m → ReshetikhinTuraev.Component w}

/-- A colour with one module `V_μ`, `μ` among the colours, is that of the module of `-w₀⁻¹ μ` of
the other part of the library, and a root colour when `μ` is in the root lattice. -/
theorem exists_support_single (hmod : IsColourModule C (ζ : ℂ) ρ col w₀) (β : I → ℤ)
    (hβ : C.toWeight β ∈ Set.range col) :
    ∃ g : I → ℕ, (-C.weightWord w₀ fun i => (g i : ℤ)) = C.toWeight β ∧
      C.toOther.IsRootColour (Finsupp.single g (1 : ℂ)) := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hmod.2.1
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hmod.2.1
  obtain ⟨b, hb⟩ := hβ
  have hnn : ∀ i, 0 ≤ C.toWeight β i := fun i =>
    hb ▸ hmod.1.nonneg hmod.pow_index_pow_ne_one b i
  refine ⟨fun i => (C.toWeight β (σ.symm i)).toNat, funext fun i => ?_, fun x hx => ?_⟩
  · simpa [hσ] using hnn i
  · obtain rfl : x = fun i => (C.toWeight β (σ.symm i)).toNat := by
      simpa using Finsupp.support_single_subset hx
    refine (C.mem_range_rootHom_toOther_iff _).2 ⟨(-C.wordProd w₀.reverse (Finsupp.equivFunOnFinite.symm β) : I →₀ ℤ), ?_⟩
    funext i
    rw [Finsupp.coe_neg, CartanDatum.toWeight_neg, Pi.neg_apply, C.toWeight_wordProd,
      Finsupp.coe_equivFunOnFinite_symm]
    have h := hσ (C.weightWord w₀.reverse (C.toWeight β)) (σ.symm i)
    rw [C.weightWord_weightWord_reverse, σ.apply_symm_apply] at h
    rw [Int.toNat_of_nonneg (hnn _), h]

/-- A framed closure with coloured components is a framed link of space, isotopic to it with the
numbering and directions, whose value in the other part of the library is the coloured value. -/
theorem exists_isLinkColourValue_colouredValue (hmod : IsColourModule C (ζ : ℂ) ρ col w₀)
    (hd : ∃ i, C.d i = 1) (h : Braid.IsFramedClosure w L e) (κ : Fin m → (I → ℤ) → RatFunc ℂ)
    (Ω : Fin m → Canon.CartanDatum.Colour I ℂ) (S : Fin m → Finset (I → ℕ))
    (hS : ∀ a, (Ω a).support ⊆ S a)
    (hSr : ∀ a, ∀ g ∈ S a, (-C.weightWord w₀ fun i => (g i : ℤ)) ∈ Set.range col)
    (hκ : ∀ a μ, κ a μ ≠ 0 → ∃ g ∈ S a, (-C.weightWord w₀ fun i => (g i : ℤ)) = μ)
    (hκΩ : ∀ a, ∀ g ∈ S a, κ a (-C.weightWord w₀ fun i => (g i : ℤ)) ∈ laurentRing ℂ ∧
      RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (κ a (-C.weightWord w₀ fun i => (g i : ℤ))) = Ω a g) :
    ∃ (F : Canon.SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents),
      L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere.toLink ∧
        (∀ k, L.framing k = F.framingNumber (a k)) ∧
          C.toOther.IsLinkColourValue ζ F (Ω ∘ a.symm) (colouredValue C (ζ : ℂ) ρ col w₀ w e κ) := by
  classical
  have hD := C.isFiniteType_toOther (CartanDatum.IsLongestWord.isFiniteType C hmod.2.1)
  obtain ⟨L₀, v, hv, g, hiso, hlab, heg, hfr⟩ := h.exists_isLabelledClosure
  refine ⟨⟨L₀.toPeriodOne, v, hv⟩, Equiv.refl (Fin m), ?_, fun i => (hfr i).symm, hD, n, _, g,
    hlab, ?_⟩
  · refine hiso.trans (Knot.Link.IsotopicB.of_eq ?_)
    exact (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀)).symm
  · set q := Equiv.ofBijective e h.bijective
    have hω : ∀ k μ, (∑ a, if e a = k then κ a μ else 0) = κ (q.symm k) μ := fun k μ => by
      rw [Finset.sum_eq_single (q.symm k) (fun a _ (ha : a ≠ q.symm k) => if_neg fun (hc : e a = k) =>
        ha ((Equiv.eq_symm_apply q).2 hc)) fun hn => (hn (Finset.mem_univ _)).elim,
        if_pos (show e (q.symm k) = k from q.apply_symm_apply k)]
    have h' := (isColourValue_eval_braidValue hmod.1 hmod.2.1 hd w ζ (Ω ∘ q.symm) (S ∘ q.symm)
      (fun k => hS _) (fun k => hSr _) (fun k μ => κ (q.symm k) μ) (fun k => hκ _)
      fun k => hκΩ _).rename hD q.symm
    have hcomp : q.symm ∘ ReshetikhinTuraev.Component.mk w = g :=
      funext fun p => (Equiv.symm_apply_eq _).2 (heg p).symm
    rw [hcomp, Equiv.symm_symm, Function.comp_assoc] at h'
    simp only [Equiv.symm_comp_self, Function.comp_id] at h'
    simp only [colouredValue, hω]
    exact h'

/-- A framed closure whose component `j` carries the Kirby colour and whose other components
carry one module each is a framed link of space with the value of these colours. -/
theorem exists_isLinkColourValue_slideColour (hmod : IsColourModule C (ζ : ℂ) ρ col w₀)
    (hd : ∃ i, C.d i = 1) (h : Braid.IsFramedClosure w L e) (j : Fin m) (β : Fin m → I → ℤ)
    (g : Fin m → I → ℕ)
    (hg : ∀ c, c ≠ j → (-C.weightWord w₀ fun i => (g c i : ℤ)) = C.toWeight (β c))
    (hβ : ∀ c, c ≠ j → C.toWeight (β c) ∈ Set.range col) :
    ∃ (F : Canon.SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents),
      L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere.toLink ∧
        (∀ k, L.framing k = F.framingNumber (a k)) ∧
          C.toOther.IsLinkColourValue ζ F
            (update (fun c => Finsupp.single (g c) (1 : ℂ)) j (C.toOther.kirbyCandidate ζ) ∘ a.symm)
            (colouredValue C (ζ : ℂ) ρ col w₀ w e fun c =>
              if c = j then IsStrongKirbyLevel.kirbyColor C (ζ : ℂ) ρ col
                else Pi.single (C.toWeight (β c)) 1) := by
  classical
  obtain ⟨S, hS, hSr, hκ, hκΩ⟩ := exists_support_kirbyColor hmod.1 hmod.2.1 hd ζ hmod.2.2
  refine exists_isLinkColourValue_colouredValue hmod hd h _ _ (update (fun c => {g c}) j S)
    (fun c => ?_) (fun c x hx => ?_) (fun c μ hμ => ?_) fun c x hx => ?_
  all_goals by_cases hc : c = j
  · subst hc; simpa using hS
  · simp [hc]
  · subst hc; exact hSr x (by simpa using hx)
  · obtain rfl : x = g c := by simpa [hc] using hx
    rw [hg c hc]
    exact hβ c hc
  · subst hc; simpa using hκ μ (by simpa using hμ)
  · refine ⟨g c, by simp [hc], ?_⟩
    rw [hg c hc]
    by_contra hne
    exact hμ (by simp [hc, Pi.single_eq_of_ne' hne])
  · subst hc; simpa using hκΩ x (by simpa using hx)
  · obtain rfl : x = g c := by simpa [hc] using hx
    simp only [if_neg hc, update_of_ne hc, hg c hc, Pi.single_eq_same, Finsupp.single_eq_same]
    exact ⟨one_mem _, RatFunc.eval_one _ _⟩

/-- **A root of the other part of the library is a strong Kirby level.** -/
theorem isStrongKirbyLevel_of_isWRTRoot (hC : C.IsSimple) (hζ : C.toOther.IsWRTRoot ζ) :
    IsStrongKirbyLevel C (ζ : ℂ) := by
  classical
  obtain ⟨hfin, ⟨⟨hΩ, hstrong⟩, hK⟩, -⟩ := hζ
  refine isStrongKirbyLevel_iff.2 ⟨hC, Units.isOfFinOrder_val.2 hfin, exists_isColourModule C hC.1 (ζ : ℂ), fun N ρ col w₀ hmod => ?_⟩
  have hD := C.isFiniteType_toOther hC.1
  have hne : ∀ ε : ℤˣ, IsStrongKirbyLevel.kirbyValue C (ζ : ℂ) ρ col
      (braiding C ratParam ρ ρ w₀) ([(0, decide (ε = 1))] : List (Fin (2 - 1) × Bool)) ≠ 0 := by
    intro ε
    obtain ⟨x, hx0, hx⟩ := hK.2 ε
    obtain ⟨-, v, hv, hxe⟩ := isColourValue_kirbyValue_kink hmod hC.2.2 ε
    obtain ⟨-, v', hv', hxe'⟩ := hx
    rwa [hxe, Finset.sum_congr rfl fun g hg => congrArg _ ((hv g hg).unique hD (hv' g hg)), ← hxe']
  refine ⟨by simpa using hne 1, by simpa using hne (-1), fun n n' m m' w w' L L' e e' hcl hcl' => ?_⟩
  obtain ⟨F, a, hLF, hx⟩ := exists_isLinkColourValue_kirbyValue hmod hC.2.2 hcl
  obtain ⟨G, b, hLG, hy⟩ := exists_isLinkColourValue_kirbyValue hmod hC.2.2 hcl'
  refine ⟨fun hiso => ?_, fun hsl => ?_, fun f i j β hat hco hβ => ?_⟩
  · obtain ⟨r, hr⟩ := (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a b).2
      ((hLF.symm.trans hiso).trans hLG)
    obtain ⟨z, hz⟩ := Canon.CartanDatum.exists_isLinkColourValue hD ζ (F.reverseComponents r)
      fun _ => C.toOther.kirbyCandidate ζ
    rw [hΩ.2.1 F r _ z hx hz]
    exact (hz.of_isIsotopic hr).unique hy
  · obtain ⟨f, i, j, hat⟩ := hsl
    obtain ⟨δ, A, B, a₁, b₁, -, hA, hAf, hB, hBf, ε, φ, hAB, -⟩ := hat.exists_isOrientedBandSlide
    have hLA : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a₁).toSphere :=
      ⟨Equiv.refl _, update (fun _ => false) i δ, hA, fun k => (hAf k).symm⟩
    have hLB : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne B b₁).toSphere :=
      Knot.IntFramedLink.isotopicB_of_toLink hB fun k => (hBf k).symm
    exact hΩ.2.2 F G _ _
      ⟨A, B, (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a a₁).2
          (hLF.symm.trans hLA), ⟨_, _, _, ε, φ, hAB⟩,
        (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere b₁ b).2
          (hLB.symm.trans hLG)⟩ hx hy
  · choose! g hg hgr using fun c (hc : c ≠ j) => exists_support_single hmod (β c) (hβ c hc)
    let Ω : Fin m → Canon.CartanDatum.Colour I ℂ :=
      update (fun c => Finsupp.single (g c) 1) j (C.toOther.kirbyCandidate ζ)
    obtain ⟨δ, A, B, a₁, b₁, hδ, hA, hAf, hB, hBf, hAB⟩ := hat.exists_isOrientedBandSlide
    have hid : L.toLink.reorient (update (fun _ => false) i δ) = L.toLink := by
      rw [hδ hco, update_eq_self]
      exact Knot.Link.ext fun k t => rfl
    rw [hid] at hA
    obtain ⟨F', a', hF, hFf, hX⟩ :=
      exists_isLinkColourValue_slideColour hmod hC.2.2 hcl j β g hg hβ
    have hf : ∀ c, c ≠ f j → f.symm c ≠ j := fun c hc h => hc (f.symm_apply_eq.1 h)
    obtain ⟨G', b', hG, hGf, hY⟩ := exists_isLinkColourValue_slideColour hmod hC.2.2 hcl' (f j)
      (β ∘ f.symm) (g ∘ f.symm) (fun c hc => hg _ (hf c hc)) fun c hc => hβ _ (hf c hc)
    have hX' := hX.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
      (hF.symm.trans hA) fun c => (hFf c).symm.trans (hAf c))
    have hY' := hY.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
      (hG.symm.trans hB) fun c => (hGf c).symm.trans (hBf c))
    have ha : (Ω ∘ a'.symm) ∘ (a'.symm.trans a₁).symm = Ω ∘ a₁.symm := by
      funext c; simp
    have hb : ((update (fun c => Finsupp.single (g (f.symm c)) 1) (f j)
          (C.toOther.kirbyCandidate ζ)) ∘ b'.symm) ∘ (b'.symm.trans b₁).symm =
        (Ω ∘ a₁.symm) ∘ ((a₁.symm.trans f).trans b₁).symm := by
      funext c
      rcases eq_or_ne (b₁.symm c) (f j) with h | h
      · simp [Ω, h]
      · simp [Ω, h, hf _ h]
    rw [ha] at hX'
    erw [hb] at hY'
    have := hstrong A B _ (a₁ i) (a₁ j) (Ω ∘ a₁.symm) _ _ hAB (by simp [Ω]) (fun c hc => ?_) hX' hY'
    · simpa [Function.comp_apply, Equiv.symm_apply_eq] using this
    · have hc' : a₁.symm c ≠ j := fun hh => hc (by rw [← hh, a₁.apply_symm_apply])
      simp only [Function.comp_apply, Ω, update_of_ne hc']
      exact hgr _ hc'

end Lie

end WRT

end
