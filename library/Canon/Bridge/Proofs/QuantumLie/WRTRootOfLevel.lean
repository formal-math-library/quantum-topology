/-
Strong Kirby levels are roots of the other part of the library.
-/
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Bridge.Proofs.Kirby.OrientedSlideConverse
import Canon.Bridge.Proofs.QuantumLie.StrongKirby

/-!
# From strong Kirby levels to the roots of the other part of the library

At a strong Kirby level the colour `Ω_g(ζ)` of the other part of the library is a strong Kirby colour: every
framed link of space is the closure of a braid word, reversals of components are isotopies of
unoriented links in the sphere, band slides are handle slides there, and a colour of root weights
is a combination of modules with highest weights in the root lattice.

## Main statements

* `WRT.Lie.exists_isFramedClosure_isLinkColourValue`: every framed link of space is a closed word
  with the value of the Kirby colour.
* `WRT.Lie.IsStrongKirbyLevel.isWRTRoot`: a strong Kirby level is such a root.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric QuantumGroup QuantumInvariant Function Set

/-- A sum over tuples, the entry `j` summed last. -/
theorem Fintype.sum_piFinset_eq_sum_update {ι X M : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq X] [AddCommMonoid M] (T : ι → Finset X) (j : ι) (z : X) (F : (ι → X) → M) :
    ∑ g ∈ Fintype.piFinset T, F g =
      ∑ h ∈ Fintype.piFinset (update T j {z}), ∑ t ∈ T j, F (update h j t) := by
  rw [← Finset.sum_product' (Fintype.piFinset (update T j {z})) (T j) fun h t => F (update h j t)]
  refine Finset.sum_nbij' (fun g => (update g j z, g j)) (fun p => update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hg ⊢
    exact ⟨fun k => by rcases eq_or_ne k j with rfl | hk <;> simp [*], hg j⟩
  · intro p hp
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
    intro k
    rcases eq_or_ne k j with rfl | hk
    · simpa using hp.2
    · simpa [hk] using hp.1 k
  · intro g _
    simp
  · intro p hp
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hp
    have := hp.1 j
    simp only [update_self, Finset.mem_singleton] at this
    exact Prod.ext (funext fun k => by rcases eq_or_ne k j with rfl | hk <;> simp [*]) (by simp)
  · intro g _
    simp

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂˣ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I} {n : ℕ} {w : List (Fin (n - 1) × Bool)} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {e : Fin m → ReshetikhinTuraev.Component w}

/-- Every framed link of space is, in the sphere, a framed closure of a word, and the invariant of
the word coloured by the Kirby colour is its value in the other part of the library. -/
theorem exists_isFramedClosure_isLinkColourValue (hmod : IsColourModule C (ζ : ℂ) ρ col w₀)
    (hd : ∃ i, C.d i = 1) (F : Canon.SpatialFramedLink) {m : ℕ}
    (a : Fin m ≃ Fin F.numComponents) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w),
      Braid.IsFramedClosure w (Knot.IntFramedLink.ofPeriodOne F a).toSphere e ∧
        C.toOther.IsLinkColourValue ζ F (fun _ => C.toOther.kirbyCandidate ζ)
          (IsStrongKirbyLevel.kirbyValue C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) w) := by
  have hD := C.isFiniteType_toOther (CartanDatum.IsLongestWord.isFiniteType C hmod.2.1)
  obtain ⟨n, β, f, hl⟩ := Canon.BraidGroup.exists_isLabelledClosure F
  obtain ⟨w, rfl⟩ := Canon.BraidGroup.ofWord_surjective β
  obtain ⟨e, hcl, he⟩ := Braid.exists_isFramedClosure_of_isLabelledClosure
    (L := (Knot.IntFramedLink.ofPeriodOne F a).toSphere) hl a (Knot.Link.IsotopicB.refl _)
    fun _ => rfl
  let q := (Equiv.ofBijective e hcl.bijective).symm.trans a
  have hq : q ∘ ReshetikhinTuraev.Component.mk w = f := funext fun p => by
    show a ((Equiv.ofBijective e hcl.bijective).symm _) = f p
    rw [show ReshetikhinTuraev.Component.mk w p =
      Equiv.ofBijective e hcl.bijective (a.symm (f p)) from (he p).symm,
      Equiv.symm_apply_apply, a.apply_symm_apply]
  have h := (isColourValue_kirbyValue hmod.1 hmod.2.1 hd w ζ hmod.2.2).rename hD q
  rw [hq] at h
  exact ⟨n, w, e, hcl, hD, n, _, f, hl, h⟩

/-- In the strong form of a strong Kirby level the colours other than the Kirby one may be any
modules with highest weights in the root lattice. -/
theorem IsStrongKirbyLevel.slide_eq (hζ : IsStrongKirbyLevel C (ζ : ℂ))
    {A B : Canon.SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
    {i j : Fin A.numComponents} (hAB : A.IsOrientedBandSlide B e i j)
    (h : Fin A.numComponents → I → ℕ)
    (hh : ∀ k, k ≠ j → (fun i => (h k i : ℤ)) ∈ LinearMap.range C.toOther.weightLattice.rootHom)
    {x y : ℂ}
    (hx : C.toOther.IsLinkColourValue ζ A
      (update (fun k => Finsupp.single (h k) (1 : ℂ)) j (C.toOther.kirbyCandidate ζ)) x)
    (hy : C.toOther.IsLinkColourValue ζ B
      (update (fun k => Finsupp.single (h k) (1 : ℂ)) j (C.toOther.kirbyCandidate ζ) ∘ e.symm) y) :
    x = y := by
  classical
  obtain ⟨hC, -, -, hlev⟩ := isStrongKirbyLevel_iff.1 hζ
  obtain ⟨w₀, hw₀⟩ := (CartanDatum.exists_isLongestWord_iff C).2 hC.1
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  let μ : Fin A.numComponents → I → ℤ := fun k => -C.weightWord w₀ fun i => (h k i : ℤ)
  obtain ⟨N, ρ, col, hmod, hsub⟩ := exists_isColourModule_superset hC.1 ζ hw₀
    (Finset.univ.image μ) (by
      rintro ν hν i
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hν
      simp [μ, hσ])
  have hroot : ∀ k, k ≠ j → ∃ b : I → ℤ, C.toWeight b = μ k := fun k hk => by
    obtain ⟨b, hb⟩ := (C.mem_range_rootHom_toOther_iff _).1 (hh k hk)
    refine ⟨(-C.wordProd w₀ (Finsupp.equivFunOnFinite.symm b) : I →₀ ℤ), ?_⟩
    rw [Finsupp.coe_neg, CartanDatum.toWeight_neg, C.toWeight_wordProd,
      Finsupp.coe_equivFunOnFinite_symm, hb]
  choose! b hb using hroot
  obtain ⟨m, a, L, L', hat, hco, hAL, hAf, hBL, hBf⟩ := hAB.exists_isHandleSlideAt
  obtain ⟨n, β, f, hl⟩ := Canon.BraidGroup.exists_isLabelledClosure A
  obtain ⟨w, rfl⟩ := Canon.BraidGroup.ofWord_surjective β
  obtain ⟨eA, hcl, -⟩ := Braid.exists_isFramedClosure_of_isLabelledClosure (L := L) hl a hAL.symm
    fun k => (hAf k).symm
  obtain ⟨n', β', f', hl'⟩ := Canon.BraidGroup.exists_isLabelledClosure B
  obtain ⟨w', rfl⟩ := Canon.BraidGroup.ofWord_surjective β'
  obtain ⟨eB, hcl', -⟩ := Braid.exists_isFramedClosure_of_isLabelledClosure (L := L') hl'
    (a.trans e) hBL.symm fun k => (hBf k).symm
  have hj : ∀ c, c ≠ a.symm j → a c ≠ j := fun c hc hh' => hc (by rw [← hh', a.symm_apply_apply])
  have hβ : ∀ c, c ≠ a.symm j → C.toWeight (b (a c)) ∈ Set.range col := fun c hc => by
    rw [hb _ (hj c hc)]
    exact hsub (by simp)
  have hg : ∀ c, c ≠ a.symm j →
      (-C.weightWord w₀ fun i => (h (a c) i : ℤ)) = C.toWeight (b (a c)) :=
    fun c hc => (hb _ (hj c hc)).symm
  obtain ⟨F, a₁, hF, hFf, hX⟩ :=
    exists_isLinkColourValue_slideColour hmod hC.2.2 hcl (a.symm j) (fun c => b (a c)) _ hg hβ
  obtain ⟨G, b₁, hG, hGf, hY⟩ :=
    exists_isLinkColourValue_slideColour hmod hC.2.2 hcl' (a.symm j) (fun c => b (a c)) _ hg hβ
  have hX' := hX.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink (b := a)
    (hF.symm.trans hAL.symm) fun k => (hFf k).symm.trans (hAf k).symm)
  have hY' := hY.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
    (b := a.trans e) (hG.symm.trans hBL.symm) fun k => (hGf k).symm.trans (hBf k).symm)
  have key : ∀ (l : Fin A.numComponents),
      update (fun c => Finsupp.single (h (a c)) (1 : ℂ)) (a.symm j) (C.toOther.kirbyCandidate ζ)
        (a.symm l) =
      update (fun k => Finsupp.single (h k) (1 : ℂ)) j (C.toOther.kirbyCandidate ζ) l := fun l => by
    rcases eq_or_ne l j with rfl | hl
    · simp
    · simp [hl]
  have hxe := hx.unique (by convert hX' using 1; funext l; simpa using (key l).symm)
  have hye := hy.unique (by convert hY' using 1; funext l; simpa using (key (e.symm l)).symm)
  rw [hxe, hye]
  exact ((hlev N ρ col w₀ hmod).2.2 _ _ _ _ w w' L L' eA eB hcl hcl').2.2 (Equiv.refl _) _ _
    (fun c => b (a c)) hat hco hβ

/-- **A strong Kirby level is a root of the other part of the library.** -/
theorem IsStrongKirbyLevel.isWRTRoot (hζ : IsStrongKirbyLevel C (ζ : ℂ)) :
    C.toOther.IsWRTRoot ζ := by
  classical
  obtain ⟨hC, hfin, ⟨N, ρ, col, w₀, hmod⟩, hlev⟩ := isStrongKirbyLevel_iff.1 hζ
  have hD := C.isFiniteType_toOther hC.1
  have hfin' : IsOfFinOrder ζ := Units.isOfFinOrder_val.1 hfin
  obtain ⟨hpos, hneg, hmoves⟩ := hlev N ρ col w₀ hmod
  have hiso : ∀ {F G : Canon.SpatialFramedLink} {m m' : ℕ} (a : Fin m ≃ Fin F.numComponents)
      (b : Fin m' ≃ Fin G.numComponents) {x y : ℂ},
      (Knot.IntFramedLink.ofPeriodOne F a).toSphere.IsotopicB
          (Knot.IntFramedLink.ofPeriodOne G b).toSphere →
        C.toOther.IsLinkColourValue ζ F (fun _ => C.toOther.kirbyCandidate ζ) x →
          C.toOther.IsLinkColourValue ζ G (fun _ => C.toOther.kirbyCandidate ζ) y → x = y := by
    intro F G m m' a b x y hFG hx hy
    obtain ⟨n, w, e, hcl, hv⟩ := exists_isFramedClosure_isLinkColourValue hmod hC.2.2 F a
    obtain ⟨n', w', e', hcl', hv'⟩ := exists_isFramedClosure_isLinkColourValue hmod hC.2.2 G b
    rw [hx.unique hv, hy.unique hv']
    exact (hmoves n n' m m' w w' _ _ e e' hcl hcl').1 hFG
  have hhs : C.toOther.IsHandleSlideColour ζ (C.toOther.kirbyCandidate ζ) := by
    refine ⟨⟨hD, hfin'⟩, fun F r x y hx hy => ?_, fun F F' x y hFF hx hy => ?_⟩
    · exact hiso (Equiv.refl _) (Equiv.refl _)
        ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere _ _).1
          ⟨r, Canon.SpatialFramedLink.isIsotopic_refl _⟩) hx hy
    · obtain ⟨A, B, hFA, ⟨eB, i₀, j₀, ε, φ, hAB⟩, hBF⟩ := hFF
      obtain ⟨L₀, eA, D, c, d, M, f, r, r', hc, hd, ha, hva, hb, hvb, hM, hAL, hBM, -, -⟩ :=
        hAB.exists_sumLink_via
      obtain ⟨X, Y, g, g', hLX, hMY, hmove⟩ :=
        Canon.SpatialFramedLink.exists_isHandleSlide_of_isSumLink hM hc hd ha hva hb hvb
      have hsph : ∀ {P Q : Canon.SpatialFramedLink} {k l : ℕ} (p : Fin k ≃ Fin P.numComponents)
          (q : Fin l ≃ Fin Q.numComponents), P.IsIsotopicUnoriented Q →
          (Knot.IntFramedLink.ofPeriodOne P p).toSphere.IsotopicB
            (Knot.IntFramedLink.ofPeriodOne Q q).toSphere :=
        fun p q h => (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere p q).1 h
      have hFX := ((hsph (Equiv.refl _) (Equiv.refl _) hFA).trans
        (hsph (Equiv.refl _) (Equiv.refl _) ⟨r, eA, hAL⟩)).trans (hsph _ g hLX)
      have hYF := ((hsph (Equiv.refl _) g' hMY).symm.trans
        (hsph (Equiv.refl _) (Equiv.refl _) ⟨r', _, hBM⟩).symm).trans
        (hsph (Equiv.refl _) (Equiv.refl _) hBF)
      obtain ⟨n, w, e, hcl, hv⟩ := exists_isFramedClosure_isLinkColourValue hmod hC.2.2 X g
      obtain ⟨n', w', e', hcl', hv'⟩ := exists_isFramedClosure_isLinkColourValue hmod hC.2.2 Y g'
      rw [hiso _ _ hFX hx hv, ← hiso _ _ hYF hv' hy]
      exact (hmoves n n' _ _ w w' _ _ e e' hcl hcl').2.1 hmove
  refine ⟨hfin', ⟨⟨hhs, fun A B e i j Γ x y hAB hj hroot hx hy => ?_⟩, hhs, fun ε => ?_⟩,
    C.isNormalisedSimple_toOther hC⟩
  · obtain ⟨-, n, β, f, hl, hlab, v, hv, rfl⟩ := hx
    obtain ⟨-, n', β', f', hl', hy'⟩ := hy
    have hy'' := hy'.rename hD e.symm
    simp only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      at hy''
    obtain ⟨hlab', v', hv', rfl⟩ := hy''
    suffices key : ∑ g ∈ Fintype.piFinset (fun k => (Γ k).support), (∏ k, Γ k (g k)) * v g =
        ∑ g ∈ Fintype.piFinset (fun k => (Γ k).support), (∏ k, Γ k (g k)) * v' g by
      convert key
    conv_lhs => rw [Fintype.sum_piFinset_eq_sum_update _ j 0]
    conv_rhs => rw [Fintype.sum_piFinset_eq_sum_update _ j 0]
    refine Finset.sum_congr rfl fun h hh => ?_
    simp only [Fintype.mem_piFinset] at hh
    have hmem : ∀ k, k ≠ j → h k ∈ (Γ k).support := fun k hk => by simpa [hk] using hh k
    let Δ := update (fun k => Finsupp.single (h k) (1 : ℂ)) j (C.toOther.kirbyCandidate ζ)
    have hΔ : (fun k => (Δ k).support) = update (fun k => {h k}) j (Γ j).support := by
      funext k
      rcases eq_or_ne k j with rfl | hk
      · simp [Δ, hj]
      · simp [Δ, hk]
    have hsub : ∀ g : Fin A.numComponents → I → ℕ, (∀ k, g k ∈ (Δ k).support) →
        ∀ k, g k ∈ (Γ k).support := fun g hg k => by
      have hgk : g k ∈ (update (fun k => {h k}) j (Γ j).support : Fin A.numComponents → _) k :=
        (congrFun hΔ k) ▸ hg k
      rcases eq_or_ne k j with rfl | hk
      · simpa using hgk
      · have hgh : g k = h k := by simpa [hk] using hgk
        exact hgh ▸ hmem k hk
    have hxv : C.toOther.IsLinkColourValue ζ A Δ
        (∑ g ∈ Fintype.piFinset fun k => (Δ k).support, (∏ k, Δ k (g k)) * v g) :=
      ⟨hD, n, β, f, hl, hlab, v, fun g hg =>
        hv g (by simp only [Fintype.mem_piFinset] at hg ⊢; exact hsub g hg), by convert rfl⟩
    have hyv : C.toOther.IsLinkColourValue ζ B (Δ ∘ e.symm)
        (∑ g ∈ Fintype.piFinset fun k => (Δ k).support, (∏ k, Δ k (g k)) * v' g) := by
      refine ⟨hD, n', β', f', hl', ?_⟩
      have : C.toOther.IsColourValue ζ β' (e.symm ∘ f') Δ
          (∑ g ∈ Fintype.piFinset fun k => (Δ k).support, (∏ k, Δ k (g k)) * v' g) :=
        ⟨hlab', v', fun g hg =>
          hv' g (by simp only [Fintype.mem_piFinset] at hg ⊢; exact hsub g hg), by convert rfl⟩
      simpa [← Function.comp_assoc] using this.rename hD e
    have hslide := hζ.slide_eq hAB h (fun k hk => hroot k hk _ (hmem k hk)) hxv hyv
    have hpoint : ∀ (u : (Fin A.numComponents → I → ℕ) → ℂ),
        ∑ g ∈ Fintype.piFinset (fun k => (Δ k).support), (∏ k, Δ k (g k)) * u g =
          ∑ t ∈ (Γ j).support, Γ j t * u (update h j t) := fun u => by
      have hupd : update (update (fun k => ({h k} : Finset (I → ℕ))) j (Γ j).support) j {h j} =
          fun k => {h k} := by
        rw [update_idem]; exact update_eq_self j _
      rw [Fintype.sum_piFinset_eq_sum_update _ j (h j), hΔ, hupd, Fintype.piFinset_singleton,
        Finset.sum_singleton, show (Δ j).support = (Γ j).support by simp [Δ, hj]]
      refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Finset.prod_eq_one fun k hk => ?_, mul_one]
      · simp [Δ, hj]
      · obtain ⟨hk, -⟩ := Finset.mem_erase.1 hk
        simp [Δ, hk]
    rw [hpoint, hpoint] at hslide
    have hfac : ∀ (t : I → ℕ), ∏ k, Γ k (update h j t k) =
        Γ j t * ∏ k ∈ Finset.univ.erase j, Γ k (h k) := fun t => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), update_self]
      exact congrArg _ (Finset.prod_congr rfl fun k hk => by
        rw [update_of_ne (Finset.mem_erase.1 hk).1])
    simp only [hfac, mul_comm (Γ j _) (∏ k ∈ Finset.univ.erase j, _), mul_assoc, ← Finset.mul_sum,
      hslide]
  · exact ⟨_, by rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa,
      isColourValue_kirbyValue_kink hmod hC.2.2 ε⟩

end Lie

end WRT

end
