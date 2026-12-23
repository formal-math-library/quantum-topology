/-
Bounded homotopies on the levels of two boundary tori of one cusp.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CuspPeriods
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusHomotopy

/-!
# The homotopies on the levels

Two maps of tori to the link of a cusp with lifts to the level of its label, the translations
acting by the same elements, have the same periods in every chart of the link.  So the first is
boundedly homotopic to a bijection, and the second to that bijection composed with the change of
charts.

## Main results

* `LowDimensionalTopology.Tower.periods_eq_of_levelLift`: the periods depend on the elements alone.
* `LowDimensionalTopology.Tower.exists_levelHomotopy`: both homotopies at once.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set Diagram Pointwise Complex
open scoped Classical MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

universe u

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {q₀ : UpperHalfSpace} {Cl : Set (Fin 4 → ℝ)} {q : Set S.Γ → Fin 4 → ℝ}
  {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {α β : Fin k → ℂ}

/-- The developed point of a point of the level of a label lies in the link of its vertex. -/
theorem developedPoint_mem_cuspLink [Fintype (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl))]
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) timeForm futureCone Cl q)
    {A₁ : Set S.Γ} {d : LabelChain (labels (distanceForm S.Γ q₀) '' Cl)} (hd : d.1 = {A₁})
    {x : Fin 4 → ℝ} (hx : x ∈ Cl)
    (hw : starWeight (distanceForm S.Γ q₀) timeForm Cl q A₁ x = 1 / 2) :
    developedPoint (distanceForm S.Γ q₀) timeForm Cl q x ∈
      cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) d.orbit (1 / 2) :=
  ⟨(h.markWeight_spec hx).1.modelPoint_mem,
    (h.developedPoint_orbit hx (by rw [hw]; norm_num) hd).trans hw⟩

/-- **The periods depend on the elements alone.**  Maps to the level of a label whose translations
act by the same elements have lifts to a chart with the same periods. -/
theorem periods_eq_of_levelLift (hc : S.IsCuspCoordinates m l g α β)
    [Fintype (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl))]
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) timeForm futureCone Cl q)
    (hcusp : ∀ x ∈ Cl, x ∉ futureCone →
      ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (g i)))
    {A₁ : Set S.Γ} (hA : A₁ ∈ labels (distanceForm S.Γ q₀) '' Cl) (hAi : A₁.Infinite)
    {d : LabelChain (labels (distanceForm S.Γ q₀) '' Cl)} (hd : d.1 = {A₁})
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℕ} {T₁ : Set W} {cl : ℂ → W}
    {dl : W → ℂ} (hL : IsTorusChart N T₁ cl dl)
    {Φ : (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ) → W} (hΦ : Continuous Φ)
    (hΦT : MapsTo Φ (cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) d.orbit (1 / 2))
      T₁)
    (L L' : C(ℂ, Fin 4 → ℝ))
    (hLl : ∀ w, (L w ∈ Cl ∧ L w ∈ futureCone) ∧
      starWeight (distanceForm S.Γ q₀) timeForm Cl q A₁ (L w) = 1 / 2)
    (hLl' : ∀ w, (L' w ∈ Cl ∧ L' w ∈ futureCone) ∧
      starWeight (distanceForm S.Γ q₀) timeForm Cl q A₁ (L' w) = 1 / 2)
    (γ : S.Γ) {v : ℂ} (hLγ : L v = actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm γ (L 0))
    (hLγ' : L' v = actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm γ (L' 0))
    {f f' : C(ℂ, ℂ)}
    (hf : ∀ z, cl (f z) = Φ (developedPoint (distanceForm S.Γ q₀) timeForm Cl q (L z)))
    (hf' : ∀ z, cl (f' z) = Φ (developedPoint (distanceForm S.Γ q₀) timeForm Cl q (L' z))) :
    f v - f 0 = f' v - f' 0 := by
  let B := distanceForm S.Γ q₀
  set ρ := lorentzRep.comp S.Γ.subtype
  obtain ⟨e, s, hs, hsinj, hsurj, hiff⟩ := exists_levelChart hc h hcusp hA hAi
  let link := cuspLink (chainComplex (labels B '' Cl)) d.orbit (1 / 2)
  let F : ℂ → link := fun z => ⟨developedPoint B timeForm Cl q (s z),
    developedPoint_mem_cuspLink h hd (hs z).1.1 (hs z).2⟩
  have hFc : Continuous F := Continuous.subtype_mk
    (h.continuousOn_developedPoint.comp_continuous s.continuous fun z => (hs z).1) _
  have hFs : Function.Surjective F := fun y => by
    obtain ⟨x, hx, hxw, hxy⟩ := h.exists_mem_level hAi hd y.2
    obtain ⟨z, rfl⟩ := hsurj x hx hxw
    exact ⟨z, Subtype.ext hxy⟩
  obtain ⟨hFcov, -⟩ :=
    exists_homeomorph_latticeTorus hFc hFs fun z w => Subtype.ext_iff.trans (hiff z w)
  have hsR : ∀ z, s z ∈ truncatedRegion B timeForm Cl q := fun z =>
    h.mem_truncatedRegion_of_eq_half hA hAi (hs z).1.1 (hs z).2
  -- maps into the level factor through its chart
  have hfactor : ∀ M : C(ℂ, Fin 4 → ℝ), (∀ z, (M z ∈ Cl ∧ M z ∈ futureCone) ∧
      starWeight B timeForm Cl q A₁ (M z) = 1 / 2) → ∃ u : C(ℂ, ℂ), ∀ z, s (u z) = M z := by
    intro M hM
    obtain ⟨z₀, hz₀⟩ := hsurj _ (hM 0).1 (hM 0).2
    let P : C(ℂ, link) := ⟨fun z => ⟨developedPoint B timeForm Cl q (M z),
      developedPoint_mem_cuspLink h hd (hM z).1.1 (hM z).2⟩, Continuous.subtype_mk
      (h.continuousOn_developedPoint.comp_continuous M.continuous fun z => (hM z).1) _⟩
    obtain ⟨u, ⟨hu0, huF⟩, -⟩ := hFcov.existsUnique_continuousMap_lifts P 0 z₀
      (Subtype.ext (congrArg (developedPoint B timeForm Cl q) hz₀))
    exact ⟨u, congrFun (h.eq_of_developedPoint_eq (s.continuous.comp u.continuous) M.continuous
      (fun z => hsR _) (fun z => h.mem_truncatedRegion_of_eq_half hA hAi (hM z).1.1 (hM z).2)
      (fun z => congrArg Subtype.val (congrFun huF z))
      (z₀ := 0) (by show s (u 0) = M 0; rw [hu0, hz₀]))⟩
  have hγA : γ • A₁ = A₁ :=
    h.smul_eq_of_act_eq hA hAi (hLl 0).1.1 (hLl v).1.1 (hLl 0).2 (hLl v).2 hLγ.symm
  obtain ⟨a, ha⟩ := hfactor L hLl
  obtain ⟨a', ha'⟩ := hfactor L' hLl'
  obtain ⟨σ, hσ⟩ := hfactor ⟨fun z => actOnSlice ρ timeForm γ (s z),
    continuous_subtype_val.comp ((h.continuous_act γ).comp (s.continuous.subtype_mk hsR))⟩
    fun z => by
      have hR := h.act_mem_truncatedRegion γ (hsR z)
      refine ⟨⟨hR.1, h.mem_future_of_mem_truncatedRegion hR⟩, ?_⟩
      have := h.starWeight_act (A := A₁) γ (hs z).1.1
      rwa [hγA, (hs z).2] at this
  obtain ⟨κ, hκ, -⟩ := hL.exists_lift
    (γ := fun z => Φ (developedPoint B timeForm Cl q (s z)))
    (hΦ.comp (h.continuousOn_developedPoint.comp_continuous s.continuous fun z => (hs z).1))
    fun z => hΦT (developedPoint_mem_cuspLink h hd (hs z).1.1 (hs z).2)
  have hconst : ∀ y y', κ (σ y) - κ y = κ (σ y') - κ y' := hL.sub_eq_sub (by fun_prop) (by fun_prop)
    fun z => by
      rw [hκ, hκ, hσ]
      exact congrArg Φ (h.developedPoint_act (hs z).1.1 γ)
  have h1 := hL.sub_eq_sub (u := fun z => f z) (v := fun z => κ (a z)) (by fun_prop) (by fun_prop)
    (fun z => by rw [hf, hκ, ha]) v 0
  have h2 := hL.sub_eq_sub (u := fun z => f' z) (v := fun z => κ (a' z)) (by fun_prop) (by fun_prop)
    (fun z => by rw [hf', hκ, ha']) v 0
  have e1 : a v = σ (a 0) := hsinj ((ha v).trans
    (hLγ.trans ((congrArg (actOnSlice ρ timeForm γ) (ha 0).symm).trans (hσ (a 0)).symm)))
  have e2 : a' v = σ (a' 0) := hsinj ((ha' v).trans
    (hLγ'.trans ((congrArg (actOnSlice ρ timeForm γ) (ha' 0).symm).trans (hσ (a' 0)).symm)))
  rw [e1] at h1
  rw [e2] at h2
  linear_combination h1 - h2 + hconst (a 0) (a' 0)

/-- **The homotopies on the two levels of a cusp.**  One bounded bijection of the first torus to
the link, boundedly homotopic to the first map, and to the second one through the charts. -/
theorem exists_levelHomotopy (hc : S.IsCuspCoordinates m l g α β)
    [Fintype (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl))]
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) timeForm futureCone Cl q)
    (hcusp : ∀ x ∈ Cl, x ∉ futureCone →
      ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (g i)))
    {A₁ : Set S.Γ} (hA : A₁ ∈ labels (distanceForm S.Γ q₀) '' Cl) (hAi : A₁.Infinite)
    {d : LabelChain (labels (distanceForm S.Γ q₀) '' Cl)} (hd : d.1 = {A₁}) {M : ℕ}
    (Lm : (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ) ≃L[ℝ] (Fin M → ℝ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {T T' : Set E} {cc cc' : ℂ → E} {dd dd' : E → ℂ} (hT : IsTorusChart N T cc dd)
    (hT' : IsTorusChart N T' cc' dd') {cl : ℂ → Fin M → ℝ} {dl : (Fin M → ℝ) → ℂ}
    (hL : IsTorusChart N (Lm '' cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl))
      d.orbit (1 / 2)) cl dl)
    {φ φ' : E → Fin M → ℝ} (hφ : ContinuousOn φ T) (hφ' : ContinuousOn φ' T')
    (hφN : HasPiecesOn N φ T) (hφN' : HasPiecesOn N φ' T') (L L' : C(ℂ, Fin 4 → ℝ))
    (hLl : ∀ w, (L w ∈ Cl ∧ L w ∈ futureCone) ∧
      starWeight (distanceForm S.Γ q₀) timeForm Cl q A₁ (L w) = 1 / 2)
    (hLl' : ∀ w, (L' w ∈ Cl ∧ L' w ∈ futureCone) ∧
      starWeight (distanceForm S.Γ q₀) timeForm Cl q A₁ (L' w) = 1 / 2)
    (hLφ : ∀ w, φ (cc w) = Lm (developedPoint (distanceForm S.Γ q₀) timeForm Cl q (L w)))
    (hLφ' : ∀ w, φ' (cc' w) = Lm (developedPoint (distanceForm S.Γ q₀) timeForm Cl q (L' w)))
    (π : ℤ × ℤ → S.Γ) (hπ : ∀ γ : S.Γ, γ • A₁ = A₁ → ∃! p, π p = γ)
    (hLπ : ∀ w (p : ℤ × ℤ), L (w + (p.1 + p.2 * I)) =
      actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm (π p) (L w))
    (hLπ' : ∀ w (p : ℤ × ℤ), L' (w + (p.1 + p.2 * I)) =
      actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm (π p) (L' w)) :
    let B := iteratedExp 12 (N + Module.finrank ℝ E + M + 10)
    let T₁ := Lm '' cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) d.orbit (1 / 2)
    ∃ (h : E → Fin M → ℝ) (G G' : E × ℝ → Fin M → ℝ),
      ContinuousOn h T ∧ BijOn h T T₁ ∧ HasPiecesOn B h T ∧
      ContinuousOn G (T ×ˢ Icc 0 1) ∧ MapsTo G (T ×ˢ Icc 0 1) T₁ ∧
      HasPiecesOn B G (T ×ˢ Icc 0 1) ∧ (∀ x ∈ T, G (x, 0) = φ x ∧ G (x, 1) = h x) ∧
      ContinuousOn G' (T' ×ˢ Icc 0 1) ∧ MapsTo G' (T' ×ˢ Icc 0 1) T₁ ∧
      HasPiecesOn B G' (T' ×ˢ Icc 0 1) ∧ (∀ x ∈ T', G' (x, 0) = φ' x) ∧
      ∀ w, G' (cc' w, 1) = h (cc w) := by
  intro B T₁
  let Bf := distanceForm S.Γ q₀
  have hmem : ∀ (L : C(ℂ, Fin 4 → ℝ)), (∀ w, (L w ∈ Cl ∧ L w ∈ futureCone) ∧
      starWeight Bf timeForm Cl q A₁ (L w) = 1 / 2) →
      ∀ w, Lm (developedPoint Bf timeForm Cl q (L w)) ∈ T₁ :=
    fun L hL w => mem_image_of_mem _ (developedPoint_mem_cuspLink h hd (hL w).1.1 (hL w).2)
  have hφm : MapsTo φ T T₁ := fun x hx => by
    rw [← (hT.section_spec x hx).1, hLφ]
    exact hmem L hLl _
  have hφm' : MapsTo φ' T' T₁ := fun x hx => by
    rw [← (hT'.section_spec x hx).1, hLφ']
    exact hmem L' hLl' _
  have hper : ∀ f : C(ℂ, ℂ), (∀ z, cl (f z) = φ (cc z)) →
      ∀ a b : ℤ, ∃! p : ℤ × ℤ, f (p.1 + p.2 * I) = f 0 + a + b * I := fun f hf =>
    existsUnique_period hc h hcusp hA hAi hd (c := fun z => Lm.symm (cl z))
      (Lm.symm.continuous.comp hL.continuous)
      (by rw [show (fun z => Lm.symm (cl z)) = Lm.symm ∘ cl from rfl, range_comp, hL.range_eq,
        image_image]; simp)
      (fun z w => Lm.symm.injective.eq_iff.trans (hL.eq_iff z w)) L.continuous hLl π hπ
      (fun p => by simpa using hLπ 0 p) f fun z => by rw [hf, hLφ, Lm.symm_apply_apply]
  obtain ⟨h₁, G, hGc, hGm, hGN, hGe, hh₁c, hh₁b, hh₁N⟩ :=
    exists_torus_homotopy hT hL hφ hφm hφN hper
  obtain ⟨fφ, hfφ, -⟩ := hL.exists_lift (γ := fun z => φ (cc z))
    (hφ.comp_continuous hT.continuous hT.apply_mem) fun z => hφm (hT.apply_mem z)
  -- the end of the second homotopy
  let ψ : E → Fin M → ℝ := fun x => h₁ (cc (dd' x))
  have hψcc : ∀ z, ψ (cc' z) = h₁ (cc z) := fun z => congrArg h₁ ((hT.eq_iff _ _).2
    ((hT'.eq_iff _ _).1 (hT'.section_spec _ (hT'.apply_mem z)).1))
  have hψ : ContinuousOn ψ T' := hT'.continuousOn_of_comp (by
    rw [show ψ ∘ cc' = fun z => h₁ (cc z) from funext hψcc]
    exact hh₁c.comp_continuous hT.continuous hT.apply_mem)
  have hψm : MapsTo ψ T' T₁ := fun x _ => hh₁b.mapsTo (hT.apply_mem _)
  set x := N + Module.finrank ℝ E + M + 10 with hx
  rw [Module.finrank_fin_fun, ← hx] at hGN hh₁N
  have hB : iteratedExp 4 x ≤ B := iteratedExp_le_iteratedExp (by norm_num) le_rfl
  have hψN : HasPiecesOn (iteratedExp 4 x * N * N + N) ψ T' :=
    ((hh₁N.comp hT.piecesMap fun z _ => hT.apply_mem z).comp hT'.piecesSection
      fun y hy => (hT'.section_spec y hy).2).mono (Nat.le_add_right _ _)
  have hNle : N ≤ iteratedExp 4 x * N * N + N := Nat.le_add_left _ _
  obtain ⟨G', hG'c, hG'm, hG'N, hG'e⟩ := exists_torus_homotopy_of_periods
    (hT'.mono hNle) (hL.mono hNle) hφ' hφm' (hφN'.mono hNle) hψ hψm hψN
    fun f f' hf hf' a b => by
      have hv : ∀ L : C(ℂ, Fin 4 → ℝ), (∀ w (p : ℤ × ℤ), L (w + (p.1 + p.2 * I)) =
          actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm (π p) (L w)) →
          L (a + b * I) = actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm (π (a, b)) (L 0) :=
        fun L hL => by simpa using hL 0 (a, b)
      rw [periods_eq_of_levelLift hc h hcusp hA hAi hd hL Lm.continuous (mapsTo_image _ _) L' L
        hLl' hLl (π (a, b)) (hv L' hLπ') (hv L hLπ) (f := f) (f' := fφ)
        (fun z => (hf z).trans (hLφ' z)) fun z => (hfφ z).trans (hLφ z)]
      exact hL.periods_eq_of_homotopy hT hGc hGm
        (fun z => (hfφ z).trans (hGe _ (hT.apply_mem z)).1.symm)
        (fun z => (hf' z).trans ((hψcc z).trans (hGe _ (hT.apply_mem z)).2.symm)) a b
  refine ⟨h₁, G, G', hh₁c, hh₁b, hh₁N.mono hB, hGc, hGm, hGN.mono hB, hGe, hG'c, hG'm,
    hG'N.mono ?_, fun y hy => (hG'e y hy).1,
    fun w => (hG'e _ (hT'.apply_mem w)).2.trans (hψcc w)⟩
  rw [Module.finrank_fin_fun]
  have hx0 : 0 < x := by omega
  have hNN : N * N ≤ iteratedExp 4 x :=
    (iteratedExp_mul_le hx0 (k := 0) (by simp; omega) (by simp; omega)).trans
      (iteratedExp_le_iteratedExp (by norm_num) le_rfl)
  have h6 : iteratedExp 4 x * N * N ≤ iteratedExp 6 x := by
    rw [mul_assoc]; exact iteratedExp_mul_le hx0 le_rfl hNN
  have h7 : 2 * iteratedExp 6 x ≤ iteratedExp 7 x := two_mul_iteratedExp_le 6 hx0
  have hxle := self_le_iteratedExp 6 x
  calc iteratedExp 4 (iteratedExp 4 x * N * N + N + Module.finrank ℝ E + M + 10)
      ≤ iteratedExp 4 (iteratedExp 7 x) := iteratedExp_mono_right 4 (by omega)
    _ = iteratedExp 11 x := (iteratedExp_add 4 7 x).symm
    _ ≤ B := iteratedExp_le_iteratedExp (by norm_num) le_rfl

end LowDimensionalTopology.Tower
