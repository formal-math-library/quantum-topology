/-
Framings and relative signs of gluings at the outer ends of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceField
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel

/-!
# Gluings at the outer ends

When two joined normal forms are framed, the appended borders frame the glued normal form for all
long necks, over compact families with one bound on the inverse, and their relative signs are the
products of those of the pieces with the sign of reordering.  Three pieces glued at the two outer
ends are framed as soon as both necks are long.

## Main results

* `FarFloer.Signs.exists_hasInverse_sideField`: framings over compact families.
* `FarFloer.Signs.exists_relSign_side`: relative signs for operators with any lead fields;
  `FarFloer.Signs.exists_relSign_sideField` for gluings of normal forms.
* `FarFloer.Signs.exists_hasInverse_sideField_twice`: three pieces.
-/

open MeasureTheory Set Filter Topology SingularInstanton
open HeegaardFloer (strip stripTargets stripForms StripBorder stripSections)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleForms triangleTargets triangleSections)
open scoped ENNReal Matrix

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The zero form is admitted on the triangle. -/
theorem zero_mem_triangleForms : (fun _ => (0 : ℝ)) ∈ triangleForms d :=
  ⟨(0, 1), 0, ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, by simp⟩, rfl⟩

/-- Framed potentials of a compact family on the triangle have bounded inverses. -/
theorem exists_hasInverse_triangle {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {a b c : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {S : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ K, IsTrianglePotential a b c (S τ)) (hSc : IsTriangleSupContinuous S K)
    {g : StripBorder d} (hg : ∀ τ ∈ K, IsTriangleFraming g (S τ)) :
    ∃ C, ∀ τ ∈ K,
      HasInverse (W := TriangleW d) rep (triangleSpaces d) (triangleModelMap d (S τ)) g C := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · exact ⟨0, fun τ hτ => absurd hτ (notMem_empty τ)⟩
  exact exists_hasInverse_of_isCompact hK (rep_triangleSectionEmb two_lt_four four_ne_top)
    (fun τ hτ => realises_triangleModelMap ha hb hc (hS τ hτ))
    (fun τ hτ => isFredholm_triangleModelMap (hS τ hτ) ha hb hc)
    (continuousOn_triangleModelMap hS hSc) (hg τ₀ hτ₀).1 (hg τ₀ hτ₀).2.1
    (fun _ hq => exists_clm_of_triangleForm hq) hg

/-- Framed potentials of a compact family on the strip have bounded inverses. -/
theorem exists_hasInverse_strip {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {a b : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
    {S : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : ∀ τ ∈ K, IsPotential a b (S τ))
    (hSc : IsSupContinuous S K) {f : StripBorder d} (hf : ∀ τ ∈ K, IsModelFraming f (S τ)) :
    ∃ C, ∀ τ ∈ K,
      HasInverse (W := StripW d) rep (stripSpaces d) (spacedStripMap (S τ)) f C := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · exact ⟨0, fun τ hτ => absurd hτ (notMem_empty τ)⟩
  exact exists_hasInverse_of_isCompact hK rep_stripSpaces_emb
    (fun τ hτ => (realises_stripModelMap ha hb (hS τ hτ)).1)
    (fun τ hτ => (realises_stripModelMap ha hb (hS τ hτ)).2)
    (continuousOn_spacedStripMap (fun τ hτ => (hS τ hτ).contDiffOn.continuousOn)
      (fun τ hτ => (hS τ hτ).exists_bound) hSc) (hf τ₀ hτ₀).1 (hf τ₀ hτ₀).2.1
    (fun _ hq => exists_clm_of_stripForm hq) hf

/-- A bounded inverse gives a framing of a normal form on the triangle. -/
theorem HasInverse.isTriangleFraming {a b c : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsTrianglePotential a b c S) {g : StripBorder d} {C : ℝ}
    (h : HasInverse (W := TriangleW d) rep (triangleSpaces d) (triangleModelMap d S) g C) :
    IsTriangleFraming g S :=
  h.isFraming (rep_triangleSectionEmb two_lt_four four_ne_top)
    (realises_triangleModelMap ha hb hc hS) (isFredholm_triangleModelMap hS ha hb hc)

variable {σ : ℤˣ} {R : ℝ} {V V₁ V₂ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {a b c e e' e₁ e₁' e₂ e₂' : Fin d → ℝ}

/-- **Framings of gluings.**  Over a compact family of joined and framed pieces the appended
borders frame all long gluings, with one bound. -/
theorem exists_hasInverse_sideField {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e) (he' : IsGeneric e')
    {S S' : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ K, IsTrianglePotential a b c (S τ)) (hSc : IsTriangleSupContinuous S K)
    (hS' : ∀ τ ∈ K, IsPotential e e' (S' τ)) (hSc' : IsSupContinuous S' K)
    (hJ : ∀ τ ∈ K, IsJunction σ R V (S τ) (S' τ)) {g f : StripBorder d}
    (hg : ∀ τ ∈ K, IsTriangleFraming g (S τ)) (hf : ∀ τ ∈ K, IsModelFraming f (S' τ)) :
    ∃ C L, ∀ T ≥ L, ∀ τ ∈ K, ∀ a' b' c',
      IsTrianglePotential a' b' c' (sideField σ (S τ) (S' τ) T) →
        HasInverse (W := TriangleW d) rep (triangleSpaces d)
            (triangleModelMap d (sideField σ (S τ) (S' τ) T)) (g.append (sideBorder σ f T)) C ∧
          HasInverse (W := TriangleW d) rep (triangleSpaces d)
            (triangleModelMap d (sideField σ (S τ) (S' τ) T)) ((sideBorder σ f T).append g) C := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · exact ⟨0, 0, fun T _ τ hτ => absurd hτ (notMem_empty τ)⟩
  obtain ⟨M₁, h₁⟩ := exists_hasInverse_triangle hK ha hb hc hS hSc hg
  obtain ⟨M₂, h₂⟩ := exists_hasInverse_strip hK he he' hS' hSc' hf
  obtain ⟨C, δ, L, hδ, h⟩ :=
    exists_hasInverse_side (hf τ₀ hτ₀).1 (hf τ₀ hτ₀).2.1 g.m (max M₁ M₂)
  obtain ⟨R₀, hR₀⟩ := exists_isSideSmall σ (hg τ₀ hτ₀).1 (hg τ₀ hτ₀).2.1 hδ
  refine ⟨C, max L (max (4 * R₀) (2 * R)), fun T hT τ hτ a' b' c' hB => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨M, hM⟩ := (hS' τ hτ).exists_bound
  exact h σ T hT.1 _ _ _ (coeFn_triangleModelMap hB) (coeFn_triangleModelMap (hS τ hτ))
    (isModelMap_spacedStripMap (hS' τ hτ).contDiffOn.continuousOn hM)
    (fun x _ hx => (hJ τ hτ).eq_triangle hT.2.2 hx) (fun x _ hx => (hJ τ hτ).eq_strip hT.2.2 hx)
    g rfl ((h₁ τ hτ).mono (le_max_left _ _)) (hR₀ _ (by linarith [hT.2.1]))
    ((h₂ τ hτ).mono (le_max_right _ _))

/-- A border of the triangle is a block at an outer end once the neck is long. -/
theorem exists_isBorderBlock_small {m n : ℕ} {ψ : Fin m → ℝ × ℝ → Fin d → ℂ}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (hψ : ∀ j, ψ j ∈ triangleTargets d) (hQ : ∀ i, (fun u => Q u i) ∈ triangleForms d)
    {ℓ : Fin n → TriangleW d →L[ℝ] ℝ} (hℓ : ∀ i w, ℓ i w = Q (rep w) i) (σ : ℤˣ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ L, ∀ T ≥ L, ∀ hT : 4 ≤ T,
      (timePatching d 4 σ hT).IsBorderBlock (triangleSpaces d) (triangleSpaces d) ψ ℓ ψ Q ℓ δ := by
  obtain ⟨R₀, hR₀⟩ :=
    exists_isSideSmall σ (b := (⟨m, n, ψ, Q, M⟩ : StripBorder d)) hψ hQ
      (show 0 < δ / 40 by linarith)
  refine ⟨4 * R₀, fun T hTR hT => ?_⟩
  obtain ⟨hu, hx⟩ := hR₀ (T / 4) (by linarith)
  choose hu₀ u hu₁ hue using hu
  choose z hz lz hzR hzQ using hx
  have h := isBorderBlock_triangle (σ := σ) (p := 4) two_lt_four four_ne_top le_rfl hT (ψ := ψ) hψ
    (x := z) hz (fun i => lt_of_le_of_lt (hzR i) (by linarith)) (l := lz) (Q := Q)
    (fun i v => hzQ i v) (R := T / 4) (δ := δ / 40) (by linarith)
    fun j => ⟨u j, hu₁ j, hue j⟩
  rw [show 40 * (δ / 40) = δ by ring] at h
  have e : ∀ i, (lz i).comp (triangleEval two_lt_four four_ne_top (z i)) = ℓ i := fun i =>
    ContinuousLinearMap.ext fun w => by
      rw [hℓ, ContinuousLinearMap.comp_apply, triangleEval_apply]
      exact (hzQ i (rep w)).symm
  simp only [e] at h
  exact h

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Relative signs at an outer end.**  For long necks and operators whose fields are those of
the pieces where these are seen, the relative sign of the appended borders is the product of those
of the pieces and the sign of reordering. -/
theorem exists_relSign_side (σ : ℤˣ) {r : ℝ} (hr : 0 ≤ r)
    {D₁ D₂ : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {L₁ : TriangleW d →L[ℝ] TriangleE d}
    {L₂ : StripW d →L[ℝ] StripE d} (hR₁ : (triangleSpaces d).Realises D₁ L₁)
    (hL₁ : L₁.IsFredholm) (hR₂ : (stripSpaces d).Realises D₂ L₂) (hL₂ : L₂.IsFredholm)
    {A₁ A₂ B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hm₁ : IsLeadMap A₁ B₁ L₁)
    (hm₂ : IsLeadMap A₂ B₂ L₂) {f g f' g' : StripBorder d}
    (hf : f.IsFraming D₁ (triangleSections d) (triangleTargets d) (triangleForms d))
    (hg : g.IsFraming D₁ (triangleSections d) (triangleTargets d) (triangleForms d))
    (hf' : f'.IsFraming D₂ (stripSections d) (stripTargets d) (stripForms d))
    (hg' : g'.IsFraming D₂ (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ L, ∀ T ≥ L, ∀ (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ) (LB : TriangleW d →L[ℝ] TriangleE d),
      (triangleSpaces d).Realises D LB → LB.IsFredholm → IsLeadMap A B LB →
      (∀ x ∈ interior strip, ∀ v, ‖A x v‖ ≤ r * ‖v‖ ∧ ‖A₁ x v‖ ≤ r * ‖v‖ ∧ ‖A₂ x v‖ ≤ r * ‖v‖) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 3 * T / 2 → A x = A₁ x) →
      (∀ x ∈ interior strip, T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        A x = A₂ (moveTime (sideShift σ T) x)) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 3 * T / 2 → B x = B₁ x) →
      (∀ x ∈ interior strip, T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        B x = B₂ (moveTime (sideShift σ T) x)) →
      relSign D (triangleSections d) (triangleTargets d) (triangleForms d)
          (f.append (sideBorder σ f' T)) (g.append (sideBorder σ g' T)) =
        (-1) ^ ((f.m + g.m) * (f'.m + f'.n)) *
          (relSign D₁ (triangleSections d) (triangleTargets d) (triangleForms d) f g *
            relSign D₂ (stripSections d) (stripTargets d) (stripForms d) f' g') ∧
      relSign D (triangleSections d) (triangleTargets d) (triangleForms d)
          ((sideBorder σ f' T).append f) ((sideBorder σ g' T).append g) =
        (-1) ^ ((f'.m + g'.m) * (f.m + f.n)) *
          (relSign D₂ (stripSections d) (stripTargets d) (stripForms d) f' g' *
            relSign D₁ (triangleSections d) (triangleTargets d) (triangleForms d) f g) := by
  obtain ⟨c₀, K, hc₀, hK, hpatch⟩ := exists_isPatched_timePatching_lead d 4 hr
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨μ, ν, φ, P, N⟩ := g
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  obtain ⟨μ', ν', φ', P', N'⟩ := g'
  choose ℓf hℓf using fun i => exists_clm_of_triangleForm (hf.2.1 i)
  choose ℓg hℓg using fun i => exists_clm_of_triangleForm (hg.2.1 i)
  choose ℓf' hℓf' using fun i => exists_clm_of_stripForm (hf'.2.1 i)
  choose ℓg' hℓg' using fun i => exists_clm_of_stripForm (hg'.2.1 i)
  choose x l hx hQl using hf'.2.1
  choose y k hy hPk using hg'.2.1
  have e₁ : ∀ {n : ℕ} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ℓ : Fin n → TriangleW d →L[ℝ] ℝ},
      (∀ i w, ℓ i w = Q (rep w) i) →
        ∀ i, ∀ u : triangleSectionSubmodule d, Q u i = ℓ i ((triangleSpaces d).emb u) :=
    fun {_ Q _} h i u => ((h i _).trans (congrArg (fun v => Q v i)
      (rep_triangleSectionEmb two_lt_four four_ne_top u))).symm
  have e₂ : ∀ {n : ℕ} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ℓ : Fin n → StripW d →L[ℝ] ℝ},
      (∀ i w, ℓ i w = Q (rep w) i) →
        ∀ i, ∀ u : sectionSubmodule d, Q u i = ℓ i ((stripSpaces d).emb u) :=
    fun {_ Q _} h i u => ((h i _).trans (congrArg (fun v => Q v i) (rep_stripSpaces_emb u))).symm
  obtain ⟨η₁, hη₁, h₁⟩ := Patching.exists_relSign_append (R := triangleSpaces d)
    zero_mem_triangleForms zero_mem_triangleForms zero_mem_stripForms hR₁ hL₁ hR₂ hL₂ hf hg hf' hg'
    (e₁ hℓf) (e₁ hℓg) (e₂ hℓf') (e₂ hℓg') c₀
  obtain ⟨η₂, hη₂, h₂⟩ := Patching.exists_relSign_append (R := triangleSpaces d)
    zero_mem_triangleForms zero_mem_stripForms zero_mem_triangleForms hR₂ hL₂ hR₁ hL₁ hf' hg' hf hg
    (e₂ hℓf') (e₂ hℓg') (e₁ hℓf) (e₁ hℓg) c₀
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨Lf, hLf⟩ := exists_isBorderBlock_small (M := M) hf.1 hf.2.1 hℓf σ hη
  obtain ⟨Lg, hLg⟩ := exists_isBorderBlock_small (M := N) hg.1 hg.2.1 hℓg σ hη
  obtain ⟨ℓ, Lf', hℓ, hLf'⟩ := exists_isBorderBlock_side (p := 4) two_lt_four four_ne_top hf'.1 hx
    (fun i u => congrFun (hQl i) u) hη
  obtain rfl : ℓ = ℓf' := funext fun i => ContinuousLinearMap.ext fun w =>
    (hℓ i w).trans (hℓf' i w).symm
  obtain ⟨ℓ', Lg', hℓ', hLg'⟩ := exists_isBorderBlock_side (p := 4) two_lt_four four_ne_top hg'.1 hy
    (fun i u => congrFun (hPk i) u) hη
  obtain rfl : ℓ' = ℓg' := funext fun i => ContinuousLinearMap.ext fun w =>
    (hℓ' i w).trans (hℓg' i w).symm
  refine ⟨max (max (max Lf Lg) (max Lf' Lg')) (max 4 (K / η)),
    fun T hT A B D LB hR hL hm hA g₁ g₂ k₁ k₂ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨⟨tf, tg⟩, tf', tg'⟩, hT4, hTK⟩ := hT
  have hKT : K / T ≤ η := by
    rw [div_le_iff₀ hη] at hTK
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hP := hpatch σ T hT4 A A₁ A₂ B B₁ B₂ LB L₁ L₂ hm hm₁ hm₂ hA g₁ g₂ k₁ k₂
  obtain ⟨_, -, bf'⟩ := hLf' σ T T tf' le_rfl hT4
  obtain ⟨_, -, bg'⟩ := hLg' σ T T tg' le_rfl hT4
  constructor
  · rw [← mul_assoc]
    exact h₁ _ _ _ (K / T) η hR hL hP (by positivity) (hKT.trans (min_le_left _ _)) hη.le
      (min_le_left _ _) _ _ _ _ _ _ _ _ _ _ _ _ (hLf T tf hT4) (hLg T tg hT4) bf' bg'
  · rw [← mul_assoc]
    exact h₂ _ _ _ (K / T) η hR hL hP.swap (by positivity) (hKT.trans (min_le_right _ _)) hη.le
      (min_le_right _ _) _ _ _ _ _ _ _ _ _ _ _ _ bf' bg' (hLf T tf hT4) (hLg T tg hT4)


/-- **Relative signs of gluings.**  For long necks the relative sign of the appended borders is
the product of those of the pieces and the sign of reordering. -/
theorem exists_relSign_sideField {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e) (he' : IsGeneric e')
    (hS : IsTrianglePotential a b c S) (hS' : IsPotential e e' S') (hJ : IsJunction σ R V S S')
    {f g f' g' : StripBorder d} (hf : IsTriangleFraming f S) (hg : IsTriangleFraming g S)
    (hf' : IsModelFraming f' S') (hg' : IsModelFraming g' S') :
    ∃ L, ∀ T ≥ L, ∀ a' b' c', IsGeneric a' → IsGeneric b' → IsGeneric c' →
      IsTrianglePotential a' b' c' (sideField σ S S' T) →
      relSign (triangleModelOperator (sideField σ S S' T)) (triangleSections d)
          (triangleTargets d) (triangleForms d) (f.append (sideBorder σ f' T))
          (g.append (sideBorder σ g' T)) =
        (-1) ^ ((f.m + g.m) * (f'.m + f'.n)) *
          (relSign (triangleModelOperator S) (triangleSections d) (triangleTargets d)
            (triangleForms d) f g * modelRelSign S' f' g') ∧
      relSign (triangleModelOperator (sideField σ S S' T)) (triangleSections d)
          (triangleTargets d) (triangleForms d) ((sideBorder σ f' T).append f)
          ((sideBorder σ g' T).append g) =
        (-1) ^ ((f'.m + g'.m) * (f.m + f.n)) *
          (modelRelSign S' f' g' * relSign (triangleModelOperator S) (triangleSections d)
            (triangleTargets d) (triangleForms d) f g) := by
  obtain ⟨hR₂, hL₂⟩ := realises_stripModelMap he he' hS'
  obtain ⟨C, hC⟩ := hS'.exists_bound
  obtain ⟨L, h⟩ := exists_relSign_side σ zero_le_one (realises_triangleModelMap ha hb hc hS)
    (isFredholm_triangleModelMap hS ha hb hc) hR₂ hL₂ (coeFn_triangleModelMap hS)
    (isModelMap_spacedStripMap hS'.contDiffOn.continuousOn hC) hf hg hf' hg'
  refine ⟨max L (2 * R), fun T hT a' b' c' ha' hb' hc' hB => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  exact h T hT.1 _ _ _ _ (realises_triangleModelMap ha' hb' hc' hB)
    (isFredholm_triangleModelMap hB ha' hb' hc') (coeFn_triangleModelMap hB)
    (fun _ _ v => ⟨(norm_mulI v).trans_le (one_mul _).ge, (norm_mulI v).trans_le (one_mul _).ge,
      (norm_mulI v).trans_le (one_mul _).ge⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x _ hx => hJ.eq_triangle hT.2 hx) fun x _ hx => hJ.eq_strip hT.2 hx

/-- **Three pieces.**  Gluings at both outer ends are framed, with one bound, once both necks are
long. -/
theorem exists_hasInverse_sideField_twice {S S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he₁ : IsGeneric e₁) (he₁' : IsGeneric e₁') (he₂ : IsGeneric e₂) (he₂' : IsGeneric e₂')
    (hS : IsTrianglePotential a b c S) (hS₁ : IsPotential e₁ e₁' S₁) (hS₂ : IsPotential e₂ e₂' S₂)
    (hJ₁ : IsJunction (-σ) R V₁ S S₁) (hJ₂ : IsJunction σ R V₂ S S₂) {g f₁ f₂ : StripBorder d}
    (hg : IsTriangleFraming g S) (hf₁ : IsModelFraming f₁ S₁) (hf₂ : IsModelFraming f₂ S₂) :
    ∃ C L, ∀ T ≥ L, ∀ T' ≥ L, ∀ a' b' c' a'' b'' c'',
      IsTrianglePotential a' b' c' (sideField (-σ) S S₁ T) →
      IsTrianglePotential a'' b'' c'' (sideField σ (sideField (-σ) S S₁ T) S₂ T') →
        HasInverse (W := TriangleW d) rep (triangleSpaces d)
            (triangleModelMap d (sideField σ (sideField (-σ) S S₁ T) S₂ T'))
            (((sideBorder (-σ) f₁ T).append g).append (sideBorder σ f₂ T')) C ∧
          HasInverse (W := TriangleW d) rep (triangleSpaces d)
            (triangleModelMap d (sideField σ (sideField (-σ) S S₁ T) S₂ T'))
            ((sideBorder σ f₂ T').append (g.append (sideBorder (-σ) f₁ T))) C := by
  obtain ⟨C₁, L₁, h₁⟩ := exists_hasInverse_sideField (K := ({()} : Set Unit)) isCompact_singleton
    ha hb hc he₁ he₁' (S := fun _ => S) (S' := fun _ => S₁) (fun _ _ => hS)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hS₁)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hJ₁)
    (fun _ _ => hg) (fun _ _ => hf₁)
  obtain ⟨M₂, h₂⟩ := exists_hasInverse_strip (K := ({()} : Set Unit)) isCompact_singleton he₂ he₂'
    (S := fun _ => S₂) (fun _ _ => hS₂)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hf₂)
  obtain ⟨C, δ, L, hδ, h⟩ := exists_hasInverse_side hf₂.1 hf₂.2.1 (f₁.m + g.m) (max C₁ M₂)
  obtain ⟨R₀, hR₀⟩ := exists_isSideSmall σ hg.1 hg.2.1 hδ
  obtain ⟨L₂, hL₂⟩ := exists_isSideSmall_opposite hf₁.1 hf₁.2.1
  refine ⟨C, max (max L₁ L₂) (max L (max (max (4 * R₀) (2 * R)) 1)),
    fun T hT T' hT' a' b' c' a'' b'' c'' hA hB => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT hT'
  obtain ⟨⟨t₁, t₂⟩, -, -, ht⟩ := hT
  obtain ⟨-, s, ⟨s₁, s₂⟩, -⟩ := hT'
  obtain ⟨M, hM⟩ := hS₂.exists_bound
  have hin := h₁ T t₁ () rfl a' b' c' hA
  have hside : IsSideSmall σ (T' / 4) δ (sideBorder (-σ) f₁ T) := by
    have := hL₂ (-σ) T t₂ (T' / 4) (by linarith [hJ₂.1]) δ hδ.le
    rwa [neg_neg] at this
  have hsg := hR₀ (T' / 4) (by linarith)
  have hm : ((sideBorder (-σ) f₁ T).append g).m = f₁.m + g.m ∧
      (g.append (sideBorder (-σ) f₁ T)).m = f₁.m + g.m := by
    obtain ⟨_, _, _, _, _⟩ := f₁
    obtain ⟨_, _, _, _, _⟩ := g
    exact ⟨rfl, add_comm _ _⟩
  have key := h σ T' s _ _ _ (coeFn_triangleModelMap hB) (coeFn_triangleModelMap hA)
    (isModelMap_spacedStripMap hS₂.contDiffOn.continuousOn hM)
    (fun x _ hx => (hJ₂.opposite (by linarith)).eq_triangle s₂ hx)
    (fun x _ hx => (hJ₂.opposite (by linarith)).eq_strip s₂ hx)
  exact ⟨(key _ hm.1 (hin.2.mono (le_max_left _ _)) (isSideSmall_append hside hsg)
      ((h₂ () rfl).mono (le_max_right _ _))).1,
    (key _ hm.2 (hin.1.mono (le_max_left _ _)) (isSideSmall_append hsg hside)
      ((h₂ () rfl).mono (le_max_right _ _))).2⟩

end FarFloer.Signs
