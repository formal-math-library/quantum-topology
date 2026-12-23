/-
Markings of bracketings determine the parametrisation up to isotopy.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Generation
import Canon.Lemmas.BordismPresentation.GenusZero.Decomposition
import Canon.Lemmas.BordismPresentation.GenusZero.Normalise
import Canon.Lemmas.AdditionalLemmas.Lego.TreeRigidity

/-!
# Parametrisations and markings

In a parametrisation of a surface of genus zero by the disc with holes, a standard marking whose
seams lie below the real axis is that of a bracketing, up to isotopy.  If the markings of two
bracketings in two parametrisations have one class, then so have the markings of every bracketing in
these parametrisations.

## Main results

* `AdditionalLemmas.Lego.exists_wordMarking`: standard markings as words.
* `AdditionalLemmas.Lego.exists_bracketing_of_lower`
* `AdditionalLemmas.Lego.toClass_eq_of_toClass_eq`
-/

open scoped Manifold ContDiff
open Metric Set BordismPresentation BordismPresentation.GenusZero Surface

noncomputable section

namespace AdditionalLemmas.Lego

variable {k : ℕ} {g : ℂ ≃ₜ ℂ}

/-- Homeomorphisms of the model are words, up to isotopy. -/
theorem exists_modelIsotopic_wordHomeo (hk : 2 ≤ k) (hg : IsModelHomeo k g) :
    ∃ w, ModelIsotopic k g (wordHomeo k w) := by
  obtain ⟨v, hv, h⟩ := exists_mem_closure_modelIsotopic hk hg
  suffices Subgroup.closure (elementaryHomeos k) ≤ (wordHomeo k).range by
    obtain ⟨w, rfl⟩ := this hv
    exact ⟨w, h⟩
  rw [Subgroup.closure_le]
  rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact ⟨.of (.inl ⟨i, by omega⟩), by simp [wordHomeo]⟩
  · exact ⟨.of (.inr ⟨j, hj⟩), by simp [wordHomeo]⟩

/-- **Homeomorphisms of the model which keep the arcs below the holes** are isotopic to the
identity. -/
theorem modelIsotopic_one_of_keepsLower (hk : 2 ≤ k) (hg : IsModelHomeo k g) (h : KeepsLower k g) :
    ModelIsotopic k g 1 := by
  obtain ⟨w, hw⟩ := exists_modelIsotopic_wordHomeo hk hg
  have hwm := isModelHomeo_wordHomeo hk w
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hw
  have hout {z : ℂ} (hz : z ∉ modelRegion k) (u) : F (u, z) = z := by
    obtain ⟨m, hm, hmF⟩ := hF u
    rw [← hmF, hm z hz]
  have hw1 : KeepsLower k (wordHomeo k w) := fun j => by
    obtain ⟨p, a, b, q, r, hp0, hp1, hp, hq, hr, H⟩ := h j
    have hb0 : p 0 ∉ modelRegion k := fun h => by
      refine (mem_modelRegion.1 h).1.ne ?_
      rw [hp0, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (nodeRadius_pos (by omega))]
    have hb1 : p 1 ∉ modelRegion k := fun h => by
      refine ((mem_modelRegion.1 h).2 j j.2).ne' ?_
      rw [hp1, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I]
      norm_num
    let B : C(unitInterval × unitInterval, modelDisc k) :=
      ⟨fun x => ⟨wordHomeo k w (F (unitInterval.symm x.1, p x.2)), (hwm.mem_modelDisc_iff _).2 (by
        obtain ⟨m, hm, hmF⟩ := hF (unitInterval.symm x.1)
        rw [← hmF]
        exact (mem_modelDisc_iff_of_mem_fixing hm _).1 (hp x.2).1)⟩, by fun_prop⟩
    have hB1 (s) : B (1, s) = q s := Subtype.ext <| by
      show wordHomeo k w (F (unitInterval.symm 1, p s)) = _
      rw [unitInterval.symm_one, h0, hq]
      exact (wordHomeo k w).apply_symm_apply _
    have hB0 (u) : B (u, 0) = a := by
      rw [← q.source, ← hB1]
      refine Subtype.ext (congrArg (wordHomeo k w) ?_)
      exact (hout hb0 _).trans (hout hb0 _).symm
    have hB0' (u) : B (u, 1) = b := by
      rw [← q.target, ← hB1]
      refine Subtype.ext (congrArg (wordHomeo k w) ?_)
      exact (hout hb1 _).trans (hout hb1 _).symm
    refine ⟨p, a, b, ⟨⟨fun s => B (0, s), by fun_prop⟩, hB0 0, hB0' 0⟩, r, hp0, hp1, hp, fun s => ?_,
      hr, .trans ⟨⟨⟨B, fun s => rfl, hB1⟩, fun u x hx => ?_⟩⟩ H⟩
    · show wordHomeo k w (F (unitInterval.symm 0, p s)) = _
      rw [unitInterval.symm_zero, h1, Homeomorph.one_apply]
    · rcases hx with rfl | rfl
      · exact (hB0 u).trans (hB0 0).symm
      · exact (hB0' u).trans (hB0' 0).symm
  have h2 : ModelIsotopic k (wordHomeo k w) 1 := by
    rw [← map_one (wordHomeo k), modelIsotopic_wordHomeo_iff hk, map_one]
    exact framedBraid_eq_one_of_keepsLower hk hw1
  rw [ModelIsotopic, inv_one, one_mul] at h2 ⊢
  simpa using h2.mul hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {Φ Φ' : ℂ → S} {M M' N N' : Marking X} {t t' u : Bracketing Unit}

/-- **Standard markings are words:** they are markings of bracketings in a parametrisation which
differs from a given one by a word in half twists and twists of the holes. -/
theorem exists_wordMarking (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (hM : M.IsStandard) :
    ∃ w t, size t = k ∧ ∀ N, IsTreeMarking X (Φ ∘ wordHomeo k w) t N → N.toClass = M.toClass := by
  obtain ⟨Ψ, t, hΨ, ht, ho, hT⟩ := exists_isTreeMarking_of_isStandard hΦ hk hM
  obtain ⟨g, hg, h⟩ := exists_modelHomeo_treeConnected hΦ hΨ hk ho ht
  obtain ⟨w, hw⟩ := exists_modelIsotopic_wordHomeo hk hg
  exact ⟨w, t, ht, fun N hN => (toClass_eq_of_modelIsotopic hΦ (isModelHomeo_wordHomeo hk w) hw ht
    ((h M).2 hT) hN).symm⟩

omit [FiniteDimensional ℝ E] in
/-- A parametrisation with the seams of a bracketing below the real axis of another one. -/
theorem toClass_eq_of_lower (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (hg : IsModelHomeo k g)
    (h : KeepsLower k g) (ht : size t = k) (hM : IsTreeMarking X (Φ ∘ g) t M)
    (hN : IsTreeMarking X Φ t N) : M.toClass = N.toClass :=
  toClass_eq_of_modelIsotopic hΦ .one (modelIsotopic_one_of_keepsLower hk hg h) ht
    hM hN

/-- **Markings with seams below the real axis** are markings of bracketings, up to isotopy. -/
theorem exists_bracketing_of_lower (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (hM : M.IsStandard)
    (h : ∀ A ∈ M.seams, A ⊆ Φ '' lowerHalf k) :
    ∃ t, size t = k ∧ ∀ N, IsTreeMarking X Φ t N → N.toClass = M.toClass := by
  obtain ⟨Ψ, t, hΨ, ht, ho, hT⟩ := exists_isTreeMarking_of_isStandard hΦ hk hM
  obtain ⟨g, hg, hgT⟩ := exists_modelHomeo_treeConnected hΦ hΨ hk ho ht
  have hT' := (hgT M).2 hT
  refine ⟨t, ht, fun N hN => (toClass_eq_of_lower hΦ hk hg (fun j => ?_) ht hT' hN).symm⟩
  obtain ⟨γ, hγ⟩ := exists_seamPath hk ht j.2
  have h1 (s) : γ s ∈ lowerHalf k ∧ g (γ s) ∈ lowerHalf k := by
    obtain ⟨A, hA, hz⟩ := hγ s
    have h1 := treeSeam_subset_lowerHalf ht hA hz
    obtain ⟨w, hw, he⟩ := h _ (hT'.seams_eq ▸ mem_image_of_mem _ hA) (mem_image_of_mem _ hz)
    exact ⟨h1, hΦ.injOn hw.1 ((hg.mem_modelDisc_iff _).2 h1.1) he ▸ hw⟩
  let q : Path (⟨g (γ 0), (h1 0).2.1⟩ : modelDisc k) ⟨g (γ 1), (h1 1).2.1⟩ :=
    ⟨⟨fun s => ⟨g (γ s), (h1 s).2.1⟩, by fun_prop⟩, rfl, rfl⟩
  exact ⟨γ, _, _, q, q, γ.source, γ.target, fun s => (h1 s).1, fun s => rfl, fun s => (h1 s).2.2,
    .refl q⟩

/-- **If two parametrisations have one marking in common, up to isotopy, then so they have the
markings of all bracketings.** -/
theorem toClass_eq_of_toClass_eq (hΦ : IsParam X k Φ) (hΦ' : IsParam X k Φ') (hk : 2 ≤ k)
    (ho : Φ' '' sphere 0 (nodeRadius k) = Φ '' sphere 0 (nodeRadius k))
    (ht : size t = k) (ht' : size t' = k) (hM : IsTreeMarking X Φ t M)
    (hM' : IsTreeMarking X Φ' t' M') (e : M.toClass = M'.toClass) (hu : size u = k)
    (hN : IsTreeMarking X Φ u N) (hN' : IsTreeMarking X Φ' u N') : N.toClass = N'.toClass := by
  obtain ⟨g, hg, hgT⟩ := exists_modelHomeo_treeConnected hΦ hΦ' hk ho hu
  have hT := (hgT N').2 hN'
  refine (toClass_eq_of_lower hΦ hk hg (fun j => ?_) hu hT hN).symm
  obtain ⟨h, h', π, hc, hc', hm, hm', hl, hr, hh, -, -, hv₀, hv⟩ := exists_paramChange hΦ hΦ' hk ho
  obtain ⟨γ, hγ⟩ := exists_seamPath hk hu j.2
  obtain ⟨σ, hσ⟩ := hg.translate
  have h1 (s) : γ s ∈ lowerHalf k ∧ h' (g (γ s)) ∈ lowerHalf k := by
    obtain ⟨A, hA, hz⟩ := hγ s
    have h1 := treeSeam_subset_lowerHalf hu hA hz
    have h2 : (Φ ∘ g) '' A ∈ N'.seams := hT.seams_eq ▸ mem_image_of_mem _ hA
    rw [hN'.seams_eq] at h2
    obtain ⟨B, hB, he⟩ := h2
    obtain ⟨d, hd, hde⟩ := he.symm.subset (mem_image_of_mem _ hz)
    have hd' := treeSeam_subset_lowerHalf hu hB hd
    have h3 : h d = g (γ s) := hΦ.injOn (hm hd'.1) ((hg.mem_modelDisc_iff _).2 h1.1)
      ((hh d hd'.1).trans hde)
    rw [← h3, hl hd'.1]
    exact ⟨h1, hd'⟩
  let f : C(modelDisc k, modelDisc k) :=
    ⟨fun z => ⟨h z, hm z.2⟩, (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _⟩
  obtain ⟨p, r, hp, hr', H⟩ := exists_homotopic_of_toClass_eq hΦ' hΦ hk ht' ht hM' hM e.symm (h := f)
    (fun z => hh z z.2) (a := ⟨_, (outer_mem_lowerHalf hk).1⟩) rfl (π.symm (σ j)).2
    (b := ⟨_, (hole_mem_lowerHalf hk (π.symm (σ j)).2).1⟩) rfl
  have hO : (-nodeRadius k * Complex.I : ℂ) = circlePoint 0 (nodeRadius k) 0 := by
    rw [circlePoint_zero]
    ring
  have hlow (i : Fin k) : GenusZero.holeCentre k i - 1 / 2 * Complex.I =
      circlePoint (GenusZero.holeCentre k i) (1 / 2) 0 := by
    rw [circlePoint_zero]
    push_cast
    rfl
  have h0 : h' (g (γ 0)) = -nodeRadius k * Complex.I := by
    rw [γ.source, hg.fixed _ (by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real]
      exact le_abs_self _), hO]
    nth_rw 1 [← hv₀]
    exact hl (hO ▸ (outer_mem_lowerHalf hk).1)
  have h2 : h' (g (γ 1)) = GenusZero.holeCentre k (π.symm (σ j)) - 1 / 2 * Complex.I := by
    rw [γ.target, hσ j _ (by
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I]
      norm_num), sub_add_sub_cancel', hlow, hlow]
    have h3 := hv (π.symm (σ j))
    rw [π.apply_symm_apply] at h3
    rw [← h3]
    exact hl (hlow _ ▸ (hole_mem_lowerHalf hk (Fin.is_lt _)).1)
  let δ : Path (⟨_, (outer_mem_lowerHalf hk).1⟩ : modelDisc k)
      ⟨_, (hole_mem_lowerHalf hk (π.symm (σ j)).2).1⟩ :=
    ⟨⟨fun s => ⟨h' (g (γ s)), (h1 s).2.1⟩, (hc'.comp_continuous (g.continuous.comp γ.continuous)
      fun s => (hg.mem_modelDisc_iff _).2 (h1 s).1.1).subtype_mk _⟩, Subtype.ext h0, Subtype.ext h2⟩
  exact ⟨γ, _, _, δ.map f.continuous, r, γ.source, γ.target, fun s => (h1 s).1,
    fun s => hr ((hg.mem_modelDisc_iff _).2 (h1 s).1.1), hr',
    ((homotopic_of_im_nonpos hk (fun s => (h1 s).2.2) hp).map f).trans H⟩

end AdditionalLemmas.Lego
