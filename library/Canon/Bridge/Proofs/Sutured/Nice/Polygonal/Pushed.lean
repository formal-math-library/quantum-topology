/-
A stage with one family pushed in a chart by the model finger.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.ComplexCharts
import Canon.Bridge.Proofs.Sutured.Nice.StageCovering
import Canon.Bridge.Proofs.Sutured.Nice.NiceOfStage
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMove

/-!
# A finger in a stage

In a chart onto the plane inside the surface, off the completed edges of one family, in which that
family is the line `y = 0` and the other lies in the line `y = 1`, the first family is pushed onto
the graph of the finger.  If isotopies lead from stage to stage this gives a stage, and circles
that were crossed still are.

## Main definitions

* `Sutured.Nice.Stage.HasIsotopies`: isotopies of one family lead from stage to stage.
* `Sutured.Nice.Stage.IsCrossed`: every circle meets the other family.

## Main results

* `Sutured.Nice.Stage.exists_pushed`.
-/

noncomputable section

open Set Filter Topology Function Canon.Floer.Heegaard
open HeegaardFloer.CurveFamily (Crosses)
open scoped Manifold ContDiff ComplexConjugate

namespace Sutured.Nice.Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

/-- An isotopy of one family, supported in a compact part of the surface off its completed edges
and with transverse end, leads to a stage with the moved family and the other unchanged. -/
def HasIsotopies (F : Frame M) (Q : DecomposingSurface γ → Prop) : Prop :=
  ∀ (s : Stage F Q) (c : Bool) (L : Set F.Closed), IsCompact L → L ⊆ F.surface →
    (∀ i, Disjoint L (range (F.added c i))) →
    ∀ Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      Crosses (fun k => Φ.map 1 ∘ s.fine.curve c k) (s.fine.curve (!c)) →
      ∃ (s' : Stage F Q) (h : s'.diagram.size = s.diagram.size),
        (∀ i, range (s'.fine.curve (!c) (Fin.castAdd F.num i)) =
          range (s.fine.curve (!c) (Fin.castAdd F.num (Fin.cast h i)))) ∧
        ∀ i, range (s'.fine.curve c (Fin.castAdd F.num i)) =
          Φ.map 1 '' range (s.fine.curve c (Fin.castAdd F.num (Fin.cast h i)))

variable (s : Stage F Q)

/-- Every circle and completed edge meets the other family. -/
def IsCrossed : Prop :=
  ∀ c i, ∃ φ, s.fine.path c i φ ∈ s.fine.crossings

/-- A curve is crossed when it meets the other family. -/
theorem exists_crossing_iff (c : Bool) (i : Fin (s.diagram.size + F.num)) :
    (∃ φ, s.fine.path c i φ ∈ s.fine.crossings) ↔
      (range (s.fine.curve c i) ∩ s.fine.union (!c)).Nonempty := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨_, mem_range_self _, s.fine.path_mem_crossings_iff.1 hφ⟩
  · rintro ⟨_, ⟨t, rfl⟩, hx⟩
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    exact ⟨φ, s.fine.path_mem_crossings_iff.2 hx⟩

variable {s}

/-- **A finger in a stage.** -/
theorem exists_pushed (hmove : HasIsotopies F Q) (hs : s.IsCrossed) (c : Bool)
    {χ : OpenPartialHomeomorph F.Closed (EuclideanSpace ℝ (Fin 2))}
    (hpos : IsPositiveChart F.orientation χ) (htgt : χ.target = univ)
    (hU : χ.source ⊆ F.surface) (hadd : ∀ i, Disjoint χ.source (range (F.added c i)))
    (hline : ∀ z ∈ χ.source, z ∈ s.fine.union c ↔ χ z 1 = 0)
    (hopp : ∀ z ∈ χ.source, z ∈ s.fine.union (!c) → χ z 1 = 1) :
    ∃ (s' : Stage F Q) (Φ : C(ℝ × F.Closed, F.Closed)) (K : Set F.Closed),
      s'.IsCrossed ∧ s'.fine.union (!c) = s.fine.union (!c) ∧
      s'.fine.union c = (fun z => Φ (1, z)) '' s.fine.union c ∧
      IsCompact K ∧ K ⊆ χ.source ∧ (∀ z, Φ (0, z) = z) ∧ (∀ t, ∀ z ∉ K, Φ (t, z) = z) ∧
      (∀ t, ∀ z ∈ χ.source, Φ (t, z) ∈ χ.source) ∧
      ∀ z ∈ χ.source, z ∈ s'.fine.union c ↔ χ z 1 = fingerProfile (χ z 0) := by
  -- the push, for the system of the line and the line above
  let H : CurveSystem F.Closed 1 0 :=
    ⟨fun _ => χ.symm '' {v | v 1 = 1}, fun _ => s.fine.union c, Fin.elim0⟩
  let fc : H.FingerChart F.orientation :=
    { chart := χ
      isPositive := hpos
      target_eq := htgt
      base_notMem := fun i => i.elim0
      alpha_iff := fun z hz => by
        refine (show z ∈ (⋃ _ : Fin 1, χ.symm '' {v | v 1 = 1}) ↔ _ from ?_)
        rw [iUnion_const]
        exact ⟨fun ⟨v, hv, e⟩ => by rwa [← e, χ.right_inv (htgt ▸ mem_univ v)],
          fun h => ⟨χ z, h, χ.left_inv hz⟩⟩
      beta_iff := fun z hz => by
        refine (show z ∈ (⋃ _ : Fin 1, s.fine.union c) ↔ _ from ?_)
        rw [iUnion_const]
        exact hline z hz }
  obtain ⟨Φ, K, hK, hKs, hΦ, hΦ0, hΦK, hΦ1⟩ := fc.exists_push
  have hKs' : K ⊆ χ.source := hKs
  have hmem : ∀ z ∈ χ.source, z ∈ Φ 1 '' s.fine.union c ↔ χ z 1 = fingerProfile (χ z 0) := by
    intro z hz
    have h := hΦ1 z hz
    rwa [show H.betaUnion = s.fine.union c from iUnion_const _] at h
  have hsymm : ∀ t, ∀ z ∉ K, (Φ t).symm z = z := fun t z hz =>
    (congrArg (Φ t).symm (hΦK t z hz).symm).trans ((Φ t).symm_apply_apply z)
  have hsrc : ∀ t, ∀ z ∈ χ.source, Φ t z ∈ χ.source := fun t z hz => by
    by_contra h
    have h' := hsymm t _ fun hk => h (hKs' hk)
    rw [(Φ t).symm_apply_apply] at h'
    exact h (h' ▸ hz)
  let Ψ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Kᶜ :=
    { map := fun t => F.toComplexDiffeomorph (Φ t)
      contMDiff_map := F.contMDiff_dom_complex hΦ
      contMDiff_symm := F.contMDiff_dom_complex (Canon.contMDiff_symm_family Φ hΦ)
      map_zero := hΦ0
      map_eq_self := fun t z hz => hΦK t z hz }
  -- the end is transverse: old crossings stay, the two new ones are in a corner chart
  have hcross : Crosses (fun k => Ψ.map 1 ∘ s.fine.curve c k) (s.fine.curve (!c)) := by
    intro k j u v huv
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
    set x := s.fine.curve (!c) j (Circle.exp φ)
    have hx : Φ 1 (s.fine.path c k θ) = x := huv
    have hxu : x ∈ s.fine.union (!c) := s.fine.path_mem_union _ _ φ
    have hca := (s.fine.isCurveFamily c).contMDiff k
    by_cases hxs : x ∈ χ.source
    swap
    · have hxK : x ∉ K := fun h => hxs (hKs' h)
      have he : s.fine.path c k θ = x := by
        rw [← (Φ 1).symm_apply_apply (s.fine.path c k θ), hx, hsymm 1 x hxK]
      have hnear : ∀ᶠ u in 𝓝 θ, Φ 1 (s.fine.path c k u) = s.fine.path c k u :=
        ((s.fine.continuous_path c k).continuousAt.eventually_mem
          (hK.isClosed.isOpen_compl.mem_nhds (he.symm ▸ hxK : s.fine.path c k θ ∈ Kᶜ))).mono
          fun u hu => hΦK 1 _ hu
      have hvel : HeegaardFloer.velocity (Ψ.map 1 ∘ s.fine.curve c k) (Circle.exp θ) =
          HeegaardFloer.velocity (s.fine.curve c k) (Circle.exp θ) := by
        refine EventuallyEq.deriv_eq ?_
        have hlim : Tendsto (fun u : ℝ => θ + u) (𝓝 0) (𝓝 θ) :=
          (continuous_const.add continuous_id).tendsto' 0 θ (by simp)
        filter_upwards [hlim.eventually hnear] with u hu
        have hu0 : Φ 1 (s.fine.curve c k (Circle.exp θ)) = s.fine.curve c k (Circle.exp θ) :=
          hΦK 1 _ (he.symm ▸ hxK : s.fine.path c k θ ∈ Kᶜ)
        simp only [Function.comp_apply, Ψ, Frame.toComplexDiffeomorph_apply, hu0,
          ← Circle.exp_add]
        exact congrArg _ hu
      exact fun h => s.fine.crosses_not (c := c) he (by simpa only [hvel] using h)
    -- in the chart
    have hx1 : χ x 1 = 1 := hopp x hxs hxu
    have hmemc : x ∈ Φ 1 '' s.fine.union c := ⟨_, s.fine.path_mem_union c k θ, hx⟩
    have hx0 : χ x 0 ^ 2 = 1 := by
      rcases fingerProfile_eq_one_iff.1 (((hmem x hxs).1 hmemc).symm.trans hx1) with h | h <;>
        simp [h]
    obtain ⟨e, he, hes, he0, hev⟩ := exists_fingerCorner hx0
    have hxe : x ∈ (χ ≫ₕ e).source := ⟨hxs, by
      show χ x ∈ e.source
      convert hes using 1
      ext l; fin_cases l <;> simp [hx1]⟩
    have hcurve : ∀ u, Ψ.map 1 (s.fine.curve c k (Circle.exp u)) ∈ Φ 1 '' s.fine.union c :=
      fun u => ⟨_, s.fine.path_mem_union c k u, rfl⟩
    have hΦs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Ψ.map 1) := (Ψ.map 1).contMDiff
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
        fun u : ℝ => (Ψ.map 1 ∘ s.fine.curve c k) (Circle.exp u) :=
      (hΦs.of_le (by simp)).comp hca
    have hva : HeegaardFloer.velocity (Ψ.map 1 ∘ s.fine.curve c k) (Circle.exp θ) ≠ 0 :=
      velocity_comp_ne_zero hca ((s.fine.isCurveFamily c).velocity_ne_zero k _) (Ψ.map 1)
    have hind := velocity_independent_of_axes ((s.fine.isCurveFamily (!c)).contMDiff j) hsm
      (huv.symm) ((s.fine.isCurveFamily (!c)).velocity_ne_zero j _) hva (hpos.trans he).1 hxe
      (by
        filter_upwards [(s.fine.continuous_path (!c) j).continuousAt.eventually_mem
          ((χ ≫ₕ e).open_source.mem_nhds hxe)] with u hu
        exact ((hev _ hu.2).1).2 (hopp _ hu.1 (s.fine.path_mem_union _ _ u)))
      (by
        filter_upwards [hsm.continuous.continuousAt.eventually_mem
          ((χ ≫ₕ e).open_source.mem_nhds (show
            (Ψ.map 1 ∘ s.fine.curve c k) (Circle.exp θ) ∈ (χ ≫ₕ e).source by
              rw [show (Ψ.map 1 ∘ s.fine.curve c k) (Circle.exp θ) = x from huv]; exact hxe))]
          with u hu
        exact ((hev _ hu.2).2).2 ((hmem _ hu.1).1 (hcurve u)))
    intro h
    refine hind ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith
  obtain ⟨s', hsize, hsame, himg⟩ := hmove s c K hK (hKs'.trans hU)
    (fun i => (hadd i).mono_left hKs') Ψ hcross
  have hfixadd : ∀ i, Φ 1 '' range (F.added c i) = range (F.added c i) := fun i => by
    refine (image_congr fun z hz => hΦK 1 z fun h => ?_).trans (image_id' _)
    exact Set.disjoint_left.1 (hadd i) (hKs' h) hz
  -- the curves of the new stage
  let old : Fin (s'.diagram.size + F.num) → Fin (s.diagram.size + F.num) :=
    Fin.addCases (fun i => Fin.castAdd _ (Fin.cast hsize i)) fun i => Fin.natAdd _ i
  have hold : Surjective old := fun j => by
    refine Fin.addCases (fun i => ⟨Fin.castAdd _ (Fin.cast hsize.symm i), by simp [old]⟩)
      (fun i => ⟨Fin.natAdd _ i, by simp [old]⟩) j
  have hopp' : ∀ j, range (s'.fine.curve (!c) j) = range (s.fine.curve (!c) (old j)) := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [old] using hsame i
    · simp only [old, Fin.addCases_right, range_natAdd]
  have hnew : ∀ j, range (s'.fine.curve c j) = Φ 1 '' range (s.fine.curve c (old j)) := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [old, Fin.addCases_left]
      exact himg i
    · simp only [old, Fin.addCases_right, range_natAdd, hfixadd]
  have hunion' : s'.fine.union (!c) = s.fine.union (!c) := by
    show (⋃ j, range (s'.fine.curve (!c) j)) = ⋃ j, range (s.fine.curve (!c) j)
    simp only [hopp']
    exact hold.iUnion_comp fun j => range (s.fine.curve (!c) j)
  have hunion : s'.fine.union c = Φ 1 '' s.fine.union c := by
    show (⋃ j, range (s'.fine.curve c j)) = Φ 1 '' ⋃ j, range (s.fine.curve c j)
    simp only [hnew, image_iUnion]
    exact hold.iUnion_comp fun j => Φ 1 '' range (s.fine.curve c j)
  have hfixed : ∀ z ∈ s.fine.union c, z ∈ s.fine.union (!c) → Φ 1 z = z := fun z h1 h2 =>
    hΦK 1 z fun h => by linarith [(hline z (hKs' h)).1 h1, hopp z (hKs' h) h2]
  refine ⟨s', ⟨fun p => Φ p.1 p.2, hΦ.continuous⟩, K, fun b j => ?_, hunion', hunion, hK, hKs',
    hΦ0, hΦK, hsrc, fun z hz => by rw [hunion]; exact hmem z hz⟩
  rw [s'.exists_crossing_iff]
  obtain ⟨z, hz, hz'⟩ := (s.exists_crossing_iff b (old j)).1 (hs b (old j))
  rcases eq_or_ne b c with rfl | hb
  · refine ⟨z, ?_, hunion'.symm ▸ hz'⟩
    rw [hnew]
    exact ⟨z, hz, hfixed z (mem_iUnion.2 ⟨_, hz⟩) hz'⟩
  · obtain rfl : b = !c := Bool.eq_not.2 hb
    rw [Bool.not_not] at hz' ⊢
    exact ⟨z, (hopp' j).symm ▸ hz, hunion.symm ▸ ⟨z, hz', hfixed z hz' (mem_iUnion.2 ⟨_, hz⟩)⟩⟩

end Sutured.Nice.Stage
