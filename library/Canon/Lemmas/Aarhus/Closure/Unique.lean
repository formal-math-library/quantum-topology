/-
A string link has only one closure up to isotopy.
-/
import Canon.Lemmas.Aarhus.Closure.Middle

/-!
# Uniqueness of closures

Two closures of a string link are brought to normal pictures with the same part in the box. Their
returning arcs are then both isotopic to the same standard arcs.

* `TangleB.ClosesTo.isotopicB`: closures of a string link are isotopic, with the numbering and
  the orientations of the components.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ} {p : Fin n → ℝ} {h δ : ℝ} {γ γ' : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- A margin below half the distances of the points and below their distances to the ends. -/
theorem exists_spacing (hinj : Injective p) (hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ i j, i ≠ j → 2 * ε < |p i - p j|) ∧ ∀ i, ε < p i ∧ ε < 1 - p i := by
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ i j, i ≠ j → 2 * ε < |p i - p j|) ∧
      ∀ i, ε < p i ∧ ε < 1 - p i := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and (eventually_all.2
      fun i => (eventually_lt_nhds (hmem i).1).and (eventually_lt_nhds (sub_pos.2 (hmem i).2)))
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h' => absurd hij h'
    · refine (((continuous_const.mul continuous_id).continuousAt.eventually_lt_const ?_).mono
        fun _ h' _ => h')
      simpa using sub_ne_zero.2 (hinj.ne hij)
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, h1, h2⟩

/-- Roomy pictures with the same part in the box give isotopic links. -/
theorem IsRoomy.curveIsotopic (hR : IsRoomy p h δ γ) (hR' : IsRoomy p h δ γ')
    (he : ∀ i, EqOn (γ i) (γ' i) (Icc 0 π)) : CurveIsotopic γ γ' := by
  have hP := hR.normal.picture
  obtain ⟨ε, hε, hsep, hεp⟩ := exists_spacing hP.inj hP.mem
  obtain ⟨η, η₁, hη, hη₁, hi⟩ := hR.returnIsotopic_standard hε hsep hεp
  obtain ⟨η', η₁', hη', hη₁', hi'⟩ := hR'.returnIsotopic_standard hε hsep hεp
  obtain rfl := hη.unique hR.normal.isReturn (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain rfl := hη'.unique hR'.normal.isReturn (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain rfl := hη₁.unique hη₁' he fun _ _ _ => rfl
  exact hi.trans hi'.symm

/-- Normal pictures with the same part in the box give isotopic links. -/
theorem IsNormal.curveIsotopic {δ' : ℝ} (hN : IsNormal p h δ γ) (hN' : IsNormal p h δ' γ')
    (he : ∀ i, EqOn (γ i) (γ' i) (Icc 0 π)) : CurveIsotopic γ γ' :=
  let ⟨_, hR, hR'⟩ := (hN.eventually_isRoomy.and hN'.eventually_isRoomy).exists
  hR.curveIsotopic hR' he

/-- A closure of a string link is given by a normal picture. -/
theorem exists_normal_of_closesTo {T : TangleB n 0} (hp : T.IsStringLink p)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : T.ClosesTo L) :
    ∃ (γ : Fin n → ℝ → ℝ × ℝ × ℝ) (δ : ℝ) (hN : IsNormal p T.height δ γ),
      T.FixedEndIsotopic hN.picture.tangle ∧ L.IsotopicB hN.picture.isLink.link := by
  obtain ⟨-, T', K, hT, h0, hLK, hK⟩ := hL
  obtain ⟨γ, a, b, hP, hTP, hKP⟩ := exists_isClosurePicture hp hT h0 hK
  obtain ⟨γ₁, hP₁, hT₁, ⟨_, _, hi₁⟩, hd⟩ := hP.exists_transversal
  obtain ⟨γ₂, hP₂, hT₂, ⟨_, _, hi₂⟩, hv⟩ := hP₁.exists_vertical hd
  obtain ⟨γ₃, δ, hN, hT₃, ⟨_, _, hi₃⟩⟩ := exists_normal hP₂ hv
  exact ⟨γ₃, δ, hN, ((hTP.trans hT₁).trans hT₂).trans hT₃,
    (((hLK.trans hKP).trans hi₁).trans hi₂).trans hi₃⟩

end Aarhus.Closure

namespace TangleB

open Aarhus.Closure

/-- **Closures are unique.** Two closures of a string link are isotopic with the same numbering
and orientations of the components. -/
theorem ClosesTo.isotopicB {n : ℕ} {T : TangleB n 0}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : T.ClosesTo L)
    (hL' : T.ClosesTo L') : L.IsotopicB L' := by
  obtain ⟨p, hp⟩ := hL.1
  obtain ⟨γ, δ, hN, hT, hi⟩ := exists_normal_of_closesTo hp hL
  obtain ⟨γ', δ', hN', hT', hi'⟩ := exists_normal_of_closesTo hp hL'
  obtain ⟨η, δ'', hη, ⟨_, _, hγη⟩, he⟩ := exists_eqOn_interval hN hN' (hT.symm.trans hT')
  obtain ⟨_, _, hηγ⟩ := hη.curveIsotopic hN' he
  exact ((hi.trans hγη).trans hηγ).trans hi'.symm

end TangleB

end
