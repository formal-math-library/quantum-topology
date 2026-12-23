/-
The cobordism that caps a pair of parallels off and bears it anew has the image of a bare annulus.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.HandleValue
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Circle
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Carried
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Space
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube

/-!
# The images of cup after cap

The cobordism `⌣ ∘ ⌢` ends with the birth of a pair of parallels, a bare annulus.  What is capped
off before is arbitrary, as a closed annulus is worth `2`.  So its map has the image of the map of
the bare annulus.

## Main results

* `StatementNotions.IsCapCup.range_totalMap`: the images agree.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna Lasagna.Shape FoamCat.KirbyColour

noncomputable section

namespace StatementNotions

variable {n : ℕ} {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {k : (Fin n → ℕ) × (Fin n → ℕ)} {i : Fin n}

/-- The images agree for tubes in space. -/
theorem IsCapCup.range_totalMap_toSphere (hA : A.IsKhRTwo)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
    {E : Diagram (fun _ : Unit => cable T.toSphere (addPair k i))
      (cable T.toSphere (addPair k i))} (hE : IsCapCup T.toSphere i E) :
    LinearMap.range (A.totalMap E) = LinearMap.range (A.bareMap T.toSphere k i) := by
  obtain ⟨M, K, S, m, j, ε, C, c, δ, p, α, hS, hC, hroom, hm, hj, hs, hα, -⟩ :=
    exists_narrowTubes T k i true none fun _ h => absurd h (by simp)
  obtain ⟨f, hf, -⟩ := exists_isTarget_of_le_one hm
  have hI := hA.ignoresFraming
  have hfac := fun {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K) =>
    hA.factorsThroughSymmetricGroups S.toSphere
  obtain ⟨x, hx, hcap⟩ := exists_isHandleValue hA
  -- the motion to the tube
  obtain ⟨P, e, hP, he, hcc⟩ := SubTube.exists_capCup_square hI hS hC hroom α hα hj hs
  obtain ⟨C', hC', hCle⟩ := exists_norm_point_le (k := addPair k i)
  obtain ⟨P', e', e₁, hP', h0, h1, hball, he', hbare, -⟩ := SubTube.exists_birth_square (x := x) hS
    (Theory.ignoresSweptFields_of_ignoresFraming hI _) α hα hj hs (max_lt hC hC')
    (fun a => ((SubTube.abs_re_place_le hS.pos (hS.dir_sq _) _).trans (hroom _)).trans
      (le_max_left _ _))
    fun a => ((Complex.abs_re_le_norm _).trans (hCle a)).trans (le_max_right _ _)
  have hee := hP.eq_permMap_comp (hfac T) hS
    ⟨fun a => ⟨(h1 a).1, (h1 a).2.1⟩, hP', h0, fun a => (h1 a).2.2, hball⟩ 1
    (fun a => CablePerm.onStrands_one _) he he'
  rw [Theory.permMap_one (hfac T), Module.End.one_eq_id, LinearMap.id_comp] at hee
  -- the birth and the death
  obtain ⟨E₀, hE₀⟩ := exists_capCupDiagram S.toSphere (m, 0) j
  have hg := isExtendedTarget_extendTarget (Nat.zero_le (m j)) f
  have key : ∀ v, A.totalMap E (e (targetMap S (hfac S) (hg.isTarget hf) v)) =
      A.bareMap T.toSphere k i (e₁ (targetMap S (hfac S) hf
        (deathMap A S (Nat.zero_le (m j)) rfl v))) := fun v => by
    have h₁ := LinearMap.congr_fun (hcc E₀ E hE₀ hE) (targetMap S (hfac S) (hg.isTarget hf) v)
    have h₂ := LinearMap.congr_fun
      (targetMap_comp_capCup hI (hfac S) (Nat.zero_le (m j)) hf hE₀) v
    have h₃ := targetMap_birthMap (hfac S) (Theory.ignoresSweptFields_of_ignoresFraming hI _)
      (hasUniqueGeneratorShells_of_cap hA hcap S) (Nat.zero_le (m j)) hf hg
      (deathMap A S (Nat.zero_le (m j)) rfl v)
    have h₄ := LinearMap.congr_fun hbare (targetMap S (hfac S) hf
      (deathMap A S (Nat.zero_le (m j)) rfl v))
    rw [hee] at h₄
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁ h₂ h₄
    rw [← h₁, ← h₂, h₃, h₄]
  have hd : ∀ w, ∃ v, deathMap A S (Nat.zero_le (m j)) rfl v = w := fun w =>
    ⟨birthMap A S (Nat.zero_le (m j)) rfl ((2 : F)⁻¹ • w), by
      have := LinearMap.congr_fun (deathMap_comp_birthMap (T := S) hA hx (Nat.zero_le (m j)) rfl)
        ((2 : F)⁻¹ • w)
      rwa [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
        mul_inv_cancel₀ two_ne_zero, one_smul] at this⟩
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := ((targetMap S (hfac S) (hg.isTarget hf)).trans e).surjective v
    exact ⟨_, (key v).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := ((targetMap S (hfac S) hf).trans e₁).surjective v
    obtain ⟨v, rfl⟩ := hd v
    exact ⟨_, key v⟩

/-- **The map of `⌣ ∘ ⌢` has the image of the map of the bare annulus.** -/
theorem IsCapCup.range_totalMap (hA : A.IsKhRTwo)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (hE : IsCapCup T i E) : LinearMap.range (A.totalMap E) = LinearMap.range (A.bareMap T k i) := by
  obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
  obtain ⟨ε, ⟨L', T', Ξ, hΞ, hmod, hT⟩, T₀, hT₀⟩ :=
    (hev.and (CableBraid.Winding.eventually_exists_spaceTube hgen hW)).exists
  have hT₁ : ∀ j (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ.symm (T₀.toSphere j (t, w)) = T j (t, w) :=
    fun j t w hw => by
      have e : T₀.toSphere j (t, w) = Ξ (T j (t, w)) := by
        rw [hT j t w hw, hmod.2]
        exact congrArg Knot.stereoInv (hT₀ j (t, w))
      rw [e, Ξ.symm_apply_apply]
  obtain ⟨E₀, hE₀⟩ := exists_capCupDiagram T₀.toSphere k i
  have h₁ := IsCapCup.totalMap_comp_cableTransport A hΞ.symm hT₁ hE₀ hE
  have h₂ := A.bareMap_comp_transportSum hΞ.symm hT₁ (k := k) i
  have h₃ := congrArg (Submodule.map (A.cableTransport hΞ.symm hT₁ (addPair k i)).toLinearMap)
    (hE₀.range_totalMap_toSphere hA)
  rwa [← LinearMap.range_comp, ← LinearMap.range_comp, ← h₁, ← h₂,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)] at h₃

end StatementNotions

end
