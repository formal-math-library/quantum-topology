/-
The surgery formula of `PSU(2)` at an odd level as even Kirby brackets.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.QuantumLie.EvenColourBracket
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Bridge.Proofs.QuantumLie.Value
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.RootSystem.LevelWeightsRankOne
import Canon.WRT.PSUInvariant

/-!
# The colour of `PSU(2)` at an odd level

At the root `exp(πi/(2r))`, `r = k + 2` odd, the Kirby colour of the level `k` with weights in the
root lattice of `sl₂` is the colour of the even weights, so a closed word coloured by it has the
even Kirby bracket of every diagram of its framed closure as value.

## Main statements

* `WRT.IsPSUValue.mem_rootWeights_two`: the root lattice of `sl₂` is the even weights.
* `WRT.IsPSUValue.isColourValue_linkValue`
* `WRT.IsPSUValue.exists_linkValue_eq_bracketEval`, `WRT.IsPSUValue.linkValue_kink`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric QuantumGroup QuantumInvariant

namespace WRT

namespace IsPSUValue

/-- The root lattice of `sl₂` is the even weights. -/
theorem mem_rootWeights_two {x : Fin 1 → ℤ} : x ∈ rootWeights 2 ↔ Even (x 0) := by
  have hg : ∀ i : Fin 1, (CartanDatum.typeA 1).toWeight (Pi.single i 1) = fun _ => 2 := by decide
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      show Even ((CartanDatum.typeA 1).toWeight (Pi.single (i : Fin 1) 1) 0)
      rw [hg]
      exact even_two
    | zero => exact ⟨0, rfl⟩
    | add a b _ _ ha hb => exact ha.add hb
    | neg a _ ha => exact ha.neg
  · rintro ⟨m, hm⟩
    have hx : x = m • (CartanDatum.typeA 1).toWeight (Pi.single (0 : Fin 1) 1) := by
      funext i
      rw [Subsingleton.elim i 0, Pi.smul_apply, hg, hm, smul_eq_mul]
      ring
    rw [hx]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self (0 : Fin 1))) m

open Canon.RankOneBridge (evenColour evenColour_apply support_evenColour_subset)
open Canon.CartanDatum (suLevelRoot)

variable {k N n : ℕ}
  {ρ : Uq (RatFunc ℂ) (Lie.ratParam ^ (CartanDatum.typeA 1).index)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- The root of the level of `PSU(2)` is `exp(πi/(2(k + 2)))`. -/
theorem param_two (k : ℕ) :
    Lie.IsLevelValue.param (CartanDatum.typeA 1) k = (suLevelRoot 2 k : ℂ) :=
  CartanDatum.exp_level_typeA QuantumInvariant.isSimple_typeA_one k

/-- The value of a closed word in the colour of the level is the value in the other part of the library of the
colour of the even weights. -/
theorem isColourValue_linkValue
    (hmod : Lie.IsLevelValue.IsModule (CartanDatum.typeA 1) k ρ col w₀)
    (w : List (Fin (n - 1) × Bool)) :
    (Canon.CartanDatum.typeA 1).IsColourValue (suLevelRoot 2 k) (Canon.BraidGroup.ofWord w)
      (ReshetikhinTuraev.Component.mk w) (fun _ => evenColour k (suLevelRoot 2 k))
      (Lie.IsLevelValue.linkValue (CartanDatum.typeA 1) k (rootWeights 2) ρ col
        (braiding (CartanDatum.typeA 1) Lie.ratParam ρ ρ w₀) w) := by
  classical
  obtain ⟨hρ, hw₀, hlev⟩ := hmod
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply _ hw₀
  have hneg : ∀ g : Fin 1 → ℕ,
      (-(CartanDatum.typeA 1).weightWord w₀ fun i => (g i : ℤ)) = fun i => (g i : ℤ) := fun g =>
    funext fun i => by rw [Pi.neg_apply, hσ, neg_neg, Subsingleton.elim (σ i) i]
  set S : Finset (Fin 1 → ℕ) :=
    Finset.univ.image fun (i : Fin (k / 2 + 1)) (_ : Fin 1) => 2 * (i : ℕ) with hS
  have hS' : ∀ g ∈ S, ∃ i : Fin (k / 2 + 1), g = fun _ => 2 * (i : ℕ) := fun g hg => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hg
    exact ⟨i, hi.symm⟩
  have hmem : ∀ g ∈ S, (fun i => (g i : ℤ)) ∈ (CartanDatum.typeA 1).levelWeights k ∧
      (fun i => (g i : ℤ)) ∈ rootWeights 2 := fun g hg => by
    obtain ⟨i, rfl⟩ := hS' g hg
    refine ⟨CartanDatum.typeA1_mem_levelWeights_iff.2 ?_, mem_rootWeights_two.2 ?_⟩
    · have := i.isLt
      simp only
      omega
    · exact ⟨i, by push_cast; ring⟩
  rw [Lie.IsLevelValue.linkValue, param_two]
  refine CartanDatum.toOther_typeA 1 ▸ isColourValue_eval_braidValue hρ hw₀ ⟨0, rfl⟩ w
    (suLevelRoot 2 k) _ (fun _ => S) (fun _ => support_evenColour_subset k _)
    (fun _ g hg => hlev ((hneg g).symm ▸ (hmem g hg).1)) _ (fun _ μ hμ => ?_) fun _ g hg => ?_
  · obtain ⟨h₁, h₂⟩ : μ ∈ (CartanDatum.typeA 1).levelWeights k ∧ μ ∈ rootWeights 2 := by
      by_contra h
      exact hμ (if_neg h)
    obtain ⟨h₀, h₁⟩ := CartanDatum.typeA1_mem_levelWeights_iff.1 h₁
    obtain ⟨m, hm⟩ := mem_rootWeights_two.1 h₂
    refine ⟨fun _ => 2 * m.toNat, Finset.mem_image.2
      ⟨⟨m.toNat, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hneg]
    funext i
    rw [Subsingleton.elim i 0]
    omega
  · obtain ⟨h₁, h₂⟩ := eval_quantumDim hρ hw₀ ⟨0, rfl⟩ (suLevelRoot 2 k) g
      (hlev ((hneg g).symm ▸ (hmem g hg).1))
    simp only [Lie.IsLevelValue.colour, hneg g, if_pos (hmem g hg)] at h₁ h₂ ⊢
    refine ⟨h₁, h₂.trans ?_⟩
    obtain ⟨i, rfl⟩ := hS' g hg
    have hN : (Canon.CartanDatum.typeA 1).connectionIndex = 2 := by
      rw [Canon.CartanDatum.TypeA.isFiniteType.connectionIndex_eq_natAbs_det]
      simp [Canon.CartanDatum.typeA, CartanMatrix.A]
    rw [CartanDatum.toOther_typeA, evenColour_apply, Canon.CartanDatum.quantumParameter, hN,
      Canon.colorWeight, pow_mul, neg_one_sq, one_pow, one_mul, Canon.qInt_natCast]
    exact Canon.LusztigSpecialisation.trace_pivotalElement_weylModule_A1 _ _

/-- A framed closure of a word is a framed link of space of which every diagram has the value of
the word as even Kirby bracket at the root of the level. -/
theorem exists_linkValue_eq_bracketEval
    (hmod : Lie.IsLevelValue.IsModule (CartanDatum.typeA 1) k ρ col w₀) (hk : Odd k)
    {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (h : Braid.IsFramedClosure w L e) :
    ∃ (F : Canon.SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere ∧
        ∀ D : Canon.LinkDiagram, D.RepresentsFramed F →
          Lie.IsLevelValue.linkValue (CartanDatum.typeA 1) k (rootWeights 2) ρ col
              (braiding (CartanDatum.typeA 1) Lie.ratParam ρ ρ w₀) w =
            Canon.bracketEval (suLevelRoot 2 k) (D.evenKirbyBracket (k + 2)) := by
  obtain ⟨L₀, v, hv, g, hiso, hlab, -, hfr⟩ := h.exists_isLabelledClosure
  refine ⟨⟨L₀.toPeriodOne, v, hv⟩, Equiv.refl (Fin m),
    Knot.IntFramedLink.isotopicB_of_toLink ?_ fun i => hfr i, fun D hD =>
      Canon.RankOneBridge.eq_bracketEval_evenKirbyBracket_of_isColourValue hk
        (isColourValue_linkValue hmod w) hlab.isFramedClosure hD⟩
  exact hiso.trans (Knot.Link.IsotopicB.of_eq
    (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀)).symm)

/-- The unknots framed `±1` have the even Kirby brackets of the curls. -/
theorem linkValue_kink (hmod : Lie.IsLevelValue.IsModule (CartanDatum.typeA 1) k ρ col w₀)
    (hk : Odd k) (o : Bool) :
    Lie.IsLevelValue.linkValue (CartanDatum.typeA 1) k (rootWeights 2) ρ col
        (braiding (CartanDatum.typeA 1) Lie.ratParam ρ ρ w₀) ([(0, o)] : List (Fin (2 - 1) × Bool)) =
      Canon.bracketEval (suLevelRoot 2 k)
        ((bif o then Canon.LinkDiagram.curl else Canon.LinkDiagram.curl.mirror).evenKirbyBracket
          (k + 2)) := by
  obtain ⟨_, M, -, hM⟩ :=
    Canon.BraidWord.exists_represents_closureDiagram ([(0, o)] : Canon.BraidWord 2) two_pos
  have hR : (Canon.BraidWord.closureDiagram ([(0, o)] : Canon.BraidWord 2)).RepresentsFramed
      (M.blackboard hM.1.immersed) := ⟨M, hM, Canon.SpatialFramedLink.isIsotopic_refl _⟩
  refine Canon.RankOneBridge.eq_bracketEval_evenKirbyBracket_of_isColourValue hk
    (isColourValue_linkValue hmod _) ⟨([(0, o)] : Canon.BraidWord 2), rfl, hR⟩ (hR.of_isIso ?_)
  cases o
  · exact ⟨by decide, Equiv.refl _, by decide, by decide⟩
  · exact ⟨by decide, Equiv.refl _, by decide, by decide⟩

end IsPSUValue

end WRT

end
