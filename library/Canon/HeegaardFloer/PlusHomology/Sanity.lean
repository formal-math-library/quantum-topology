/-
Tests for the plus homology over the integers and the canonical class of orientation systems.
-/
import Canon.HeegaardFloer.PlusHomology
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.HeegaardFloer.IntegralHomology.Sanity
import Canon.HeegaardFloer.Invariance.Sanity
import Canon.HeegaardFloer.RelativeGrading.Sanity
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairClasses
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherNotions.PlusHomology.LevelArrows
import Canon.Lemmas.FurtherNotions.PlusHomology.LoopShifts
import Canon.Lemmas.FurtherNotions.PlusHomology.ModTwo
import Canon.Lemmas.FurtherNotions.PlusHomology.OrientationChange
import Canon.Lemmas.FurtherNotions.PlusHomology.TwistedSquare
import Canon.Lemmas.FurtherNotions.PlusHomology.Untwisted
import Canon.Models.FurtherNotions.PlusHomology.BigonSigns
import Canon.Models.FurtherNotions.PlusHomology.BigonTriples
import Canon.Models.FurtherNotions.PlusHomology.TorsionClass

/-!
# Tests for the plus homology over the integers

* The algebraic condition: a rank one complex shifted by its translation has it; with a translation
  that does not shift, or without a class, it fails.
* A generator with two disks to another one that differ by a periodic class of index zero, as for
  `S² × S¹`: with opposite signs the condition holds, with equal signs it fails.
* The bigon of the plane through the basepoint: the twisted differential lowers the level by one
  and adds the domain of the bigon less the surface, with the sign of the disk, and is zero back.
* A class has exactly one normalised domain, which vanishes at the basepoint and is the domain
  less a multiple of the surface; juxtaposition adds them, so that the shifts keep the triples and
  the differential maps them to themselves.
* On two great circles of the sphere with the basepoint in a third region, two bigons in turn are
  a loop of index two and multiplicity zero, which so acts as `U`.
* The maps that act as powers of `U`: the level shift is `U` itself, and a class of index `2 k`
  lowers the level by its multiplicity and adds its domain, as `U ^ k`.
* The diagram of genus zero of the 3-sphere has a system in the canonical class and gives the
  tower `ℤ[U, U⁻¹] / U ℤ[U]`; the free module `ℤ[U]` is `HF⁺` of nothing, and a structure without
  generators has no canonical system.
* The differential of a triple adds up the disks from its generator.  For a complete set of paths it
  is the formula of the source, with the powers `e ^ A(φ)`; its square is zero; forgetting the
  functions it is the differential of `CF^∞`.  The discs are asked to be balanced, as they are for
  a generic path (`FurtherNotions.PlusHomology.holdsForGenericPath_hasBalancedDiscs`).
* Two systems of orientations give conjugate differentials, and the canonical systems of a diagram
  are one equivalence class.
* `HF⁺` lies in an exact triangle with `HF⁻` and `HF^∞`, and for torsion structures it has an
  element of infinite order.
* Reduction modulo two maps `HF⁺` to the group over the field with two elements, with kernel
  `2 HF⁺`; on the 3-sphere it is onto the total group there.
* On a diagram of `S² × S¹` a system is canonical exactly when the two bigons have disks of
  opposite signs.  Then `HF⁺` is a sum of two towers in the torsion structure, where the other
  systems give a group killed by two, and zero in another structure.
-/

noncomputable section

namespace HeegaardFloer

namespace PlusHomologySanity

open scoped Manifold ContDiff Polynomial
open Set

/-! ### The algebraic condition -/

section Algebra

/-- The translation by one is to act as `U`. -/
def succShift (t : ℤ → ℤ) (k : ℤ) : Prop := k = 1 ∧ t = fun i => i + 1

/-- Example: free of rank one on the integers, shifted by the translation. -/
theorem hasLaurentHomology_shift :
    HasLaurentHomology (0 : Module.End ℤ (ℤ →₀ ℤ)) univ succShift := by
  refine ⟨(LinearMap.ker (0 : Module.End ℤ (ℤ →₀ ℤ)) ⊓ Finsupp.supported ℤ ℤ univ).subtype,
    fun v => ⟨⟨v, by simp⟩, rfl⟩, fun v => ?_, ?_⟩
  · simp
  · rintro _ _ ⟨rfl, rfl⟩ v w h
    exact h

/-- Failing case: a map that fixes the basis cannot act as `U`. -/
theorem not_hasLaurentHomology_id :
    ¬ HasLaurentHomology (0 : Module.End ℤ (ℤ →₀ ℤ)) univ fun t k => k = 1 ∧ t = id := by
  rintro ⟨e, hs, -, he⟩
  obtain ⟨v, hv⟩ := hs (Finsupp.single 0 1)
  have h := he id 1 ⟨rfl, rfl⟩ v v (by simp)
  rw [hv, Finsupp.mapDomain_single] at h
  have := DFunLike.congr_fun h 0
  simp at this

/-- Failing case: with no class at all the condition fails. -/
theorem not_hasLaurentHomology_empty {R : (ℤ → ℤ) → ℤ → Prop} :
    ¬ HasLaurentHomology (0 : Module.End ℤ (ℤ →₀ ℤ)) ∅ R := by
  rintro ⟨e, hs, -, -⟩
  obtain ⟨v, hv⟩ := hs (Finsupp.single 0 1)
  have h0 : v = 0 := Subtype.ext (by
    have := v.2.2
    simpa [Finsupp.supported_empty] using this)
  rw [h0, map_zero] at hv
  simpa using DFunLike.congr_fun hv 0

/-- The sign test: when a map is to act as the identity, a cycle whose sum with its translate is
a boundary is a boundary, there being no torsion. -/
theorem mem_map_of_add_translate {B : Type*} {δ : Module.End ℤ (B →₀ ℤ)} {V : Set B}
    {R : (B → B) → ℤ → Prop} (h : HasLaurentHomology δ V R) {t : B → B} (ht : R t 0)
    (v w : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V))
    (hw : (w : B →₀ ℤ) = Finsupp.mapDomain t (v : B →₀ ℤ))
    (hb : (v : B →₀ ℤ) + w ∈ (Finsupp.supported ℤ ℤ V).map δ) :
    (v : B →₀ ℤ) ∈ (Finsupp.supported ℤ ℤ V).map δ := by
  obtain ⟨e, -, hker, he⟩ := h
  have hsum : e (v + w) = 0 := (hker _).2 hb
  have hid : e w = e v := by
    rw [he t 0 ht v w hw]
    simp [Finsupp.mapDomain_id, show (fun m : ℤ => m) = id from rfl]
  rw [map_add, hid] at hsum
  exact (hker v).1 (Finsupp.ext fun m => by
    have := DFunLike.congr_fun hsum m
    simp only [Finsupp.add_apply, Finsupp.zero_apply] at this ⊢
    omega)

/-- The triples of two generators, `true` and `false`, with a level and a twist in `ℤ`. -/
abbrev TwoGen : Type := Bool × ℤ × ℤ

/-- Two disks from `true` to `false` that differ by a periodic class, with signs `1` and `ε`. -/
def twoDisks (ε : ℤ) : Module.End ℤ (TwoGen →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun b =>
    if b.1 then Finsupp.single (false, b.2.1, b.2.2 + 1) 1 + Finsupp.single (false, b.2) ε else 0

/-- `U` lowers the level, as `U`, and the periodic classes, of index zero, move the twist. -/
def twoShift (t : TwoGen → TwoGen) (k : ℤ) : Prop :=
  (k = 1 ∧ t = fun b => (b.1, b.2.1 - 1, b.2.2)) ∨
    k = 0 ∧ ∃ m, t = fun b => (b.1, b.2.1, b.2.2 + m)

/-- Failing case: with equal signs, as for the other class of systems of `S² × S¹`, the periodic
class acts by `-1`, and the condition fails. -/
theorem not_hasLaurentHomology_twoDisks : ¬ HasLaurentHomology (twoDisks 1) univ twoShift := by
  intro h
  have hmem : ∀ b : ℤ × ℤ, Finsupp.single (false, b) (1 : ℤ) ∈
      LinearMap.ker (twoDisks 1) ⊓ Finsupp.supported ℤ ℤ univ := fun b =>
    ⟨by simp [twoDisks], by simp⟩
  obtain ⟨u, -, hu⟩ := mem_map_of_add_translate h (t := fun b => (b.1, b.2.1, b.2.2 + 1))
    (Or.inr ⟨rfl, 1, rfl⟩) ⟨_, hmem (0, 0)⟩ ⟨_, hmem (0, 1)⟩ (by simp)
    ⟨Finsupp.single (true, 0, 0) 1, by simp, by simp [twoDisks, add_comm]⟩
  let F : (TwoGen →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun b =>
    if b.1 then 0 else if Even b.2.2 then 1 else -1
  have hF : F ∘ₗ twoDisks 1 = 0 := Finsupp.lhom_ext fun b r => by
    obtain ⟨g, i, k⟩ := b
    cases g
    · simp [twoDisks]
    · by_cases hk : Even k
      · simp [F, twoDisks, hk, Int.not_odd_iff_even.2 hk]
      · simp [F, twoDisks, hk, Int.not_even_iff_odd.1 hk]
  have := congrArg F hu
  rw [show F (twoDisks 1 u) = 0 from LinearMap.congr_fun hF u] at this
  simp [F] at this

/-- The twist of a combination of triples, forgotten. -/
def forgetTwist : (TwoGen →₀ ℤ) →ₗ[ℤ] (TwoGen →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ fun b => (b.1, b.2.1, 0)

/-- Off the twist, a combination without a triple of `true` is a boundary. -/
theorem sub_forgetTwist_mem {v : TwoGen →₀ ℤ} (hv : ∀ b : ℤ × ℤ, v (true, b) = 0) :
    v - forgetTwist v ∈ LinearMap.range (twoDisks (-1)) := by
  have step : ∀ i h : ℤ, Finsupp.single ((false, i, h) : TwoGen) (1 : ℤ) -
      Finsupp.single (false, i, 0) 1 ∈ LinearMap.range (twoDisks (-1)) := by
    intro i h
    have hd : ∀ j, Finsupp.single ((false, i, j + 1) : TwoGen) (1 : ℤ) -
        Finsupp.single (false, i, j) 1 ∈ LinearMap.range (twoDisks (-1)) := fun j =>
      ⟨Finsupp.single (true, i, j) 1, by
        simp [twoDisks, sub_eq_add_neg, Finsupp.single_neg]⟩
    induction h using Int.induction_on with
    | zero => simp
    | succ n ih => simpa using Submodule.add_mem _ (hd n) ih
    | pred n ih =>
      have := Submodule.sub_mem _ ih (hd (-(n : ℤ) - 1))
      simpa using this
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨g, i, h⟩ := b
  cases g
  · have := Submodule.smul_mem _ (v (false, i, h)) (step i h)
    simpa [forgetTwist, smul_sub] using this
  · exact absurd (hv (i, h)) (Finsupp.mem_support_iff.1 hb)

/-- Example: with opposite signs, as for the canonical class of `S² × S¹`, each level leaves one
class, on which the periodic class acts trivially. -/
theorem hasLaurentHomology_twoDisks : HasLaurentHomology (twoDisks (-1)) univ twoShift := by
  let L : (TwoGen →₀ ℤ) →ₗ[ℤ] (ℤ →₀ ℤ) := Finsupp.linearCombination ℤ fun b =>
    if b.1 then 0 else Finsupp.single (-b.2.1) 1
  have hL : L ∘ₗ twoDisks (-1) = 0 := Finsupp.lhom_ext fun b r => by
    obtain ⟨g, i, h⟩ := b
    cases g <;> simp [L, twoDisks, Finsupp.single_neg]
  have hcyc : ∀ v ∈ LinearMap.ker (twoDisks (-1)), ∀ b : ℤ × ℤ, v (true, b) = 0 := by
    intro v hv
    have key : ∀ (u : TwoGen →₀ ℤ) (i h : ℤ),
        twoDisks (-1) u (false, i, h) = u (true, i, h - 1) - u (true, i, h) := by
      intro u i h
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, Finsupp.add_apply]
        ring
      | single b r =>
        obtain ⟨g, j, k⟩ := b
        cases g
        · simp [twoDisks]
        · simp only [twoDisks, Finsupp.linearCombination_single, if_true, smul_add,
            Finsupp.smul_single, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq]
          simp only [true_and]
          split_ifs <;> first | omega | simp_all
    intro b
    obtain ⟨i, h⟩ := b
    have hstep : ∀ k, v (true, i, k - 1) = v (true, i, k) := fun k => by
      have := key v i k
      rw [LinearMap.mem_ker.1 hv] at this
      simp at this
      omega
    have hconst : ∀ n : ℕ, v (true, i, h + n) = v (true, i, h) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have := hstep (h + (n + 1 : ℕ))
        rw [show h + ((n + 1 : ℕ) : ℤ) - 1 = h + n by push_cast; ring, ih] at this
        exact this.symm
    by_contra hne
    have hsub : Set.range (fun n : ℕ => ((true, i, h + n) : TwoGen)) ⊆ (v.support : Set TwoGen) :=
      range_subset_iff.2 fun n => Finsupp.mem_support_iff.2 (by rw [hconst]; exact hne)
    exact Set.infinite_range_of_injective (fun m n e => by simpa using e)
      (v.support.finite_toSet.subset hsub)
  refine ⟨L ∘ₗ Submodule.subtype _, fun p => ?_, fun v => ⟨fun hv => ?_, ?_⟩, ?_⟩
  · let j : ℤ → TwoGen := fun m => (false, -m, 0)
    have hk : twoDisks (-1) (Finsupp.mapDomain j p) = 0 := by
      rw [twoDisks, Finsupp.linearCombination_mapDomain]
      simp [Finsupp.linearCombination_apply, Function.comp_def, j]
    refine ⟨⟨Finsupp.mapDomain j p, hk, by simp⟩, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, L,
      Finsupp.linearCombination_mapDomain]
    simp [Finsupp.linearCombination_apply, Function.comp_def, j]
  · have h0 := hcyc v v.2.1
    obtain ⟨u, hu⟩ := sub_forgetTwist_mem h0
    refine ⟨u, by simp, ?_⟩
    have hz : forgetTwist v = 0 := by
      refine Finsupp.ext fun b => ?_
      have hval : forgetTwist (v : TwoGen →₀ ℤ) b =
          if b.1 then 0 else if b.2.2 = 0 then L v (-b.2.1) else 0 := by
        revert h0
        generalize (v : TwoGen →₀ ℤ) = w
        intro h0
        rw [← Finsupp.sum_single w, Finsupp.sum, map_sum, map_sum, Finsupp.coe_finsetSum,
          Finset.sum_apply]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
        split_ifs with hg hk
        · refine Finset.sum_eq_zero fun c hc => ?_
          obtain ⟨g, i, k⟩ := c
          cases g
          · simp [forgetTwist, Prod.ext_iff, hg]
          · exact absurd (h0 (i, k)) (Finsupp.mem_support_iff.1 hc)
        all_goals
          first
            | refine Finset.sum_congr rfl fun c hc => ?_
            | refine Finset.sum_eq_zero fun c hc => ?_
          obtain ⟨g, i, k⟩ := c
          cases g
          · simp [forgetTwist, L, Finsupp.single_apply, Prod.ext_iff, hg, hk, Ne.symm]
          · exact absurd (h0 (i, k)) (Finsupp.mem_support_iff.1 hc)
      rw [hval, show L (v : TwoGen →₀ ℤ) = 0 from hv]
      simp
    rw [hz, sub_zero] at hu
    exact hu
  · rintro ⟨u, -, hu⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hu]
    exact LinearMap.congr_fun hL u
  · rintro t k (⟨rfl, rfl⟩ | ⟨rfl, m, rfl⟩) v w hw
    all_goals
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hw]
      generalize (v : TwoGen →₀ ℤ) = u
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
      | single b r =>
        obtain ⟨g, i, h⟩ := b
        cases g <;> simp [L, Finsupp.mapDomain_single, add_comm, sub_eq_neg_add]

/-- The condition passes along a bijection of the bases that carries the endomorphisms and the
translations to each other, up to a sign. -/
theorem hasLaurentHomology_iff_of_injective {B B' : Type*} {δ : Module.End ℤ (B →₀ ℤ)}
    {δ' : Module.End ℤ (B' →₀ ℤ)} {V : Set B} {R : (B → B) → ℤ → Prop} {R' : (B' → B') → ℤ → Prop}
    {Φ : B' → B} (hΦ : Function.Injective Φ) (hV : range Φ = V) (u : ℤˣ)
    (hδ : ∀ b, δ (Finsupp.single (Φ b) 1) =
      (u : ℤ) • Finsupp.mapDomain Φ (δ' (Finsupp.single b 1)))
    (hR : ∀ t k, R t k → ∃ t', R' t' k ∧ t ∘ Φ = Φ ∘ t')
    (hR' : ∀ t' k, R' t' k → ∃ t, R t k ∧ t ∘ Φ = Φ ∘ t') :
    HasLaurentHomology δ V R ↔ HasLaurentHomology δ' univ R' := by
  set F := Finsupp.lmapDomain ℤ ℤ Φ with hF
  have hFi : Function.Injective F := Finsupp.mapDomain_injective hΦ
  have hFδ : ∀ v, δ (F v) = (u : ℤ) • F (δ' v) := fun v =>
    LinearMap.congr_fun (Finsupp.lhom_ext' fun b => LinearMap.ext_ring <| by
      simpa [hF] using hδ b : δ ∘ₗ F = (u : ℤ) • F ∘ₗ δ') v
  have hFδ' : ∀ v, F (δ' v) = (u : ℤ) • δ (F v) := fun v => by
    rw [hFδ, smul_smul, Int.units_coe_mul_self, one_smul]
  have hrange : LinearMap.range F = Finsupp.supported ℤ ℤ V := by
    rw [← hV, ← image_univ, ← Finsupp.lmapDomain_supported, Finsupp.supported_univ,
      Submodule.map_top]
  have hmem : ∀ v, F v ∈ LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V ↔
      v ∈ LinearMap.ker δ' ⊓ Finsupp.supported ℤ ℤ univ := fun v => by
    rw [← hrange, Finsupp.supported_univ, inf_top_eq, Submodule.mem_inf, LinearMap.mem_ker,
      LinearMap.mem_ker, and_iff_left ⟨v, rfl⟩, hFδ]
    refine ⟨fun h => hFi ?_, fun h => by rw [h, map_zero, smul_zero]⟩
    rw [map_zero, hFδ', hFδ, h, smul_zero]
  have hmap : ∀ v, F v ∈ (Finsupp.supported ℤ ℤ V).map δ ↔
      v ∈ (Finsupp.supported ℤ ℤ univ).map δ' := fun v => by
    rw [← hrange, Finsupp.supported_univ]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hw⟩
      exact ⟨(u : ℤ) • w, trivial, hFi (by rw [map_smul, map_smul, ← hFδ, hw])⟩
    · rintro ⟨w, -, rfl⟩
      exact ⟨(u : ℤ) • F w, ⟨(u : ℤ) • w, map_smul _ _ _⟩, by rw [map_smul, ← hFδ']⟩
  have hcomp : ∀ {t t'} (_ : t ∘ Φ = Φ ∘ t') v,
      F (Finsupp.mapDomain t' v) = Finsupp.mapDomain t (F v) := fun {t t'} h v => by
    rw [hF, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp, h]
  let E := LinearEquiv.ofBijective (F.restrict fun v hv => (hmem v).2 hv)
    ⟨fun v w h => Subtype.ext (hFi (congrArg Subtype.val h)), fun v => by
      obtain ⟨w, hw⟩ : (v : B →₀ ℤ) ∈ LinearMap.range F := hrange.symm.le v.2.2
      exact ⟨⟨w, (hmem w).1 (by rw [hw]; exact v.2)⟩, Subtype.ext hw⟩⟩
  constructor
  · rintro ⟨e, hs, hk, he⟩
    refine ⟨e ∘ₗ E.toLinearMap, hs.comp E.surjective, fun v => (hk (E v)).trans (hmap v),
      fun t' k ht' v w hw => ?_⟩
    obtain ⟨t, ht, h⟩ := hR' t' k ht'
    exact he t k ht (E v) (E w) ((congrArg F hw).trans (hcomp h v))
  · rintro ⟨e, hs, hk, he⟩
    refine ⟨e ∘ₗ E.symm.toLinearMap, hs.comp E.symm.surjective, fun v => ?_,
      fun t k ht v w hw => ?_⟩
    · obtain ⟨v, rfl⟩ := E.surjective v
      exact ((congrArg (fun w => e w = 0) (E.symm_apply_apply v)).to_iff.trans (hk v)).trans
        (hmap v).symm
    · obtain ⟨t', ht', h⟩ := hR t k ht
      obtain ⟨v, rfl⟩ := E.surjective v
      obtain ⟨w, rfl⟩ := E.surjective w
      have := he t' k ht' v w (hFi (hw.trans (hcomp h v).symm))
      simpa using this

end Algebra

/-! ### The bigon -/

section Bigon

open PlaneModel Complex IntegralHomologySanity AnalyticDiagram

/-- `-i` is off the two curves and no disk between them winds about it. -/
theorem hasWinding_neg_I {f : ℂ → ℂ} (hc : ContinuousOn f (Metric.sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I) :
    ModelDisk.HasWinding (fun z => f z - -I) 0 := by
  have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ Metric.sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hpos : ∀ t : ℝ, f (Complex.exp (t * I)) - -I ∈ slitPlane := by
    intro t
    rw [Complex.mem_slitPlane_iff]
    right
    simp only [sub_neg_eq_add, Complex.add_im, Complex.I_im]
    intro him
    rcases le_total 0 (Complex.exp (t * I)).re with h | h
    · rw [hα _ (Complex.norm_exp_ofReal_mul_I t) h] at him
      norm_num at him
    · obtain ⟨h1, h2⟩ := hβ _ (Complex.norm_exp_ofReal_mul_I t) h
      refine h2 (Complex.ext ?_ (by simp only [Complex.neg_im, Complex.I_im]; linarith))
      have hsq := Complex.sq_norm (f (Complex.exp (t * I)))
      rw [h1, Complex.normSq_apply, show (f (Complex.exp (t * I))).im = -1 by linarith] at hsq
      simp only [Complex.neg_re, Complex.I_re, neg_zero]
      nlinarith [mul_self_nonneg (f (Complex.exp (t * I))).re]
  have hϑ : Continuous fun t : ℝ => arg (f (Complex.exp (t * I)) - -I) :=
    ContinuousOn.comp_continuous (fun z hz => (Complex.continuousAt_arg hz).continuousWithinAt)
      ((hc.comp_continuous (by fun_prop) hmem).sub continuous_const) hpos
  refine ⟨_, _, hϑ.continuousOn, hϑ.continuousOn,
    fun t _ => ModelDisk.exp_arg_mul_I (slitPlane_ne_zero (hpos t)),
    fun t _ => ModelDisk.exp_arg_mul_I (slitPlane_ne_zero (hpos t)), ?_⟩
  have e : Complex.exp (((3 * Real.pi / 2 : ℝ) : ℂ) * I) =
      Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) := by
    rw [show ((3 * Real.pi / 2 : ℝ) : ℂ) * I =
      ((-(Real.pi / 2) : ℝ) : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [e]
  push_cast
  ring

/-- A point off the curves is in the bigon, in one of the two other regions, or is `-i`. -/
theorem off_cases {p : ℂ} (hp : p ∉ (⋃ i, axisFamily i) ∪ ⋃ i, circleFamily i) :
    (‖p‖ < 1 ∧ 0 < p.im) ∨ (‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) ∨ p = -I := by
  simp only [axisFamily, circleFamily, Set.mem_union, Set.mem_iUnion, exists_const,
    Set.mem_ofPred_eq, not_or, not_and, not_ne_iff] at hp
  obtain ⟨him, hc⟩ := hp
  rcases lt_trichotomy ‖p‖ 1 with h | h | h
  · rcases Ne.lt_or_gt him with h' | h'
    · exact Or.inr (Or.inl (Or.inl ⟨h, h'⟩))
    · exact Or.inl ⟨h, h'⟩
  · exact Or.inr (Or.inr (hc h))
  · exact Or.inr (Or.inl (Or.inr ⟨h, him⟩))

open Classical in
/-- The domain of the bigon less the surface. -/
def bigonDomain (p : ℂ) : ℤ :=
  if p ∈ (⋃ i, axisFamily i) ∪ ⋃ i, circleFamily i then 0
  else if ‖p‖ < 1 ∧ 0 < p.im then 0 else -1

/-- At a point off the curves the bigon has its one multiplicity. -/
theorem hasClassMultiplicity_bigon {p : ℂ}
    (hp : p ∉ (⋃ i, axisFamily i) ∪ ⋃ i, circleFamily i) (n : ℤ) :
    HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisFamily circleFamily p bigonClass n ↔
      n = bigonDomain p + 1 := by
  unfold bigonDomain
  rw [if_neg hp]
  rcases off_cases hp with ⟨h, h'⟩ | h | rfl
  · rw [if_pos ⟨h, h'⟩, hasClassMultiplicity_bigonClass_iff_of_im_pos h h']
    rfl
  · rw [if_neg (by rintro ⟨h₁, h₂⟩; rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith),
      hasClassMultiplicity_bigonClass_iff_of_off h]
    rfl
  · rw [if_neg (by simp)]
    refine ⟨?_, fun hn => ?_⟩
    · rintro ⟨U, hU, -, hU'⟩
      obtain ⟨hα, hβ, -, -⟩ := boundary_of_isWhitneyDisk_eval hU
      simpa using (hasWinding_of_hasMultiplicity_eval hU').unique (hasWinding_neg_I
        ((continuousOn_diskExtension _).mono Metric.sphere_subset_closedBall) hα hβ)
    · refine ⟨planeDisk bigonDisk, isWhitneyDisk_planeDisk_bigonDisk, rfl,
        (hasMultiplicity_iff_of_forall_ne fun z hz => ?_).2 (by omega)⟩
      obtain ⟨hα, hβ, -, -⟩ := boundary_of_isWhitneyDisk isWhitneyDisk_bigonDisk_punctured
      have := (hasWinding_neg_I ((continuousOn_diskExtension bigonDisk).mono
        Metric.sphere_subset_closedBall) hα hβ).forall_ne_zero_of_zero
        (continuousOn_diskExtension_sub bigonDisk (-I))
        (differentiableOn_diskExtension_bigonDisk.sub_const _) z z.2
      exact this (by rw [diskExtension_of_mem bigonDisk z.2, hz, sub_self])

/-- The normalised domain of the bigon: multiplicity one at a basepoint inside it, and zero
there after normalisation. -/
theorem hasNormalizedDomain_bigon :
    HasNormalizedDomain (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2) bigonClass 1
        bigonDomain ∧
      bigonDomain (I / 2) = 0 ∧ bigonDomain (2 * I) = -1 := by
  refine ⟨⟨(hasClassMultiplicity_bigonClass_iff_of_im_pos (by norm_num) (by norm_num)).2 rfl,
    fun p hp => (hasClassMultiplicity_bigon hp _).2 rfl, fun p hp => if_pos hp⟩, ?_, ?_⟩
  all_goals norm_num [bigonDomain, axisFamily, circleFamily]

/-- The coefficient of the bigon: from `(-1, i, P)` to `(1, i - 1, P + A)` and to no other
triple. -/
theorem count_bigon (ε : ℤ) (i j : ℤ) (P Q : ℂ → ℤ) :
    twistedInfinityDifferential.count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2)
        standardStructure (fun _ _ _ _ => ε) (genMinus, i, P) (genPlus, j, Q) =
      open Classical in if j = i - 1 ∧ Q = P + bigonDomain then ε else 0 := by
  classical
  have hz : ∀ n, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2)
      bigonClass n ↔ n = 1 := fun n =>
    hasClassMultiplicity_bigonClass_iff_of_im_pos (by norm_num) (by norm_num)
  have hcar : j = i - 1 → (twistedInfinityDifferential.CarriesDomain (fun p : Fin 1 → ℂ => p)
      axisFamily circleFamily bigonClass (i, P) (j, Q) ↔ Q = P + bigonDomain) := by
    rintro rfl
    refine ⟨fun h => funext fun p => ?_, ?_⟩
    · by_cases hp : p ∈ (⋃ i, axisFamily i) ∪ ⋃ i, circleFamily i
      · have := h.2 p hp
        simp only [Pi.add_apply, bigonDomain, if_pos hp] at this ⊢
        omega
      · have := (hasClassMultiplicity_bigon hp _).1 ((h.1 p hp _).2 rfl)
        simp only [Pi.add_apply] at this ⊢
        omega
    · rintro rfl
      refine ⟨fun p hp n => (hasClassMultiplicity_bigon hp n).trans ?_, fun p hp => ?_⟩
      · simp only [Pi.add_apply]
        omega
      · show P p + bigonDomain p = P p
        rw [show bigonDomain p = 0 from if_pos hp, add_zero]
  unfold twistedInfinityDifferential.count
  by_cases hlt : i < j
  · rw [if_pos hlt, if_neg (by omega)]
  rw [if_neg hlt]
  refine (finsum_eq_single _ bigonClass fun φ hφ => ?_).trans ?_
  · split_ifs
    · have e : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure
          (torus.model (fun p : Fin 1 → ℂ => p) axisFamily)
          (torus.model (fun p : Fin 1 → ℂ => p) circleFamily) (genMinus : Fin 1 → ℂ)
          (genPlus : Fin 1 → ℂ) φ = ∅ := unparametrizedModuli_eq_empty_of_ne_bigonClass hφ
      rw [e]
      exact finsum_mem_empty
    · rfl
  · have e : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure
        (torus.model (fun p : Fin 1 → ℂ => p) axisFamily)
        (torus.model (fun p : Fin 1 → ℂ => p) circleFamily) (genMinus : Fin 1 → ℂ)
        (genPlus : Fin 1 → ℂ) bigonClass = {{V | IsTranslate (planeDisk bigonDisk) V}} :=
      unparametrizedModuli_bigonClass
    rw [e, finsum_mem_singleton]
    by_cases h : j = i - 1 ∧ Q = P + bigonDomain
    · rw [if_pos h, if_pos ⟨(isCounted_bigonClass_iff _ hz _).2 (by
        show i - j = 1
        omega), (hcar h.1).2 h.2⟩]
    · rw [if_neg h, if_neg]
      rintro ⟨hc, hc'⟩
      have hj : i - j = 1 := (isCounted_bigonClass_iff _ hz _).1 hc
      exact h ⟨by omega, (hcar (by omega)).1 hc'⟩

/-- A value: with the basepoint in the bigon, of sign `ε`, the twisted differential takes
`(-1, i, P)` to `ε` times `(1, i - 1, P + A)` and sends `(1, i, P)` to zero. -/
theorem twistedInfinityDifferential_bigon (ε : ℤ) (i : ℤ) (P : ℂ → ℤ) :
    twistedInfinityDifferential.model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2)
        standardStructure (fun _ _ _ _ => ε) univ (Finsupp.single (genMinus, i, P) 1) =
      Finsupp.single (genPlus, i - 1, P + bigonDomain) ε ∧
    twistedInfinityDifferential.model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2)
        standardStructure (fun _ _ _ _ => ε) univ (Finsupp.single (genPlus, i, P) 1) = 0 := by
  classical
  have hsame : ∀ (x : PlaneGen) (t u : ℤ × (ℂ → ℤ)),
      twistedInfinityDifferential.count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2)
        standardStructure (fun _ _ _ _ => ε) (x, t) (x, u) = 0 := by
    intro x t u
    unfold twistedInfinityDifferential.count
    split_ifs
    · rfl
    refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => ?_
    rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
      exact not_isCounted_same (I / 2) _ φ _ h.1
  have hback : ∀ t u : ℤ × (ℂ → ℤ),
      twistedInfinityDifferential.count (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2)
        standardStructure (fun _ _ _ _ => ε) (genPlus, t) (genMinus, u) = 0 := by
    intro t u
    unfold twistedInfinityDifferential.count
    split_ifs
    · rfl
    refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    split_ifs
    · have e : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure
          (torus.model (fun p : Fin 1 → ℂ => p) axisFamily)
          (torus.model (fun p : Fin 1 → ℂ => p) circleFamily) (genPlus : Fin 1 → ℂ)
          (genMinus : Fin 1 → ℂ) φ = ∅ := unparametrizedModuli_reversed_eq_empty φ
      rw [e]
      exact finsum_mem_empty
    · rfl
  unfold twistedInfinityDifferential.model
  refine ⟨?_, ?_⟩ <;> rw [Finsupp.linearCombination_single, one_smul]
  · refine (finsum_eq_single _ (genPlus, i - 1, P + bigonDomain) fun u hu => ?_).trans ?_
    · obtain ⟨y, j, Q⟩ := u
      rw [if_pos (mem_univ _)]
      rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · rw [hsame, Finsupp.single_zero]
      · rw [count_bigon, if_neg (fun h => hu (by rw [h.1, h.2])), Finsupp.single_zero]
    · rw [if_pos (mem_univ _), count_bigon, if_pos ⟨rfl, rfl⟩]
  · refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
    obtain ⟨y, j, Q⟩ := u
    rw [if_pos (mem_univ _)]
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · rw [hback, Finsupp.single_zero]
    · rw [hsame, Finsupp.single_zero]

/-- The bigon through the basepoint is counted from the level `0` to the level `-1`, and takes away
the surface, as outside the bigon. -/
theorem exists_count_bigon :
    ∃ P : ℂ → ℤ, P (2 * I) = -1 ∧ twistedInfinityDifferential.count (fun p : Fin 1 → ℂ => p)
      axisFamily circleFamily (I / 2) standardStructure (fun _ _ _ _ => 1) (genMinus, 0, 0)
        (genPlus, -1, P) = 1 :=
  ⟨0 + bigonDomain, (zero_add _).trans hasNormalizedDomain_bigon.2.2,
    (count_bigon 1 0 (-1) 0 _).trans (if_pos ⟨rfl, rfl⟩)⟩

end Bigon

/-! ### Normalised domains -/

section Domains

open AnalyticDiagram FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S}

/-- The union of the curves. -/
abbrev curves (a b : Fin d → Set S) : Set S := (⋃ i, a i) ∪ ⋃ i, b i

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off the union lies on no curve. -/
theorem notMem_curve {p : S} (hp : p ∉ curves a b) : (∀ k, p ∉ a k) ∧ ∀ k, p ∉ b k :=
  ⟨fun k h => hp (Or.inl (mem_iUnion.2 ⟨k, h⟩)), fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩

/-- Each class has exactly one normalised domain, zero at the basepoint. -/
theorem existsUnique_hasNormalizedDomain (hz : z ∉ curves a b) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) :
    ∃ (n : ℤ) (P : S → ℤ), HasNormalizedDomain SymmetricProductSpace.mk a b z φ n P ∧ P z = 0 ∧
      ∀ m Q, HasNormalizedDomain SymmetricProductSpace.mk a b z φ m Q → m = n ∧ Q = P := by
  classical
  obtain ⟨hza, hzb⟩ := notMem_curve hz
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
  have hex : ∀ p, ∃ m, p ∉ curves a b →
      HasClassMultiplicity SymmetricProductSpace.mk a b p φ m := fun p => by
    by_cases hp : p ∈ curves a b
    · exact ⟨0, fun h => absurd hp h⟩
    · obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity (notMem_curve hp).1 (notMem_curve hp).2 φ
      exact ⟨m, fun _ => hm⟩
  choose f hf using hex
  refine ⟨n, fun p => if p ∈ curves a b then 0 else f p - n,
    ⟨hn, fun p hp => ?_, fun p hp => if_pos hp⟩, ?_, ?_⟩
  · simp only [show p ∉ curves a b from hp, if_false, sub_add_cancel]
    exact hf p hp
  · simp only [hz, if_false]
    rw [ DiagramClasses.hasClassMultiplicity_unique hza hzb (hf z hz) hn, sub_self]
  · rintro m Q ⟨hm, hQ, hQ0⟩
    obtain rfl := DiagramClasses.hasClassMultiplicity_unique hza hzb hm hn
    refine ⟨rfl, funext fun p => ?_⟩
    by_cases hp : p ∈ curves a b
    · rw [if_pos hp, hQ0 p hp]
    · have := DiagramClasses.hasClassMultiplicity_unique (notMem_curve hp).1 (notMem_curve hp).2
        (hQ p hp) (hf p hp)
      rw [if_neg hp]
      omega

/-- Normalised domains and multiplicities add under juxtaposition. -/
theorem hasNormalizedDomain_juxtapose (hz : z ∉ curves a b)
    {x y w : SymmetricProductSpace S d} (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (hw : w ∈ torus a ∩ torus b) {φ : WhitneyClass (torus a) (torus b) x y}
    {ψ : WhitneyClass (torus a) (torus b) y w} {n m : ℤ} {P Q : S → ℤ}
    (hφ : HasNormalizedDomain SymmetricProductSpace.mk a b z φ n P)
    (hψ : HasNormalizedDomain SymmetricProductSpace.mk a b z ψ m Q) :
    HasNormalizedDomain SymmetricProductSpace.mk a b z (juxtapose φ ψ) (n + m) (P + Q) := by
  refine ⟨isClassMultiplicity_juxtapose hz hx hy hw hφ.1 hψ.1, fun p hp => ?_, fun p hp => ?_⟩
  · have := isClassMultiplicity_juxtapose hp hx hy hw (hφ.2.1 p hp) (hψ.2.1 p hp)
    rwa [show P p + n + (Q p + m) = (P + Q) p + (n + m) by simp only [Pi.add_apply]; ring] at this
  · rw [Pi.add_apply, hφ.2.2 p hp, hψ.2.2 p hp, add_zero]

/-- The class of the point `x` gives the triples `(x, i, 0)` at `x`. -/
theorem mem_twistedBasis_self (hz : z ∉ curves a b)
    {G : Set ↥(torus a ∩ torus b)} {x : ↥(torus a ∩ torus b)} (hx : x ∈ G) (i : ℤ) :
    (x, i, (0 : S → ℤ)) ∈ twistedBasis.model SymmetricProductSpace.mk a b z G x := by
  let c := (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)
  obtain ⟨n, P, hP, -, hu⟩ := existsUnique_hasNormalizedDomain hz c
  have hc : juxtapose c c = c := (juxtapose_refl x.2 x.2 c).1
  obtain ⟨h₁, h₂⟩ := hu _ _ (hc ▸ hasNormalizedDomain_juxtapose hz x.2 x.2 x.2 hP hP)
  have hP0 : P = 0 := funext fun p => by
    have := congrFun h₂ p
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    omega
  exact ⟨hx, c, n, hP0 ▸ hP⟩

/-- A shift keeps the triples of the complex. -/
theorem twistedBasis_shift (hz : z ∉ curves a b)
    {G : Set ↥(torus a ∩ torus b)} {x₀ : ↥(torus a ∩ torus b)}
    {f : ↥(torus a ∩ torus b) × ℤ × (S → ℤ) → ↥(torus a ∩ torus b) × ℤ × (S → ℤ)} {k : ℤ}
    (hf : IsUPowerShift.model SymmetricProductSpace.mk a b z x₀ f k)
    {t : ↥(torus a ∩ torus b) × ℤ × (S → ℤ)}
    (ht : t ∈ twistedBasis.model SymmetricProductSpace.mk a b z G x₀) :
    f t ∈ twistedBasis.model SymmetricProductSpace.mk a b z G x₀ := by
  obtain ⟨hG, φ, m, hφ⟩ := ht
  rcases hf with ⟨-, rfl⟩ | ⟨ψ, n, P, hψ, -, rfl⟩
  · exact ⟨hG, φ, m, hφ⟩
  · refine ⟨hG, juxtapose ψ φ, n + m, ?_⟩
    have h := hasNormalizedDomain_juxtapose hz x₀.2 x₀.2 t.1.2 hψ hφ
    rwa [add_comm P] at h

/-- The differential maps the triples of the complex to themselves: a class that carries one
triple to another adds its normalised domain. -/
theorem count_eq_zero_of_notMem (hz : z ∉ curves a b)
    {G : Set ↥(torus a ∩ torus b)} {x₀ : ↥(torus a ∩ torus b)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {w : ∀ x y : ↥(torus a ∩ torus b),
      WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y →
        Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ}
    {t u : ↥(torus a ∩ torus b) × ℤ × (S → ℤ)}
    (ht : t ∈ twistedBasis.model SymmetricProductSpace.mk a b z G x₀) (hu : u.1 ∈ G)
    (hu' : u ∉ twistedBasis.model SymmetricProductSpace.mk a b z G x₀) :
    twistedInfinityDifferential.count SymmetricProductSpace.mk a b z J w t u = 0 := by
  unfold twistedInfinityDifferential.count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  rintro ⟨hc, hd, hd0⟩
  obtain ⟨-, ψ, n, hψ⟩ := ht
  obtain ⟨m, Q, hQ, -⟩ := existsUnique_hasNormalizedDomain hz φ
  have hm : m = t.2.1 - u.2.1 := (hc.2 m).1 hQ.1
  have hQ' : t.2.2 + Q = u.2.2 := funext fun p => by
    by_cases hp : p ∈ curves a b
    · rw [Pi.add_apply, hQ.2.2 p hp, add_zero]
      exact (hd0 p hp).symm
    · have := (hd p hp _).1 (hQ.2.1 p hp)
      simp only [Pi.add_apply]
      omega
  exact hu' ⟨hu, juxtapose ψ φ, n + m, hQ' ▸ hasNormalizedDomain_juxtapose hz x₀.2 t.1.2 u.1.2
    hψ hQ⟩

end Domains

/-! ### The square of the differential -/

section Square

open AnalyticDiagram FloerAnalysis FloerAnalysis.Degeneration FarFloer.Signs.Degeneration
open FurtherNotions.PlusHomology

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- A class is counted from one level and function to another exactly when it has index one, lowers
the level by its multiplicity at the basepoint and adds its domain less this multiplicity. -/
theorem isCounted_and_carriesDomain_iff
    (hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {x y : D.Generator}
    {φ : Cls D.lower D.upper x y} {t u : ℤ × (D.Surface → ℤ)} :
    integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint φ (t.1 - u.1) ∧
      twistedInfinityDifferential.CarriesDomain SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) φ t u ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧ t + shift D.basepoint φ = u := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram fun _ _ => ⟨rfl, rfl⟩
  rw [add_shift_eq_iff hz]
  refine ⟨fun ⟨h, h'⟩ => ⟨(h.1 1).2 rfl, (h.2 _).2 rfl, h'.1, fun p hp => h'.2 p (not_not.1 hp)⟩,
    fun ⟨h, h1, h2, h3⟩ => ⟨⟨fun μ => ?_, fun k => ?_⟩, h2, fun p hp => h3 p (not_not.2 hp)⟩⟩
  · exact ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique h' h,
      fun e => e ▸ h⟩
  · exact ⟨fun h' => (existsUnique_mult φ hz).unique h' h1, fun e => e ▸ h1⟩

open Classical in
/-- The differential of a triple is the sum of the triples in `G` with their coefficients. -/
theorem twistedInfinityDifferential_model_single {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (w : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ)
    (G : Set ↥(torus.model q a ∩ torus.model q b))
    (t : ↥(torus.model q a ∩ torus.model q b) × ℤ × (S → ℤ)) :
    twistedInfinityDifferential.model q a b z J w G (Finsupp.single t 1) =
      ∑ᶠ u : ↥(torus.model q a ∩ torus.model q b) × ℤ × (S → ℤ), Finsupp.single u
        (if u.1 ∈ G then twistedInfinityDifferential.count q a b z J w t u else 0) := by
  unfold twistedInfinityDifferential.model
  rw [Finsupp.linearCombination_single, one_smul]

/-- For balanced discs the differential of a triple adds up the discs from its generator: each
lowers the level by its multiplicity at the basepoint and adds its domain less this multiplicity. -/
theorem twistedInfinityDifferential_single {or : D.Orientations} {J : D.StructurePath}
    {G : Set D.Generator} (h : HasBalancedDiscs D.lower D.upper or J D.basepoint G)
    {x : D.Generator} (hx : x ∈ G) (t : ℤ × (D.Surface → ℤ)) :
    D.twistedInfinityDifferential or J G (Finsupp.single (x, t) 1) =
      ∑ᶠ u : D.Generator × ℤ × (D.Surface → ℤ), Finsupp.single u
        (∑ᶠ r : {r : Disc D.lower D.upper J x u.1 // t + shift D.basepoint r.1.1 = u.2},
          discSign or J r.1) := by
  classical
  have hfin := h.finite x hx
  refine (twistedInfinityDifferential_model_single _ _ _ _ J _ G (x, t)).trans
    (finsum_congr fun u => congrArg (Finsupp.single u) ?_)
  have : Finite (Disc D.lower D.upper J x u.1) :=
    Finite.of_injective (fun r => (⟨u.1, r⟩ : Σ y, Disc D.lower D.upper J x y)) sigma_mk_injective
  have hsum := signedCount_eq_finsum_disc (o := or) (J := J) fun φ : Cls D.lower D.upper x u.1 =>
    isCounted_and_carriesDomain_iff h.notMem (t := t) (u := u.2)
  by_cases hu : u.1 ∈ G ∧ ¬ t.1 < u.2.1
  · refine (if_pos hu.1).trans (((if_neg hu.2).trans (finsum_congr fun φ => ?_)).trans hsum)
    congr
  have : IsEmpty {r : Disc D.lower D.upper J x u.1 // t + shift D.basepoint r.1.1 = u.2} := by
    refine ⟨fun r => hu ⟨h.mem x hx _ r.1, fun hlt => ?_⟩⟩
    have := h.nonneg x hx _ r.1 _ ((add_shift_eq_iff h.notMem).1 r.2).1
    omega
  refine Eq.trans ?_ (finsum_of_isEmpty _).symm
  by_cases h' : u.1 ∈ G
  · exact (if_pos h').trans (if_pos (not_not.1 fun hlt => hu ⟨h', hlt⟩))
  · exact if_neg h'

/-- **The square of the differential is zero** on the generators in `G` when the discs from them
are balanced, as they are for a generic path of a diagram strongly admissible for a structure and
its generators. -/
theorem twistedInfinityDifferential_apply_apply {or : D.Orientations} {J : D.StructurePath}
    {G : Set D.Generator} (h : HasBalancedDiscs D.lower D.upper or J D.basepoint G)
    {v : D.Generator × ℤ × (D.Surface → ℤ) →₀ ℤ}
    (hv : v ∈ Finsupp.supported ℤ ℤ {t | t.1 ∈ G}) :
    D.twistedInfinityDifferential or J G (D.twistedInfinityDifferential or J G v) = 0 :=
  h.apply_apply_eq_zero (fun _ hx t => twistedInfinityDifferential_single h hx t) hv

/-- The multiplicity and the normalised domain of a class are what it takes from the level and adds
to the function. -/
theorem hasNormalizedDomain_iff {x y : D.Generator} {φ : Cls D.lower D.upper x y} {n : ℤ}
    {P : D.Surface → ℤ} :
    HasNormalizedDomain SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint
      φ n P ↔ shift D.basepoint φ = (-n, P) := by
  have hz := FurtherTheory.OrientationSystems.basepoint_mem (D := D)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  rw [eq_comm, eq_shift_iff hz hf, neg_inj]
  refine (and_congr_left' (hf _ hz n)).trans (and_congr_right fun hn => and_congr ?_ ?_)
  · exact forall₂_congr fun p hp => (hf p hp _).trans (by rw [hn]; exact eq_sub_iff_add_eq.symm)
  · exact forall_congr' fun p => imp_congr_left not_not.symm

/-- The differential as the source writes it: the sum over the discs of index one from `x` of
their signs times what they lead to. -/
theorem twistedInfinityDifferential_single_eq_finsum {or : D.Orientations} {J : D.StructurePath}
    {G : Set D.Generator} (h : HasBalancedDiscs D.lower D.upper or J D.basepoint G)
    {x : D.Generator} (hx : x ∈ G) (t : ℤ × (D.Surface → ℤ)) :
    D.twistedInfinityDifferential or J G (Finsupp.single (x, t) 1) =
      ∑ᶠ r : Σ y, Disc D.lower D.upper J x y,
        Finsupp.single (r.1, t + shift D.basepoint r.2.1.1) (discSign or J r.2) := by
  have := h.finite x hx
  exact (twistedInfinityDifferential_single h hx t).trans
    (finsum_single_sigma (fun y (r : Disc D.lower D.upper J x y) => t + shift D.basepoint r.1.1)
      fun y r => discSign or J r)

/-- With a class `θ y` from `x₀` to each generator `y`, a complete set of paths, every class from
`x` to `y` is one from `x₀` to itself, which stands for an element of `H¹(Y; ℤ)`. -/
theorem existsUnique_loop {G : Set D.Generator} {x₀ : D.Generator}
    (θ : ∀ y : G, Cls D.lower D.upper x₀ y.1) (x y : G) (φ : Cls D.lower D.upper x.1 y.1) :
    ∃! ψ : Cls D.lower D.upper x₀ x₀, juxtapose ψ (θ y) = juxtapose (θ x) φ := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨η, h1, h2, -⟩ := exists_inverse_class ha hb hab x₀.2 y.1.2 (θ y)
  refine ⟨juxtapose (juxtapose (θ x) φ) η, ?_, fun ψ hψ => ?_⟩
  · exact (juxtapose_assoc x₀.2 y.1.2 x₀.2 y.1.2 _ _ _).trans
      ((congrArg (juxtapose _) h2).trans (juxtapose_refl x₀.2 y.1.2 _).1)
  · refine (juxtapose_refl x₀.2 x₀.2 ψ).1.symm.trans ((congrArg (juxtapose ψ) h1.symm).trans
      ((juxtapose_assoc x₀.2 x₀.2 y.1.2 x₀.2 _ _ _).symm.trans ?_))
    exact congrArg (fun χ => juxtapose χ η) hψ

/-- **The formula of the source**: for a complete set of paths `θ` write `e ^ h [x, i]` for the
triple `(x, i, h + T x)`, `T x` the normalised domain of `θ x` and `h` that of a class from `x₀` to
itself.  Then `[x, i]` goes to the sum of `e ^ A(φ) [y, i - n_z(φ)]` over the discs, with signs,
`A(φ)` the element of `H¹(Y; ℤ)` that the paths give to the class `φ`. -/
theorem twistedInfinityDifferential_paths {or : D.Orientations} {J : D.StructurePath}
    {G : Set D.Generator} (h : HasBalancedDiscs D.lower D.upper or J D.basepoint G)
    {x₀ : D.Generator} (θ : ∀ y : G, Cls D.lower D.upper x₀ y.1) {m : G → ℤ}
    {T : G → D.Surface → ℤ}
    (hT : ∀ y, HasNormalizedDomain SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint (θ y) (m y) (T y)) :
    ∃ (A : ∀ x y : G, Cls D.lower D.upper x.1 y.1 → D.Surface → ℤ)
      (n : ∀ x y : G, Cls D.lower D.upper x.1 y.1 → ℤ),
      (∀ x y φ, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint φ (n x y φ)) ∧
      (∀ x y φ ψ, juxtapose ψ (θ y) = juxtapose (θ x) φ → ∃ k, HasNormalizedDomain
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint ψ k (A x y φ)) ∧
      ∀ (x : G) i P, D.twistedInfinityDifferential or J G (Finsupp.single (x.1, i, P + T x) 1) =
        ∑ᶠ r : Σ y : G, Disc D.lower D.upper J x.1 y.1, Finsupp.single
          (r.1.1, i - n x r.1 r.2.1.1, P + A x r.1 r.2.1.1 + T r.1) (discSign or J r.2) := by
  have hz := h.notMem
  have hθ : ∀ y, shift D.basepoint (θ y) = (-m y, T y) := fun y =>
    hasNormalizedDomain_iff.1 (hT y)
  refine ⟨fun x y φ => T x + (shift D.basepoint φ).2 - T y, fun x y φ => -(shift D.basepoint φ).1,
    fun x y φ => ?_, fun x y φ ψ hψ => ?_, fun x i P => ?_⟩
  · exact (hasNormalizedDomain_iff (P := (shift D.basepoint φ).2).2
      (Prod.ext (neg_neg _).symm rfl)).1
  · refine ⟨-(shift D.basepoint ψ).1, hasNormalizedDomain_iff.2 (Prod.ext (neg_neg _).symm ?_)⟩
    have h1 := (shift_juxtapose hz ψ (θ y)).trans ((congrArg (shift D.basepoint) hψ).trans
      (shift_juxtapose hz (θ x) φ).symm)
    rw [hθ, hθ] at h1
    exact eq_sub_of_add_eq (congrArg Prod.snd h1)
  · rw [twistedInfinityDifferential_single_eq_finsum h x.2]
    refine (finsum_eq_of_bijective (fun r : Σ y : G, Disc D.lower D.upper J x.1 y.1 =>
      (⟨r.1.1, r.2⟩ : Σ y, Disc D.lower D.upper J x.1 y)) ⟨?_, fun r =>
        ⟨⟨⟨r.1, h.mem _ x.2 _ r.2⟩, r.2⟩, rfl⟩⟩ fun r => ?_).symm
    · rintro ⟨⟨y, hy⟩, r⟩ ⟨⟨y', hy'⟩, r'⟩ e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e
      rfl
    · refine congrArg (fun t => Finsupp.single t _) (Prod.ext rfl (Prod.ext ?_ ?_))
      · exact sub_neg_eq_add _ _
      · show P + (T x + (shift D.basepoint r.2.1.1).2 - T r.1) + T r.1 =
          P + T x + (shift D.basepoint r.2.1.1).2
        abel

/-- The signed counts without twists add the signs of the discs of each multiplicity. -/
theorem hasDiscCounts {or : D.Orientations} {J : D.StructurePath} {G : Set D.Generator}
    (h : HasBalancedDiscs D.lower D.upper or J D.basepoint G) :
    HasDiscCounts D.basepoint or J fun x y : G => integralHomology.count SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
      fun φ O => CoherentOrientation.diskSign or J φ O := fun x y n => by
  classical
  have hz := h.notMem
  have := h.finite _ x.2
  have : Finite (Disc D.lower D.upper J x.1 y.1) :=
    Finite.of_injective (fun r => (⟨y.1, r⟩ : Σ y, Disc D.lower D.upper J x.1 y)) sigma_mk_injective
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram fun _ _ => ⟨rfl, rfl⟩
  have key : ∀ φ : Cls D.lower D.upper x.1 y.1, -(shift D.basepoint φ).1 = n ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n := fun φ => by
    obtain ⟨f, hf⟩ := exists_isDomain φ
    rw [((eq_shift_iff hz hf).1 rfl).1, neg_neg, hf _ hz, eq_comm]
  have hsum := signedCount_eq_finsum_disc (o := or) (J := J) (x := x.1) (y := y.1)
    (P := fun φ => integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint φ n) (R := fun φ => -(shift D.basepoint φ).1 = n) fun φ => by
    rw [key]
    refine ⟨fun h => ⟨(h.1 1).2 rfl, (h.2 n).2 rfl⟩, fun ⟨h, h'⟩ => ⟨fun μ => ?_, fun k => ?_⟩⟩
    · exact ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique h' h,
        fun e => e ▸ h⟩
    · exact ⟨fun h => (existsUnique_mult φ hz).unique h h', fun e => e ▸ h'⟩
  by_cases hn : n < 0
  · refine (if_pos hn).trans (Eq.symm ?_)
    have : IsEmpty {r : Disc D.lower D.upper J x.1 y.1 // -(shift D.basepoint r.1.1).1 = n} :=
      ⟨fun r => absurd (h.nonneg _ x.2 _ r.1 n ((key _).1 r.2)) (not_le.2 hn)⟩
    exact finsum_of_isEmpty _
  · exact (if_neg hn).trans (Eq.trans (finsum_congr fun φ => by congr) hsum)

/-- **The reduction without twists**: forgetting the function `P` is a chain map to the complex
`CF^∞` with the same signs. -/
theorem forget_twistedInfinityDifferential {or : D.Orientations} {J : D.StructurePath}
    {G : Set D.Generator} (h : HasBalancedDiscs D.lower D.upper or J D.basepoint G)
    {v : D.Generator × ℤ × (D.Surface → ℤ) →₀ ℤ}
    (hv : v ∈ Finsupp.supported ℤ ℤ {t | t.1 ∈ G}) :
    forget D.Surface G (D.twistedInfinityDifferential or J G v) =
      levelDifferential (fun x y : G => integralHomology.count SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
        fun φ O => CoherentOrientation.diskSign or J φ O) Flavour.infinity.levels
          (forget D.Surface G v) :=
  (hasDiscCounts h).forget_apply h (fun _ hx t => twistedInfinityDifferential_single h hx t) hv

end Square

/-! ### A loop that acts as `U` -/

section Loop

open AnalyticDiagram FloerAnalysis FloerAnalysis.SpherePair SphereMaslov OnePoint
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  power_isManifold power_isManifold_real

/-- A reference point of a region is off the two great circles. -/
theorem regionMark_notMem (j : Fin 4) :
    regionMark j ∉ curves realCircle SphereMaslov.unitCircle := by
  rw [curves, mem_union, mem_iUnion, mem_iUnion]
  rintro (⟨k, h⟩ | ⟨k, h⟩)
  · rw [regionMark, coe_mem_realCircle] at h
    exact im_regionPoint_ne_zero j h
  · rw [regionMark, coe_mem_unitCircle] at h
    exact norm_regionPoint_ne_one j h

/-- Value: the bigon from `-1` to `1` followed by one back has index two and multiplicity zero at
the basepoint of a third region, and acts as `U`: the level stays and its domain is added. -/
theorem exists_isUPowerShift_sphere :
    ∃ (x₀ : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle)) (P : OnePoint ℂ → ℤ),
      P (regionMark 0) = 1 ∧ (x₀ : SymmetricProductSpace (OnePoint ℂ) 1) = minusPoint ∧
      IsUPowerShift.model SymmetricProductSpace.mk realCircle SphereMaslov.unitCircle
        (regionMark 2) x₀ (fun t => (t.1, t.2.1 - 0, t.2.2 + P)) 1 := by
  have htori : ∀ c : ℂ, c = 1 ∨ c = -1 → SymmetricProductSpace.mk (pt c) ∈
      torus realCircle ∩ torus SphereMaslov.unitCircle := fun c hc => by
    have h := mk_mem_tori hc
    rwa [curves_eq.1, curves_eq.2] at h
  obtain ⟨φ, -, hφ⟩ := exists_bigon_class (p := pt (-1)) (q := pt 1) rfl rfl 0
    (by simp [corner]) (by simp [corner])
  obtain ⟨ψ, -, hψ⟩ := exists_bigon_class (p := pt 1) (q := pt (-1)) rfl rfl 1
    (by simp [corner]) (by simp [corner])
  have hoff : ∀ j, regionMark j ∈ offCurves realCircle SphereMaslov.unitCircle := fun j => by
    simpa [offCurves, curveUnion, curves] using regionMark_notMem j
  have hm : ∀ j, IsClassMultiplicity realCircle SphereMaslov.unitCircle (regionMark j)
      (juxtapose φ ψ) ((if j = 0 then 1 else 0) + if j = 1 then 1 else 0) := fun j =>
    isClassMultiplicity_juxtapose (hoff j) (htori _ (Or.inr rfl)) (htori _ (Or.inl rfl))
      (htori _ (Or.inr rfl)) (hφ j) (hψ j)
  obtain ⟨n, hrel, hμ, hn⟩ := exists_turns_class (a := -1) (b := -1) (p := pt (-1)) (q := pt (-1))
    rfl rfl (Or.inr rfl) (Or.inr rfl) (by simp) (by simp) (juxtapose φ ψ)
  obtain ⟨m, P, hP, -, -⟩ :=
    existsUnique_hasNormalizedDomain (regionMark_notMem 2) (juxtapose φ ψ)
  have hm0 : m = 0 := by
    rw [hn 2 m hP.1, ← hn 2 _ (hm 2)]
    simp
  subst hm0
  refine ⟨⟨_, htori _ (Or.inr rfl)⟩, P, ?_, rfl, Or.inr ⟨juxtapose φ ψ, 0, P, hP, ?_, rfl⟩⟩
  · have h0 := hn 0 _ (hP.2.1 _ (regionMark_notMem 0))
    rw [← hn 0 _ (hm 0)] at h0
    simpa using h0
  · refine (hμ _).2 ?_
    simp only [Fin.sum_univ_four, ← hn 0 _ (hm 0), ← hn 1 _ (hm 1), ← hn 2 _ (hm 2),
      ← hn 3 _ (hm 3)]
    rfl

end Loop

/-! ### Diagrams -/

section Diagrams

open AnalyticDiagramSanity

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- `U` lowers the level, and acts as the first power of itself. -/
theorem isUPowerShift_U (x₀ : D.Generator) :
    D.IsUPowerShift x₀ (fun t => (t.1, t.2.1 - 1, t.2.2)) 1 :=
  Or.inl ⟨rfl, rfl⟩

/-- A class of index `2 k` with multiplicity `n` at the basepoint acts as `U ^ k`: it lowers the
level by `n` and adds its normalised domain. -/
theorem isUPowerShift_class (x₀ : D.Generator)
    (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x₀ : D.SymProduct) x₀) (n k : ℤ) (P : D.Surface → ℤ)
    (hψ : AnalyticDiagram.HasNormalizedDomain SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint ψ n P)
    (hk : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) ψ
      (2 * k)) :
    D.IsUPowerShift x₀ (fun t => (t.1, t.2.1 - n, t.2.2 + P)) k :=
  Or.inr ⟨ψ, n, P, hψ, hk, rfl⟩

variable [CompactSpace M] (s : Manifold.VectorFieldClass (𝓡 3) M)

/-- A canonical system asks for strong admissibility, as `∞` does. -/
theorem isStronglyAdmissible_of_canonical {or : D.Orientations}
    (h : D.IsCanonicalOrientation or s) :
    IsStronglyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s :=
  (InvarianceSanity.isAdmissibleFor_minus_infinity D s).1.1
    ((InvarianceSanity.isAdmissibleFor_minus_infinity D s).2.1 h.1)

/-- Failing case: without a generator of `s` no system is canonical for `s`. -/
theorem not_isCanonicalOrientation_of_eq_empty (h : D.spinGenerators s = ∅)
    (or : D.Orientations) : ¬ D.IsCanonicalOrientation or s :=
  fun hc => hc.2.1.ne_empty h

/-- Every element of `HF⁺` is killed by a power of `U`. -/
theorem exists_pow_smul_eq_zero_of_isPlusHomology {V : ModuleCat ℤ[X]}
    (h : IsPlusHomology o s V) (v : V) :
    ∃ n : ℕ, (Polynomial.X : ℤ[X]) ^ n • v = 0 := by
  obtain ⟨D, or, -, hP⟩ := h
  obtain ⟨J, -, ⟨e⟩⟩ := exists_of_holdsForGenericPath D hP
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Polynomial.X : ℤ[X]) ^ n • e.symm v = 0 :=
    FloerAnalysis.FlavourLevels.exists_pow_smul_eq_zero
      (show BddBelow Flavour.plus.levels from ⟨0, fun _ hk => hk⟩) _
  exact ⟨n, e.symm.injective (by rw [map_smul, hn, map_zero])⟩

/-- Non-example: the free module `ℤ[U]`, the group `HF⁻` of the 3-sphere, is `HF⁺` of nothing. -/
theorem not_isPlusHomology_polynomial (o : Manifold.Orientation (𝓡 3) M) :
    ¬ IsPlusHomology o s (ModuleCat.of ℤ[X] ℤ[X]) := fun h => by
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_isPlusHomology s h (1 : ℤ[X])
  simp at hn

/-- The relation is one of modules up to isomorphism, and it uses a canonical system. -/
theorem isPlusHomology_congr {V W : ModuleCat ℤ[X]} (h : IsPlusHomology o s V)
    (e : V ≃ₗ[ℤ[X]] W) :
    IsPlusHomology o s W ∧ ∃ (D : AnalyticDiagram o) (or : D.Orientations),
      D.IsCanonicalOrientation or s := by
  obtain ⟨D, or, hc, hP⟩ := h
  obtain ⟨U, hUo, hU, hG⟩ := hP
  exact ⟨⟨D, or, hc, U, hUo, hU,
    GenericPathSanity.holdsForGenericPath_mono (fun J _ ⟨f⟩ => ⟨f.trans e⟩) hG⟩, D, or, hc⟩

end Diagrams

/-! ### The 3-sphere -/

section Sphere

open SphereDiagram AnalyticDiagramSanity

/-- The class of a constant field in the quaternion frame. -/
abbrev sphereSpin : Manifold.VectorFieldClass (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single

/-- Without a periodic domain: the curves are empty and the sphere is connected. -/
theorem periodicDomain_eq_zero (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℤ)
    (hφ : Manifold3.IsPeriodicDomain (analyticDiagram.lowerBody ∩ analyticDiagram.upperBody)
      (Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i)
      (Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i)
      {analyticDiagram.inclusion analyticDiagram.basepoint} φ) :
    ∀ y ∈ (analyticDiagram.lowerBody ∩ analyticDiagram.upperBody) \
      (Manifold3.circleSet (fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i) ∪
        Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i),
      φ y = 0 := fun y hy => by
  have : IsEmpty (Fin (analyticDiagram.genus + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty (Fin analyticDiagram.genus) := inferInstanceAs (IsEmpty (Fin 0))
  have : PreconnectedSpace analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  have hr := analyticDiagram.isDiagram.complexStructure.range_eq
  refine (hφ.1 y hy _ ?_).symm.trans (hφ.2.1 _ rfl)
  have hc : Manifold3.circleSet (fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i) ∪
      Manifold3.circleSet (fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i) = ∅ := by
    simp [Manifold3.circleSet]
  rw [hc, Set.sdiff_empty, ← hr]
  exact (isPreconnected_range
    analyticDiagram.isDiagram.complexStructure.isEmbedding.continuous).subset_connectedComponentIn
      (hr ▸ hy.1) subset_rfl (Set.mem_range_self _)

/-- The complex of a surface with no curves: one class, of index zero and without domain, so that
the triples are those of zero function, and with zero signs the homology is that of the levels. -/
theorem hasLaurentHomology_point {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X] [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X]
    [Subsingleton X] (q : (Fin 0 → S) → X) (a b : Fin 0 → Set S) (z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X)
    {w : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ}
    (hw : ∀ x y φ O, w x y φ O = 0) (x₀ : ↥(torus.model q a ∩ torus.model q b)) :
    HasLaurentHomology (AnalyticDiagram.twistedInfinityDifferential.model q a b z J w univ)
      (AnalyticDiagram.twistedBasis.model q a b z univ x₀)
      (AnalyticDiagram.IsUPowerShift.model q a b z x₀) := by
  have hδ : AnalyticDiagram.twistedInfinityDifferential.model q a b z J w univ = 0 := by
    refine Finsupp.lhom_ext fun t r => ?_
    rw [AnalyticDiagram.twistedInfinityDifferential.model, Finsupp.linearCombination_single,
      finsum_eq_zero_of_forall_eq_zero, smul_zero]
    · rfl
    intro u
    rw [Finsupp.single_eq_zero, if_pos (mem_univ _)]
    unfold AnalyticDiagram.twistedInfinityDifferential.count
    split_ifs
    · rfl
    refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    split_ifs
    · exact finsum_mem_eq_zero_of_forall_eq_zero fun O _ => hw _ _ φ O
    · rfl
  have hdom : ∀ {x y : X} {φ : WhitneyClass (torus.model q a) (torus.model q b) x y} {n : ℤ}
      {P : S → ℤ}, AnalyticDiagram.HasNormalizedDomain q a b z φ n P → n = 0 ∧ P = 0 := by
    intro x y φ n P h
    refine ⟨(PointModel.hasClassMultiplicity_iff q a b z φ n).1 h.1, funext fun p => ?_⟩
    have hn := (PointModel.hasClassMultiplicity_iff q a b z φ n).1 h.1
    have := (PointModel.hasClassMultiplicity_iff q a b p φ _).1 (h.2.1 p (by simp))
    simp only [Pi.zero_apply]
    omega
  have hV : AnalyticDiagram.twistedBasis.model q a b z univ x₀ = {t | t.2.2 = 0} := by
    ext t
    refine ⟨fun ⟨_, ψ, n, h⟩ => (hdom h).2, fun h => ⟨mem_univ _, Quot.mk _ ⟨PointModel.disk q,
      PointModel.isWhitneyDisk_disk q a b _ _⟩, 0, ?_⟩⟩
    exact ⟨(PointModel.hasClassMultiplicity_iff q a b z _ 0).2 rfl,
      fun p _ => (PointModel.hasClassMultiplicity_iff q a b p _ _).2 (by rw [h]; rfl),
      fun p _ => congrFun h p⟩
  rw [hδ, hV]
  refine ⟨Finsupp.lmapDomain ℤ ℤ (fun t => -t.2.1) ∘ₗ Submodule.subtype _, fun p => ?_,
    fun v => ?_, ?_⟩
  · refine ⟨⟨Finsupp.mapDomain (fun m => (x₀, -m, 0)) p, rfl,
      (Finsupp.mem_supported ℤ _).2 fun t ht => ?_⟩, ?_⟩
    · classical
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ht)
      rfl
    · simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lmapDomain_apply,
        ← Finsupp.mapDomain_comp]
      simp [Function.comp_def, show (fun m : ℤ => m) = id from rfl, Finsupp.mapDomain_id]
  · simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lmapDomain_apply,
      Submodule.map_zero, Submodule.mem_bot]
    refine ⟨fun h => Finsupp.mapDomain_injOn _ ?_ v.2.2 ?_ (by simpa using h),
      fun h => by rw [h, Finsupp.mapDomain_zero]⟩
    · rintro ⟨y, i, P⟩ (hP : P = 0) ⟨y', i', P'⟩ (hP' : P' = 0) (e : -i = -i')
      rw [show y = y' from Subtype.ext (Subsingleton.elim _ _), neg_inj.1 e, hP, hP']
    · simp
  · rintro t k ht v w hw'
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lmapDomain_apply, hw',
      ← Finsupp.mapDomain_comp]
    congr 1
    rcases ht with ⟨rfl, rfl⟩ | ⟨ψ, n, P, hψ, hk, rfl⟩
    · funext t
      simp only [Function.comp_apply]
      omega
    · obtain ⟨rfl, rfl⟩ := hdom hψ
      have := (PointModel.hasClassMaslovIndex_iff q a b ψ _).1 hk
      funext t
      simp only [Function.comp_apply]
      omega

/-- Example: on the diagram of genus zero of the sphere some system is in the canonical class. -/
theorem exists_isCanonicalOrientation_sphereDiagram :
    ∃ or : analyticDiagram.Orientations, analyticDiagram.IsCanonicalOrientation or sphereSpin := by
  obtain ⟨or⟩ : Nonempty analyticDiagram.Orientations :=
    PointOrientation.nonempty_coherentOrientation_zeroDim
      (d := analyticDiagram.genus + 1 - 1) rfl _ _ _
  obtain ⟨⟨hU⟩, hG⟩ := InvarianceSanity.spinGenerators_sphereDiagram
  refine ⟨or, InvarianceSanity.isAdmissibleFor_of_eq_zero _ _ periodicDomain_eq_zero _,
    hG ▸ ⟨hU.default, mem_univ _⟩, holdsForGenericPath_of_forall _ fun J _ x₀ _ => ?_⟩
  rw [hG]
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      (a b : Fin 0 → Set S) (z : S)
      (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))
      (w : ∀ x y : ↥(torus a ∩ torus b), WhitneyClass (torus a) (torus b)
        (x : SymmetricProductSpace S 0) y →
          Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S 0) → ℤ),
      (∀ x y φ O, w x y φ O = 0) → ∀ x₀ : ↥(torus a ∩ torus b),
      HasLaurentHomology
        (AnalyticDiagram.twistedInfinityDifferential.model SymmetricProductSpace.mk a b z J w univ)
        (AnalyticDiagram.twistedBasis.model SymmetricProductSpace.mk a b z univ x₀)
        (AnalyticDiagram.IsUPowerShift.model SymmetricProductSpace.mk a b z x₀) := by
    intro S _ _ _ _ a b z J w hw x₀
    have := SphereDiagram.subsingleton_symmetricProduct S
    exact hasLaurentHomology_point _ a b z J hw x₀
  exact key analyticDiagram.Surface _ _ _ J _ (fun x y φ O =>
    IntegralHomologySanity.diskSign_zeroDim (d := analyticDiagram.genus + 1 - 1) rfl or J φ O) x₀

/-- Value: `HF⁺` of the 3-sphere over the integers is the tower `ℤ[U, U⁻¹] / U ℤ[U]`: free on
the levels `i ≥ 0`, `U` carrying the level `i + 1` to the level `i`. -/
theorem isPlusHomology_sphere_tower :
    ∃ V : ModuleCat.{0} ℤ[X], IsPlusHomology (Manifold.sphereOrientation 3) sphereSpin V ∧
      ∃ Φ : V ≃+ (Flavour.plus.levels →₀ ℤ), ∀ (v : V) (i : Flavour.plus.levels),
        Φ ((Polynomial.X : ℤ[X]) • v) i =
          Φ v ⟨(i : ℤ) + 1, show (0 : ℤ) ≤ i + 1 by have : (0 : ℤ) ≤ i := i.2; omega⟩ := by
  obtain ⟨or, hor⟩ := exists_isCanonicalOrientation_sphereDiagram
  obtain ⟨⟨hU⟩, hG⟩ := InvarianceSanity.spinGenerators_sphereDiagram
  let G := ↥(univ : Set analyticDiagram.Generator)
  have : Unique G :=
    { default := ⟨hU.default, trivial⟩, uniq := fun x => Subtype.ext (hU.uniq x.1) }
  obtain ⟨Φ, -, hX⟩ := FlavourValues.exists_addEquiv (G := G) (L := Flavour.plus.levels)
    (c := fun (_ _ : G) (_ : ℤ) => (0 : ℤ)) fun _ _ _ => rfl
  refine ⟨levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ℤ)) Flavour.plus.levels,
    ⟨analyticDiagram, or, hor, holdsForGenericPath_of_forall _ fun J _ => ?_⟩, Φ,
    fun v i => (hX v i).1 _⟩
  rw [hG]
  have key : ∀ c : G → G → ℤ → ℤ, (∀ x y n, c x y n = 0) →
      Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[ℤ[X]]
        levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ℤ)) Flavour.plus.levels) := fun c hc => by
    obtain rfl : c = fun _ _ _ => 0 := funext fun x => funext fun y => funext fun n => hc x y n
    exact ⟨LinearEquiv.refl _ _⟩
  exact key _ fun x y n => IntegralHomologySanity.count_sphereDiagram or J x.1 y.1 n

end Sphere

/-! ### Change of orientations -/

section OrientationChange

open AnalyticDiagram FloerAnalysis FurtherTheory.OrientationSystems FurtherNotions.PlusHomology

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {x₀ : D.Generator}
  {G : Set D.Generator}

section Triples

/-- The functions of the triples at a generator are those that the classes to it add. -/
theorem mem_twistedBasis_iff {t : D.Generator × ℤ × (D.Surface → ℤ)} :
    t ∈ D.twistedBasis G x₀ ↔
      t.1 ∈ G ∧ ∃ φ : DiskClass D x₀ t.1, (shift D.basepoint φ).2 = t.2.2 :=
  and_congr_right fun _ => exists_congr fun φ =>
    ⟨fun ⟨_, h⟩ => (congrArg Prod.snd (hasNormalizedDomain_iff.1 h) :), fun h =>
      ⟨-(shift D.basepoint φ).1, hasNormalizedDomain_iff.2 (Prod.ext (neg_neg _).symm h)⟩⟩

variable (D) in
/-- The translation of the triples by a level and a function. -/
def translate (a : ℤ × (D.Surface → ℤ)) :
    D.Generator × ℤ × (D.Surface → ℤ) ≃ D.Generator × ℤ × (D.Surface → ℤ) :=
  (Equiv.refl _).prodCongr (Equiv.addRight a)

/-- The maps that are to act as powers of `U` are translations. -/
theorem isUPowerShift_iff {f : D.Generator × ℤ × (D.Surface → ℤ) →
    D.Generator × ℤ × (D.Surface → ℤ)} {k : ℤ} :
    D.IsUPowerShift x₀ f k ↔ (k = 1 ∧ f = translate D (-1, 0)) ∨
      ∃ φ : DiskClass D x₀ x₀, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ (2 * k) ∧
        f = translate D (shift D.basepoint φ) := by
  refine or_congr (and_congr_right fun _ => Eq.congr_right ?_) (exists_congr fun φ => ?_)
  · funext t
    exact Prod.ext rfl (Prod.ext (sub_eq_add_neg _ _) (add_zero _).symm)
  · refine ⟨fun ⟨n, P, h, hk, hf⟩ => ⟨hk, hf.trans ?_⟩, fun ⟨hk, hf⟩ => ⟨_, _,
      hasNormalizedDomain_iff.2 (Prod.ext (neg_neg _).symm rfl), hk, hf.trans ?_⟩⟩
    · rw [hasNormalizedDomain_iff.1 h]
      funext t
      exact Prod.ext rfl (Prod.ext (sub_eq_add_neg _ _) rfl)
    · funext t
      exact Prod.ext rfl (Prod.ext (sub_neg_eq_add _ _).symm rfl)

/-- The differential commutes with the translations. -/
theorem twistedInfinityDifferential_translate (or : D.Orientations) (J : D.StructurePath)
    (a : ℤ × (D.Surface → ℤ)) (v : D.Generator × ℤ × (D.Surface → ℤ) →₀ ℤ) :
    D.twistedInfinityDifferential or J G (Finsupp.mapDomain (translate D a) v) =
      Finsupp.mapDomain (translate D a) (D.twistedInfinityDifferential or J G v) := by
  classical
  refine linearCombination_mapDomain (translate D a) (fun t u => ?_) v
  obtain ⟨x, i, P⟩ := t
  obtain ⟨y, j, Q⟩ := u
  change (if y ∈ G then twistedInfinityDifferential.count _ _ _ _ J _
    (x, i + a.1, P + a.2) (y, j + a.1, Q + a.2) else 0) = _
  simp only [twistedInfinityDifferential.count, twistedInfinityDifferential.CarriesDomain,
    Pi.add_apply, add_sub_add_right_eq_sub, add_left_inj, add_lt_add_iff_right]
  rfl

/-- The maps that are to act as powers of `U` act on the cycles. -/
theorem mapDomain_mem_cycles (or : D.Orientations) (J : D.StructurePath)
    {f : D.Generator × ℤ × (D.Surface → ℤ) → D.Generator × ℤ × (D.Surface → ℤ)} {k : ℤ}
    (hf : D.IsUPowerShift x₀ f k) {v : D.Generator × ℤ × (D.Surface → ℤ) →₀ ℤ}
    (hv : v ∈ LinearMap.ker (D.twistedInfinityDifferential or J G) ⊓
      Finsupp.supported ℤ ℤ (D.twistedBasis G x₀)) :
    Finsupp.mapDomain f v ∈ LinearMap.ker (D.twistedInfinityDifferential or J G) ⊓
      Finsupp.supported ℤ ℤ (D.twistedBasis G x₀) := by
  obtain ⟨a, rfl, ha⟩ : ∃ a, f = translate D a ∧
      MapsTo (translate D a) (D.twistedBasis G x₀) (D.twistedBasis G x₀) := by
    rcases isUPowerShift_iff.1 hf with ⟨-, rfl⟩ | ⟨ψ, -, rfl⟩ <;>
      refine ⟨_, rfl, fun t ht => ?_⟩ <;> obtain ⟨hG, φ, hφ⟩ := mem_twistedBasis_iff.1 ht
    · exact mem_twistedBasis_iff.2 ⟨hG, φ, hφ.trans (add_zero _).symm⟩
    · refine mem_twistedBasis_iff.2 ⟨hG, juxtapose ψ φ,
        (congrArg Prod.snd (shift_juxtapose basepoint_mem ψ φ)).symm.trans ?_⟩
      rw [Prod.snd_add, hφ, add_comm]
      rfl
  exact ⟨(twistedInfinityDifferential_translate or J a v).trans (by
    rw [LinearMap.mem_ker.1 hv.1, Finsupp.mapDomain_zero]),
    Finsupp.supported_comap_lmapDomain ℤ ℤ _ _ (Finsupp.supported_mono ha hv.2)⟩

end Triples

section Change

variable (hg : 0 < D.genus) {or or₂ : D.Orientations} {J : D.StructurePath}
  {σ : D.Generator × (D.Surface → ℤ) → ℤˣ}
include hg

/-- **Two systems of orientations give conjugate differentials**, by signs of the triples that each
class changes by the ratio of the systems. -/
theorem twistedInfinityDifferential_smul
    (hσ : ∀ a b (φ : DiskClass D a.1 b.1), a.2 + (shift D.basepoint φ).2 = b.2 →
      σ b = σ a * ratio or or₂ φ) (v : D.Generator × ℤ × (D.Surface → ℤ) →₀ ℤ) :
    D.twistedInfinityDifferential or₂ J G (levelSigns D σ • v) =
      levelSigns D σ • D.twistedInfinityDifferential or J G v := by
  classical
  refine linearCombination_smul (σ := levelSigns D σ) (fun t u => ?_) v
  unfold twistedInfinityDifferential.count
  split_ifs with hu hl
  · rw [mul_zero]
  · refine (finsum_diskSign_eq hg (or := or) (ε := σ (t.1, t.2.2) * σ (u.1, u.2.2))
      (fun φ hφ => ?_) J).trans ?_
    · rw [hσ (t.1, t.2.2) (u.1, u.2.2) φ, ← mul_assoc, Int.units_mul_self, one_mul]
      exact congrArg Prod.snd ((add_shift_eq_iff basepoint_mem).2 ⟨(hφ.1.2 _).2 rfl, hφ.2.1,
        fun p hp => hφ.2.2 p (notMem_compl_iff.1 hp)⟩)
    · rw [Units.val_mul]
      rfl
  · rw [mul_zero]

/-- `U` keeps the signs of the triples, and a class from the base point to itself changes them by
the ratio over it. -/
theorem levelSigns_apply (h₀ : σ (x₀, 0) = 1)
    (hσ : ∀ a b (φ : DiskClass D a.1 b.1), a.2 + (shift D.basepoint φ).2 = b.2 →
      σ b = σ a * ratio or or₂ φ) {t : D.Generator × ℤ × (D.Surface → ℤ)}
    (ht : t ∈ D.twistedBasis G x₀) :
    (levelSigns D σ).val (translate D (-1, 0) t) = 1 * (levelSigns D σ).val t ∧
      ∀ ψ : DiskClass D x₀ x₀, (levelSigns D σ).val (translate D (shift D.basepoint ψ) t) =
        ratio or or₂ ψ * (levelSigns D σ).val t := by
  refine ⟨?_, fun ψ => ?_⟩
  · rw [one_mul]
    exact congrArg (fun P => ((σ (t.1, P) : ℤˣ) : ℤ)) (add_zero t.2.2)
  · obtain ⟨-, φ, hφ⟩ := mem_twistedBasis_iff.1 ht
    have h : ∀ η : DiskClass D x₀ t.1, σ (t.1, (shift D.basepoint η).2) = ratio or or₂ η :=
      fun η => by rw [hσ (x₀, 0) (t.1, _) η (zero_add _), h₀, one_mul]
    have e : σ (t.1, t.2.2 + (shift D.basepoint ψ).2) = ratio or or₂ ψ * σ (t.1, t.2.2) := by
      rw [← hφ, add_comm, ← Prod.snd_add, shift_juxtapose basepoint_mem, h, h, ratio_juxtapose hg]
    exact (congrArg Units.val e).trans (Units.val_mul _ _)

/-- **Systems that agree over the classes from the base point to itself** give the twisted complex
the Laurent polynomials as homology together. -/
theorem hasLaurentHomology_of_ratio (h : ∀ ψ : DiskClass D x₀ x₀, ratio or or₂ ψ = 1)
    (hor : HasLaurentHomology (D.twistedInfinityDifferential or J G) (D.twistedBasis G x₀)
      (D.IsUPowerShift x₀)) :
    HasLaurentHomology (D.twistedInfinityDifferential or₂ J G) (D.twistedBasis G x₀)
      (D.IsUPowerShift x₀) := by
  obtain ⟨e, he, hker, hR⟩ := hor
  obtain ⟨σ, h₀, hσ⟩ := exists_signs hg or or₂ x₀
  have hδ := twistedInfinityDifferential_smul (G := G) (J := J) hg hσ
  have hδ' := conj_symm hδ
  refine ⟨e ∘ₗ signCycles _ hδ', fun a => ?_, fun v => ?_, fun f k hf v w hw => ?_⟩
  · obtain ⟨v, rfl⟩ := he a
    exact ⟨signCycles _ hδ v, congrArg e (Subtype.ext (unit_smul_smul _ _))⟩
  · refine (hker _).trans ⟨fun hv => ?_, unit_smul_mem_map hδ'⟩
    rw [← unit_smul_smul (levelSigns D σ) (v : _ →₀ ℤ)]
    exact unit_smul_mem_map hδ hv
  · refine hR f k hf _ _ ((congrArg _ hw).trans ((unit_smul_mapDomain (s := 1) (fun t ht => ?_)
      v.2.2).trans (one_smul _ _)))
    rcases isUPowerShift_iff.1 hf with ⟨-, rfl⟩ | ⟨ψ, -, rfl⟩
    · exact (levelSigns_apply hg h₀ hσ ht).1
    · exact ((levelSigns_apply hg h₀ hσ ht).2 ψ).trans (by rw [h, Units.val_one])

/-- **At most one class of systems** gives the twisted complex the Laurent polynomials as homology:
two such systems agree over every class from the base point to itself. -/
theorem ratio_eq_one_of_hasLaurentHomology
    (hor : HasLaurentHomology (D.twistedInfinityDifferential or J G) (D.twistedBasis G x₀)
      (D.IsUPowerShift x₀))
    (hor₂ : HasLaurentHomology (D.twistedInfinityDifferential or₂ J G) (D.twistedBasis G x₀)
      (D.IsUPowerShift x₀)) (ψ : DiskClass D x₀ x₀) : ratio or or₂ ψ = 1 := by
  obtain ⟨e, -, hker, hR⟩ := hor
  obtain ⟨e₂, he₂, hker₂, hR₂⟩ := hor₂
  obtain ⟨σ, h₀, hσ⟩ := exists_signs hg or or₂ x₀
  have hδ := twistedInfinityDifferential_smul (G := G) (J := J) hg hσ
  obtain ⟨k, hk⟩ := exists_isMaslovIndex_two_mul ψ
  have hU : D.IsUPowerShift x₀ (translate D (-1, 0)) 1 := isUPowerShift_iff.2 (.inl ⟨rfl, rfl⟩)
  have hψ : D.IsUPowerShift x₀ (translate D (shift D.basepoint ψ)) k :=
    isUPowerShift_iff.2 (.inr ⟨ψ, hk, rfl⟩)
  have key : ∀ {f k} {r : ℤ} (hf : D.IsUPowerShift x₀ f k) (_ : ∀ t ∈ D.twistedBasis G x₀,
        (levelSigns D σ).val (f t) = r * (levelSigns D σ).val t)
      (v : ↥(LinearMap.ker (D.twistedInfinityDifferential or J G) ⊓
        Finsupp.supported ℤ ℤ (D.twistedBasis G x₀))),
      e₂ (signCycles _ hδ ⟨_, mapDomain_mem_cycles or J hf v.2⟩) =
        r • Finsupp.mapDomain (fun m => m + k) (e₂ (signCycles _ hδ v)) := by
    intro f k r hf hr v
    rw [← hR₂ _ _ hf (signCycles _ hδ v)
      ⟨_, mapDomain_mem_cycles or₂ J hf (signCycles _ hδ v).2⟩ rfl, ← map_smul]
    exact congrArg e₂ (Subtype.ext (unit_smul_mapDomain hr v.2.2))
  refine Units.ext (eq_one_of_quotients (e₁ := e) (e₂ := e₂ ∘ₗ signCycles _ hδ)
    (U := fun v => ⟨_, mapDomain_mem_cycles or J hU v.2⟩)
    (F := fun v => ⟨_, mapDomain_mem_cycles or J hψ v.2⟩) (k := k)
    (fun v hv => (hker₂ _).2 (unit_smul_mem_map hδ ((hker v).1 hv))) (fun a => ?_)
    (fun v => hR _ _ hU _ _ rfl) (fun v => ?_) (fun v => hR _ _ hψ _ _ rfl)
    (key hψ fun t ht => (levelSigns_apply hg h₀ hσ ht).2 ψ))
  · obtain ⟨v, rfl⟩ := he₂ a
    exact ⟨signCycles _ (conj_symm hδ) v, congrArg e₂ (Subtype.ext (unit_smul_smul _ _))⟩
  · exact (key hU (fun t ht => (levelSigns_apply hg h₀ hσ ht).1) v).trans (one_smul _ _)

/-- **The canonical systems of a diagram are one equivalence class**, if there are any. -/
theorem isCanonicalOrientation_iff_areEquivalent [CompactSpace M]
    {s : Manifold.VectorFieldClass (𝓡 3) M} (h : D.IsCanonicalOrientation or s) :
    D.IsCanonicalOrientation or₂ s ↔ D.AreEquivalent or or₂ (D.spinGenerators s) := by
  rw [areEquivalent_iff_ratio hg]
  refine ⟨fun h₂ x hx ψ => ?_, fun hr => ?_⟩
  · obtain ⟨J, hJ, hJ₂⟩ := FlavourLevels.exists_path_and D h.2.2 h₂.2.2
    exact ratio_eq_one_of_hasLaurentHomology hg (hJ x hx) (hJ₂ x hx) ψ
  · obtain ⟨ha, hne, U, hUo, hU, Γ, hΓ, hd, hJ⟩ := h
    exact ⟨ha, hne, U, hUo, hU, Γ, hΓ, hd, fun J hJΓ x hx =>
      hasLaurentHomology_of_ratio hg (hr x hx) (hJ J hJΓ x hx)⟩

/-- **Change of orientations**: for two systems signs of the triples turn one differential into the
other; at a triple of a class from `x₀` the sign is the ratio of the systems over this class. -/
theorem exists_conj_twistedInfinityDifferential (or or₂ : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) (x₀ : D.Generator) :
    ∃ σ : (D.Generator × ℤ × (D.Surface → ℤ) → ℤ)ˣ,
      (∀ v, D.twistedInfinityDifferential or₂ J G (σ • v) =
        σ • D.twistedInfinityDifferential or J G v) ∧
      ∀ (y : D.Generator) (i n : ℤ) (P : D.Surface → ℤ) (φ : DiskClass D x₀ y),
        HasNormalizedDomain SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ n P → σ.val (y, i, P) = ratio or or₂ φ := by
  obtain ⟨σ, h₀, hσ⟩ := exists_signs hg or or₂ x₀
  refine ⟨levelSigns D σ, twistedInfinityDifferential_smul hg hσ, fun y i n P φ h => ?_⟩
  have h' := hσ (x₀, 0) (y, P) φ ((zero_add _).trans
    (congrArg Prod.snd (hasNormalizedDomain_iff.1 h) :))
  rw [h₀, one_mul] at h'
  exact congrArg Units.val h'

end Change

end OrientationChange

/-! ### The exact triangle -/

section Triangle

open FloerAnalysis FloerAnalysis.Degeneration FurtherNotions.PlusHomology

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {s : Manifold.VectorFieldClass (𝓡 3) M}

variable (o s) in
/-- The discs of a generic path are balanced on every diagram that is strongly admissible for `s`,
whatever the system of orientations. -/
def IsBalanced : Prop :=
  ∀ D : AnalyticDiagram o, D.IsAdmissibleFor .infinity s → ∀ or : D.Orientations,
    D.HoldsForGenericPath fun J => HasBalancedDiscs D.lower D.upper or J D.basepoint
      (D.spinGenerators s)

/-- **The exact triangle and the reduced group**: `HF⁺` lies in a triangle with a finitely generated
module `HF⁻` and a module `HF^∞` on which `U` is bijective.  A large power of `U` has on `HF⁺` the
image of `HF^∞`, whose cokernel is `HF_red`, and on `HF⁻` the kernel of the map to `HF^∞`. -/
theorem exists_triangle_of_isPlusHomology (hb : IsBalanced o s) {V : ModuleCat ℤ[X]}
    (h : IsPlusHomology o s V) :
    ∃ (A B : ModuleCat.{0} ℤ[X]) (i : A →ₗ[ℤ[X]] B) (p : B →ₗ[ℤ[X]] V) (k : V →ₗ[ℤ[X]] A) (N : ℕ),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧ Module.Finite ℤ[X] A ∧
      (Function.Bijective fun b : B => (Polynomial.X : ℤ[X]) • b) ∧
      ∀ n ≥ N, (∀ a, (Polynomial.X : ℤ[X]) ^ n • a = 0 ↔ i a = 0) ∧
        ∀ v, (∃ w, (Polynomial.X : ℤ[X]) ^ n • w = v) ↔ ∃ b, p b = v := by
  obtain ⟨D, or, hc, hP⟩ := h
  obtain ⟨J, ⟨e⟩, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hP (hb D hc.1 or))
  have := AnalyticBridge.finite_generator D
  have hd := hasDiscCounts hJ
  obtain ⟨i, p, k, N, h1, h2, h3, hN⟩ := FlavourLevels.exists_reduced (hd.finite hJ)
    (fun x y n hn => hd.eq_zero_of_neg hJ x y hn)
    (LinearMap.ext fun v => hd.levelDifferential_apply_apply hJ v)
  refine ⟨_, _, i, e.toLinearMap ∘ₗ p, k ∘ₗ e.symm.toLinearMap, N, ?_, ?_, ?_,
    FlavourLevels.finite_levelHomology_minus, FlavourLevels.X_smul_bijective_infinity
      (hd.finite hJ) (fun x y n hn => hd.eq_zero_of_neg hJ x y hn),
    fun n hn => ⟨(hN n hn).1, fun v => ?_⟩⟩
  · exact fun b => e.map_eq_zero_iff.trans (h1 b)
  · exact fun v => (h2 (e.symm v)).trans (exists_congr fun b => e.eq_symm_apply)
  · exact fun a => (h3 a).trans (e.symm.surjective.exists (p := fun v => k v = a))
  · refine Iff.trans ⟨fun ⟨w, hw⟩ => ⟨e.symm w, ?_⟩, fun ⟨w, hw⟩ => ⟨e w, ?_⟩⟩
      (((hN n hn).2 (e.symm v)).trans (exists_congr fun b => e.eq_symm_apply))
    · exact (map_smul e.symm _ w).symm.trans (congrArg e.symm hw)
    · exact (map_smul e _ w).symm.trans ((congrArg e hw).trans (e.apply_symm_apply v))

/-- **An element of infinite order**: where the relative grading of `s` is by the integers, as when
`c₁(s)` is torsion, `HF⁺` is not a torsion group.  This is where the canonical class matters: on
`S² × S¹` another system of orientations gives a group killed by two. -/
theorem exists_infinite_order_of_isPlusHomology (hb : IsBalanced o s)
    (ht : ∀ D : AnalyticDiagram o, D.gradingIndeterminacy (D.spinGenerators s) = 0)
    {V : ModuleCat ℤ[X]} (h : IsPlusHomology o s V) : ∃ v : V, ∀ n : ℤ, n ≠ 0 → n • v ≠ 0 := by
  obtain ⟨D, or, hc, hP⟩ := h
  obtain ⟨J, ⟨⟨e⟩, hL⟩, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticDiagram.holdsForGenericPath_and hP hc.2.2)
      (hb D hc.1 or))
  obtain ⟨x₀, hx₀⟩ := hc.2.1
  have := AnalyticBridge.finite_generator D
  have hab := DiagramClasses.isCurveFamily_and_crosses D.isDiagram fun _ _ => ⟨rfl, rfl⟩
  have : CompactSpace D.Surface := by
    have hC := D.isDiagram.complexStructure
    refine ⟨hC.isEmbedding.isCompact_iff.2 ?_⟩
    rw [image_univ, hC.range_eq]
    exact (hC.isHeegaardSplitting.isClosed_fst.inter hC.isHeegaardSplitting.isClosed_snd).isCompact
  have hbasis : D.twistedBasis (D.spinGenerators s) x₀ =
      loopTriples D.basepoint (D.spinGenerators s) x₀ := Set.ext fun _ => mem_twistedBasis_iff
  have hloop : ∀ ψ : Cls D.lower D.upper x₀ x₀, D.IsUPowerShift x₀
      (tripleShift (-(shift D.basepoint ψ).1) (shift D.basepoint ψ).2)
        (-(shift D.basepoint ψ).1) := fun ψ => by
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hab.1 hab.2.1 hab.2.2 ψ
    have hn := (hasNormalizedDomain_iff (φ := ψ) (n := -(shift D.basepoint ψ).1)
      (P := (shift D.basepoint ψ).2)).2 (Prod.ext (neg_neg _).symm rfl)
    have h0 : ((D.gradingIndeterminacy (D.spinGenerators s) : ℕ) : ℤ) ∣ _ :=
      RelativeGradingSanity.gradingIndeterminacyModel_dvd hx₀ ψ hμ hn.1
    rw [ht D, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at h0
    exact Or.inr ⟨ψ, _, _, hn, h0 ▸ hμ, rfl⟩
  obtain ⟨b, hb⟩ := (hasDiscCounts hJ).exists_infinite_order hab hJ
    (fun _ hx t => twistedInfinityDifferential_single hJ hx t) (R := D.IsUPowerShift x₀)
    (Or.inl ⟨rfl, funext fun t => Prod.ext rfl (Prod.ext rfl (add_zero _))⟩) hloop
    (hbasis ▸ hL x₀ hx₀)
  exact ⟨e b, fun n hn h0 => hb n hn (e.injective ((map_zsmul e n b).trans
    (h0.trans (map_zero e).symm)))⟩

end Triangle

/-! ### Reduction modulo two -/

section ModTwo

open FloerAnalysis FloerAnalysis.Degeneration FurtherNotions.PlusHomology

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- `HF⁺(Y, s)` is the plus homology of the generators of `s` of a diagram with a system of
orientations in the canonical class. -/
theorem isPlusHomology_iff_plusHomology {V : ModuleCat ℤ[X]} :
    IsPlusHomology o s V ↔ ∃ (D : AnalyticDiagram o) (or : D.Orientations),
      D.IsCanonicalOrientation or s ∧ D.HoldsForGenericPath fun J =>
        Nonempty (plusHomology or J (D.spinGenerators s) ≃ₗ[ℤ[X]] V) :=
  Iff.rfl

variable (o s) in
/-- The disks of index one of a generic path have signs on every diagram that is strongly
admissible for `s`, whatever the system of orientations. -/
def IsSigned : Prop :=
  ∀ D : AnalyticDiagram o, D.IsAdmissibleFor .infinity s → ∀ or : D.Orientations,
    D.HoldsForGenericPath fun J => ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → ∀ O ∈ Orbits D.lower D.upper J φ,
        CoherentOrientation.diskSign or (x := x) (y := y) J φ O = 1 ∨
          CoherentOrientation.diskSign or (x := x) (y := y) J φ O = -1

/-- **Reduction modulo two**: `HF⁺` has a map, compatible with `U`, to the plus homology over the
field with two elements of the generators of `s` of some diagram and a generic path; its kernel is
`2 HF⁺`. -/
theorem exists_reduction_of_isPlusHomology (hb : IsBalanced o s) (hs : IsSigned o s)
    {V : ModuleCat ℤ[X]} (h : IsPlusHomology o s V) :
    ∃ D : AnalyticDiagram o, D.IsAdmissibleFor .infinity s ∧ D.HoldsForGenericPath fun J =>
      ∃ f : V →+ D.homology J .plus (D.spinGenerators s),
        (∀ v, f ((Polynomial.X : ℤ[X]) • v) = (Polynomial.X : (ZMod 2)[X]) • f v) ∧
        ∀ v, f v = 0 ↔ ∃ w, w + w = v := by
  obtain ⟨D, or, hc, hP⟩ := h
  refine ⟨D, hc.1, AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticDiagram.holdsForGenericPath_and hP
      (AnalyticDiagram.holdsForGenericPath_and (hb D hc.1 or) (hs D hc.1 or))) ?_⟩
  rintro J ⟨⟨e⟩, hJ, hsJ⟩
  have := AnalyticBridge.finite_generator D
  have hd := hasDiscCounts hJ
  have hfin : ∀ x y : D.spinGenerators s, {φ : Cls D.lower D.upper x.1 y.1 |
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (Orbits D.lower D.upper J φ).Nonempty}.Finite := fun x y => by
    have := hJ.finite x.1 x.2
    have : Finite (Disc D.lower D.upper J x.1 y.1) := Finite.of_injective
      (fun r => (⟨y.1, r⟩ : Σ y, Disc D.lower D.upper J x.1 y)) sigma_mk_injective
    exact (finite_range fun r : Disc D.lower D.upper J x.1 y.1 => r.1.1).subset
      fun φ ⟨hφ, O, hO⟩ => ⟨⟨⟨φ, hφ⟩, O, hO⟩, rfl⟩
  obtain ⟨f, hX, h0⟩ := exists_plusReduction (G := D.spinGenerators s)
    (c₂ := fun x y n => levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint J (x.1 : D.SymProduct) y.1 n)
    (fun x y n => count_cast_eq_levelCount (hsJ x.1 y.1) (hfin x y) n) (hd.finite hJ)
    (fun x y n hn => hd.eq_zero_of_neg hJ x y hn) fun v => hd.levelDifferential_apply_apply hJ v
  refine ⟨f.comp e.symm.toLinearMap.toAddMonoidHom, fun v => ?_, fun v => ?_⟩
  · exact (congrArg f (map_smul e.symm _ v)).trans (hX _)
  · refine (h0 (e.symm v)).trans ⟨fun ⟨w, hw⟩ => ⟨e w, ?_⟩, fun ⟨w, hw⟩ => ⟨e.symm w, ?_⟩⟩
    · exact (map_add e w w).symm.trans ((congrArg e hw).trans (e.apply_symm_apply v))
    · exact (map_add e.symm w w).symm.trans (congrArg e.symm hw)

/-- On the three-sphere the reduction is onto the total plus group over the field with two
elements: the tower over the integers modulo two is the tower over that field. -/
theorem exists_isPlusHomology_isTotalPlusHomology_sphere :
    ∃ (V : ModuleCat.{0} ℤ[X]) (W : ModuleCat.{0} (ZMod 2)[X]) (f : V →+ W),
      IsPlusHomology (Manifold.sphereOrientation 3) sphereSpin V ∧
      IsTotalPlusHomology (Manifold.sphereOrientation 3) W ∧ Function.Surjective f ∧
      (∀ v, f ((Polynomial.X : ℤ[X]) • v) = (Polynomial.X : (ZMod 2)[X]) • f v) ∧
      ∀ v, f v = 0 ↔ ∃ w, w + w = v := by
  obtain ⟨V, hV, Φ, hΦ⟩ := isPlusHomology_sphere_tower
  obtain ⟨W, hW, ⟨Ψ, hΨ⟩, -⟩ := AnalyticDiagramSanity.isTotalPlusHomology_sphere_tower
  refine ⟨V, W, Ψ.symm.toAddMonoidHom.comp ((mapTwo _).comp Φ.toAddMonoidHom), hV, hW,
    Ψ.symm.surjective.comp (mapTwo_surjective.comp Φ.surjective), fun v => Ψ.injective ?_,
    fun v => ?_⟩
  · refine Finsupp.ext fun i => ?_
    simp [hΦ, hΨ]
  · refine Ψ.symm.map_eq_zero_iff.trans ⟨fun h => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := exists_of_mapTwo_eq_zero h
      exact ⟨Φ.symm w, Φ.injective (by simpa using hw)⟩
    · rintro ⟨w, rfl⟩
      exact Finsupp.ext fun i => by simp [CharTwo.add_self_eq_zero]

end ModTwo

/-! ### The product of the sphere and the circle -/

section SphereCircle

open AnalyticDiagram FloerAnalysis FurtherNotions.PlusHomology
open FurtherTheory.OrientationSystems FurtherTheory.OrientationSystems.SphereCircle
open FurtherNotions.KnotFloer.HandleUnknot (isMaslovIndex_iff)
open SphereCircleFinger (bigons inclusion offCircles)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

variable {z : AngleTorus} (hz : SphereCircleFinger.inclusion z ∈ offCircles)

/-- The triples of the complex at `x₀`, numbered by crossing, level and loops. -/
theorem range_triple {x₀ : (diagram hz).Generator} (ψ : DiskClass (diagram hz) x₀ (source hz)) :
    range (triple hz (shift (diagram hz).basepoint ψ)) = (diagram hz).twistedBasis univ x₀ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨g, i, k⟩, rfl⟩
    obtain ⟨φ, hφ⟩ := (exists_shift_eq_iff ψ g _).2 ⟨k, rfl⟩
    refine ⟨mem_univ _, φ, -(shift (diagram hz).basepoint φ).1,
      hasNormalizedDomain_iff.2 (Eq.symm ?_)⟩
    refine Prod.ext (neg_neg _) ?_
    rw [hφ]
    exact congrArg (· + (k • loopShift hz).2) (zero_add _)
  · rintro ⟨y, i, P⟩ ⟨-, φ, n, h⟩
    replace h := (hasNormalizedDomain_iff.1 h).symm
    obtain ⟨g, rfl⟩ : ∃ g, y = bif g then source hz else target hz := by
      rcases eq_source_or_eq_target hz y with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨k, hk⟩ := (exists_shift_eq_iff ψ g _).1 ⟨φ, rfl⟩
    refine ⟨(g, i + n, k), Prod.ext rfl ?_⟩
    refine (add_assoc _ _ _).trans ((congrArg _ (h.trans hk).symm).trans ?_)
    exact Prod.ext (add_neg_cancel_right i n) (zero_add P)

/-- The maps that act as powers of `U` on the triples at `x₀`. -/
theorem isUPowerShift_iff_smul {x₀ : (diagram hz).Generator}
    {f : (diagram hz).Generator × ℤ × ((diagram hz).Surface → ℤ) →
      (diagram hz).Generator × ℤ × ((diagram hz).Surface → ℤ)} {k : ℤ} :
    (diagram hz).IsUPowerShift x₀ f k ↔ (k = 1 ∧ f = fun t => (t.1, t.2.1 - 1, t.2.2)) ∨
      k = 0 ∧ ∃ m : ℤ, f = fun t => (t.1, t.2 + m • loopShift hz) := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨ψ, n, P, h, hk, rfl⟩
    obtain ⟨m, hm⟩ := exists_shift_eq_smul hz ψ
    have h0 : 2 * k = 0 := ((isMaslovIndex_iff (curves_eq hz).1
      (curves_eq hz).2 x₀.2 x₀.2 ψ _).1 hk).trans (sub_self _)
    refine ⟨by omega, m, funext fun t => ?_⟩
    rw [← hm, hasNormalizedDomain_iff.1 h]
    exact Prod.ext rfl (Prod.ext (sub_eq_add_neg _ _) rfl)
  · rintro ⟨rfl, m, rfl⟩
    obtain ⟨ψ, hψ⟩ := exists_loop_shift_eq_smul hz x₀ m
    refine ⟨ψ, -(shift (diagram hz).basepoint ψ).1, (shift (diagram hz).basepoint ψ).2,
      hasNormalizedDomain_iff.2 (Prod.ext (neg_neg _).symm rfl),
      (isMaslovIndex_iff (curves_eq hz).1
        (curves_eq hz).2 x₀.2 x₀.2 ψ _).2 (sub_self _).symm, funext fun t => ?_⟩
    rw [← hψ]
    exact Prod.ext rfl (Prod.ext (sub_neg_eq_add _ _).symm rfl)

/-- Between other crossings nothing counts. -/
theorem twistedCount_eq_zero {x y : (diagram hz).Generator}
    (h : ¬ (x = source hz ∧ y = target hz)) (J : (diagram hz).StructurePath)
    (w : ∀ x y : (diagram hz).Generator, DiskClass (diagram hz) x y →
      Set C(Metric.closedBall (0 : ℂ) 1, (diagram hz).SymProduct) → ℤ)
    (t u : ℤ × ((diagram hz).Surface → ℤ)) :
    twistedInfinityDifferential.count SymmetricProductSpace.mk (range ∘ (diagram hz).lower)
      (range ∘ (diagram hz).upper) (diagram hz).basepoint J w (x, t) (y, u) = 0 := by
  unfold twistedInfinityDifferential.count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hc => h ?_
  obtain ⟨e, e'⟩ := eq_of_isMaslovIndex (curves_eq hz).1 (curves_eq hz).2 x.2 y.2 (φ := φ)
    ((hc.1.1 1).2 rfl)
  exact ⟨Subtype.ext e, Subtype.ext e'⟩

section Differential

variable {or : (diagram hz).Orientations} {J : (diagram hz).StructurePath} {ε : Bool → ℤˣ}
  (hε : ∀ s, classCount or J (theta hz s) = ε s)
  (h0 : ∀ φ : DiskClass (diagram hz) (source hz) (target hz), (∀ s, φ ≠ theta hz s) →
    classCount or J φ = 0)

include hε h0

/-- From the first crossing to the second the two bigons count, each with its sign. -/
theorem count_source_target (t u : ℤ × ((diagram hz).Surface → ℤ)) :
    twistedInfinityDifferential.count SymmetricProductSpace.mk (range ∘ (diagram hz).lower)
        (range ∘ (diagram hz).upper) (diagram hz).basepoint J
        (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) (source hz, t) (target hz, u) =
      Finsupp.single (t + shift (diagram hz).basepoint (theta hz true)) (ε true : ℤ) u +
        Finsupp.single (t + shift (diagram hz).basepoint (theta hz false)) (ε false : ℤ) u := by
  classical
  obtain ⟨h1, h2, -⟩ := shift_theta hz
  rw [Finsupp.single_apply, Finsupp.single_apply]
  by_cases hlt : t.1 < u.1
  · have hlev : ∀ v : ℤ × ((diagram hz).Surface → ℤ), v.1 ≤ 0 → t + v ≠ u := fun v hv h =>
      hlt.not_ge ((congrArg Prod.fst h).symm.trans_le (add_le_of_nonpos_right hv))
    refine (if_pos hlt).trans ?_
    rw [if_neg (hlev _ (h1.trans_le (neg_nonpos.2 (le_max_right _ _)))),
      if_neg (hlev _ (h2.trans_le (neg_nonpos.2 (le_max_right _ _)))), add_zero]
  refine (if_neg hlt).trans ((finsum_eq_add (a := theta hz true) (b := theta hz false)
    (bigon_true_ne_false (curves_eq hz).1 (curves_eq hz).2) fun φ h1 h2 => ?_).trans
      (congrArg₂ (· + ·) ?_ ?_))
  · refine ite_eq_right_iff.2 fun _ => h0 φ fun s => ?_
    cases s
    exacts [h2, h1]
  all_goals
    rw [← hε]
    refine if_congr ((isCounted_and_carriesDomain_iff (basepoint_mem (D := diagram hz))).trans
      (and_iff_right ?_)) rfl rfl
    exact (isMaslovIndex_bigon (curves_eq hz).1 (curves_eq hz).2 _ 1).2 rfl

/-- **The differential of the complex** is that of two disks from one generator to another that
differ by a periodic class, up to a sign. -/
theorem twistedInfinityDifferential_triple (a : ℤ × ((diagram hz).Surface → ℤ)) (b : TwoGen) :
    (diagram hz).twistedInfinityDifferential or J univ (Finsupp.single (triple hz a b) 1) =
      (ε true : ℤ) • Finsupp.mapDomain (triple hz a)
        (twoDisks (ε true * ε false : ℤˣ) (Finsupp.single b 1)) := by
  classical
  obtain ⟨g, i, k⟩ := b
  refine (twistedInfinityDifferential_model_single _ _ _ _ J _ univ
    (triple hz a (g, i, k))).trans ?_
  cases g
  · refine (finsum_eq_zero_of_forall_eq_zero fun u => ?_).trans ?_
    · refine (congrArg (Finsupp.single u) ((if_pos (mem_univ u.1)).trans
        (twistedCount_eq_zero hz (fun h => source_ne_target hz h.1.symm) J _ _ u.2))).trans
        (Finsupp.single_zero u)
    · simp [twoDisks]
      rfl
  · obtain ⟨h1, h2⟩ := triple_false hz a i k
    have hv : ∀ u : (diagram hz).Generator × ℤ × ((diagram hz).Surface → ℤ),
        twistedInfinityDifferential.count SymmetricProductSpace.mk (range ∘ (diagram hz).lower)
          (range ∘ (diagram hz).upper) (diagram hz).basepoint J
          (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) (triple hz a (true, i, k)) u =
        (Finsupp.single (triple hz a (false, i, k + 1)) (ε true : ℤ) +
          Finsupp.single (triple hz a (false, i, k)) (ε false : ℤ)) u := by
      rintro ⟨y, u⟩
      rw [h1, h2, Finsupp.add_apply]
      rcases eq_source_or_eq_target hz y with rfl | rfl
      · rw [Finsupp.single_eq_of_ne fun h => source_ne_target hz (congrArg Prod.fst h),
          Finsupp.single_eq_of_ne fun h => source_ne_target hz (congrArg Prod.fst h), add_zero]
        exact twistedCount_eq_zero hz (fun h => source_ne_target hz h.2) J _ _ u
      · refine (count_source_target hz hε h0 _ u).trans ?_
        rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
        simp only [Prod.mk.injEq, true_and]
        rfl
    refine (finsum_congr fun u => ?_).trans ((finsum_single_apply
      (Finsupp.single (triple hz a (false, i, k + 1)) (ε true : ℤ) +
        Finsupp.single (triple hz a (false, i, k)) (ε false : ℤ))).trans ?_)
    · exact congrArg (Finsupp.single u) ((if_pos (mem_univ u.1)).trans (hv u))
    · have htwo : ∀ c : ℤ, twoDisks c (Finsupp.single (true, i, k) 1) =
          Finsupp.single (false, i, k + 1) 1 + Finsupp.single (false, i, k) c := fun c => by
        simp [twoDisks]
      rw [htwo, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, smul_add,
        Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, Units.val_mul,
        ← mul_assoc, Int.units_coe_mul_self, one_mul]

end Differential

/-- **The condition by the signs of the bigons**: it holds exactly when they are opposite. -/
theorem hasLaurentHomology_iff {or : (diagram hz).Orientations} {J : (diagram hz).StructurePath}
    {r : ℤˣ} (h : HasBigonSigns hz or J r) (x₀ : (diagram hz).Generator) :
    HasLaurentHomology ((diagram hz).twistedInfinityDifferential or J univ)
      ((diagram hz).twistedBasis univ x₀) ((diagram hz).IsUPowerShift x₀) ↔ r = -1 := by
  obtain ⟨ε, rfl, hε, h0⟩ := h
  obtain ⟨ψ⟩ := (nonempty_generator_and_diskClass hz).2 x₀ (source hz)
  refine (hasLaurentHomology_iff_of_injective (triple_injective hz _) (range_triple hz ψ)
    (ε true) (twistedInfinityDifferential_triple hz hε h0 _) (R' := twoShift)
      (fun f k hf => ?_) fun f k hf => ?_).trans ?_
  · rcases (isUPowerShift_iff_smul hz).1 hf with ⟨rfl, rfl⟩ | ⟨rfl, m, rfl⟩
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩, (comp_triple hz _ 0).1⟩
    · exact ⟨_, Or.inr ⟨rfl, m, rfl⟩, (comp_triple hz _ m).2⟩
  · rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, m, rfl⟩
    · exact ⟨_, (isUPowerShift_iff_smul hz).2 (Or.inl ⟨rfl, rfl⟩), (comp_triple hz _ 0).1⟩
    · exact ⟨_, (isUPowerShift_iff_smul hz).2 (Or.inr ⟨rfl, m, rfl⟩), (comp_triple hz _ m).2⟩
  · rcases Int.units_eq_one_or (ε true * ε false) with e | e <;> rw [e]
    · exact iff_of_false not_hasLaurentHomology_twoDisks (by decide)
    · exact iff_of_true hasLaurentHomology_twoDisks rfl

/-- **Canonical systems by the signs of the bigons**: for the structure of the two crossings a
system is canonical exactly when a generic path has disks of opposite signs in the two bigons. -/
theorem isCanonicalOrientation_iff {or : (diagram hz).Orientations} {r : ℤˣ}
    (h : (diagram hz).HoldsForGenericPath fun J => HasBigonSigns hz or J r)
    {s : Manifold.VectorFieldClass (𝓡 3) _} (hs : (diagram hz).spinGenerators s = univ) :
    (diagram hz).IsCanonicalOrientation or s ↔ r = -1 := by
  constructor
  · rintro ⟨-, -, hc⟩
    rw [hs] at hc
    obtain ⟨J, h1, h2⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (holdsForGenericPath_and h hc)
    exact (hasLaurentHomology_iff hz h1 (source hz)).1 (h2 _ (mem_univ _))
  · rintro rfl
    have hx : source hz ∈ (diagram hz).spinGenerators s := hs.ge (mem_univ _)
    refine ⟨isAdmissibleFor_infinity hz hx, ⟨_, hx⟩, ?_⟩
    rw [hs]
    exact holdsForGenericPath_mono h fun J hJ x₀ _ => (hasLaurentHomology_iff hz hJ x₀).2 rfl

/-- The counts of the diagram: each bigon counts with its sign at its multiplicity, which is one for
the bigon that has the basepoint and zero for the other. -/
theorem exists_count_eq {or : (diagram hz).Orientations} {J : (diagram hz).StructurePath} {r : ℤˣ}
    (h : HasBigonSigns hz or J r) : ∃ ε : Bool → ℤˣ, ε true * ε false = r ∧
      ∀ (x y : (diagram hz).Generator) n, AnalyticDiagram.integralHomology.count
        SymmetricProductSpace.mk (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper)
        (diagram hz).basepoint J x.1 y.1
        (fun φ O => CoherentOrientation.diskSign or (x := x) (y := y) J φ O) n =
          open Classical in if x = source hz ∧ y = target hz then
            (if n = max (bigons (inclusion z)) 0 then (ε true : ℤ) else 0) +
              (if n = max (-bigons (inclusion z)) 0 then (ε false : ℤ) else 0) else 0 := by
  classical
  obtain ⟨ε, hr, hε, h0⟩ := h
  refine ⟨ε, hr, fun x y n => ?_⟩
  by_cases hxy : x = source hz ∧ y = target hz
  · obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨h1, h2⟩ := isCounted_iff (curves_eq hz).1 (curves_eq hz).2
      (basepoint_mem (D := diagram hz)) n
    rw [if_pos ⟨rfl, rfl⟩]
    unfold AnalyticDiagram.integralHomology.count
    by_cases hn : n < 0
    · rw [if_pos hn, if_neg (hn.trans_le (le_max_right _ _)).ne,
        if_neg (hn.trans_le (le_max_right _ _)).ne, add_zero]
    rw [if_neg hn]
    refine (finsum_eq_add (a := theta hz true) (b := theta hz false)
      (bigon_true_ne_false (curves_eq hz).1 (curves_eq hz).2) fun φ h1 h2 =>
        ite_eq_right_iff.2 fun _ => h0 φ fun s => by cases s; exacts [h2, h1]).trans ?_
    exact congrArg₂ (· + ·) (if_congr h1 (hε true) rfl) (if_congr h2 (hε false) rfl)
  · exact (count_eq_zero hz hxy J _ n).trans (if_neg hxy).symm

section Outside

variable (hb : bigons (inclusion z) = 0)

include hb

/-- With the basepoint outside the bigons and opposite signs nothing is counted. -/
theorem count_eq_zero_of_neg {or : (diagram hz).Orientations} {J : (diagram hz).StructurePath}
    (h : HasBigonSigns hz or J (-1)) (x y : (diagram hz).Generator) (n : ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ (diagram hz).lower)
      (range ∘ (diagram hz).upper) (diagram hz).basepoint J x.1 y.1
      (fun φ O => CoherentOrientation.diskSign or (x := x) (y := y) J φ O) n = 0 := by
  classical
  obtain ⟨ε, hr, hc⟩ := exists_count_eq hz h
  refine (hc x y n).trans (ite_eq_right_iff.2 fun _ => ?_)
  rcases Int.units_eq_one_or (ε true) with e | e <;>
    rcases Int.units_eq_one_or (ε false) with e' | e' <;> simp [e, e', hb] at hr ⊢ <;>
      split_ifs <;> rfl

/-- Value (`S² × S¹`): in the structure of the two crossings `HF⁺` over the integers is a sum of two
towers, free on two generators and the levels `i ≥ 0`, `U` carrying the level `i + 1` to `i`. -/
theorem isPlusHomology_towers {s : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space}
    (hs : (diagram hz).spinGenerators s = univ) :
    ∃ V : ModuleCat.{0} ℤ[X], IsPlusHomology SphereCircleModel.orientation s V ∧
      ∃ Φ : V ≃+ (Fin 2 × Flavour.plus.levels →₀ ℤ), ∀ v b (i : Flavour.plus.levels),
        Φ ((Polynomial.X : ℤ[X]) • v) (b, i) =
          Φ v (b, ⟨(i : ℤ) + 1, show (0 : ℤ) ≤ i + 1 by have : (0 : ℤ) ≤ i := i.2; omega⟩) := by
  classical
  obtain ⟨or, hor⟩ := exists_orientations hz (-1)
  let G := ↥(univ : Set (diagram hz).Generator)
  let e : Fin 2 ≃ G := (Equiv.ofBijective _ (FurtherNotions.KnotFloer.HandleUnknot.bijective_crossings
    hz)).trans (Equiv.Set.univ _).symm
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_of_eq_zero (L := Flavour.plus.levels)
    (c := fun (_ _ : G) (_ : ℤ) => (0 : ℤ)) fun _ _ _ => rfl
  have key : ∀ c : G → G → ℤ → ℤ, (∀ x y n, c x y n = 0) →
      Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[ℤ[X]]
        levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ℤ)) Flavour.plus.levels) := fun c hc => by
    obtain rfl : c = fun _ _ _ => 0 := funext fun x => funext fun y => funext fun n => hc x y n
    exact ⟨LinearEquiv.refl _ _⟩
  refine ⟨levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ℤ)) Flavour.plus.levels,
    ⟨diagram hz, or, (isCanonicalOrientation_iff hz hor hs).2 rfl,
      AnalyticDiagram.holdsForGenericPath_mono hor fun J hJ => ?_⟩,
    Φ.trans (Finsupp.domCongr (e.symm.prodCongr (Equiv.refl _))), fun v b i =>
      (hΦ v (e b) i).trans (dif_pos _)⟩
  rw [hs]
  exact key _ fun x y n => count_eq_zero_of_neg hz hb hJ x.1 y.1 n

/-- With equal signs, as for the other class of systems, the same complex has a group killed by
two. -/
theorem add_self_eq_zero_of_one {or : (diagram hz).Orientations} {J : (diagram hz).StructurePath}
    (h : HasBigonSigns hz or J 1)
    (v : (diagram hz).integralHomology or J Flavour.plus univ) : v + v = 0 := by
  classical
  obtain ⟨ε, hr, hc⟩ := exists_count_eq hz h
  simp only [hb, neg_zero, max_self, ← ite_add_zero, ← ite_and, and_assoc] at hc
  let G := ↥(univ : Set (diagram hz).Generator)
  have key : ∀ c : G → G → ℤ → ℤ, (∀ (x y : G) n, c x y n =
      if x.1 = source hz ∧ y.1 = target hz ∧ n = 0 then (ε true + ε false : ℤ) else 0) →
      ∀ v : levelHomology c Flavour.plus.levels, v + v = 0 := fun c hc v => by
    have hne : ∀ u v n, c u v n ≠ 0 → u = ⟨source hz, trivial⟩ ∧ v = ⟨target hz, trivial⟩ ∧ n = 0 :=
      fun u v n h => by
        rw [hc] at h
        obtain ⟨h1, h2, h3⟩ := (ite_ne_right_iff.1 h).1
        exact ⟨Subtype.ext h1, Subtype.ext h2, h3⟩
    have h0 : c ⟨source hz, trivial⟩ ⟨target hz, trivial⟩ 0 = ε true + ε false :=
      (hc _ _ _).trans (if_pos ⟨rfl, rfl, rfl⟩)
    have h2 : (ε true + ε false : ℤ) = 2 ∨ (ε true + ε false : ℤ) = -2 := by
      rcases Int.units_eq_one_or (ε true) with e | e <;>
        rcases Int.units_eq_one_or (ε false) with e' | e' <;> simp [e, e'] at hr ⊢
    have hv := smul_eq_zero_of_arrow
      (fun h => source_ne_target hz (congrArg Subtype.val h))
      (fun u => (eq_source_or_eq_target hz u.1).imp (fun h => Subtype.ext h)
        fun h => Subtype.ext h) hne (by rw [h0]; omega) v
    rw [h0] at hv
    rcases h2 with h2 | h2 <;> rw [h2] at hv
    · rwa [two_smul] at hv
    · rwa [neg_smul, two_smul, neg_eq_zero] at hv
  exact key _ (fun x y n => hc x.1 y.1 n) v

end Outside

/-- **`HF⁺` of `S² × S¹`** over the integers is a sum of two towers in a structure with torsion
first Chern class.  On the same diagram another system of orientations is not canonical, and its
complex has a group killed by two. -/
theorem isPlusHomology_sphereCircle :
    ∃ s : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space,
      HasTorsionChernClass SphereCircleModel.orientation s ∧
      (∃ V : ModuleCat.{0} ℤ[X], IsPlusHomology SphereCircleModel.orientation s V ∧
        ∃ Φ : V ≃+ (Fin 2 × Flavour.plus.levels →₀ ℤ), ∀ v b (i : Flavour.plus.levels),
          Φ ((Polynomial.X : ℤ[X]) • v) (b, i) =
            Φ v (b, ⟨(i : ℤ) + 1, show (0 : ℤ) ≤ i + 1 by have : (0 : ℤ) ≤ i := i.2; omega⟩)) ∧
      ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (or or' : D.Orientations),
        D.IsCanonicalOrientation or s ∧ ¬ D.IsCanonicalOrientation or' s ∧
          D.HoldsForGenericPath fun J =>
            ∀ v : D.integralHomology or' J .plus (D.spinGenerators s), v + v = 0 := by
  have hz := SphereCircleFinger.inclusion_torusBasepoint_mem
  have hb : bigons (inclusion SphereCircleFinger.torusBasepoint) = 0 := by
    rw [SphereCircleFinger.inclusion_torusBasepoint, SphereCircleFinger.bigons_outerPoint.2]
  obtain ⟨s, hs, -⟩ := exists_isAdmissibleFor_infinity hz
  obtain ⟨or, h⟩ := exists_orientations hz (-1)
  obtain ⟨or', h'⟩ := exists_orientations hz 1
  refine ⟨s, (hasTorsionChernClass_iff hz (hs.ge (mem_univ (source hz)))).2 hb,
    isPlusHomology_towers hz hb hs, diagram hz, or, or',
    (isCanonicalOrientation_iff hz h hs).2 rfl,
    fun hc => absurd ((isCanonicalOrientation_iff hz h' hs).1 hc) (by decide), ?_⟩
  rw [hs]
  exact holdsForGenericPath_mono h' fun J hJ v => add_self_eq_zero_of_one hz hb hJ v

/-- **One system of `S² × S¹` is canonical and another is not**, on one diagram and for one
structure. -/
theorem exists_isCanonicalOrientation_and_not :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (s : Manifold.VectorFieldClass (𝓡 3) _)
      (or or' : D.Orientations),
        D.IsCanonicalOrientation or s ∧ ¬ D.IsCanonicalOrientation or' s := by
  obtain ⟨s, -, -, D, or, or', h, h', -⟩ := isPlusHomology_sphereCircle
  exact ⟨D, s, or, or', h, h'⟩

/-- **With the basepoint in a bigon `HF⁺` is zero**: the differential of `CF⁺` is a sign and a sign
times `U`. -/
theorem isPlusHomology_punit {s : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space}
    (hs : (diagram hz).spinGenerators s = univ) (hb : bigons (inclusion z) ≠ 0) :
    IsPlusHomology SphereCircleModel.orientation s (ModuleCat.of ℤ[X] PUnit) := by
  classical
  obtain ⟨or, h⟩ := exists_orientations hz (-1)
  refine ⟨diagram hz, or, (isCanonicalOrientation_iff hz h hs).2 rfl,
    AnalyticDiagram.holdsForGenericPath_mono h fun J hJ => ?_⟩
  obtain ⟨ε, -, hc⟩ := exists_count_eq hz hJ
  rw [hs]
  have : Subsingleton ((diagram hz).integralHomology or J .plus univ) := by
    refine subsingleton_plus_of_arrow (y := ⟨target hz, trivial⟩)
      (x := (⟨source hz, trivial⟩ : ↥(univ : Set (diagram hz).Generator)))
      (fun h => source_ne_target hz (congrArg Subtype.val h))
      (fun u => (eq_source_or_eq_target hz u.1).imp Subtype.ext Subtype.ext) (fun u v n h => ?_) ?_
    · have huv : u.1 = source hz ∧ v.1 = target hz := by
        by_contra huv
        exact h ((hc u.1 v.1 n).trans (if_neg huv))
      refine ⟨Subtype.ext huv.1, Subtype.ext huv.2, not_lt.1 fun hn => h ?_⟩
      refine (hc u.1 v.1 n).trans ((if_pos huv).trans ?_)
      rw [if_neg (hn.trans_le (le_max_right _ _)).ne, if_neg (hn.trans_le (le_max_right _ _)).ne,
        add_zero]
    · refine ((hc (source hz) (target hz) 0).trans (if_pos ⟨rfl, rfl⟩)).symm ▸ ?_
      rcases hb.lt_or_gt with hb | hb
      · rw [if_pos (max_eq_right hb.le).symm, if_neg (by omega), add_zero]
        exact (ε true).isUnit
      · rw [if_neg (by omega), if_pos (by omega), zero_add]
        exact (ε false).isUnit
  exact ⟨⟨0, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩⟩

/-- **`HF⁺` of `S² × S¹` in a structure that is not torsion**: it is zero for one of them. -/
theorem exists_isPlusHomology_punit :
    ∃ s : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space,
      ¬ HasTorsionChernClass SphereCircleModel.orientation s ∧
        IsPlusHomology SphereCircleModel.orientation s (ModuleCat.of ℤ[X] PUnit) := by
  have hz := SphereCircleFinger.inclusion_bigonBasepoint_mem
  have hb : bigons (inclusion SphereCircleFinger.bigonBasepoint) ≠ 0 := by
    rw [SphereCircleFinger.inclusion_bigonBasepoint, SphereCircleFinger.bigons_bigonPoint.2]
    decide
  obtain ⟨s, hs, -⟩ := exists_isAdmissibleFor_infinity hz
  exact ⟨s, fun h => hb ((hasTorsionChernClass_iff hz (hs.ge (mem_univ (source hz)))).1 h),
    isPlusHomology_punit hz hs hb⟩

end SphereCircle

end PlusHomologySanity

end HeegaardFloer

end
