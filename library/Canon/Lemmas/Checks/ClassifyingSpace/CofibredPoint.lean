import Canon.Lemmas.CobordismLurie.TopologicalEquivariant.CellSection
import Canon.Lemmas.Topology.Cofibred
import Canon.Lemmas.Topology.CWComplex.WellPointed
import Canon.Lemmas.Topology.PrincipalBundle
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# Points of CW complexes are cofibred

A point of a Hausdorff CW complex is the zero set of a continuous function that is one off a given
neighbourhood: the function is built cell by cell, as an equivariant section for the trivial group,
by Tietze's theorem on discs.  With the deformation of a neighbourhood to the point this makes the
inclusion of the point a closed cofibration.

## Main results

* `Checks.ClassifyingSpace.exists_function`: the function.
* `Checks.ClassifyingSpace.cofibred_singleton`: the point is cofibred.
-/

open Metric Set Topology unitInterval

namespace Checks.ClassifyingSpace

/-- A continuous function on a closed part of a disc, with values in `[0, 1]`, extends to the disc
without new zeros. -/
theorem exists_extension_disc {k : ℕ} {T : Set (closedBall (0 : Fin k → ℝ) 1)} (hT : IsClosed T)
    (g : C(T, I)) : ∃ c : C(closedBall (0 : Fin k → ℝ) 1, I),
      (∀ v : T, c v = g v) ∧ ∀ v, c v = 0 → v ∈ T := by
  have : CompactSpace (closedBall (0 : Fin k → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨f, hf, hfg⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
    (⟨fun v => (g v : ℝ), by fun_prop⟩ : C(T, ℝ)) (t := Icc 0 1) (fun v => (g v).2)
    ⟨0, by simp⟩ hT.isClosedEmbedding_subtypeVal
  obtain ⟨δ, hδ, -, -, hδI⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ hT.isCompact
    hT.isGδ isClosed_empty (disjoint_empty T)
  have hmem : ∀ v, 1 - δ v * (1 - f v) ∈ Icc (0 : ℝ) 1 := fun v => by
    have h1 := hf v
    have h2 := hδI v
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, mul_nonneg h2.1 (sub_nonneg.2 h1.2)]
  refine ⟨⟨fun v => ⟨1 - δ v * (1 - f v), hmem v⟩, Continuous.subtype_mk (by fun_prop) _⟩,
    fun v => ?_, fun v hv => ?_⟩
  · have h1 : δ v = 1 := by
      have : v.1 ∈ δ ⁻¹' {1} := hδ ▸ v.2
      exact this
    have h2 : f v = g v := congrFun hfg v
    exact Subtype.ext (by change 1 - δ v * (1 - f v) = _; rw [h1, h2]; ring)
  · have h1 := hf v
    have h2 := hδI v
    have h3 : 1 - δ v * (1 - f v) = 0 := congrArg Subtype.val hv
    rw [hδ]
    change δ v = 1
    nlinarith [h1.1, h1.2, h2.1, h2.2, mul_nonneg h2.1 h1.1]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- A point of a CW complex is the zero set of a continuous function that is one off a given
neighbourhood of the point. -/
theorem exists_function (x₀ : X) {V : Set X} (hV : IsOpen V) (hx : x₀ ∈ V) :
    ∃ u : C(X, I), (∀ x, u x = 0 ↔ x = x₀) ∧ ∀ x ∉ V, u x = 1 := by
  classical
  let W : Type := {w : X × I // (w.2 = 0 ↔ w.1 = x₀) ∧ (w.1 ∉ V → w.2 = 1)}
  let _ : MulAction Unit X :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let _ : MulAction Unit W :=
    { smul := fun _ w => w
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul Unit X := ⟨continuous_snd⟩
  have : ContinuousSMul Unit W := ⟨continuous_snd⟩
  have h : IsPrincipalBundle Unit (id : X → X) := IsQuotientCoveringMap.isPrincipalBundle
    { IsQuotientMap.id with
      continuous_const_smul := fun _ => continuous_id
      apply_eq_iff_mem_orbit := fun {a b} => ⟨fun e => ⟨(), e.symm⟩, fun ⟨_, e⟩ => e.symm⟩
      disjoint := fun _ => ⟨univ, Filter.univ_mem, fun _ _ => rfl⟩ }
  obtain ⟨J, hJ, -⟩ := CobordismLurie.TopEq.exists_equivariant_section h (W := W)
    ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩ (fun _ _ => rfl) fun k p w hw => by
      have hw : ∀ s, (w s).1.1 = p ⟨s.1, sphere_subset_closedBall s.2⟩ := hw
      let S : Set (closedBall (0 : Fin k → ℝ) 1) := {v | v.1 ∈ sphere (0 : Fin k → ℝ) 1}
      have hS : IsClosed S := isClosed_sphere.preimage continuous_subtype_val
      have hA : IsClosed (p ⁻¹' {x₀}) := isClosed_singleton.preimage p.continuous
      have hB : IsClosed (p ⁻¹' Vᶜ) := hV.isClosed_compl.preimage p.continuous
      let g : closedBall (0 : Fin k → ℝ) 1 → I := fun v =>
        if hv : v ∈ S then (w ⟨v.1, hv⟩).1.2 else if p v = x₀ then 0 else 1
      have hgS : ∀ v (hv : v ∈ S), g v = (w ⟨v.1, hv⟩).1.2 := fun v hv => dif_pos hv
      have hgA : ∀ v, p v = x₀ → g v = 0 := fun v hv => by
        by_cases hvS : v ∈ S
        · rw [hgS v hvS]
          exact (w _).2.1.2 ((hw _).trans hv)
        · rw [show g v = _ from dif_neg hvS, if_pos hv]
      have hgB : ∀ v, p v ∉ V → g v = 1 := fun v hv => by
        by_cases hvS : v ∈ S
        · rw [hgS v hvS]
          exact (w _).2.2 fun h => hv (Eq.mp (congrArg (· ∈ V) (hw ⟨v.1, hvS⟩)) h)
        · rw [show g v = _ from dif_neg hvS, if_neg fun h : p v = x₀ => hv (h.symm ▸ hx)]
      let T : Set (closedBall (0 : Fin k → ℝ) 1) := S ∪ (p ⁻¹' {x₀} ∪ p ⁻¹' Vᶜ)
      have hg : ContinuousOn g T := by
        refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed
          (continuousOn_const.congr hgA) (continuousOn_const.congr hgB) hA hB) hS (hA.union hB)
        refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr ?_ fun v =>
          (hgS v.1 v.2).symm)
        exact continuous_snd.comp (continuous_subtype_val.comp (w.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun v => v.2)))
      obtain ⟨c, hc, hc0⟩ := exists_extension_disc (hS.union (hA.union hB))
        ⟨T.domRestrict g, hg.domRestrict⟩
      have hcT : ∀ v ∈ T, c v = g v := fun v hv => hc ⟨v, hv⟩
      have hzero : ∀ v, c v = 0 ↔ p v = x₀ := fun v => by
        refine ⟨fun h => ?_, fun h => (hcT v (Or.inr (Or.inl h))).trans (hgA v h)⟩
        have hvT := hc0 v h
        rw [hcT v hvT] at h
        rcases hvT with hv | hv | hv
        · exact (hw ⟨v.1, hv⟩).symm.trans ((w _).2.1.1 ((hgS v hv).symm.trans h))
        · exact hv
        · exact absurd ((hgB v hv).symm.trans h) one_ne_zero
      refine ⟨⟨fun v => ⟨(p v, c v), hzero v, fun hv => (hcT v (Or.inr (Or.inr hv))).trans
        (hgB v hv)⟩, (p.continuous.prodMk c.continuous).subtype_mk _⟩, fun _ => rfl, fun s => ?_⟩
      exact Subtype.ext (Prod.ext (hw s).symm ((hcT _ (Or.inl s.2)).trans (hgS _ s.2)))
  exact ⟨⟨fun x => (J x).1.2, continuous_snd.comp (continuous_subtype_val.comp J.continuous)⟩,
    fun x => (J x).2.1.trans (by rw [show (J x).1.1 = x from hJ x]),
    fun x hx => (J x).2.2 (by rwa [show (J x).1.1 = x from hJ x])⟩

/-- **Points of CW complexes are cofibred.** The deformation of a neighbourhood to the point runs
the faster the closer it starts. -/
theorem cofibred_singleton (x₀ : X) : Cofibred ({x₀} : Set X) := by
  obtain ⟨V, h, hV, hx, h0, hfix, -, h1⟩ := CWComplex.exists_deformation_to_point x₀
  obtain ⟨u, hu, huV⟩ := exists_function x₀ hV hx
  let k : X × I → X := fun p => h (clampI ((p.2 : ℝ) / u p.1), p.1)
  have hk : Continuous k := by
    refine continuous_iff_continuousAt.2 fun ⟨x, t⟩ => ?_
    by_cases hxx : x = x₀
    · subst hxx
      refine fun N hN => ?_
      have hN' : ∀ s, N ∈ 𝓝 (h (s, x)) := fun s => (hfix s).symm ▸ (hfix _).symm ▸ hN
      have hev : ∀ᶠ y in 𝓝 x, ∀ s ∈ (univ : Set I), h (s, y) ∈ N :=
        isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
          (h.continuous.comp continuous_swap).continuousAt.eventually_mem (hN' s)
      exact (continuousAt_fst.eventually hev).mono fun p hp => hp _ (mem_univ _)
    · have hux : (u x : ℝ) ≠ 0 := fun e => hxx ((hu x).1 (Subtype.ext e))
      refine h.continuous.continuousAt.comp (ContinuousAt.prodMk
        (continuous_clampI.continuousAt.comp (ContinuousAt.div ?_ ?_ hux)) continuousAt_fst)
      · fun_prop
      · fun_prop
  refine ⟨u, ⟨k, hk⟩, fun x => ?_, ?_, hu, fun x t hxt => ?_⟩
  · change h (clampI ((0 : ℝ) / u x), x) = x
    rw [zero_div, clampI_of_nonpos le_rfl, h0]
  · rintro x rfl t
    exact hfix _
  · by_cases hxx : x = x₀
    · subst hxx
      exact hfix _
    · have hux : 0 < (u x : ℝ) := (u x).2.1.lt_of_ne fun e => hxx ((hu x).1 (Subtype.ext e.symm))
      have hxV : x ∈ V := by
        by_contra hxV
        rw [huV x hxV] at hxt
        exact (not_lt.2 t.2.2) hxt
      change h (clampI ((t : ℝ) / u x), x) = x₀
      rw [clampI_of_one_le ((one_le_div hux).2 (le_of_lt hxt)), h1 x hxV]

end Checks.ClassifyingSpace
