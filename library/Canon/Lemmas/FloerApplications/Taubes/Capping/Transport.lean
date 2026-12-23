/-
Transport of framings along paths of linear maps, on smaller spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Capping.Framings
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TransportHomotopy

/-!
# Transport on smaller spaces

Let the maps `D t`, `0 ≤ t ≤ 1`, restrict to the maps `D' t` on smaller spaces.  If each map `D t`
has a framing by vectors of the smaller space that frames the near maps continuously, then two such
framings of `D 0` and `D 1` have the same transported sign along both paths.

## Main result

* `FarFloer.Taubes.exists_transportSign_carryBorder`
-/

open FarFloer.Signs (carryBorder)
open FarTopology.InstantonClosed
open Set Topology
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarFloer.Taubes

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T'] {F : U' →ₗ[ℝ] U}
  {G : T' →ₗ[ℝ] T} {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {U0 : Submodule ℝ U}
  {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {b c : Border U T} {e : T → T'}

/-- The solutions of the extended equations. -/
private theorem solve_eq {D' : U' → T'} {D : U → T} (h : IsRestriction F G D' D U0' T0' U0 T0)
    (hb : b.IsFraming D U0 T0 Q0) (he : ∀ j, e (b.ψ j) ∈ T0' ∧ G (e (b.ψ j)) = b.ψ j) {w : T'}
    (hw : w ∈ T0') (y : Fin b.n → ℝ) {x : U' × (Fin b.m → ℝ)}
    (hx : Border.solve D' U0' (carryBorder e F b).ψ (carryBorder e F b).Q (carryBorder e F b).M
      (w, y) = x) : Border.solve D U0 b.ψ b.Q b.M (G w, y) = (F x.1, x.2) := by
  obtain ⟨h1, h2⟩ := Border.solve_spec ((h.isFraming_transport hb he).2.2.2.2 w hw y).exists
  rw [hx] at h1 h2
  refine Border.solve_eq (hb.2.2.2.2 (G w) (h.mapsTo' hw) y) ⟨h.mapsTo h1, Prod.ext ?_ ?_⟩
  · have h3 : D' x.1 + ∑ j, x.2 j • e (b.ψ j) = w := congrArg Prod.fst h2
    refine Eq.trans ?_ (congrArg G h3)
    simp only [Border.extend, map_add, map_sum, map_smul, h.comm h1, (he _).2]
  · exact (congrArg Prod.snd h2 :)

/-- Framings that depend continuously on a parameter. -/
private theorem isContinuousFraming {D' : ℝ → U' → T'} {D : ℝ → U → T} {S : Set ℝ}
    (h : ∀ t ∈ S, IsRestriction F G (D' t) (D t) U0' T0' U0 T0)
    (he : ∀ j, e (b.ψ j) ∈ T0' ∧ G (e (b.ψ j)) = b.ψ j) (hb : IsContinuousFraming D U0 T0 Q0 S b) :
    IsContinuousFraming D' U0' T0' ((fun q u => q (F u)) '' Q0) S (carryBorder e F b) := by
  refine ⟨fun t ht => (h t ht).isFraming_transport (hb.1 t ht) he, fun w hw y => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨continuousOn_empty _, fun _ _ => continuousOn_empty _⟩
  have h1 (t) (ht : t ∈ S) := solve_eq (h t ht) (hb.1 t ht) he hw y rfl
  obtain ⟨h2, h3⟩ := hb.2 (G w) ((h t₀ ht₀).mapsTo' hw) y
  refine ⟨h2.congr fun t ht => congrArg Prod.snd (h1 t ht).symm, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (h3 q hq).congr fun t ht => congrArg (fun x => q x.1) (h1 t ht).symm

/-- **Transport on the smaller spaces** has the same sign, if near each parameter one framing with
vectors from the smaller space depends continuously on the parameter. -/
theorem exists_transportSign_carryBorder {D' : ℝ → U' → T'} {D : ℝ → U → T}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (hD' : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0' => D' t u)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsRestriction F G (D' t) (D t) U0' T0' U0 T0)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ g : Border U T,
      (∀ j, e (g.ψ j) ∈ T0' ∧ G (e (g.ψ j)) = g.ψ j) ∧
        ∃ S ∈ 𝓝[Icc (0 : ℝ) 1] t, IsContinuousFraming D U0 T0 Q0 S g)
    (hb : b.IsFraming (D 0) U0 T0 Q0) (hbe : ∀ j, e (b.ψ j) ∈ T0' ∧ G (e (b.ψ j)) = b.ψ j)
    (hc : c.IsFraming (D 1) U0 T0 Q0) (hce : ∀ j, e (c.ψ j) ∈ T0' ∧ G (e (c.ψ j)) = c.ψ j) :
    ∃ s, IsUnit s ∧ TransportSign D U0 T0 Q0 b c s ∧
      TransportSign D' U0' T0' ((fun q u => q (F u)) '' Q0) (carryBorder e F b)
        (carryBorder e F c) s := by
  choose g hge S hS hg using hloc
  choose W hW using fun t ht => mem_nhdsWithin.1 (hS t ht)
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun t : Icc (0 : ℝ) 1 => W t t.2) (fun t => (hW t t.2).1) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, (hW x hx).2.1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  obtain ⟨h0, h1, hmono, hmem⟩ := gridPoint_spec N
  choose i hi using fun k : Fin (N + 1) => hcov (gridPoint N k.castSucc) (hmem _)
  have hle (k : Fin (N + 1)) : gridPoint N k.castSucc ≤ gridPoint N k.succ :=
    hmono.monotone (Fin.castSucc_le_succ k)
  have hsub (k : Fin (N + 1)) : Icc (gridPoint N k.castSucc) (gridPoint N k.succ) ⊆ Icc 0 1 :=
    Icc_subset_Icc (hmem _).1 (hmem _).2
  have hf (k : Fin (N + 1)) : IsContinuousFraming D U0 T0 Q0
      (Icc (gridPoint N k.castSucc) (gridPoint N k.succ)) (g (i k) (i k).2) := by
    refine (hg _ _).comp continuousOn_id fun x hx => (hW _ _).2.2 ⟨hi k ?_, hsub k hx⟩
    have h2 : gridPoint N k.succ - gridPoint N k.castSucc < δ := by
      have h3 := (div_lt_iff₀ hδ).1 hN
      rw [gridPoint, gridPoint, ← sub_div, div_lt_iff₀ (by positivity)]
      simp
      linarith
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]
    exact (sub_le_sub_right hx.2 _).trans_lt h2
  have h2 := transportSign_chainSign hD hf hb hc
  have h3 := transportSign_chainSign hD' (fun k => isContinuousFraming
    (fun t ht => h t (hsub k ht)) (hge _ _) (hf k))
      ((h 0 ⟨le_rfl, zero_le_one⟩).isFraming_transport hb hbe)
        ((h 1 ⟨zero_le_one, le_rfl⟩).isFraming_transport hc hce)
  refine ⟨_, h2.2, h2.1, (congrArg (TransportSign D' U0' T0' _ _ _) ?_).mp h3.1⟩
  have e0 : (0 : ℝ) ∈ Icc (gridPoint N (0 : Fin (N + 1)).castSucc) (gridPoint N (Fin.succ 0)) :=
    ⟨h0.le, (hmem _).1⟩
  have e1 : (1 : ℝ) ∈ Icc (gridPoint N (Fin.last N).castSucc) (gridPoint N (Fin.last N).succ) :=
    ⟨(hmem _).2, h1.ge⟩
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k _ => ?_)) ?_
  · exact (h 0 (hsub _ e0)).relSign_transport hb hbe ((hf 0).1 0 e0) (hge _ _)
  · exact (h _ (hmem _)).relSign_transport ((hf _).1 _ (right_mem_Icc.2 (hle k.castSucc)))
      (hge _ _) ((hf _).1 _ (left_mem_Icc.2 (hle k.succ))) (hge _ _)
  · exact (h 1 (hsub _ e1)).relSign_transport ((hf _).1 1 e1) (hge _ _) hc hce

end FarFloer.Taubes
