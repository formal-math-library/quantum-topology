/-
Framings of linear maps on a space that is the union of spaces of faster decaying functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SmallerPaths

/-!
# Borders on a union of spaces

The functions that decay exponentially are the union of the spaces of functions that decay at a
given rate, each of which lies in a Banach space.  If a family of maps is realised there by
operators between Banach spaces, its framings on the union are those on the parts, with the same
signs.

## Main definitions

* `FarFloer.Taubes.IsScale U W`: the space `U` is the union of the spaces embedded by `W`.
* `FarFloer.Taubes.RealisesScale U W Q₀ I D L`: operators realise the maps on all these spaces.

## Main results

* `FarFloer.Taubes.RealisesScale.isFraming`: framings on a part are framings on the union.
* `FarFloer.Taubes.RealisesScale.exists_isContinuousFraming`: they frame near maps, continuously.
* `FarFloer.Taubes.RealisesScale.transportSign`: transport on a part is transport on the union.
-/

open Filter Set Topology
open FarTopology.InstantonClosed (IsContinuousFraming)
open FurtherProofs.InstantonKnot
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarFloer.Taubes

variable {X E F Λ : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X} {V : ℕ → Submodule ℝ X}
  {W : ∀ n, WeakSpaces (V n) E F}

variable (U W) in
/-- The space `U` is the union of the growing spaces `V n`, the first of which is dense in all. -/
structure IsScale : Prop where
  monotone : Monotone V
  le (n : ℕ) : V n ≤ U
  exists_mem {u : X} : u ∈ U → ∃ n, u ∈ V n
  denseRange (n : ℕ) : DenseRange fun u : V 0 => (W n).value ⟨u, monotone n.zero_le u.2⟩

namespace IsScale

variable (h : IsScale U W)
include h

/-- Finitely many elements lie in one of the spaces. -/
theorem exists_forall_mem {ι : Type*} [Finite ι] {u : ι → X} (hu : ∀ i, u i ∈ U) :
    ∃ n, ∀ m ≥ n, ∀ i, u i ∈ V m := by
  choose k hk using fun i => h.exists_mem (hu i)
  obtain ⟨n, hn⟩ := (finite_range k).bddAbove
  exact ⟨n, fun m hm i => h.monotone ((hn ⟨i, rfl⟩).trans hm) (hk i)⟩

theorem denseRange_of_le {m n : ℕ} (hmn : m ≤ n) :
    DenseRange fun u : V m => (W n).value ⟨u, h.monotone hmn u.2⟩ :=
  (h.denseRange n).mono (by
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨u, h.monotone m.zero_le u.2⟩, rfl⟩)

/-- A map that is linear on the parts is linear on the union. -/
theorem isLinearMap {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {D : X → Y}
    (hD : ∀ n, IsLinearMap ℝ fun u : V n => D u) : IsLinearMap ℝ fun u : U => D u where
  map_add u v := by
    obtain ⟨n, hn⟩ := h.exists_forall_mem (u := ![(u : X), v]) fun i => by
      fin_cases i
      exacts [u.2, v.2]
    exact (hD n).map_add ⟨u, hn n le_rfl 0⟩ ⟨v, hn n le_rfl 1⟩
  map_smul c u := by
    obtain ⟨n, hn⟩ := h.exists_mem u.2
    exact (hD n).map_smul c ⟨u, hn⟩

end IsScale

variable (U W) in
/-- The operators `L n t` realise the maps `D t` on all the spaces, and the solutions lie in the
space of the right-hand side. -/
structure RealisesScale [TopologicalSpace Λ] (Q₀ : Set (X → ℝ)) (I : Set Λ) (D : Λ → X → X)
    (L : ℕ → Λ → E →L[ℝ] F) : Prop extends IsScale U W where
  gains (n : ℕ) {t : Λ} : t ∈ I → Gains U (V n) (D t)
  realisesFamily (n : ℕ) : (W n).RealisesFamily Q₀ I D (L n)

namespace RealisesScale

variable [TopologicalSpace Λ] {Q₀ : Set (X → ℝ)} {I : Set Λ} {D : Λ → X → X}
  {L : ℕ → Λ → E →L[ℝ] F} {t : Λ} {f g : Border X X} {n : ℕ}

section

variable (h : RealisesScale U W Q₀ I D L)
include h

theorem isLinearMap (ht : t ∈ I) : IsLinearMap ℝ fun u : U => D t u :=
  h.toIsScale.isLinearMap fun n => ((h.realisesFamily n).realises t ht).isLinearMap

theorem isLinearMap_form {q : X → ℝ} (hq : q ∈ Q₀) : IsLinearMap ℝ fun u : U => q u :=
  h.toIsScale.isLinearMap fun n => (h.realisesFamily n).isLinearMap_form q hq

/-- The gain on a part. -/
theorem gains_of_le {m : ℕ} (ht : t ∈ I) : Gains (V m) (V n) (D t) :=
  fun u hu => h.gains n ht u (h.le m hu)

/-- Framings on a part are framings on the larger parts. -/
theorem isFraming_of_le (ht : t ∈ I) (hf : f.IsFraming (D t) (V n) (V n) Q₀) {m : ℕ}
    (hnm : n ≤ m) : f.IsFraming (D t) (V m) (V m) Q₀ :=
  ((h.realisesFamily m).realises t ht).isFraming_of_le ((h.realisesFamily m).isFredholm t ht)
    (h.gains_of_le ht) (h.monotone hnm) (h.denseRange_of_le hnm)
    (h.realisesFamily m).isLinearMap_form hf

/-- **Framings on a part** are framings on the union. -/
theorem isFraming (ht : t ∈ I) (hf : f.IsFraming (D t) (V n) (V n) Q₀) :
    f.IsFraming (D t) U U Q₀ := by
  have hQ : IsLinearMap ℝ fun u : U => f.Q u :=
    ⟨fun u v => funext fun k => (h.isLinearMap_form (hf.2.1 k)).map_add u v,
      fun c u => funext fun k => (h.isLinearMap_form (hf.2.1 k)).map_smul c u⟩
  refine ⟨fun j => h.le n (hf.1 j), hf.2.1, fun u hu v hv => hQ.map_add ⟨u, hu⟩ ⟨v, hv⟩,
    fun c u hu => hQ.map_smul c ⟨u, hu⟩, fun w hw y => ?_⟩
  obtain ⟨k, hk⟩ := h.exists_mem hw
  have hw' := h.monotone (le_max_right n k) hk
  have hf' := h.isFraming_of_le ht hf (le_max_left n k)
  obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := hf'.2.2.2.2 w hw' y
  refine ⟨x, ⟨h.le _ hx, hx'⟩, fun z hz => hu z ⟨h.gains _ ht _ hz.1 ?_, hz.2⟩⟩
  rw [eq_sub_of_add_eq (congrArg Prod.fst hz.2 : D t z.1 + ∑ j, z.2 j • f.ψ j = w)]
  exact sub_mem hw' (sum_mem fun j _ => Submodule.smul_mem _ _ (hf'.1 j))

/-- **Framings on the union** are framings on the parts that hold their vectors. -/
theorem isFraming_part (ht : t ∈ I) (hf : f.IsFraming (D t) U U Q₀) (hn : ∀ j, f.ψ j ∈ V n) :
    f.IsFraming (D t) (V n) (V n) Q₀ :=
  (h.gains n ht).isFraming (h.le n) hf hn

/-- The solutions on the union are those on the parts. -/
theorem solve_eq (ht : t ∈ I) (hf : f.IsFraming (D t) (V n) (V n) Q₀) {w : X} (hw : w ∈ V n)
    (y : Fin f.n → ℝ) :
    Border.solve (D t) U f.ψ f.Q f.M (w, y) = Border.solve (D t) (V n) f.ψ f.Q f.M (w, y) := by
  obtain ⟨x, hx, -⟩ := hf.2.2.2.2 w hw y
  rw [Border.solve_eq (hf.2.2.2.2 w hw y) hx,
    Border.solve_eq ((h.isFraming ht hf).2.2.2.2 w (h.le n hw) y) ⟨h.le n hx.1, hx.2⟩]

/-- Relative signs on the union are those on the parts. -/
theorem relSign_eq (ht : t ∈ I) (hf : f.IsFraming (D t) (V n) (V n) Q₀)
    (hg : g.IsFraming (D t) (V n) (V n) Q₀) :
    relSign (D t) U U Q₀ f g = relSign (D t) (V n) (V n) Q₀ f g :=
  (relSign_eq_of_le (h.le n) (h.isFraming ht hf) (h.isFraming ht hg) hf hg).symm

/-- **Framings exist.** -/
theorem exists_isFraming (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0) (ht : t ∈ I) :
    ∃ f : Border X X, f.IsFraming (D t) U U Q₀ := by
  obtain ⟨f, hf⟩ := ((h.realisesFamily 0).realises t ht).exists_isFraming
    ((h.realisesFamily 0).isFredholm t ht) (h.realisesFamily 0).isLinearMap_form
    fun u hu => hsep u (h.le 0 hu)
  exact ⟨f, h.isFraming ht hf⟩

variable [CompleteSpace E] [CompleteSpace F]

/-- Borders that frame the maps on a part do so continuously on the union. -/
theorem isContinuousFraming {J : Set Λ} (hJ : J ⊆ I)
    (hf : ∀ t ∈ J, f.IsFraming (D t) (V n) (V n) Q₀) : IsContinuousFraming D U U Q₀ J f := by
  refine ⟨fun t ht => h.isFraming (hJ ht) (hf t ht), fun w hw y => ?_⟩
  obtain ⟨k, hk⟩ := h.exists_mem hw
  have hw' := h.monotone (le_max_right n k) hk
  have hf' : ∀ t ∈ J, f.IsFraming (D t) (V (max n k)) (V (max n k)) Q₀ := fun t ht =>
    h.isFraming_of_le (hJ ht) (hf t ht) (le_max_left n k)
  have key : ∀ t ∈ J, ∃ K ∈ 𝓝[J] t, t ∈ K ∧
      IsContinuousFraming D (V (max n k)) (V (max n k)) Q₀ K f := fun t ht => by
    obtain ⟨K, hK, -, hc, -⟩ :=
      (h.realisesFamily (max n k)).exists_isContinuousFraming (hJ ht) (hf' t ht)
    exact ⟨K, nhdsWithin_mono t hJ hK, mem_of_mem_nhdsWithin (hJ ht) hK, hc⟩
  have hs : EqOn (fun t => Border.solve (D t) U f.ψ f.Q f.M (w, y))
      (fun t => Border.solve (D t) (V (max n k)) f.ψ f.Q f.M (w, y)) J := fun t ht =>
    h.solve_eq (hJ ht) (hf' t ht) hw' y
  refine ⟨ContinuousOn.congr (fun t ht => ?_) fun t ht => congrArg Prod.snd (hs ht), fun q hq =>
    ContinuousOn.congr (fun t ht => ?_) fun t ht => congrArg (fun x => q x.1) (hs ht)⟩ <;>
  obtain ⟨K, hK, htK, hc⟩ := key t ht
  · exact ((hc.2 w hw' y).1 t htK).mono_of_mem_nhdsWithin hK
  · exact ((hc.2 w hw' y).2 q hq t htK).mono_of_mem_nhdsWithin hK

/-- **A framing of one map** frames the near ones, with continuous solutions. -/
theorem exists_isContinuousFraming (ht : t ∈ I) (hf : f.IsFraming (D t) U U Q₀) :
    ∃ J ∈ 𝓝[I] t, J ⊆ I ∧ IsContinuousFraming D U U Q₀ J f := by
  obtain ⟨n, hn⟩ := h.toIsScale.exists_forall_mem hf.1
  obtain ⟨J, hJ, hJI, hc, -⟩ := (h.realisesFamily n).exists_isContinuousFraming ht
    (h.isFraming_part ht hf (hn n le_rfl))
  exact ⟨J, hJ, hJI, h.isContinuousFraming hJI hc.1⟩

end

/-- **Transport on a part** is transport on the union. -/
theorem transportSign [CompleteSpace E] [CompleteSpace F] {D : ℝ → X → X} {L : ℕ → ℝ → E →L[ℝ] F}
    (h : RealisesScale U W Q₀ (Icc 0 1) D L) (hf : f.IsFraming (D 0) (V n) (V n) Q₀)
    (hg : g.IsFraming (D 1) (V n) (V n) Q₀) {s : ℤ}
    (hs : TransportSign D (V n) (V n) Q₀ f g s) : TransportSign D U U Q₀ f g s := by
  obtain ⟨-, N, r, c, h0, h1, hm, hc, -, hs⟩ := hs
  have hr := SingularInstanton.mem_Icc_of_subdivision h0 h1 hm
  have hi (i : Fin (N + 1)) : Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 :=
    Icc_subset_Icc (hr i.castSucc).1 (hr i.succ).2
  have hcont (i : Fin (N + 1)) := h.isContinuousFraming (hi i) (hc i)
  refine ⟨fun t ht => ⟨⟨U, rfl, h.isLinearMap ht⟩, U, rfl⟩, N, r, c, h0, h1, hm,
    fun i => (hcont i).1, fun i => (hcont i).2, ?_⟩
  have hleft (i : Fin (N + 1)) : r i.castSucc ∈ Icc (r i.castSucc) (r i.succ) :=
    left_mem_Icc.2 (hm.monotone i.castSucc_lt_succ.le)
  have hright (i : Fin (N + 1)) : r i.succ ∈ Icc (r i.castSucc) (r i.succ) :=
    right_mem_Icc.2 (hm.monotone i.castSucc_lt_succ.le)
  rw [h.relSign_eq ⟨le_rfl, zero_le_one⟩ hf (hc 0 0 (h0 ▸ hleft 0)),
    h.relSign_eq ⟨zero_le_one, le_rfl⟩ (hc (.last N) 1 (h1 ▸ hright (.last N))) hg,
    Finset.prod_congr rfl fun i _ => h.relSign_eq (hr _)
      (hc i.castSucc _ (i.succ_castSucc ▸ hright _)) (hc i.succ _ (hleft _)), hs]

end RealisesScale

end FarFloer.Taubes
