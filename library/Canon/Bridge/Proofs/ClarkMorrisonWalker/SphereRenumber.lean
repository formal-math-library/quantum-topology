import Canon.Bridge.Proofs.ClarkMorrisonWalker.IsotopyTracks
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.IsotopyLaws

/-!
# Renumbered ends of isotopies in the sphere

An isotopy in the sphere read between links that differ from its ends only by the numbering of
the components keeps its composition laws, and a track of an isotopy in space whose ends are
numbered in any way is, in the slab, the track of the renumbered isotopy.

## Main definitions

* `Canon.SphereIsotopy.renumber`: the isotopy between renumbered ends.

## Main results

* `Canon.SphereIsotopy.isIsotopic_renumber_trans`, `Canon.SphereIsotopy.isIsotopic_trans_renumber`;
* `Knot.LinkCobordism.IsTrackOf.toSlab_of_curve`;
* `Knot.LinkCobordism.exists_carrier_eq_of_renumbered`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Real Metric

namespace Canon.SphereIsotopy

variable {A A' B B' C C' : SphereLink}

/-- An isotopy between links with the same curves numbered in another way. -/
def renumber (f : SphereIsotopy A B) (p : Fin A'.numComponents ≃ Fin A.numComponents)
    (hp : ∀ i, A'.curve i = A.curve (p i)) (q : Fin B.numComponents ≃ Fin B'.numComponents)
    (hq : ∀ j, B.curve j = B'.curve (q j)) : SphereIsotopy A' B' where
  curve i := f.curve (p i)
  norm_curve i := f.norm_curve (p i)
  smooth i := f.smooth (p i)
  periodic i := f.periodic (p i)
  deriv_ne_zero i := f.deriv_ne_zero (p i)
  eq_imp i j s t t' h := (f.eq_imp _ _ _ _ _ h).imp_left fun e => p.injective e
  start_eq i s hs := by rw [hp i]; exact f.start_eq (p i) s hs
  component := p.trans (f.component.trans q)
  reparam i := f.reparam (p i)
  final_eq i s t hs := by rw [f.final_eq (p i) s t hs, hq]; rfl

/-- Renumbering respects isotopy of isotopies. -/
theorem IsIsotopic.renumber {f g : SphereIsotopy A B} (h : f.IsIsotopic g)
    (p : Fin A'.numComponents ≃ Fin A.numComponents) (hp : ∀ i, A'.curve i = A.curve (p i))
    (q : Fin B.numComponents ≃ Fin B'.numComponents) (hq : ∀ j, B.curve j = B'.curve (q j)) :
    (f.renumber p hp q hq).IsIsotopic (g.renumber p hp q hq) := by
  obtain ⟨F, h0, h1, hc, hs⟩ := h
  exact ⟨fun u => (F u).renumber p hp q hq, by simp [h0], by simp [h1],
    fun u => congrArg (fun e : Fin A.numComponents ≃ Fin B.numComponents => p.trans (e.trans q))
      (hc u), fun i => hs (p i)⟩

/-- A renumbering of the middle link does not show in a composite. -/
theorem isIsotopic_renumber_trans (f : SphereIsotopy A B) (g : SphereIsotopy B C)
    (q : Fin B.numComponents ≃ Fin B'.numComponents) (hq : ∀ j, B.curve j = B'.curve (q j))
    (r : Fin C.numComponents ≃ Fin C'.numComponents) (hr : ∀ j, C.curve j = C'.curve (r j)) :
    ((f.renumber (Equiv.refl _) (fun _ => rfl) q hq).trans
        (g.renumber q.symm (fun j => by rw [hq, Equiv.apply_symm_apply]) r hr)).IsIsotopic
      ((f.trans g).renumber (Equiv.refl _) (fun _ => rfl) r hr) := by
  refine isIsotopic_iff.2 (IsIsotopicIn.of_curve_eq ?_ fun _ _ _ => mem_univ _)
  funext i s t
  simp [renumber, SphereIsotopy.trans]

/-- A renumbering of the last link passes through a composite. -/
theorem isIsotopic_trans_renumber (f : SphereIsotopy A B) (g : SphereIsotopy B C)
    (r : Fin C.numComponents ≃ Fin C'.numComponents) (hr : ∀ j, C.curve j = C'.curve (r j)) :
    ((f.trans g).renumber (Equiv.refl _) (fun _ => rfl) r hr).IsIsotopic
      (f.trans (g.renumber (Equiv.refl _) (fun _ => rfl) r hr)) :=
  isIsotopic_iff.2 (IsIsotopicIn.of_curve_eq rfl fun _ _ _ => mem_univ _)

end Canon.SphereIsotopy

namespace Knot.LinkCobordism

variable {n n₀ n₁ : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀} {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- In the slab a track with ends numbered in any way is the track of every isotopy in the sphere
with the same curves. -/
theorem IsTrackOf.toSlab_of_curve {S : LinkCobordism K K'} {f : Link.Isotopy L L'}
    (h : S.IsTrackOf f)
    (g : Canon.SphereIsotopy K.toPeriodOne.toSphereLink K'.toPeriodOne.toSphereLink)
    (p : Fin n₀ ≃ Fin n) (hg : ∀ i, g.curve i = f.spaceTrackIsotopy.curve (p i)) :
    S.toSlab.IsTrackOf g := by
  intro τ hτ
  refine ⟨(f.toFun τ).toPeriodOne, p, ⟨?_, fun i s => ?_⟩, fun i t => ?_⟩
  · rw [Link.image_toPeriodOne]
    ext x
    exact ⟨fun hx => (h.2 τ x).1 hx.1, fun hx => ⟨(h.2 τ x).2 hx, hτ⟩⟩
  · set y := 2 * π * s with hy
    have hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 := fun i =>
      Link.contMDiff_prod_iff_contDiff.1 (f.contMDiff' i)
    have h0 : ∀ t < 0, ∀ i, ∃ j, ∀ u, f.toFun t i u = K j u := fun t ht i => by
      obtain ⟨ε, hε, he⟩ := f.start'
      obtain ⟨e, hK⟩ := h.1
      exact ⟨e i, fun u => by rw [he t (by linarith), hK]⟩
    obtain ⟨hV, hsm, hinj, hopen, -⟩ := isPositiveChart_traceMap f.toFun hΦ i y
    have hcar : S.carrier = {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (f.toFun p.2).carrier} :=
      Set.ext fun p => h.2 p.2 p.1
    have hφ : IsPositiveChart S.carrier S.coframe (Ioo (y - π) (y + π) ×ˢ univ)
        (fun q : ℝ × ℝ => (f.toFun q.2 i q.1, q.2)) :=
      ⟨hV, hsm, hinj, hcar ▸ hopen,
        fun q _ => wedge_coframe_traceMap_pos_of_relabelled S hΦ h.2 h0 i q⟩
    have hq : (y, τ) ∈ Ioo (y - π) (y + π) ×ˢ (univ : Set ℝ) :=
      ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, mem_univ _⟩
    have hp : (f.toFun τ i y, τ) ∈ S.surface :=
      ⟨(h.2 τ _).2 (mem_iUnion.2 ⟨i, y, rfl⟩), hτ⟩
    refine ⟨(fderiv ℝ (fun p : ℝ × ℝ => f.toFun p.1 i p.2) (τ, y) (1, 0), 1), one_pos, ?_⟩
    refine (S.isPositiveFrame_toSlab_iff hφ hq hp).2
      ⟨(0, 1), (2 * π, 0), (Link.fderiv_traceMap_snd f.toFun (hΦ i) (y, τ)).symm, ?_, ?_⟩
    · have hz : ((2 * π : ℝ), (0 : ℝ)) = (2 * π) • ((1 : ℝ), (0 : ℝ)) := by simp
      rw [hz, map_smul, Link.fderiv_traceMap_fst f.toFun (hΦ i) (y, τ)]
      show (deriv (fun r => f.toFun τ i (2 * π * r)) s, (0 : ℝ)) = _
      rw [Link.deriv_curve_comp_const_mul]
      simp [hy]
    · show (0 : ℝ) * 0 - 1 * (2 * π) < 0
      linarith [pi_pos]
  · rw [hg]
    exact f.spaceTrackIsotopy_curve (p i) τ t

/-- A cobordism is one between the same links with their components numbered in another way. -/
theorem exists_carrier_eq_of_renumbered {m : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (S : LinkCobordism L₀ L₁)
    (e : Fin n ≃ Fin n₀) (he : ∀ i s, L₀ i s = K (e i) s)
    (e' : Fin m ≃ Fin n₁) (he' : ∀ i s, L₁ i s = K' (e' i) s) :
    ∃ S' : LinkCobordism K K', S'.carrier = S.carrier := by
  have hcar : L₀.carrier = K.carrier := by
    ext x
    simp only [Link.mem_carrier, he]
    exact ⟨fun ⟨i, s, hs⟩ => ⟨e i, s, hs⟩, fun ⟨j, s, hs⟩ => ⟨e.symm j, s, by simpa using hs⟩⟩
  have hcar' : L₁.carrier = K'.carrier := by
    ext x
    simp only [Link.mem_carrier, he']
    exact ⟨fun ⟨i, s, hs⟩ => ⟨e' i, s, hs⟩, fun ⟨j, s, hs⟩ => ⟨e'.symm j, s, by simpa using hs⟩⟩
  refine ⟨⟨S.carrier, S.coframe, S.exists_chart', S.isCompact', ?_, ?_⟩, rfl⟩
  · obtain ⟨ε, hε, h⟩ := S.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => hcar ▸ (h t ht).1 x, fun j s => ?_⟩⟩
    have hc := (h t ht).2 (e.symm j) s
    rwa [he, Equiv.apply_symm_apply,
      show L₀ (e.symm j) = K j from funext fun u => by rw [he, Equiv.apply_symm_apply]] at hc
  · obtain ⟨ε, hε, h⟩ := S.top'
    refine ⟨ε, hε, fun t ht => ⟨fun x => hcar' ▸ (h t ht).1 x, fun j s => ?_⟩⟩
    have hc := (h t ht).2 (e'.symm j) s
    rwa [he', Equiv.apply_symm_apply,
      show L₁ (e'.symm j) = K' j from funext fun u => by
        rw [he', Equiv.apply_symm_apply]] at hc

end Knot.LinkCobordism

end
