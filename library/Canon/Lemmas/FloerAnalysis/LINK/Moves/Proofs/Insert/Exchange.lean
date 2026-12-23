/-
One family of a diagram with one more pair exchanged on the surface of the first.
-/
import Canon.Lemmas.FloerAnalysis.BP.FamilyMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Pushed
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Exchange

/-!
# Exchanges read on the surface of the first diagram

In a diagram with one more pair read on the surface of the first, the family of one side is
exchanged for a pointed family there which is null on that side, along axes which miss both.

## Main results

* `FloerAnalysis.Link.LinkPointed.CanReach.exchange_lower`,
  `FloerAnalysis.Link.LinkPointed.CanReach.exchange_upper`: exchanges of one family.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

namespace LinkPointed

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {comp : Fin k → Fin r} {L : Knot.Link (𝓡 3) M.carrier r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier} {c : Fin r} {W Z : Fin (k + 1) → P.D.Surface}
  {A B : Set P.D.Surface}

/-- The pointed family `a` on the surface of `P` pulled back to a diagram which reads there with
basepoints `W`. -/
private theorem IsReadAs.pullback {Q : LinkPointed (k + 1)} {L' : Knot.Link (𝓡 3) M.carrier r}
    {g : Q.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface}
    (h : P.IsReadAs comp L U e c W Z A B Q L' g) {a : Fin (P.D.d + 1) → Circle → P.D.Surface}
    (ha : INV.IsPointedFamily W a) :
    INV.IsPointedFamily Q.D.w (fun i => g.symm ∘ a (finCongr h.d_eq i)) ∧
      (⋃ i, range (g.symm ∘ a (finCongr h.d_eq i))) = g.symm '' ⋃ i, range (a i) := by
  have hW : g.symm '' range W = range Q.D.w := by
    rw [← Q.range_w, ← range_comp]
    exact congrArg range (funext fun i => by simp [← h.w_eq i])
  refine ⟨isPointedFamily_transport ha g.symm _ Q.D.w_injective hW, ?_⟩
  simp only [range_comp, image_iUnion]
  exact (finCongr h.d_eq).surjective.iUnion_comp fun i => g.symm '' range (a i)

/-- **An exchange of the lower circles** for a pointed family null in the side, along axes which
miss both: afterwards they miss any closed set off that family. -/
theorem CanReach.exchange_lower (h : P.CanReach comp L U e c W Z A B)
    {a : Fin (P.D.d + 1) → Circle → P.D.Surface} (ha : INV.IsPointedFamily W a)
    (hz : ∀ i, Z i ∉ ⋃ j, range (a j))
    (hnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a j u))
    {ξ : Fin (k + 1) → ℂ → P.D.Surface} (hξ : IsAxes Z W (⋃ j, range (a j)) ξ)
    (hξA : axisSet ξ ⊆ A) {A' : Set P.D.Surface} (hA' : IsClosed A')
    (hAa : Disjoint A' (⋃ j, range (a j))) : P.CanReach comp L U e c W Z A' B := by
  obtain ⟨Q, L', g, h⟩ := h
  obtain ⟨hb, hbU⟩ := h.pullback ha
  have hdet := BP.det_mfderiv_symm_pos g h.det_pos
  have hends : g.symm ∘ W = Q.w ∧ g.symm ∘ Z = Q.z :=
    ⟨funext fun i => by simp [← h.w_eq i], funext fun i => by simp [← h.z_eq i]⟩
  have hξQ : IsAxes Q.z Q.w ((⋃ j, range (Q.D.lower j)) ∪
      ⋃ j, range (g.symm ∘ a (finCongr h.d_eq j))) fun i => g.symm ∘ ξ i := by
    have h1 := hends.1 ▸ hends.2 ▸ hξ.map g.symm fun x _ => hdet x
    refine { h1 with avoids := fun i => disjoint_union_right.2 ⟨?_, hbU ▸ h1.avoids i⟩ }
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hm
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    refine h.lower_off l u (hξA (mem_iUnion.2 ⟨i, z, hz, ?_⟩))
    rw [hu]
    exact (g.apply_symm_apply (ξ i z)).symm
  obtain ⟨a', ha', hx, hiso, -, hlead, hpl⟩ := h.placed.exists_exchange_lower hb (fun i hm => by
      rw [hbU, ← congrFun hends.2 i] at hm
      exact hz i (g.symm.injective.mem_set_image.1 hm))
    (fun j => let ⟨F, hF, hFu⟩ := hnull (finCongr h.d_eq j)
      ⟨F, hF, fun ζ u hu => by rw [hFu ζ u hu]; simp⟩)
    hξQ (hA'.preimage g.continuous) (by
      rw [hbU]
      refine disjoint_left.2 ?_
      rintro x hx ⟨y, hy, rfl⟩
      exact disjoint_left.1 hAa (by simpa using hx) hy)
  refine ⟨Q.withFamilies ha' (INV.isPointedFamily_upper Q.D) hx, L', g,
    { leadsTo := h.leadsTo.trans hlead
      isotopicB := h.isotopicB
      placed := hpl
      det_pos := h.det_pos
      d_eq := h.d_eq
      w_eq := h.w_eq
      z_eq := h.z_eq
      lower_off := fun i u hm => ?_
      upper_off := h.upper_off }⟩
  rw [union_assoc] at hiso
  exact disjoint_left.1 (BP.disjoint_of_isotopy hiso) (Or.inr hm) (mem_iUnion.2 ⟨i, u, rfl⟩)

/-- **An exchange of the upper circles** for a pointed family null outside the side, along axes
which miss both: afterwards they miss any closed set off that family. -/
theorem CanReach.exchange_upper (h : P.CanReach comp L U e c W Z A B)
    {b : Fin (P.D.d + 1) → Circle → P.D.Surface} (hb : INV.IsPointedFamily W b)
    (hz : ∀ i, Z i ∉ ⋃ j, range (b j))
    (hnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (b j u))
    {π : Equiv.Perm (Fin (k + 1))} {η : Fin (k + 1) → ℂ → P.D.Surface}
    (hη : IsAxes W (Z ∘ π) (⋃ j, range (b j)) η)
    (hηB : axisSet η ⊆ B) {B' : Set P.D.Surface} (hB' : IsClosed B')
    (hBb : Disjoint B' (⋃ j, range (b j))) : P.CanReach comp L U e c W Z A B' := by
  obtain ⟨Q, L', g, h⟩ := h
  obtain ⟨ha, haU⟩ := h.pullback hb
  have hdet := BP.det_mfderiv_symm_pos g h.det_pos
  have hends : g.symm ∘ W = Q.w ∧ g.symm ∘ Z = Q.z :=
    ⟨funext fun i => by simp [← h.w_eq i], funext fun i => by simp [← h.z_eq i]⟩
  have hηQ : IsAxes Q.w (Q.z ∘ π) ((⋃ j, range (Q.D.upper j)) ∪
      ⋃ j, range (g.symm ∘ b (finCongr h.d_eq j))) fun i => g.symm ∘ η i := by
    have h1 : IsAxes Q.w (Q.z ∘ π) (g.symm '' ⋃ j, range (b j)) fun i => g.symm ∘ η i := by
      rw [← hends.1, ← hends.2]
      exact hη.map g.symm fun x _ => hdet x
    refine { h1 with avoids := fun i => disjoint_union_right.2 ⟨?_, haU ▸ h1.avoids i⟩ }
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hm
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    refine h.upper_off l u (hηB (mem_iUnion.2 ⟨i, z, hz, ?_⟩))
    rw [hu]
    exact (g.apply_symm_apply (η i z)).symm
  obtain ⟨b', hb', hx, hiso, -, hlead, hpl⟩ := h.placed.exists_exchange_upper ha (fun i hm => by
      rw [haU, ← congrFun hends.2 i] at hm
      exact hz i (g.symm.injective.mem_set_image.1 hm))
    (fun j => let ⟨F, hF, hFu⟩ := hnull (finCongr h.d_eq j)
      ⟨F, hF, fun ζ u hu => by rw [hFu ζ u hu]; simp⟩)
    hηQ (hB'.preimage g.continuous) (by
      rw [haU]
      refine disjoint_left.2 ?_
      rintro x hx ⟨y, hy, rfl⟩
      exact disjoint_left.1 hBb (by simpa using hx) hy)
  refine ⟨Q.withFamilies (INV.isPointedFamily_lower Q.D) hb' hx, L', g,
    { leadsTo := h.leadsTo.trans hlead
      isotopicB := h.isotopicB
      placed := hpl
      det_pos := h.det_pos
      d_eq := h.d_eq
      w_eq := h.w_eq
      z_eq := h.z_eq
      lower_off := h.lower_off
      upper_off := fun i u hm => ?_ }⟩
  rw [union_assoc] at hiso
  exact disjoint_left.1 (BP.disjoint_of_isotopy hiso) (Or.inr hm) (mem_iUnion.2 ⟨i, u, rfl⟩)

end LinkPointed

end FloerAnalysis.Link

end
