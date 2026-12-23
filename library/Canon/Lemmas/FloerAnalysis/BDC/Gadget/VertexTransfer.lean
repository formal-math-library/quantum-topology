/-
Degrees of the vertices along the deletion of several arcs.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.EdgeTerm
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexAdmissible
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Degrees along the codes of the vertices

Resolving strips gives a code with fewer pairs.  A vertex of the code, restricted to the remaining
pairs, is a vertex of the smaller code: on its generators the relative degrees and torsion are the
same and the periodic domains have the same rank.

## Main definitions

* `FloerAnalysis.Gadget.IsVertexTransfer`: a code carries a vertex of a larger one.

## Main results

* `FloerAnalysis.Gadget.IsVertexTransfer.trans`, `FloerAnalysis.Gadget.IsVertexTransfer.mirror`.
* `FloerAnalysis.Gadget.isVertexTransfer_outsideArcs`: deleting first arcs.
* `FloerAnalysis.Gadget.exists_vertexCode`: resolving strips either way.
-/

open Finset Function HeegaardFloer Module

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour alternation cornerSum)

variable {m m₁ m₂ g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ}
  {e : Fin m₁ → Fin m} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {hc₁ : IsDartCode edge₁ fun p => circ (e p.1, p.2)} {P₁ : Finset (Fin m₁ × ZMod 4)}
  {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂] {a b : ι → Fin m} {s : ι → Bool}
  {a₁ b₁ : ι₁ → Fin m₁} {s₁ : ι₁ → Bool}

/-- The smaller code carries the vertex: on the generators at its crossings degrees and torsion
agree, and so do the ranks of periodic domains when there is such a generator. -/
structure IsVertexTransfer (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4))
    (a b : ι → Fin m) (s : ι → Bool) (hc₁ : IsDartCode edge₁ fun p => circ (e p.1, p.2))
    (P₁ : Finset (Fin m₁ × ZMod 4)) (a₁ b₁ : ι₁ → Fin m₁) (s₁ : ι₁ → Bool) : Prop where
  /-- The crossings are numbered once. -/
  emb : Injective e
  /-- Degrees agree. -/
  degree : ∀ {x y : Finset (Fin m₁)}, IsGenerator (fun p => circ (e p.1, p.2)) x →
    IsGenerator (fun p => circ (e p.1, p.2)) y → ∀ δ,
      (HasDegree hc P a b s (x.image e) (y.image e) δ ↔ HasDegree hc₁ P₁ a₁ b₁ s₁ x y δ)
  /-- Torsion agrees. -/
  torsion : ∀ {x : Finset (Fin m₁)}, IsGenerator (fun p => circ (e p.1, p.2)) x →
    (IsTorsion hc P a b s (x.image e) ↔ IsTorsion hc₁ P₁ a₁ b₁ s₁ x)
  /-- The periodic domains have one rank. -/
  rank : ∀ {x : Finset (Fin m₁)}, IsGenerator (fun p => circ (e p.1, p.2)) x →
    finrank ℤ (periodicDomains edge P a b s) = finrank ℤ (periodicDomains edge₁ P₁ a₁ b₁ s₁)

/-- **Two transfers compose.** -/
theorem IsVertexTransfer.trans {e₂ : Fin m₂ → Fin m₁}
    {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
    {hc₂ : IsDartCode edge₂ fun p => circ (e (e₂ p.1), p.2)} {P₂ : Finset (Fin m₂ × ZMod 4)}
    {a₂ b₂ : ι₂ → Fin m₂} {s₂ : ι₂ → Bool}
    (H : IsVertexTransfer hc P a b s hc₁ P₁ a₁ b₁ s₁)
    (H₂ : IsVertexTransfer (circ := fun p : Fin m₁ × Bool => circ (e p.1, p.2)) hc₁ P₁ a₁ b₁ s₁
      hc₂ P₂ a₂ b₂ s₂) :
    IsVertexTransfer (e := e ∘ e₂) hc P a b s hc₂ P₂ a₂ b₂ s₂ := by
  have gen : ∀ {x : Finset (Fin m₂)}, IsGenerator (fun p => circ (e (e₂ p.1), p.2)) x →
      IsGenerator (fun p => circ (e p.1, p.2)) (x.image e₂) := fun {x} hx =>
    (isGenerator_image_iff H₂.emb x).2 hx
  refine ⟨H.emb.comp H₂.emb, fun {x y} hx hy δ => ?_, fun {x} hx => ?_, fun {x} hx => ?_⟩
  · rw [← image_image, ← image_image, H.degree (gen hx) (gen hy)]
    exact H₂.degree hx hy δ
  · rw [← image_image, H.torsion (gen hx)]
    exact H₂.torsion hx
  · rw [H.rank (gen hx)]
    exact H₂.rank hx

/-- **The mirror of a transfer** carries the vertex with the other resolutions. -/
theorem IsVertexTransfer.mirror (H : IsVertexTransfer hc P a b s hc₁ P₁ a₁ b₁ s₁) :
    IsVertexTransfer (isDartCode_mirror hc) (mirrorBase P) b a (fun j => !s j)
      (isDartCode_mirror hc₁) (mirrorBase P₁) b₁ a₁ fun j => !s₁ j := by
  refine ⟨H.emb, fun {x y} hx hy δ => ?_, fun {x} hx => ?_, fun {x} hx => ?_⟩
  · rw [hasDegree_mirror_iff hc, hasDegree_mirror_iff hc₁]
    exact H.degree hy hx δ
  · rw [isTorsion_mirror_iff hc, isTorsion_mirror_iff hc₁]
    exact H.torsion hx
  · rw [finrank_periodicDomains_mirror hc, finrank_periodicDomains_mirror hc₁]
    exact H.rank hx

/-- A transfer to an equal code. -/
theorem IsVertexTransfer.congr {edge₁' : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
    {hc₁' : IsDartCode edge₁' fun p => circ (e p.1, p.2)} {P₁' : Finset (Fin m₁ × ZMod 4)}
    (H : IsVertexTransfer hc P a b s hc₁ P₁ a₁ b₁ s₁) (he : edge₁' = edge₁) (hP : P₁' = P₁) :
    IsVertexTransfer hc P a b s hc₁' P₁' a₁ b₁ s₁ := by
  subst he hP
  exact H

/-- A transfer from an equal code. -/
theorem IsVertexTransfer.congr_source {edge' : Fin m × ZMod 4 → Fin m × ZMod 4}
    {hc' : IsDartCode edge' circ} {P' : Finset (Fin m × ZMod 4)}
    (H : IsVertexTransfer hc P a b s hc₁ P₁ a₁ b₁ s₁) (he : edge = edge') (hP : P = P') :
    IsVertexTransfer hc' P' a b s hc₁ P₁ a₁ b₁ s₁ := by
  subst he hP
  exact H

/-- **One step**: the code without the first arc of a strip. -/
theorem IsStripDeletion.isVertexTransfer [DecidableEq ι] {o : Fin m × ZMod 4} {L k N : ℕ} {l : ι}
    {φ : ι₁ → ι} (H : IsStripDeletion hc P o L k N a b l φ e a₁ b₁) (hs : s l = false) :
    IsVertexTransfer hc P a b s (isDartCode_deleteEdge (hc := hc) e H.deletable.meets H.emb)
      (deleteBase hc e P) a₁ b₁ (s ∘ φ) :=
  ⟨H.emb, fun hx hy _ => H.hasDegree_image_iff hs hx hy, fun hx => H.isTorsion_image_iff hs hx,
    fun hx => (H.periodicDomainsEquiv hs hx).finrank_eq⟩

/-- A sum over pairs numbered in another way. -/
theorem sum_comp_of_bijective {f : ι₁ → ι} (hf : Bijective f) (F : ι → ℤ) :
    ∑ j, F j = ∑ i, F (f i) :=
  (Fintype.sum_bijective f hf _ _ fun _ => rfl).symm

/-- **No deletion**: a renumbering of all crossings and pairs. -/
theorem isVertexTransfer_of_range_univ (he : Injective e) (hd : IsDeletable hc (Set.range e) P)
    (hall : ∀ p, p ∈ Set.range e) {f : ι₁ → ι} (hf : Bijective f)
    (ha : ∀ i, a (f i) = e (a₁ i)) (hb : ∀ i, b (f i) = e (b₁ i)) :
    IsVertexTransfer hc P a b s (isDartCode_deleteEdge (hc := hc) e hd.meets he)
      (deleteBase hc e P) a₁ b₁ (s ∘ f) := by
  have flat : ∀ {D : Fin m × ZMod 4 → ℤ}, IsFlat edge (Set.range e) P D ↔
      (∀ d, D (faceNext edge d) = D d) ∧ ∀ d ∈ P, D d = 0 := by
    intro D
    refine ⟨fun h => ⟨fun d => ?_, fun d hd' => h.apply_of_mem hd hd'⟩, fun h =>
      ⟨fun d _ => h.1 d, fun d _ _ => h.1 d, fun x _ hx => absurd (hall _) hx,
        fun x hx _ => h.2 x hx⟩⟩
    cases hcol : endColour d
    exacts [h.kept d hcol (hall _), h.upper d hcol]
  have hexc : ∀ (D : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m₁)) (i : ι₁),
      excess a₁ b₁ (D ∘ liftDart e) x y i = excess a b D (x.image e) (y.image e) (f i) :=
    fun D x y i => by
      rw [excess_comp_liftDart he]
      simp only [excess, endCount, comp_apply, ha, hb]
  have hidx : ∀ {D : Fin m × ZMod 4 → ℤ}, IsFlat edge (Set.range e) P D →
      ∀ (x y : Finset (Fin m₁)) (w : ι → ℤ),
      twistedIndex (isDartCode_deleteEdge (hc := hc) e hd.meets he) a₁ b₁ (D ∘ liftDart e) x y
          (w ∘ f) = twistedIndex hc a b D (x.image e) (y.image e) w := by
    intro D hD x y w
    rw [hd.twistedIndex_comp_liftDart he hD, twistedIndex, twistedIndex,
      sum_comp_of_bijective hf (fun j => w j * _)]
    simp only [endCount, comp_apply, ha, hb]
  -- the domains of the vertex of the two codes
  have down : ∀ {x y : Finset (Fin m₁)} {D : Fin m × ZMod 4 → ℤ} {w : ι → ℤ},
      IsVertexDomain edge P a b s D (x.image e) (y.image e) w →
        IsFlat edge (Set.range e) P D ∧
          IsVertexDomain (deleteEdge e hd.meets (hc := hc)) (deleteBase hc e P) a₁ b₁ (s ∘ f)
            (D ∘ liftDart e) x y (w ∘ f) := by
    intro x y D w h
    have hD : IsFlat edge (Set.range e) P D := flat.2 ⟨h.1.1, h.1.2.1⟩
    refine ⟨hD, ⟨(hd.comp_liftDart_invariant hD).1, (hd.comp_liftDart_invariant hD).2,
      fun r => ?_⟩, fun i => by rw [hexc, h.2]; rfl⟩
    have e1 := h.1.2.2 (e r)
    rw [sum_comp_of_bijective hf] at e1
    simp only [ha, hb, he.eq_iff, he.mem_finset_image] at e1
    exact e1
  have up : ∀ {x y : Finset (Fin m₁)} {G : Fin m₁ × ZMod 4 → ℤ} {v : ι₁ → ℤ},
      IsVertexDomain (deleteEdge e hd.meets (hc := hc)) (deleteBase hc e P) a₁ b₁ (s ∘ f) G x y
          v → ∃ D w, IsVertexDomain edge P a b s D (x.image e) (y.image e) w ∧
            D ∘ liftDart e = G ∧ w ∘ f = v ∧ IsFlat edge (Set.range e) P D := by
    intro x y G v h
    obtain ⟨D, hD, rfl, heq⟩ := hd.exists_flat_of_isTwisted he h.1
    obtain ⟨g', hg'⟩ := hf.surjective.hasRightInverse
    have hgf : ∀ i, g' (f i) = i := fun i => hf.injective (hg' _)
    refine ⟨D, v ∘ g', ⟨⟨(flat.1 hD).1, (flat.1 hD).2, fun p => ?_⟩, fun j => ?_⟩, rfl,
      funext fun i => congrArg v (hgf i), hD⟩
    · rw [heq, sum_comp_of_bijective hf (fun j => (v ∘ g') j * _)]
      simp only [comp_apply, hgf, ha, hb]
    · obtain ⟨i, rfl⟩ := hf.surjective j
      rw [← hexc, h.2, comp_apply, comp_apply, hgf]
  refine ⟨he, fun {x y} _ _ δ => ⟨?_, ?_⟩, fun {x} _ => ⟨?_, ?_⟩, fun _ => ?_⟩
  · rintro ⟨D, w, h, rfl⟩
    exact ⟨_, _, (down h).2, hidx (down h).1 x y w⟩
  · rintro ⟨G, v, h, rfl⟩
    obtain ⟨D, w, h', rfl, rfl, hD⟩ := up h
    exact ⟨D, w, h', (hidx hD x y w).symm⟩
  · intro htor G v h
    obtain ⟨D, w, h', rfl, rfl, hD⟩ := up h
    rw [hidx hD x x w]
    exact htor D w (by simpa using h')
  · intro htor D w h
    have h' := down (x := ∅) (y := ∅) (D := D) (w := w) (by simpa using h)
    rw [← hidx h'.1 x x w]
    exact htor _ _ h'.2
  · refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      { toFun := fun p => ⟨(p.1.1 ∘ liftDart e, p.1.2 ∘ f),
          (down (x := ∅) (y := ∅) (D := p.1.1) (w := p.1.2) (by rw [image_empty]; exact p.2)).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ⟨fun p q hpq => ?_, fun p => ?_⟩)
    · refine Subtype.ext (Prod.ext (funext fun d => ?_) (funext fun j => ?_))
      · obtain ⟨d', rfl⟩ := exists_liftDart_eq (u := d) (hall _)
        exact congrFun (congrArg (fun z => z.1.1) hpq :) d'
      · obtain ⟨i, rfl⟩ := hf.surjective j
        exact congrFun (congrArg (fun z => z.1.2) hpq :) i
    · obtain ⟨D, w, h', e1, e2, -⟩ := up (x := ∅) (y := ∅) p.2
      exact ⟨⟨(D, w), by simpa [mem_periodicDomains] using h'⟩, Subtype.ext (Prod.ext e1 e2)⟩

variable {ι : Type} [Fintype ι] {a b : ι → Fin m} {s : ι → Bool}
  {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ i, IsStrip hc (o i) P (L i) (k i) (N i))
  (hdist : Injective fun i => circ ((o i).1, false))
  (hab : ∀ i, a i = pt hc (o i) (k i) ∧ b i = pt hc (o i) 0)

include h hdist hab

/-- **Deleting the first arcs of a set of strips** carries the vertices with the second
resolution there. -/
theorem isVertexTransfer_outsideArcs (hgood : IsRigidBase edge P) :
    ∀ (T : Finset ι) {m₁ : ℕ} (e : Fin m₁ → Fin m) (he : Injective e)
      (hR : MeetsCircles circ (Set.range e)), Set.range e = outsideArcs hc o k T →
      (∀ j ∈ T, s j = false) →
      ∀ {ι₁ : Type} [Fintype ι₁] (f : ι₁ → ι), Injective f → (∀ i, f i ∉ T) →
        (∀ j, j ∉ T → ∃ i, f i = j) → ∀ {a₁ b₁ : ι₁ → Fin m₁}, (∀ i, a (f i) = e (a₁ i)) →
          (∀ i, b (f i) = e (b₁ i)) →
            IsVertexTransfer hc P a b s (isDartCode_deleteEdge (hc := hc) e hR he)
              (deleteBase hc e P) a₁ b₁ (s ∘ f) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro m₁ e he hR hr hs ι₁ _ f hf hfT hfsurj a₁ b₁ ha hb
    have hd : IsDeletable hc (Set.range e) P := by
      rw [hr] at hR ⊢
      exact isDeletable_outsideArcs h hdist hR hgood.sat (hgood.four hc)
    exact isVertexTransfer_of_range_univ he hd (fun p => by rw [hr]; simp [outsideArcs])
      ⟨hf, fun j => hfsurj j (notMem_empty j)⟩ ha hb
  | insert j T hj ih =>
    intro m₂ e he hR hr hs ι₁ _ f hf hfT hfsurj a₂ b₂ ha hb
    obtain ⟨m₁, e₁, e₂, he₁, hR₁, o₁, h₁, hd₂, rfl, he₂, hr₁, hpt, hr₂, hedge, hbase⟩ :=
      exists_step h hdist hgood hj he hR hr fun e₁ he₁ hR₁ hr₁ =>
        (rigid_and_submatrix h hdist hgood T e₁ he₁ hR₁ hr₁).1
    -- the pairs of the other strips in the code without the arcs of `T`
    have hkeep : ∀ i : {i // i ∉ T}, ∀ n, pt hc (o i.1) n ∈ Set.range e₁ := fun i =>
      pt_mem_range h hdist i.2 hr₁
    choose a' ha' using fun i : {i // i ∉ T} => hkeep i (k i.1)
    choose b' hb' using fun i : {i // i ∉ T} => hkeep i 0
    have H₁ := ih e₁ he₁ hR₁ hr₁ (fun i hi => hs i (mem_insert_of_mem hi))
      (ι₁ := Fin (Fintype.card {i // i ∉ T}))
      (fun i => ((Fintype.equivFin {i // i ∉ T}).symm i).1)
      (Subtype.val_injective.comp (Equiv.injective _))
      (fun i => ((Fintype.equivFin {i // i ∉ T}).symm i).2)
      (fun i hi => ⟨Fintype.equivFin _ ⟨i, hi⟩, by simp⟩)
      (a₁ := fun i => a' ((Fintype.equivFin {i // i ∉ T}).symm i))
      (b₁ := fun i => b' ((Fintype.equivFin {i // i ∉ T}).symm i))
      (fun i => (hab _).1.trans (ha' _).symm) (fun i => (hab _).2.trans (hb' _).symm)
    let σ := Fintype.equivFin {i // i ∉ T}
    have hfT' : ∀ i, f i ∉ T := fun i hi => hfT i (mem_insert_of_mem hi)
    have H : IsStripDeletion (isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁)
        (deleteBase hc e₁ P) o₁ (L j) (k j) (N j) (fun i => a' (σ.symm i))
        (fun i => b' (σ.symm i)) (σ ⟨j, hj⟩) (fun i => σ ⟨f i, hfT' i⟩) e₂ a₂ b₂ := by
      refine ⟨h₁, ⟨he₁ ?_, he₁ ?_⟩, fun l' hl' n _ => ?_, fun i i' hii => hf ?_, fun i hi => ?_,
        fun l' hl' => ?_, fun i => he₁ ?_, fun i => he₁ ?_, he₂, hr₂, hd₂⟩
      · simp only [Equiv.symm_apply_apply]
        rw [ha', hpt]
      · simp only [Equiv.symm_apply_apply]
        rw [hb', hpt]
      · obtain ⟨i, rfl⟩ := σ.surjective l'
        have hne : i.1 ≠ j := fun e => hl' (congrArg σ (Subtype.ext e))
        simp only [Equiv.symm_apply_apply]
        constructor <;> intro e
        · exact (pair_pt_ne h hdist hab hne n).1
            ((hpt n).symm.trans ((congrArg e₁ e).trans ((ha' i).trans (hab i.1).1.symm)))
        · exact (pair_pt_ne h hdist hab hne n).2
            ((hpt n).symm.trans ((congrArg e₁ e).trans ((hb' i).trans (hab i.1).2.symm)))
      · exact congrArg Subtype.val (σ.injective hii)
      · exact hfT i (mem_insert.2 (Or.inl (congrArg Subtype.val (σ.injective hi))))
      · obtain ⟨i, rfl⟩ := σ.surjective l'
        obtain ⟨i₁, hi₁⟩ := hfsurj i.1 fun hi => (mem_insert.1 hi).elim
          (fun e => hl' (congrArg σ (Subtype.ext e))) i.2
        exact ⟨i₁, congrArg σ (Subtype.ext hi₁)⟩
      · simp only [Equiv.symm_apply_apply]
        rw [ha', ← (hab (f i)).1, ha]
        rfl
      · simp only [Equiv.symm_apply_apply]
        rw [hb', ← (hab (f i)).2, hb]
        rfl
    have H₂ := H.isVertexTransfer
      (s := s ∘ fun i => ((Fintype.equivFin {i // i ∉ T}).symm i).1)
      (by simpa [σ] using hs j (mem_insert_self j T))
    have H' := (H₁.trans H₂).congr (hc₁' := isDartCode_deleteEdge (hc := hc) (e₁ ∘ e₂) hR he)
      hedge.symm hbase.symm
    have hs' : ((s ∘ fun i => ((Fintype.equivFin {i // i ∉ T}).symm i).1) ∘
        fun i => σ ⟨f i, hfT' i⟩) = s ∘ f := funext fun i => by simp [σ]
    rwa [hs'] at H'

/-- **The code of a vertex.**  Resolving the strips of a set either way gives a code on the kept
crossings with the other strips, whose generators are those at the chosen positions and whose cube
is that of the code between them. -/
theorem exists_vertexCode [DecidableEq ι] (hgood : IsRigidBase edge P) (S : Finset ι)
    (s : ι → Bool)
    (hK : MeetsCircles circ (keptSet hc o L k S s)) :
    ∃ (m' : ℕ) (e : Fin m' → Fin m) (he : Injective e)
      (edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4) (P' : Finset (Fin m' × ZMod 4))
      (hc' : IsDartCode edge' fun p => circ (e p.1, p.2))
      (o' : {j // j ∉ S} → Fin m' × ZMod 4)
      (h' : ∀ j, IsStrip hc' (o' j) P' (L j.1) (k j.1) (N j.1))
      (hdist' : Injective fun j => circ (e (o' j).1, false)),
      Set.range e = keptSet hc o L k S s ∧
      (∀ d, liftDart e (edge' d) = far hc (Set.range e) (liftDart e d)) ∧
      IsRigidBase edge' P' ∧ (IsAdmissibleCode edge P → IsAdmissibleCode edge' P') ∧
      P' = deleteBase hc e P ∧
      (∀ j n, liftDart e (pos hc' (o' j) n) = pos hc (o j.1) n) ∧
      (∀ x, x ∈ Set.range (liftGen he) ↔ ∀ j ∈ S, cubePos h x j = s j) ∧
      (∀ x y, cubeMatrix h hdist (liftGen he x) (liftGen he y) = cubeMatrix h' hdist' x y) ∧
      ∀ t : ι → Bool, (∀ j ∈ S, t j = s j) → IsVertexTransfer hc P a b t hc' P'
        (fun j => pt hc' (o' j) (k j.1)) (fun j => pt hc' (o' j) 0) fun j => t j.1 := by
  classical
  set F := S.filter fun j => s j = false with hF
  have hsub : keptSet hc o L k S s ⊆ outsideArcs hc o k F := fun p hp j hj => by
    rw [hF, mem_filter] at hj
    exact (hp j hj.1).1 hj.2
  obtain ⟨m₁, e₁, he₁, hr₁⟩ : ∃ (m₁ : ℕ) (e₁ : Fin m₁ → Fin m),
      Injective e₁ ∧ Set.range e₁ = outsideArcs hc o k F :=
    ⟨_, Subtype.val ∘ (Fintype.equivFin (outsideArcs hc o k F)).symm,
      Subtype.val_injective.comp (Equiv.injective _),
      by rw [EquivLike.range_comp, Subtype.range_coe]⟩
  have hR₁ : MeetsCircles circ (Set.range e₁) := hr₁ ▸ hK.mono hsub
  obtain ⟨hgood₁, o₁, h₁, hdist₁, hpos₁, hcube₁⟩ := exists_vertexCode_false h hdist hgood
    (Embedding.subtype fun j => j ∉ F) (fun i => i.2) (fun j hj => ⟨⟨j, hj⟩, rfl⟩) he₁ hR₁ hr₁
  set hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hR₁ he₁
  set hc₁m := isDartCode_mirror hc₁
  set om := fun i => mirrorDart hc₁ (o₁ i) (k i.1)
  have hm : ∀ i : {j // j ∉ F}, IsStrip hc₁m (om i) (mirrorBase (deleteBase hc e₁ P)) (L i.1)
      (L i.1 - k i.1) (N i.1) := fun i => (h₁ i).mirror hgood₁.sat
  have hdistm : Injective fun i => circ (e₁ (om i).1, false) := by
    intro a b hab
    refine hdist₁ ?_
    have e := fun i => (h₁ i).circ_pt (k i.1)
    exact (e a).symm.trans (hab.trans (e b))
  set T₁ : Finset {j // j ∉ F} := univ.filter fun i => i.1 ∈ S
  have hT₁ : ∀ i : {j // j ∉ F}, i.1 ∈ S → s i.1 = true := fun i hi => by
    by_contra hs
    exact i.2 (mem_filter.2 ⟨hi, Bool.eq_false_iff.2 hs⟩)
  have hiff : ∀ q, e₁ q ∈ keptSet hc o L k S s ↔
      q ∈ outsideArcs hc₁m om (fun i => L i.1 - k i.1) T₁ := by
    intro q
    have hout : e₁ q ∈ outsideArcs hc o k F := hr₁ ▸ ⟨q, rfl⟩
    have harc : ∀ i : {j // j ∉ F}, q ∈ outsideArc hc₁m (om i) (L i.1 - k i.1) ↔
        e₁ q ∈ insideArc hc (o i.1) (L i.1) (k i.1) := fun i => by
      rw [outsideArc_mirror _ (by have := (h i.1).lt_right; omega)]
      refine forall₃_congr fun n _ _ => not_congr ?_
      rw [show pt hc (o i.1) n = e₁ (pt hc₁ (o₁ i) n) from (congrArg Prod.fst (hpos₁ i n)).symm]
      exact he₁.eq_iff.symm
    constructor
    · intro hq i hi
      exact (harc i).2 ((hq i.1 (mem_filter.1 hi).2).2 (hT₁ i (mem_filter.1 hi).2))
    · intro hq j hj
      refine ⟨fun hs => hout j (mem_filter.2 ⟨hj, hs⟩), fun hs => ?_⟩
      have hjF : j ∉ F := fun hjF => by simp [hF, hs] at hjF
      exact (harc ⟨j, hjF⟩).1 (hq ⟨j, hjF⟩ (mem_filter.2 ⟨mem_univ _, hj⟩))
  obtain ⟨m₂, e₂, he₂, hr₂⟩ : ∃ (m₂ : ℕ) (e₂ : Fin m₂ → Fin m₁), Injective e₂ ∧
      Set.range e₂ = outsideArcs hc₁m om (fun i => L i.1 - k i.1) T₁ :=
    ⟨_, Subtype.val ∘ (Fintype.equivFin (outsideArcs hc₁m om (fun i => L i.1 - k i.1) T₁)).symm,
      Subtype.val_injective.comp (Equiv.injective _),
      by rw [EquivLike.range_comp, Subtype.range_coe]⟩
  have hr : Set.range (e₁ ∘ e₂) = keptSet hc o L k S s := by
    ext p
    rw [Set.range_comp, hr₂]
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hiff q).2 hq
    · obtain ⟨q, rfl⟩ := (hr₁ ▸ hsub hp : p ∈ Set.range e₁)
      exact ⟨q, (hiff q).1 hp, rfl⟩
  have hR : MeetsCircles circ (Set.range (e₁ ∘ e₂)) := hr ▸ hK
  have hR₂ := meetsCircles_of_comp hR
  obtain ⟨hgood₂, o₂, h₂, hdist₂, hpos₂, hcube₂⟩ := exists_vertexCode_false hm hdistm
    (hgood₁.mirror hc₁)
    ⟨fun i : {j // j ∉ S} => (⟨i.1, fun hi => i.2 (mem_filter.1 hi).1⟩ : {j // j ∉ F}),
      fun a b hab => Subtype.ext (congrArg (fun i : {j // j ∉ F} => i.1) hab :)⟩
    (fun i hi => i.2 (mem_filter.1 hi).2)
    (fun j hj => ⟨⟨j.1, fun hj' => hj (mem_filter.2 ⟨mem_univ _, hj'⟩)⟩, rfl⟩) he₂ hR₂ hr₂
  set hc₂ := isDartCode_deleteEdge (hc := hc₁m) e₂ hR₂ he₂
  have hle : ∀ j, k j ≤ L j := fun j => by have := (h j).lt_right; omega
  have h' : ∀ i : {j // j ∉ S}, IsStrip (isDartCode_mirror hc₂)
      (mirrorDart hc₂ (o₂ i) (L i.1 - k i.1))
      (mirrorBase (deleteBase hc₁m e₂ (mirrorBase (deleteBase hc e₁ P)))) (L i.1) (k i.1)
      (N i.1) := fun i => by
    have hs : IsStrip (isDartCode_mirror hc₂) (mirrorDart hc₂ (o₂ i) (L i.1 - k i.1))
        (mirrorBase (deleteBase hc₁m e₂ (mirrorBase (deleteBase hc e₁ P)))) (L i.1)
        (L i.1 - (L i.1 - k i.1)) (N i.1) := (h₂ i).mirror hgood₂.sat
    rwa [Nat.sub_sub_self (hle i.1)] at hs
  have hpos : ∀ (i : {j // j ∉ S}) n, liftDart (e₁ ∘ e₂) (pos (isDartCode_mirror hc₂)
      (mirrorDart hc₂ (o₂ i) (L i.1 - k i.1)) n) = pos hc (o i.1) n := by
    intro i n
    show liftDart e₁ (liftDart e₂ _) = _
    rw [pos_mirror, liftDart_mirrorEnd, hpos₂, pos_mirror, mirrorEnd_mirrorEnd]
    refine (hpos₁ _ _).trans ?_
    show pos hc (o i.1) (k i.1 + (L i.1 - k i.1 + n)) = _
    rw [show k i.1 + (L i.1 - k i.1 + n) = n + L i.1 by have := hle i.1; omega,
      (h i.1).pos_add_period]
  have hdist' : Injective fun i : {j // j ∉ S} =>
      circ ((e₁ ∘ e₂) (mirrorDart hc₂ (o₂ i) (L i.1 - k i.1)).1, false) := fun a b hab => by
    refine Subtype.ext (hdist ?_)
    have e := fun i => congrArg (fun d => circ (d.1, false)) (hpos i 0)
    exact (e a).symm.trans (hab.trans (e b))
  refine ⟨m₂, e₁ ∘ e₂, he₁.comp he₂, _, _, isDartCode_mirror hc₂, _, h', hdist', hr, fun d => ?_,
    hgood₂.mirror hc₂, fun hadm => (isAdmissibleCode_mirror hc₂.edge_edge).2
      (isAdmissibleCode_outsideArcs hm hdistm (hgood₁.mirror hc₁)
        ((isAdmissibleCode_mirror hc₁.edge_edge).2
          (isAdmissibleCode_outsideArcs h hdist hgood hadm F e₁ he₁ hR₁ hr₁))
        T₁ e₂ he₂ hR₂ hr₂),
    ?_, hpos, fun x => ?_, fun x y => ?_, fun t ht => ?_⟩
  · rw [deleteEdge_mirror (hc := hc₁) hR₂ he₂, mirrorEdge_mirrorEdge,
      deleteEdge_deleteEdge hR₁ he₁ hR₂ he₂]
    exact lift_deleteEdge (hc := hc) (e₁ ∘ e₂) hR d
  · rw [deleteBase_mirror (hc := hc₁) hR₂ he₂ hgood₁.sat, mirrorBase_mirrorBase]
    exact deleteBase_keptSet h hdist hgood.sat (hgood.four hc) he₁ he₂ hR₁ hr₁ hR hr
  · rw [mem_range_liftGen, hr, subset_keptSet_iff h]
  · have hlift : ∀ z, liftGen (circ := circ) (he₁.comp he₂) z =
        liftGen he₁ (liftGen (circ := fun p : Fin m₁ × Bool => circ (e₁ p.1, p.2)) he₂ z) :=
      fun z => Subtype.ext image_image.symm
    have hm' := cubeMatrix_eq_transpose h₁ hdist₁ hm hdistm
      (fun i => changeBasis_mirror (h₁ i) hgood₁.sat) countMatrix_mirror
    have hm'' := cubeMatrix_eq_transpose h₂ hdist₂ h' hdist'
      (fun i => (changeBasis_congr (Nat.sub_sub_self (hle i.1)) ((h₂ i).mirror hgood₂.sat)
        (h' i)).symm.trans (changeBasis_mirror (h₂ i) hgood₂.sat)) countMatrix_mirror
    rw [hlift, hlift, hcube₁, hm'', Matrix.transpose_apply, ← hcube₂, hm', Matrix.transpose_apply]
  · have hpt₁ : ∀ i n, e₁ (pt hc₁ (o₁ i) n) = pt hc (o i.1) n := fun i n =>
      congrArg Prod.fst (hpos₁ i n)
    have hpt₂ : ∀ i n, e₂ (pt hc₂ (o₂ i) n) = pt hc₁m (om ⟨i.1, fun hi =>
        i.2 (mem_filter.1 hi).1⟩) n := fun i n => congrArg Prod.fst (hpos₂ i n)
    have H₁ := isVertexTransfer_outsideArcs (s := t) h hdist hab hgood F e₁ he₁ hR₁ hr₁
      (fun j hj => (ht j (mem_filter.1 hj).1).trans (mem_filter.1 hj).2)
      (Subtype.val : {j // j ∉ F} → ι) Subtype.val_injective Subtype.prop
      (fun j hj => ⟨⟨j, hj⟩, rfl⟩) (a₁ := fun i => pt hc₁ (o₁ i) (k i.1))
      (b₁ := fun i => pt hc₁ (o₁ i) 0) (fun i => (hab i.1).1.trans (hpt₁ i _).symm)
      (fun i => (hab i.1).2.trans (hpt₁ i _).symm)
    have habm : ∀ i : {j // j ∉ F}, pt hc₁ (o₁ i) 0 = pt hc₁m (om i) (L i.1 - k i.1) ∧
        pt hc₁ (o₁ i) (k i.1) = pt hc₁m (om i) 0 := fun i =>
      ⟨(pt_mirror_sub (h₁ i) 0).symm.trans rfl, (pt_mirror hc₁ (o₁ i) (k i.1) 0).symm⟩
    have H₂ := isVertexTransfer_outsideArcs (s := fun i : {j // j ∉ F} => !t i.1) hm hdistm habm
      (hgood₁.mirror hc₁) T₁ e₂ he₂ hR₂ hr₂
      (fun i hi => by
        have hiS := (mem_filter.1 hi).2
        rw [ht _ hiS, hT₁ i hiS]
        rfl)
      (fun i : {j // j ∉ S} => (⟨i.1, fun hi => i.2 (mem_filter.1 hi).1⟩ : {j // j ∉ F}))
      (fun a b hab => Subtype.ext (congrArg (fun i : {j // j ∉ F} => i.1) hab :))
      (fun i hi => i.2 (mem_filter.1 hi).2)
      (fun j hj => ⟨⟨j.1, fun hj' => hj (mem_filter.2 ⟨mem_univ _, hj'⟩)⟩, rfl⟩)
      (a₁ := fun i => pt hc₂ (o₂ i) (L i.1 - k i.1)) (b₁ := fun i => pt hc₂ (o₂ i) 0)
      (fun i => (habm _).1.trans (hpt₂ i _).symm) (fun i => (habm _).2.trans (hpt₂ i _).symm)
    have e1 : ∀ i, pt (isDartCode_mirror hc₂) (mirrorDart hc₂ (o₂ i) (L i.1 - k i.1)) (k i.1) =
        pt hc₂ (o₂ i) 0 := fun i => he₂ <| he₁ <| by
      refine (congrArg Prod.fst (hpos i (k i.1))).trans ?_
      rw [hpt₂, show pt hc₁m _ 0 = _ from pt_mirror hc₁ _ _ 0, hpt₁]
      rfl
    have e2 : ∀ i, pt (isDartCode_mirror hc₂) (mirrorDart hc₂ (o₂ i) (L i.1 - k i.1)) 0 =
        pt hc₂ (o₂ i) (L i.1 - k i.1) := fun i => pt_mirror hc₂ _ _ 0
    have H₂' := H₂.mirror.congr_source (mirrorEdge_mirrorEdge _) (mirrorBase_mirrorBase _)
      (hc' := hc₁)
    simp only [Bool.not_not, comp_def] at H₁ H₂'
    have H₃ := H₁.trans H₂'
    simp only [e1, e2]
    exact H₃


end FloerAnalysis.Gadget
