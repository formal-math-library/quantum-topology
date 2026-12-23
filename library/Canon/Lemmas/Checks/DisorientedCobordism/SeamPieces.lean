/-
The seams of a disoriented surface, with collars of their two sides.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.SeamCollar
import Canon.Lemmas.Checks.OneManifoldComponents

/-!
# The seams and their sides

The seams of a smooth disoriented surface are finitely many arcs and circles.  In the surface cut
open each of them has two copies, its sides, and both have collars.

## Main definitions

* `ClarkMorrisonWalker.SmoothCobordism.SeamCollars`: the seams, with collars of their sides.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.exists_seamCollars`: they exist.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing}

/-- The seams of `M`, with collars of their sides in the surface cut open. -/
structure SeamCollars (M : SmoothCobordism S T) where
  /-- The seams with end points. -/
  Arc : Type
  /-- The closed seams. -/
  Loop : Type
  [finite_arc : Finite Arc]
  [finite_loop : Finite Loop]
  /-- The collars of the sides of the arcs. -/
  arc : Arc × Bool → EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → M.piece.Surface
  /-- The collars of the sides of the closed seams. -/
  loop : Loop × Bool → EuclideanHalfSpace 1 × OverHalfSpace 1 Circle → M.piece.Surface
  isLocalDiffeomorph_arc : ∀ i, IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ (arc i)
  isLocalDiffeomorph_loop : ∀ i, IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ (loop i)
  injective : Injective (Sum.elim (fun p : (Arc × Bool) × _ => arc p.1 p.2)
    fun p : (Loop × Bool) × _ => loop p.1 p.2)
  preserves_arc : ∀ i, (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).Preserves
    (M.piece.orientation Cover.orientation) (arc i)
  preserves_loop : ∀ i, (BordismB.halfLine.prod
    (OverHalfSpace.orientation 1 Surface.circleOrientation)).Preserves
      (M.piece.orientation Cover.orientation) (loop i)
  isSide_arc : ∀ a b s, M.IsSide (M.piece.val (arc (a, b) (halfLineMk 0, s))) b
  isSide_loop : ∀ l b z, M.IsSide (M.piece.val (loop (l, b) (halfLineMk 0, z))) b
  deck_arc : ∀ a b s, Cover.deck (M.piece.val (arc (a, b) (halfLineMk 0, s))) =
    M.piece.val (arc (a, !b) (halfLineMk 0, s))
  deck_loop : ∀ l b z, Cover.deck (M.piece.val (loop (l, b) (halfLineMk 0, z))) =
    M.piece.val (loop (l, !b) (halfLineMk 0, z))
  exists_eq : ∀ x ∈ M.piece.edgeFace, (∃ i s, arc i (halfLineMk 0, s) = x) ∨
    ∃ i z, loop i (halfLineMk 0, z) = x

variable {M : SmoothCobordism S T}

/-- **The seams have collars on both sides**, in any neighbourhood of the edge. -/
theorem exists_seamCollars {U : Set M.piece.Surface} (hU : IsOpen U) (hUe : M.piece.edgeFace ⊆ U) :
    ∃ C : M.SeamCollars, (∀ i p, C.arc i p ∈ U) ∧ ∀ i p, C.loop i p ∈ U := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 1) := (𝓡∂ 1).secondCountableTopology
  have : SecondCountableTopology M.piece.Edge :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 1) M.piece.Edge
  obtain ⟨c, R, hc, hi, h0, hcU, hR, hR'⟩ := exists_seamCollar hU hUe
  let X : CompactOrientedCurve := { carrier := M.piece.Edge, orientation := R }
  obtain ⟨m, n, α, β, h⟩ := OneManifold.exists_areComponents X
  let zero : Icc (0 : ℝ) 1 := 0
  let one : OverHalfSpace 1 Circle := OverHalfSpace.diffeomorph 1 Circle ∞ 1
  let e : Bool → M.piece.Edge → M.piece.Edge := fun b => if b then id else otherSide
  have he : ∀ b, IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (e b) := fun b => by
    cases b
    exacts [isLocalDiffeomorph_otherSide, (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph]
  have hei : ∀ b, Injective (e b) := fun b => by
    cases b
    exacts [(fun z z' h => by
      rw [← otherSide_otherSide z, ← otherSide_otherSide z']
      exact congrArg otherSide h), injective_id]
  have hes : ∀ {b z}, M.IsSide (M.piece.edgeVal z) true → M.IsSide (M.piece.edgeVal (e b z)) b :=
    fun {b z} hz => by
      cases b
      exacts [hz.deck, hz]
  have hen : ∀ b z, otherSide (e b z) = e (!b) z := fun b z => by
    cases b
    exacts [otherSide_otherSide z, rfl]
  have hseam : ∀ z, Cover.proj (M.piece.edgeVal z) ∈ M.seam := fun z =>
    (mem_edge_piece_iff (ξ := M.piece.edgeVal z)).1 z.2
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hα : ∀ i s s', M.IsSide (M.piece.edgeVal (α i s)) true →
      M.IsSide (M.piece.edgeVal (α i s')) true := fun i s s' hs => by
    have h1 : Continuous fun s : Icc (0 : ℝ) 1 => M.piece.edgeVal (α i s) :=
      NeatPiece.contMDiff_edgeVal.continuous.comp
        (h.arc_isPart i).isLocalDiffeomorph.contMDiff.continuous
    exact IsSide.of_continuous h1 (fun _ => hseam _) hs s'
  have hβ : ∀ j z z', M.IsSide (M.piece.edgeVal (β j z)) true →
      M.IsSide (M.piece.edgeVal (β j z')) true := fun j z z' hz => by
    obtain ⟨t, -, rfl⟩ := OneManifold.exists_circlePoint z
    obtain ⟨t', -, rfl⟩ := OneManifold.exists_circlePoint z'
    exact IsSide.of_continuous (P := ℝ)
      (γ := fun t => M.piece.edgeVal (β j (OneManifold.circlePoint t)))
      (NeatPiece.contMDiff_edgeVal.continuous.comp
        (h.isLocalDiffeomorph_circle j).contMDiff.continuous) (fun _ => hseam _) hz t'
  have hed : ∀ b, MDifferentiable (𝓡∂ 1) (𝓡∂ 1) (e b) := fun b => (he b).mdifferentiable (by simp)
  have hce : ∀ b, (BordismB.halfLine.prod R).Preserves (M.piece.orientation Cover.orientation)
      (c ∘ Prod.map id (e b)) := fun b => by
    cases b
    exacts [hR', hR]
  have hprod : ∀ {Y : CompactOrientedCurve} {f : Y.carrier → M.piece.Edge} (b : Bool),
      OneManifold.IsPart Y X f →
      IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ (c ∘ Prod.map id (e b) ∘ Prod.map id f) ∧
      (BordismB.halfLine.prod Y.orientation).Preserves (M.piece.orientation Cover.orientation)
        (c ∘ Prod.map id (e b) ∘ Prod.map id f) := by
    intro Y f b hf
    have h1 : ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 1) Z]
        {g : Z → M.piece.Edge}, IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ g →
          IsLocalDiffeomorph quarterPlane quarterPlane ∞
            (Prod.map (id : EuclideanHalfSpace 1 → _) g) := fun hg =>
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap hg
    have h2 : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ (c ∘ Prod.map id (e b)) := fun p =>
      IsLocalDiffeomorphAt.comp _ _ (h1 (he b) p) (hc _)
    have h3 : (BordismB.halfLine.prod Y.orientation).Preserves (BordismB.halfLine.prod R)
        (Prod.map id f) := (Manifold.Orientation.Preserves.id _).prodMap hf.preserves
      mdifferentiable_id (hf.isLocalDiffeomorph.mdifferentiable (by simp))
    exact ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (h1 hf.isLocalDiffeomorph p) (h2 _),
      fun p => Manifold.Orientation.PreservesAt.comp (g := c ∘ Prod.map id (e b)) (hce b _) (h3 p)
        (h2.mdifferentiable (by simp) _) ((h1 hf.isLocalDiffeomorph).mdifferentiable (by simp) _)⟩
  have hv : ∀ z, M.piece.val (c (halfLineMk 0, z)) = M.piece.edgeVal z := fun z =>
    congrArg M.piece.val (h0 z)
  have hside : ∀ b z, M.IsSide (M.piece.edgeVal z) true →
      M.IsSide (M.piece.val (c (halfLineMk 0, e b z))) b := fun b z hz => by
    rw [hv]
    exact hes hz
  have hdeck : ∀ b z, Cover.deck (M.piece.val (c (halfLineMk 0, e b z))) =
      M.piece.val (c (halfLineMk 0, e (!b) z)) := fun b z => by
    rw [hv, hv, ← hen]
    rfl
  refine ⟨{
    Arc := {i : Fin m // M.IsSide (M.piece.edgeVal (α i zero)) true}
    Loop := {j : Fin n // M.IsSide (M.piece.edgeVal (β j one)) true}
    arc := fun i => c ∘ Prod.map id (e i.2) ∘ Prod.map id (α i.1)
    loop := fun j => c ∘ Prod.map id (e j.2) ∘ Prod.map id (β j.1)
    isLocalDiffeomorph_arc := fun i => (hprod i.2 (h.arc_isPart i.1)).1
    isLocalDiffeomorph_loop := fun j => (hprod j.2 (h.circle_isPart j.1)).1
    injective := ?_
    preserves_arc := fun i => (hprod i.2 (h.arc_isPart i.1)).2
    preserves_loop := fun j => (hprod j.2 (h.circle_isPart j.1)).2
    isSide_arc := ?_
    isSide_loop := ?_
    deck_arc := ?_
    deck_loop := ?_
    exists_eq := ?_ }, fun i p => hcU _, fun i p => hcU _⟩
  · have key : ∀ {b b' t t' z z'}, M.IsSide (M.piece.edgeVal z) true →
        M.IsSide (M.piece.edgeVal z') true → c (t, e b z) = c (t', e b' z') →
          b = b' ∧ t = t' ∧ z = z' := fun {b b' t t' z z'} hz hz' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hi h)
      have h3 := hes (b := b) hz
      rw [h2] at h3
      obtain rfl := h3.unique (hes hz')
      exact ⟨rfl, h1, hei _ h2⟩
    refine Injective.sumElim ?_ ?_ ?_
    · rintro ⟨⟨i, b⟩, t, s⟩ ⟨⟨i', b'⟩, t', s'⟩ h1
      obtain ⟨rfl, rfl, h2⟩ := key (hα _ _ _ i.2) (hα _ _ _ i'.2) h1
      obtain ⟨h3, rfl⟩ := h.arc_injective h2
      obtain rfl := Subtype.ext h3
      rfl
    · rintro ⟨⟨i, b⟩, t, s⟩ ⟨⟨i', b'⟩, t', s'⟩ h1
      obtain ⟨rfl, rfl, h2⟩ := key (hβ _ _ _ i.2) (hβ _ _ _ i'.2) h1
      obtain ⟨h3, rfl⟩ := h.circle_injective h2
      obtain rfl := Subtype.ext h3
      rfl
    · rintro ⟨⟨i, b⟩, t, s⟩ ⟨⟨i', b'⟩, t', s'⟩ h1
      exact h.arc_ne_circle _ _ _ _ (key (hα _ _ _ i.2) (hβ _ _ _ i'.2) h1).2.2
  · exact fun a b s => hside b _ (hα _ _ _ a.2)
  · exact fun l b z => hside b _ (hβ _ _ _ l.2)
  · exact fun a b s => hdeck b _
  · exact fun l b z => hdeck b _
  · intro x hx
    let z : M.piece.Edge := ⟨M.piece.val x, hx⟩
    obtain ⟨b, hb⟩ := exists_eventually_isSide (hseam z)
    have hb' : M.IsSide (M.piece.edgeVal z) b := hb.self_of_nhds (hseam z)
    obtain ⟨z', hz', hz⟩ : ∃ z', M.IsSide (M.piece.edgeVal z') true ∧ e b z' = z := by
      cases b
      exacts [⟨otherSide z, hb'.deck, otherSide_otherSide z⟩, ⟨z, hb', rfl⟩]
    have hx' : c (halfLineMk 0, e b z') = x := by
      rw [hz, h0]
      rfl
    rcases h.exists_eq z' with ⟨i, s, rfl⟩ | ⟨j, t, -, rfl⟩
    · exact .inl ⟨(⟨i, hα _ _ _ hz'⟩, b), s, hx'⟩
    · exact .inr ⟨(⟨j, hβ _ _ _ hz'⟩, b), _, hx'⟩

end ClarkMorrisonWalker.SmoothCobordism
