/-
The tracks from a map between two cut surfaces to a map given by walks.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.RimVertex
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.TrackValue
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Adapted

/-!
# Tracks

A map between two surfaces that takes the components of one cut to those of the other, and agrees
on the boundary with a map given by walks, is joined to that map by short tracks.  The tracks run
through the two components below and above a point.  Round a small simplex they close up to loops
with trivial value, so these contract.

## Main results

* `LowDimensionalTopology.Tower.exists_tracks`: **the tracks**.

This file contains auxiliary lemmas only.
-/

open Set Finset Canon Canon.TriangleSurface Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The tracks.**  An adapted triangulation, vertices near a point and near its image, and
tracks between them that close up round each simplex. -/
theorem exists_tracks {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DecidableEq V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DecidableEq W] [LinearOrder W]
    {T : Finset (Finset V)} {R : Finset (Finset W)} {h f : V → W} {π : V → V → List W}
    {L A d N : ℕ} {rank : Finset W → ℕ} {free : Finset W → Finset W}
    (hd : Module.finrank ℝ V ≤ d ∧ Module.finrank ℝ W ≤ d)
    (hTP : HasUniqueWeights T) (hRP : HasUniqueWeights R) (hK : IsCollapse R rank free)
    (hπ : IsWalkMap (triangleFill T) (triangleFill R) L A f π)
    (hfR : ∀ x ∈ TriangleSurface.vertices T, triangleFill R (f x) (f x) (f x))
    (hbij : BijOn h (TriangleSurface.vertices (boundary T))
      (TriangleSurface.vertices (boundary R)))
    (hf : ∀ x ∈ TriangleSurface.vertices (boundary T), f x = h x)
    (hπb : ∀ e ∈ boundary T, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → π x y = [h x, h y])
    {S : Finset (Finset V)} {M : Finset V} {ρ : V → V} {ω : V → FreeGroup (W × W)}
    {lab : V → W × W} {Lc : V → W → ZMod 2}
    {S' : Finset (Finset W)} {M' : Finset W} {ρ' : W → W} {ω' : W → FreeGroup (W × W)}
    {lab' : W → W × W} {Lc' : W → W → ZMod 2}
    (hS : HasUniqueWeights S) (hS' : HasUniqueWeights S')
    (hanch : IsAnchored T S ρ) (hanch' : IsAnchored R S' ρ')
    (hunion : (⋃ s ∈ S, convexHull ℝ (s : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V))
    (hunion' : (⋃ s ∈ S', convexHull ℝ (s : Set W)) = ⋃ t ∈ R, convexHull ℝ (t : Set W))
    (hrim : (⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) =
      ⋃ e ∈ boundary T, convexHull ℝ (e : Set V))
    (hinside : ∀ e ∈ boundary S, ∃ e₀ ∈ boundary T, e.image ρ ⊆ e₀ ∧
      convexHull ℝ (e : Set V) ⊆ convexHull ℝ (e₀ : Set V))
    (hagree : ∀ x ∈ TriangleSurface.vertices (boundary S),
      f (ρ x) = ρ' (linearExtend (boundary T) h x) ∧ ω x = ω' (linearExtend (boundary T) h x))
    (hA : IsLetteredSurface S M
      (transfer (pullbackValue T (collapseValue R free) π) ρ ω) lab Lc)
    (hB : IsLetteredSurface S' M' (transfer (collapseValue R free) ρ' ω') lab' Lc')
    (hh : IsBoundaryMatch S M (transfer (pullbackValue T (collapseValue R free) π) ρ ω) lab Lc
      S' M' (transfer (collapseValue R free) ρ' ω') lab' Lc' (linearExtend (boundary T) h))
    {G : V → W} (hG : HasPiecesOn N G (⋃ t ∈ T, convexHull ℝ (t : Set V)))
    (hGc : ContinuousOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)))
    (hGm : MapsTo G (⋃ t ∈ T, convexHull ℝ (t : Set V)) (⋃ r ∈ R, convexHull ℝ (r : Set W)))
    (hGb : EqOn G (linearExtend (boundary T) h) (⋃ e ∈ boundary T, convexHull ℝ (e : Set V)))
    (harc : ∀ i, G '' (⋃ e ∈ (edges S).filter (fun e => e ⊆ arcVertices S M ∧ ∀ w ∈ e, lab w = i),
          convexHull ℝ (e : Set V)) =
        ⋃ e ∈ (edges S').filter (fun e => e ⊆ arcVertices S' M' ∧ ∀ w ∈ e, lab' w = i),
          convexHull ℝ (e : Set W))
    (hcomp : ∀ u ∈ cutSurface S M (transfer (pullbackValue T (collapseValue R free) π) ρ ω),
      ∃ u' ∈ cutSurface S' M' (transfer (collapseValue R free) ρ' ω'),
        IsDisc (component (cutSurface S M
          (transfer (pullbackValue T (collapseValue R free) π) ρ ω)) u) ∧
        IsDisc (component (cutSurface S' M' (transfer (collapseValue R free) ρ' ω')) u') ∧
        Set.InjOn Prod.fst (TriangleSurface.vertices (component (cutSurface S M
          (transfer (pullbackValue T (collapseValue R free) π) ρ ω)) u) :
            Set (V × Option Bool)) ∧
        Set.InjOn Prod.fst (TriangleSurface.vertices
          (component (cutSurface S' M' (transfer (collapseValue R free) ρ' ω')) u') :
            Set (W × Option Bool)) ∧
        (∀ z, IsEndLift S M (transfer (pullbackValue T (collapseValue R free) π) ρ ω) z →
          (z ∈ TriangleSurface.vertices (component (cutSurface S M
              (transfer (pullbackValue T (collapseValue R free) π) ρ ω)) u) ↔
            (linearExtend (boundary T) h z.1, z.2) ∈ TriangleSurface.vertices
              (component (cutSurface S' M' (transfer (collapseValue R free) ρ' ω')) u'))) ∧
        G '' (⋃ q ∈ component (cutSurface S M
            (transfer (pullbackValue T (collapseValue R free) π) ρ ω)) u,
            convexHull ℝ (Prod.fst '' (q : Set (V × Option Bool)))) =
          ⋃ q ∈ component (cutSurface S' M' (transfer (collapseValue R free) ρ' ω')) u',
            convexHull ℝ (Prod.fst '' (q : Set (W × Option Bool)))) :
    ∃ (T₂ : Finset (Finset V)) (a : V → V) (b : V → W) (τ : V → List W),
      T₂.card ≤ iteratedExp 6 (S.card + S'.card + N + d + 10) ∧
      (∀ s ∈ T₂, AffineIndependent ℝ ((↑) : s → V)) ∧
      (∀ s ∈ T₂, ∀ u ∈ T₂, convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) ⊆
        convexHull ℝ ((s : Set V) ∩ u)) ∧
      (⋃ s ∈ T₂, convexHull ℝ (s : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
      (∀ s ∈ T₂, ∃ t ∈ T, ∃ r ∈ R, convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) ∧
        G '' convexHull ℝ (s : Set V) ⊆ convexHull ℝ (r : Set W) ∧
        ∃ F : V →ᵃ[ℝ] W, EqOn G F (convexHull ℝ (s : Set V))) ∧
      (∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), ∃ t ∈ T, ∃ u, IsWeight t u ∧
        ∑ x ∈ t, u x • x = z ∧ 0 < u (a z)) ∧
      (∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), ∃ r ∈ R, ∃ v, IsWeight r v ∧
        ∑ x ∈ r, v x • x = G z ∧ 0 < v (b z)) ∧
      (∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), IsTrack (triangleFill R)
        (4 * (L + 2) * (3 * (S.card + S'.card) + 4)) (τ z) (b z) (f (a z))) ∧
      (∀ z ∈ ⋃ e ∈ boundary T, convexHull ℝ (e : Set V), b z = h (a z) ∧ τ z = [h (a z)]) ∧
      ∀ s ∈ T₂, ∀ z ∈ convexHull ℝ (s : Set V), ∀ z' ∈ convexHull ℝ (s : Set V),
        (∃ t ∈ T, a z ∈ t ∧ a z' ∈ t) ∧ (∃ r ∈ R, b z ∈ r ∧ b z' ∈ r) ∧
        ∃ n, MovesWithin (triangleFill R) n
          (τ z ++ (π (a z) (a z') ++ ((τ z').reverse ++ [b z]))) [b z] := by
  classical
  cases Subsingleton.elim ‹DecidableEq W› (fun x y => LinearOrder.toDecidableEq x y)
  have hσ := hK.isCocycle_collapseValue
  have hφ := isCocycle_pullbackValue hσ hπ hfR
  have hF := isFaceRel_triangleFill R
  set σ := collapseValue R free with hσdef
  set φ := pullbackValue T σ π with hφdef
  set g := linearExtend (boundary T) h with hg
  set C := cutSurface S M (transfer φ ρ ω) with hCdef
  set C' := cutSurface S' M' (transfer σ ρ' ω') with hC'def
  have hC : IsSurface C := isSurface_cutSurface hA.surface hA.cocycle hA.marked hA.zero
  have hC' : IsSurface C' := isSurface_cutSurface hB.surface hB.cocycle hB.marked hB.zero
  choose! cp hcp hdisc hdisc' hinj hinj' hends himage using hcomp
  have hdiscB : ∀ v ∈ C', IsDisc (component C' v) := fun v hv => by
    obtain ⟨-, z', hz', hm⟩ := hB.exists_end_mem hv
    obtain ⟨z, hz, rfl⟩ := hh.exists_isEndLift hA hB hz'
    obtain ⟨u, hu, hzu⟩ := exists_component_mem_vertices hz.1
    rw [component_eq_of_mem_vertices hC' hm ((hends u hu z hz).1 hzu)]
    exact hdisc' u hu
  obtain ⟨A, hAb, hAe⟩ := hA.exists_anchorPotential hdisc
  obtain ⟨A', hA'b, hA'e⟩ := hB.exists_anchorPotential hdiscB
  -- the potentials agree at the ends
  have hend : ∀ z, IsEndLift S M (transfer φ ρ ω) z → A' (g z.1, z.2) = A z := fun z hz => by
    rw [hAb z (hA.end_mem_boundary hz),
      hA'b _ (hB.end_mem_boundary ((hh.isEndLift_iff hA hB hz.2).2 hz)),
      hh.letterSideValue_map hA hz, (hagree z.1 hz.2).2]
  -- the links and their values
  let P : V → Finset (V × Option Bool) → V × Option Bool → W × Option Bool → Prop :=
    fun z u p q => u ∈ C ∧
      z ∈ ⋃ f ∈ component C u, convexHull ℝ (Prod.fst '' (f : Set (V × Option Bool))) ∧
      p ∈ TriangleSurface.vertices (component C u) ∧ IsCarrierVertex S z p.1 ∧
      q ∈ TriangleSurface.vertices (component C' (cp u)) ∧ IsCarrierVertex S' (G z) q.1
  let val : V → W → V × Option Bool → W × Option Bool → FreeGroup (W × W) := fun a b p q =>
    (anchorValue σ ρ' A' q b)⁻¹ * anchorValue φ ρ A p a
  have hsubC : ∀ u, component C u ⊆ C := fun u => (hC.isSaturated_component u).1
  have hsubC' : ∀ u, component C' u ⊆ C' := fun u => (hC'.isSaturated_component u).1
  have hbelow : ∀ {z : V} {u}, u ∈ C →
      z ∈ ⋃ f ∈ component C u, convexHull ℝ (Prod.fst '' (f : Set (V × Option Bool))) →
      ∃ r ∈ S', r.image (cutLift S' M' (transfer σ ρ' ω') r) ∈ component C' (cp u) ∧
        G z ∈ convexHull ℝ (r : Set W) := fun {z u} hu hz =>
    exists_cut_triangle (hsubC' _) (himage u hu ▸ Set.mem_image_of_mem G hz)
  -- every point has a link
  have hlift : ∀ {z : V} {t : Finset V} {r : Finset W}, t ∈ S → z ∈ convexHull ℝ (t : Set V) →
      r ∈ S' → G z ∈ convexHull ℝ (r : Set W) →
      r.image (cutLift S' M' (transfer σ ρ' ω') r) ∈
        component C' (cp (t.image (cutLift S M (transfer φ ρ ω) t))) →
      ∃ p q, P z (t.image (cutLift S M (transfer φ ρ ω) t)) p q := by
    intro z t r ht hzt hr hGz hrD
    have huC : t.image (cutLift S M (transfer φ ρ ω) t) ∈ C := Finset.mem_image_of_mem _ ht
    have hu : t.image (cutLift S M (transfer φ ρ ω) t) ∈ component C
        (t.image (cutLift S M (transfer φ ρ ω) t)) := mem_component.2 ⟨huC, .refl⟩
    obtain ⟨x, hx, hxz⟩ := exists_isCarrierVertex ht hzt
    obtain ⟨y, hy, hyz⟩ := exists_isCarrierVertex hr hGz
    exact ⟨cutLift S M (transfer φ ρ ω) t x, cutLift S' M' (transfer σ ρ' ω') r y, huC,
      mem_iUnion_fst_cutLift hu hzt,
      TriangleSurface.mem_vertices.2 ⟨_, hu, Finset.mem_image_of_mem _ hx⟩,
      by rwa [cutLift_fst], TriangleSurface.mem_vertices.2 ⟨_, hrD, Finset.mem_image_of_mem _ hy⟩,
      by rwa [cutLift_fst]⟩
  have hlink : ∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), ∃ u p q, P z u p q := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 (hunion.symm ▸ hz)
    have huC : t.image (cutLift S M (transfer φ ρ ω) t) ∈ C := Finset.mem_image_of_mem _ ht
    obtain ⟨r, hr, hrD, hGz⟩ :=
      hbelow huC (mem_iUnion_fst_cutLift (mem_component.2 ⟨huC, .refl⟩) hzt)
    exact ⟨_, hlift ht hzt hr hGz hrD⟩
  -- the value within one component
  have hsame : ∀ {z a b u p q p₂ q₂}, IsCarrierVertex T z a → IsCarrierVertex R (G z) b →
      P z u p q → P z u p₂ q₂ → val a b p q = val a b p₂ q₂ := by
    intro z a b u p q p₂ q₂ ha hb ⟨hu, hz, hp, hpz, hq, hqz⟩ ⟨_, _, hp₂, hpz₂, hq₂, hqz₂⟩
    obtain ⟨t, ht, htD, hzt⟩ := exists_cut_triangle (hsubC u) hz
    obtain ⟨r, hr, hrD, hGz⟩ := hbelow hu hz
    have h₁ := anchorValue_mul hφ hTP hS hanch (fun f hf => hAe f (hsubC u hf)) (hinj u hu) ht htD
      hzt hzt ha ha hp hpz hp₂ hpz₂
    have h₂ := anchorValue_mul hσ hRP hS' hanch' (fun f hf => hA'e f (hsubC' _ hf)) (hinj' u hu)
      hr hrD hGz hGz hb hb hq hqz hq₂ hqz₂
    rw [hφ.self, mul_one] at h₁
    rw [hσ.self, mul_one] at h₂
    simp only [val, h₁, h₂]
  -- the value over two components
  have hind : ∀ {z a b u p q u₂ p₂ q₂}, IsCarrierVertex T z a → IsCarrierVertex R (G z) b →
      P z u p q → P z u₂ p₂ q₂ → val a b p q = val a b p₂ q₂ := by
    intro z a b u p q u₂ p₂ q₂ ha hb hP hP₂
    obtain ⟨hu, hz, hp, hpz, hq, hqz⟩ := id hP
    obtain ⟨hu₂, hz₂, hp₂, hpz₂, hq₂, hqz₂⟩ := id hP₂
    by_cases hcomp : component C u = component C u₂
    · obtain ⟨-, z₀, hz₀, hm⟩ := hA.exists_end_mem hu
      have hcp' : component C' (cp u) = component C' (cp u₂) :=
        component_eq_of_mem_vertices hC' ((hends u hu z₀ hz₀).1 hm)
          ((hends u₂ hu₂ z₀ hz₀).1 (hcomp ▸ hm))
      exact hsame ha hb hP
        ⟨hu, hz, hcomp.symm ▸ hp₂, hpz₂, hcp'.symm ▸ hq₂, hqz₂⟩
    obtain ⟨t, ht, htD, hzt⟩ := exists_cut_triangle (hsubC u) hz
    obtain ⟨t₂, ht₂, htD₂, hzt₂⟩ := exists_cut_triangle (hsubC u₂) hz₂
    have hall : ∀ w, IsCarrierVertex S z w → w ∈ arcVertices S M := fun w hw => by
      by_contra hwA
      have h₁ := hw.mem_of_mem_convexHull hS ht Finset.Subset.rfl hzt
      have h₂ := hw.mem_of_mem_convexHull hS ht₂ Finset.Subset.rfl hzt₂
      refine hcomp (component_eq_of_mem_vertices hC (z := (w, none))
        (TriangleSurface.mem_vertices.2 ⟨_, htD, Finset.mem_image.2 ⟨w, h₁, ?_⟩⟩)
        (TriangleSurface.mem_vertices.2 ⟨_, htD₂, Finset.mem_image.2 ⟨w, h₂, ?_⟩⟩)) <;>
        rw [cutLift, if_neg hwA]
    obtain ⟨e, he, hze⟩ := exists_arcEdge hA hS ht hzt hpz hall
    obtain ⟨e', he', hGe⟩ := Set.mem_iUnion₂.1 ((Set.ext_iff.1 (harc (lab p.1)) (G z)).1
      (Set.mem_image_of_mem G (Set.mem_iUnion₂.2 ⟨e, he, hze⟩)))
    obtain ⟨he', heA', helab⟩ := Finset.mem_filter.1 he'
    obtain ⟨-, r', hr', her'⟩ := TriangleSurface.mem_edges.1 he'
    have hye := hqz.mem_of_mem_convexHull hS' hr' her' hGe
    have hxt₂ := hpz.mem_of_mem_convexHull hS ht₂ Finset.Subset.rfl hzt₂
    obtain ⟨r₂, hr₂, hrD₂, hGz₂⟩ := hbelow hu₂ hz₂
    have hyr₂ := hqz.mem_of_mem_convexHull hS' hr₂ Finset.Subset.rfl hGz₂
    -- both sides of the arc have the value of its vertices
    have key : ∀ {v p' q'}, v ∈ C → p' ∈ TriangleSurface.vertices (component C v) →
        q' ∈ TriangleSurface.vertices (component C' (cp v)) → p'.1 = p.1 → q'.1 = q.1 →
        A' q' * (A p')⁻¹ = ω' q.1 * (ω p.1)⁻¹ := by
      intro v p' q' hv hp' hq' hx hy
      obtain ⟨t', -, -, hpe⟩ := exists_eq_cutLift (vertices_mono (hsubC v) hp')
      rw [hx, cutLift, if_pos (hall _ hpz)] at hpe
      have hside := hh.mem_of_arc hA hB (hC.isSaturated_component v)
        (hC'.isSaturated_component (cp v)) (hends v hv) (hall _ hpz) (heA' hye) (helab _ hye)
        (hpe ▸ hp')
      have hqe := hinj' v hv hq' hside (by simpa using hy)
      rw [hAb p' (hpe ▸ hA.both_sides (hall _ hpz) _),
        hA'b q' (hqe ▸ hB.both_sides (heA' hye) _), hpe, hqe]
      simp only [letterSideValue, helab _ hye]
      group
    have hP₂' : P z u₂ (cutLift S M (transfer φ ρ ω) t₂ p.1)
        (cutLift S' M' (transfer σ ρ' ω') r₂ q.1) :=
      ⟨hu₂, hz₂, TriangleSurface.mem_vertices.2 ⟨_, htD₂, Finset.mem_image_of_mem _ hxt₂⟩,
        by rwa [cutLift_fst],
        TriangleSurface.mem_vertices.2 ⟨_, hrD₂, Finset.mem_image_of_mem _ hyr₂⟩,
        by rwa [cutLift_fst]⟩
    rw [hsame ha hb hP₂ hP₂']
    have k₁ := key hu hp hq rfl rfl
    have k₂ := key hu₂ hP₂'.2.2.1 hP₂'.2.2.2.2.1 cutLift_fst cutLift_fst
    simp only [val, anchorValue, cutLift_fst, mul_inv_rev, inv_inv]
    rw [mul_assoc, ← mul_assoc (A' q), k₁, ← k₂]
    group
  -- the rim
  have hrimlink : ∀ z ∈ ⋃ e ∈ boundary T, convexHull ℝ (e : Set V), ∀ a, IsCarrierVertex T z a →
      IsCarrierVertex R (G z) (h a) ∧ f a = h a ∧ ∃ u p q, P z u p q ∧ val a (h a) p q = 1 := by
    intro z hz a ha
    obtain ⟨hbz, hfa, s, hs, x, hxs, hxb, hzs, hsz, hgz, hval⟩ := exists_rimVertex hσ hTP hπ hf
      hπb hrim hinside (fun x hx => (hagree x hx).1) hh hGb hz ha
    set p := cutLift S M (transfer φ ρ ω) s x with hp
    have huC : s.image (cutLift S M (transfer φ ρ ω) s) ∈ C := Finset.mem_image_of_mem _ hs
    have hu : s.image (cutLift S M (transfer φ ρ ω) s) ∈ component C
        (s.image (cutLift S M (transfer φ ρ ω) s)) := mem_component.2 ⟨huC, .refl⟩
    have hpD : p ∈ TriangleSurface.vertices (component C
        (s.image (cutLift S M (transfer φ ρ ω) s))) :=
      TriangleSurface.mem_vertices.2 ⟨_, hu, Finset.mem_image_of_mem _ hxs⟩
    have hpend : IsEndLift S M (transfer φ ρ ω) p :=
      ⟨vertices_mono (hsubC _) hpD, by rwa [hp, cutLift_fst]⟩
    have hp1 : p.1 = x := cutLift_fst
    refine ⟨hbz, hfa, _, p, (g p.1, p.2), ⟨huC, mem_iUnion_fst_cutLift hu hzs, hpD,
      hp1 ▸ hsz, (hends _ huC p hpend).1 hpD, by rw [hp1]; exact hgz⟩, ?_⟩
    rw [← hφdef] at hval
    simp only [val, anchorValue, hp1]
    rw [hval, ← hp1, hend p hpend]
    exact inv_mul_cancel _
  -- the tracks
  set B := 4 * (L + 2) * (3 * (S.card + S'.card) + 4) with hBdef
  have htrack : ∀ z, ∃ (a : V) (b : W) (τ : List W), z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V) →
      IsCarrierVertex T z a ∧ IsCarrierVertex R (G z) b ∧ IsTrack (triangleFill R) B τ b (f a) ∧
        (∀ u p q, P z u p q → walkProd σ τ = val a b p q) ∧
        (z ∈ ⋃ e ∈ boundary T, convexHull ℝ (e : Set V) → b = h a ∧ τ = [h a]) := by
    intro z
    by_cases hz : z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V)
    swap
    · exact ⟨0, 0, [], fun h => absurd h hz⟩
    obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨a, hat, ha⟩ := exists_isCarrierVertex ht hzt
    by_cases hzb : z ∈ ⋃ e ∈ boundary T, convexHull ℝ (e : Set V)
    · obtain ⟨hb, hfa, u₀, p₀, q₀, hP₀, hv₀⟩ := hrimlink z hzb a ha
      refine ⟨a, h a, [h a], fun _ => ⟨ha, hb, ?_, fun u p q hP => ?_, fun _ => ⟨rfl, rfl⟩⟩⟩
      · rw [hfa]
        exact (IsTrack.refl (h a)).mono (by rw [hBdef]; nlinarith)
      · rw [walkProd_singleton, hind ha hb hP hP₀, hv₀]
    obtain ⟨r, hr, hGr⟩ := Set.mem_iUnion₂.1 (hGm hz)
    obtain ⟨b, hbr, hb⟩ := exists_isCarrierVertex hr hGr
    obtain ⟨u, p, q, hP⟩ := hlink z hz
    obtain ⟨hu, hzu, hp, hpz, hq, hqz⟩ := id hP
    obtain ⟨s, hs, hsD, hzs⟩ := exists_cut_triangle (hsubC u) hzu
    obtain ⟨r₁, hr₁, hrD, hGz⟩ := hbelow hu hzu
    obtain ⟨t₀, ht₀, hρ, hhull⟩ := hanch s hs
    obtain ⟨r₀, hr₀, hρ', hhull'⟩ := hanch' r₁ hr₁
    obtain ⟨z₀, hz₀, hm⟩ := (hA.exists_end_mem hu).2
    obtain ⟨τ, hτ, hτv⟩ := exists_track hσ hπ hfR hA.surface hB.surface hanch hanch' (hsubC u)
      (hsubC' (cp u)) (isConnected_component hu) (isConnected_component (hcp u hu))
      (fun f hf => hAe f (hsubC u hf)) (fun f hf => hA'e f (hsubC' _ hf)) hp hm hq
      ((hends u hu z₀ hz₀).1 hm) (hagree z₀.1 hz₀.2).1.symm (hend z₀ hz₀) (a := a)
      ⟨t₀, ht₀, hρ (Finset.mem_image_of_mem ρ (eq_cutLift_of_carrier (hinj u hu) hS hs hsD hzs hp
          hpz).2), ha.mem_of_mem_convexHull hTP ht₀ Finset.Subset.rfl (hhull hzs)⟩ (b := b)
      ⟨r₀, hr₀, hρ' (Finset.mem_image_of_mem ρ' (eq_cutLift_of_carrier (hinj' u hu) hS' hr₁ hrD
          hGz hq hqz).2), hb.mem_of_mem_convexHull hRP hr₀ Finset.Subset.rfl (hhull' hGz)⟩
    exact ⟨a, b, τ, fun _ => ⟨ha, hb, hτ, fun u' p' q' hP' => hτv.trans (hind ha hb hP hP'),
      fun h => absurd h hzb⟩⟩
  choose a b τ hτ using htrack
  -- the small simplices
  obtain ⟨T₂, hcard, haff, hglue, hcover, hsimp⟩ := exists_adapted_triangles (T := S) (R := S')
    (G := G) (N := N) (fun s hs => (hA.surface.card_eq s hs).le)
    (fun s hs => (hB.surface.card_eq s hs).le) hd (by rw [hunion]; exact hG)
    (by rw [hunion]; exact hGc) (by rw [hunion, hunion']; exact hGm)
  refine ⟨T₂, a, b, τ, hcard, haff, hglue, hcover.trans hunion, fun s hs => ?_,
    fun z hz => (hτ z hz).1, fun z hz => (hτ z hz).2.1, fun z hz => (hτ z hz).2.2.1,
    fun z hz => ?_, fun s hs z hz z' hz' => ?_⟩
  · obtain ⟨t, ht, r, hr, hst, hGr, hF'⟩ := hsimp s hs
    obtain ⟨t₀, ht₀, -, htt⟩ := hanch t ht
    obtain ⟨r₀, hr₀, -, hrr⟩ := hanch' r hr
    exact ⟨t₀, ht₀, r₀, hr₀, hst.trans htt, hGr.trans hrr, hF'⟩
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    exact (hτ z (Set.mem_iUnion₂.2 ⟨t, ht, convexHull_mono (Finset.coe_subset.2 het) hze⟩)).2.2.2.2
      hz
  obtain ⟨t, ht, r, hr, hst, hGr, F, hF'⟩ := hsimp s hs
  set m := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z' with hm
  have hms : m ∈ convexHull ℝ (s : Set V) :=
    (convex_convexHull ℝ _) hz hz' (by norm_num) (by norm_num) (by norm_num)
  have hmG : G m = (1 / 2 : ℝ) • G z + (1 / 2 : ℝ) • G z' := by
    rw [hF' hms, hF' hz, hF' hz', hm]
    exact Convex.combo_affine_apply (by norm_num)
  set u := t.image (cutLift S M (transfer φ ρ ω) t) with hu
  have huC : u ∈ C := Finset.mem_image_of_mem _ ht
  have huD : u ∈ component C u := mem_component.2 ⟨huC, .refl⟩
  obtain ⟨r', hr', hrD, hmr⟩ := hbelow huC (mem_iUnion_fst_cutLift huD (hst hms))
  have hzr : G z ∈ convexHull ℝ (r' : Set W) := mem_convexHull_of_middle hS' hr hr'
    (hGr ⟨z, hz, rfl⟩) (hGr ⟨z', hz', rfl⟩) (hmG ▸ hmr)
  have hzr' : G z' ∈ convexHull ℝ (r' : Set W) := mem_convexHull_of_middle hS' hr hr'
    (hGr ⟨z', hz', rfl⟩) (hGr ⟨z, hz, rfl⟩) (by rw [add_comm, ← hmG]; exact hmr)
  have hzT : ∀ w ∈ convexHull ℝ (s : Set V), w ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V) := fun w hw =>
    hunion ▸ Set.mem_iUnion₂.2 ⟨t, ht, hst hw⟩
  obtain ⟨ha, hb, htr, hval, -⟩ := hτ z (hzT z hz)
  obtain ⟨ha', hb', htr', hval', -⟩ := hτ z' (hzT z' hz')
  obtain ⟨t₀, ht₀, hρ, htt⟩ := hanch t ht
  obtain ⟨r₀, hr₀, hρ', hrr⟩ := hanch' r' hr'
  have hat := ha.mem_of_mem_convexHull hTP ht₀ Finset.Subset.rfl (htt (hst hz))
  have hat' := ha'.mem_of_mem_convexHull hTP ht₀ Finset.Subset.rfl (htt (hst hz'))
  have hbr := hb.mem_of_mem_convexHull hRP hr₀ Finset.Subset.rfl (hrr hzr)
  have hbr' := hb'.mem_of_mem_convexHull hRP hr₀ Finset.Subset.rfl (hrr hzr')
  refine ⟨⟨t₀, ht₀, hat, hat'⟩, ⟨r₀, hr₀, hbr, hbr'⟩, ?_⟩
  obtain ⟨p, q, hP⟩ := hlift ht (hst hz) hr' hzr hrD
  obtain ⟨p', q', hP'⟩ := hlift ht (hst hz') hr' hzr' hrD
  have h₁ := anchorValue_mul hφ hTP hS hanch (fun f hf => hAe f (hsubC u hf)) (hinj u huC) ht huD
    (hst hz) (hst hz') ha ha' hP.2.2.1 hP.2.2.2.1 hP'.2.2.1 hP'.2.2.2.1
  have h₂ := anchorValue_mul hσ hRP hS' hanch' (fun f hf => hA'e f (hsubC' _ hf)) (hinj' u huC)
    hr' hrD hzr hzr' hb hb' hP.2.2.2.2.1 hP.2.2.2.2.2 hP'.2.2.2.2.1 hP'.2.2.2.2.2
  have hfill : triangleFill T (a z) (a z) (a z') := ⟨t₀, ht₀, hat, hat, hat'⟩
  have hfa : ∀ c ∈ t₀, triangleFill R (f c) (f c) (f c) := fun c hc =>
    hfR c (TriangleSurface.mem_vertices.2 ⟨t₀, ht₀, hc⟩)
  have hrev := htr'.reverse
  obtain ⟨l₁, hl₁⟩ := exists_eq_cons (hπ.ends (a z) (a z')).1
  obtain ⟨l₂, hl₂⟩ := exists_eq_cons hrev.head
  have hwalk : walkProd σ (τ z ++ (π (a z) (a z') ++ ((τ z').reverse ++ [b z]))) = 1 := by
    rw [hl₁, List.cons_append, walkProd_join σ _ htr.last, walkProd_cons_cons, hσ.self, one_mul,
      ← List.cons_append, ← hl₁, hl₂, List.cons_append,
      walkProd_join σ _ (hπ.ends (a z) (a z')).2, walkProd_cons_cons, hσ.self, one_mul,
      ← List.cons_append, ← hl₂, walkProd_join σ [b z] hrev.last, walkProd_cons_cons,
      walkProd_singleton, mul_one, walkProd_reverse σ hσ.inv, hval _ _ _ hP, hval' _ _ _ hP']
    have hpull : φ (a z) (a z') = walkProd σ (π (a z) (a z')) := by
      rw [hφdef, pullbackValue, if_pos hfill]
    simp only [val, ← hpull, ← h₁, ← h₂, mul_inv_rev, inv_inv, hσ.inv (b z) (b z')]
    group
  refine exists_movesWithin_of_collapseValue (free := free) ?_ ?_ ?_ hwalk
  · rw [List.head?_append, htr.head]
    rfl
  · rw [List.getLast?_append, List.getLast?_append, List.getLast?_append]
    simp
  · refine (htr.edges hF).append (((hπ.walk _ _ hfill).1).append
      ((hrev.edges hF).append (List.isChain_singleton _) fun x hx y hy => ?_) fun x hx y hy => ?_)
      fun x hx y hy => ?_
    · rw [hrev.last, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hx ▸ hy ▸ ⟨r₀, hr₀, hbr', hbr', hbr⟩
    · rw [(hπ.ends _ _).2, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_append, hrev.head, Option.some_or, Option.mem_def, Option.some.injEq] at hy
      exact hx ▸ hy ▸ hfa _ hat'
    · rw [htr.last, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_append, (hπ.ends _ _).1, Option.some_or, Option.mem_def,
        Option.some.injEq] at hy
      exact hx ▸ hy ▸ hfa _ hat

end LowDimensionalTopology.Tower
