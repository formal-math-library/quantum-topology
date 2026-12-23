/-
The classes of the edges of a triangulation with intervals for vertices.
-/
import Canon.Bridge.Proofs.MullerSkein.Collapse.SideArc
import Canon.Bridge.Proofs.MullerSkein.Collapse.Transfer
import Canon.Bridge.Proofs.MullerSkein.EdgeClassIff
import Canon.Lemmas.Skein.IntervalCollapse.Band
import Canon.Lemmas.Skein.IntervalCollapse.Conjugate
import Canon.Lemmas.Skein.IntervalCollapse.Triangulation

/-!
# The classes of the edges under a collapse of the vertices

The vertices of a triangulation may be intervals of the boundary. A collapse of these to marked
points carries the triangulation to one of the marked surface. A class of an edge of the first is
the image of the class of a link on this edge of the second: twists about the ends make the arc
transverse, so that the collapse carries its band through tangles, and they move the second
triangulation by an isotopy, which keeps the edge links.

## Main results

* `Surface.IdealTriangulation.exists_isEdgeLink_of_isEdgeClass_collapse`: the link of a class;
* `Surface.IdealTriangulation.isEdgeClass_iff_collapse`: the classes are the images of the links.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Surface.IdealTriangulation

open Canon.MarkedSurface Skein.MullerSkein

/-- Whether two corners are at one vertex depends on the labels of the sides alone. -/
theorem vertex_eq_vertex_iff_of_side_eq {S S' F E : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] (T : IdealTriangulation S F E) (T' : IdealTriangulation S' F E)
    (h : T'.side = T.side) (f g : F) (k l : Fin 3) :
    T'.vertex f k = T'.vertex g l ↔ T.vertex f k = T.vertex g l := by
  show Quot.mk (CornerGlued T'.side) _ = Quot.mk (CornerGlued T'.side) _ ↔
    Quot.mk (CornerGlued T.side) _ = Quot.mk (CornerGlued T.side) _
  rw [Quot.eq, Quot.eq, h]

variable {M : Canon.MarkedSurface} {F E : Type*} [Fintype F] [Fintype E]
  {U : TopologicalSpace.Opens M.carrier} (T : IdealTriangulation U F E)
  {Φ : ℝ → M.carrier → M.carrier}

/-- A class of an edge is the image of the class of a link on this edge of the collapsed
triangulation. -/
theorem exists_isEdgeLink_of_isEdgeClass_collapse (hS : M.BoundaryMarked)
    (hΦ : Skein.IsIntervalCollapse (Manifold.Orientation.ofOther M.orientation)
      (U : Set M.carrier)ᶜ (M.marked : Set M.carrier) Φ)
    {o' : Manifold.Orientation (𝓡∂ 2) U}
    (ho : o'.Preserves (Manifold.Orientation.ofOther M.orientation) Subtype.val)
    (hs : T.IsSmooth (𝓡∂ 2) o') (T₀ : IdealTriangulation M.punctured F E)
    (hside₀ : T₀.side = T.side)
    (hmap₀ : ∀ f x, (T₀.faceMap f x : M.carrier) = Φ 1 (T.faceMap f x))
    {T' : Canon.IdealTriangulation M} (eE : Fin T'.numEdges ≃ E) (eF : Fin T'.numFaces ≃ F)
    (hside : ∀ f k, eE (T'.side f k) = T₀.side (eF f) k)
    (hface : ∀ f, T'.face f = T₀.markedFace (eF f)) {R : Type*} [CommRing R] {v : Rˣ}
    (hex : HasLiftExchange hS (Manifold.Orientation.ofOther M.orientation) v)
    (Ψ : Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
        (M.marked : Set M.carrier) R (v ^ 2) →ₐ[R]
      Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation) (U : Set M.carrier)ᶜ R (v ^ 2))
    (hΨ : ∀ (A₀ : Skein.MarkedTangle (𝓡∂ 2) (M.marked : Set M.carrier))
      (A : Skein.MarkedTangle (𝓡∂ 2) (U : Set M.carrier)ᶜ), A.1.1 = A₀.1.1 →
      Ψ (Skein.MullerSkein.mk _ _ R (v ^ 2) A₀) = Skein.MullerSkein.mk _ _ R (v ^ 2) A)
    {i : Fin T'.numEdges}
    {x : Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
      (U : Set M.carrier)ᶜ R (v ^ 2)}
    (hx : IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v T (eE i) x) :
    ∃ L, T'.IsEdgeLink i L ∧
      x = Ψ (liftValue hS (Manifold.Orientation.ofOther M.orientation) v L) := by
  classical
  obtain ⟨hb, f, k, A, a, n, hfk, ⟨c, hpar, hc, hci, hc₀, hc₁⟩, hA, rfl, hn⟩ := hx
  set γ : ℝ → M.carrier := fun t => (a (t, 0)).1 with hγdef
  have hrect0 : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ Skein.bandRect := fun t ht => ⟨ht, by simp⟩
  have hv : ∀ q ∈ Skein.bandRect, (a q).1 = (a (q.1, 0)).1 := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · exact ((hc t ht').2 s hs).trans ((hc t ht').2 0 (by simp)).symm
    · refine (hpar.2.1 0 t ?_ s hs).2
      rcases ht.1.eq_or_lt with e | e
      · exact .inl e.symm
      · exact .inr (ht.2.eq_or_lt.resolve_right fun e' => ht' ⟨e, e'⟩)
  have hinj : InjOn γ (Ioo 0 1) := fun s hs t ht e => hci hs ht
    (T.eq_of_faceMap_eq_of_pos (hc s hs).1 (Subtype.val_injective
      (((hc s hs).2 0 (by simp)).symm.trans (e.trans ((hc t ht).2 0 (by simp)))))).2
  -- transverse ends
  obtain ⟨τ, hτ, htr, A', hpar', hA', hmk⟩ :=
    exists_boundaryTwist_transverse_ends hpar hv hinj hb
        (Manifold.Orientation.ofOther M.orientation)
      (v ^ 2) A hA
  have hQ : IsClosed ({(a (0, 0)).1, (a (1, 0)).1} : Set M.carrier) := (toFinite _).isClosed
  have hends : ∀ t ∈ ({0, 1} : Set ℝ), (a (t, 0)).1 ∈ (U : Set M.carrier)ᶜ := fun t ht =>
    (hpar.2.1 0 t ht 0 (by simp)).1
  obtain ⟨φ, hφ, hφs, hφo⟩ := hτ.exists_homeomorph hQ (U := U) (fun y hy hm => by
    rcases hm with rfl | rfl
    exacts [hends 0 (by simp) hy, hends 1 (by simp) hy]) hb ho
  -- the moved triangulation after the collapse
  obtain ⟨T₁, hside₁, hmap₁, hs₁⟩ := hΦ.exists_triangulation (U₀ := M.punctured) rfl
    (compl_compl _) (T.pushforward φ) ho (hs.pushforward φ hφs hφo)
  replace hside₁ : T₁.side = T.side := hside₁
  replace hmap₁ : ∀ f x, (T₁.faceMap f x : M.carrier) = Φ 1 (τ 1 (T.faceMap f x)) := fun f x => by
    rw [hmap₁, T.pushforward_faceMap, hφ]
  have ho₁ := (Manifold.Orientation.ofOther M.orientation).restrictOpens_preserves M.punctured
  obtain ⟨T₁', eE₁, eF₁, hsd₁, hf₁, -⟩ := T₁.exists_other ho₁ hs₁
  -- the band after the collapse
  set a₁ : ℝ × ℝ → M.carrier × ℝ := Prod.map (τ 1) id ∘ a
  set a₂ : ℝ × ℝ → M.carrier × ℝ := Prod.map (Φ 1) id ∘ a₁
  have hvert : ∀ _ : Fin 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      (a₁ (t, s)).1 = (a₁ (t, 0)).1 := fun _ t ht s hs => congrArg (τ 1) (hv (t, s) ⟨ht, hs⟩)
  obtain ⟨hγ₁, -⟩ := hpar'.curve_height fun q hq => congrArg (τ 1) (hv q hq)
  have htr' : ∀ (j : Fin 1) b, Skein.KRel.endVelocity (fun _ : Fin 1 => a₁) j b 0 ≠ 0 := by
    intro j b
    have e : Skein.KRel.endVelocity (fun _ : Fin 1 => a₁) j b =
        endVelocity M (fun t => τ 1 (γ t)) b := by
      cases b
      · exact (one_smul ℝ _).symm
      · show curveVelocityWithin M true (fun t => τ 1 (γ (1 - t))) 0 =
          (-1 : ℝ) • curveVelocityWithin M true (fun t => τ 1 (γ t)) 1
        rw [curveVelocityWithin_reverse (c := fun t => τ 1 (γ t)) (left_mem_Icc.2 zero_le_one)
          (hγ₁.mdifferentiableOn (by simp) _ (by simp)), sub_zero, neg_one_smul]
    rw [e]
    exact htr b
  have hpar₂ := hΦ.isTangleParam_one hpar' (fun j => hvert j) htr'
  have hparP := hΦ.isTangleParam_prodMap hpar' (fun j => hvert j) htr' 1
  set cl : Fin 0 → ℝ × ℝ → M.carrier × ℝ := fun i => i.elim0
  have hcl : (fun i : Fin 0 => Prod.map (Φ 1) (id : ℝ → ℝ) ∘ cl i) = cl := funext fun i => i.elim0
  rw [hcl] at hpar₂ hparP
  set σ : Fin 1 → Bool → Unit := fun _ _ => ()
  let A₀ : Skein.MarkedTangle (𝓡∂ 2) (M.marked : Set M.carrier) :=
    ⟨(Skein.bandSystemSet cl fun _ : Fin 1 => a₂, Skein.bandEnds (fun _ : Fin 1 => a₂) σ),
      0, 1, cl, _, σ, hpar₂, rfl, rfl⟩
  let A₂ : Skein.MarkedTangle (𝓡∂ 2) (U : Set M.carrier)ᶜ :=
    ⟨(Skein.bandSystemSet cl fun _ : Fin 1 => a₂, Skein.bandEnds (fun _ : Fin 1 => a₂) σ),
      0, 1, cl, _, σ, hparP, rfl, rfl⟩
  have hiso : A'.IsotopicB A₂ := by
    refine hΦ.isotopicB_prodMap (σ := σ) hpar' (fun j => hvert j) htr' ?_ (by rw [hcl])
    obtain ⟨_, _, cA, aA, σA, hpA, hBA, hEA⟩ := A'.2
    refine Prod.ext hA' (funext fun l => ?_)
    dsimp only
    rw [hEA, bandEnds_eq_inter_boundary hpA, bandEnds_eq_inter_boundary hpar', ← hBA, hA']
  -- the link on the moved triangulation
  have hc' : ∀ t ∈ Ioo (0 : ℝ) 1, (∀ i, 0 < (c t : Fin 3 → ℝ) i) ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      (a₂ (t, s)).1 = (T₁.faceMap f (c t) : M.carrier) := fun t ht =>
    ⟨(hc t ht).1, fun s hs => by
      rw [hmap₁]
      exact congrArg (fun y => Φ 1 (τ 1 y)) ((hc t ht).2 s hs)⟩
  obtain ⟨L, h, r, H, hL, hlift, hexp⟩ := T₁.exists_isEdgeLink_isotopicB hS ho₁ hs₁ eE₁ eF₁ hsd₁
    hf₁ A₀ hpar₂ rfl hc' hci hc₀ hc₁
  have hn₁ : IsEdgeClass.IsSimultaneousExponent (Manifold.Orientation.ofOther M.orientation) T₁ f k
      (a₂ (0, 0)).2 (a₂ (1, 0)).2 n := by
    rcases hn with ⟨h', hn'⟩ | ⟨hne, o'', hs'', hor⟩
    · exact .inl ⟨h'.imp_left fun h' e =>
        h' ((T.vertex_eq_vertex_iff_of_side_eq T₁ hside₁ f f k (k + 1)).1 e), hn'⟩
    · refine .inr ⟨hne, (Manifold.Orientation.ofOther M.orientation).restrictOpens M.punctured,
        hs₁, .inl ⟨fun p _ => ho₁ p, ?_⟩⟩
      rcases hor with ⟨-, hend⟩ | ⟨hneg, -⟩
      · rw [hside₁]
        exact hend
      · exact absurd hneg (T.not_preservesAt_neg ho hs hs'' f)
  refine ⟨L, ?_, ?_⟩
  · obtain ⟨G, hGc, hGΦ, hGfix, hGmk⟩ := hΦ.exists_conjugate hτ.continuous
      hτ.apply_of_mem_boundary fun u => (hτ.bijective u).injective
    have hG0 : ∀ y, G 0 y = y := fun y => by
      by_cases hy : y ∈ (M.marked : Set M.carrier)
      · exact hGfix 0 y hy
      · obtain ⟨z, -, rfl⟩ := hΦ.bijOn.surjOn hy
        rw [hGΦ, hτ.time_zero]
    have hL' := isEdgeLink_of_motion (T := T₀) (T₁ := T₁) (hside₀.trans hside₁.symm) hGc hG0
      hGfix hGmk (fun g y => by rw [hmap₁, hmap₀, hGΦ]) eE eF hside hface eE₁ eF₁ hsd₁ hf₁
      (e := eE i) (L := L) (by rwa [hside₁, hfk] at hL)
    rwa [eE.symm_apply_apply] at hL'
  · rw [hex.liftValue_eq_smul_mk H, hexp n hn₁, map_smul, hmk,
      Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ hiso]
    refine congrArg _ ?_
    rw [← hΨ A₀ A₂ rfl]
    exact congrArg Ψ (Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ hlift)

/-- Under a homomorphism that sends each link to the class of its lifts, the classes of an edge
are the images of the links on the edge of the collapsed triangulation. -/
theorem isEdgeClass_iff_collapse (hS : M.BoundaryMarked)
    (hΦ : Skein.IsIntervalCollapse (Manifold.Orientation.ofOther M.orientation)
      (U : Set M.carrier)ᶜ (M.marked : Set M.carrier) Φ)
    (hT : IsTriangulation (Manifold.Orientation.ofOther M.orientation) T)
    (T₀ : IdealTriangulation M.punctured F E) (hside₀ : T₀.side = T.side)
    (hmap₀ : ∀ f x, (T₀.faceMap f x : M.carrier) = Φ 1 (T.faceMap f x))
    {T' : Canon.IdealTriangulation M} (eE : Fin T'.numEdges ≃ E) (eF : Fin T'.numFaces ≃ F)
    (hside : ∀ f k, eE (T'.side f k) = T₀.side (eF f) k)
    (hface : ∀ f, T'.face f = T₀.markedFace (eF f)) {R : Type*} [CommRing R] {v : Rˣ}
    (hex : HasLiftExchange hS (Manifold.Orientation.ofOther M.orientation) v)
    (ψ : Canon.MarkedSurface.MullerAlgebra M R v →ₐ[R] Skein.MullerSkein
      (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2))
    (hψ : ∀ L, ψ (MullerAlgebra.mk R v L) =
      liftValue hS (Manifold.Orientation.ofOther M.orientation) v L)
    (Ψ : Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
        (M.marked : Set M.carrier) R (v ^ 2) →ₐ[R]
      Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation) (U : Set M.carrier)ᶜ R (v ^ 2))
    (hΨ : ∀ (A₀ : Skein.MarkedTangle (𝓡∂ 2) (M.marked : Set M.carrier))
      (A : Skein.MarkedTangle (𝓡∂ 2) (U : Set M.carrier)ᶜ), A.1.1 = A₀.1.1 →
      Ψ (Skein.MullerSkein.mk _ _ R (v ^ 2) A₀) = Skein.MullerSkein.mk _ _ R (v ^ 2) A)
    {i : Fin T'.numEdges} {L : Link M} (hL : T'.IsEdgeLink i L)
    {x : Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
      (U : Set M.carrier)ᶜ R (v ^ 2)} :
    IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v T (eE i) x ↔
      x = (Ψ.comp ψ) (MullerAlgebra.mk R v L) := by
  obtain ⟨o', ho, hs⟩ := hT.2.2.2.1
  have key : ∀ y, IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v T (eE i) y →
      y = (Ψ.comp ψ) (MullerAlgebra.mk R v L) := fun y hy => by
    obtain ⟨L', hL', rfl⟩ := T.exists_isEdgeLink_of_isEdgeClass_collapse hS hΦ ho hs T₀ hside₀
      hmap₀ eE eF hside hface hex Ψ hΨ hy
    rw [AlgHom.comp_apply, hL.mk_eq_mk hL' hS v, hψ]
  refine ⟨key x, fun h => ?_⟩
  obtain ⟨y, hy⟩ :=
    exists_isEdgeClass T v hT (eE i)
  rwa [h, ← key y hy]

end Surface.IdealTriangulation
