/-
The map by walks of the surface of a pulled cut to the surface of its target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FlatLifts
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FrontierTrace
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SheetWalks
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceNullWalks
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetFilling

/-!
# The surface by walks

Every point of the surface goes to the middle of the crossed edge of its twins.  An edge of a
triangulation gives a walk of band vertices and so a walk of the surface of the target, with the
value of its image.  A closed walk with null image is null: its band vertices are null with twins
identified, so null in the space of the piece, and discs retreat into the surface.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_surfaceBinding`: **the binding.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Products of walks with equal steps agree. -/
theorem walkProd_eq_of_steps {U G : Type*} [Group G] {σ τ : U → U → G} :
    ∀ {w : List U}, w.IsChain (fun a b => σ a b = τ a b) → walkProd σ w = walkProd τ w
  | [], _ => rfl
  | [a], _ => by rw [walkProd_singleton, walkProd_singleton]
  | a :: b :: w, h => by
    obtain ⟨hab, hc⟩ := List.isChain_cons_cons.1 h
    rw [walkProd_cons_cons, walkProd_cons_cons, hab, walkProd_eq_of_steps hc]

/-- Closed walks that move to a vertex tell walks apart by values. -/
theorem IsWalkValue.moves_of_null {U G : Type} [Group G] {F : U → U → U → Prop} {σ : U → U → G}
    (h : IsWalkValue F σ) {w w' : List U} {a b : U} (ha : F a a a) (hw₀ : w.head? = some a)
    (hw₀' : w'.head? = some a) (hw₁ : w.getLast? = some b) (hw₁' : w'.getLast? = some b)
    (hc : w.IsChain fun x y => F x x y) (hc' : w'.IsChain fun x y => F x x y)
    (hnull : ∃ n, MovesWithin F n (w ++ w'.reverse.tail) [a]) :
    ∃ n, MovesWithin F n w w' := by
  obtain ⟨n, hn⟩ := hnull
  refine h.moves ha hw₀ hw₀' hw₁ hw₁' hc hc' ?_
  have he := h.eq_of_moves hn
  rwa [walkProd_singleton, walkProd_join_tail σ hw₁ (by rw [List.head?_reverse, hw₁']),
    walkProd_reverse σ h.inv, mul_inv_eq_one] at he

variable {s w j : ℕ} {dY d : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π₀ : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ} {d₁ : ℕ × List (List ℕ)}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
  {G : Type} [Group G] {σ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → G}

/-- **The binding.**  A placed triangulation `T` of the surface is mapped to that of the target by
walks with the values of the sheet walks, by the map of the frontier on the boundary, and only
null walks have null images. -/
theorem IsPulledCut.exists_surfaceBinding (hY : IsTetrahedronList dY)
    (hp : IsMatchedPiece s dY X g d P f π₀) (hy : IsTargetCut s j dY V y)
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2))
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hσ : IsWalkValue (listFace dY) σ)
    {T : Finset (Finset (Fin (d.1 + 1) → ℝ))} (hTP : HasUniqueWeights T)
    (hcover : (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand Vd x {0})
    (htetra : ∀ t ∈ T, ∃ u : Fin (tetraList d).length, ∀ z ∈ t, ∀ i, z i ≠ 0 → i ∈ range (Vd u))
    (hTb : ∀ e ∈ TriangleSurface.boundary T,
      convexHull ℝ (e : Set (Fin (d.1 + 1) → ℝ)) ⊆ edgeSet (tetrahedraSpace d))
    {R : Finset (Finset (Fin (dY.1 + 1) → ℝ))}
    {κ : (Fin (dY.1 + 1) → ℝ) → Fin (dY.1 + 1) × Fin (dY.1 + 1)}
    (hκ : ∀ a b, IsCrossed V y a b → pos a b →
      edgeMiddle (a, b) ∈ TriangleSurface.vertices R ∧ κ (edgeMiddle (a, b)) = (a, b))
    (hstep : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → pos p.1 p.2 →
      triangleFill R (edgeMiddle p) (edgeMiddle p) (edgeMiddle r))
    (hface : ∀ z₁ z₂ z₃, triangleFill R z₁ z₂ z₃ → listFace dY (κ z₁).1 (κ z₂).1 (κ z₃).1)
    (hRnull : ∀ (v : List (Fin (dY.1 + 1) → ℝ)) z, triangleFill R z z z → v.head? = some z →
      v.getLast? = some z → v.IsChain (fun p q => triangleFill R p p q) →
      (∃ n, MovesWithin (listFace dY) n (v.map fun p => (κ p).1) [(κ z).1]) →
      ∃ n, MovesWithin (triangleFill R) n v [z])
    (hmatch : ∀ z ∈ TriangleSurface.vertices (TriangleSurface.boundary T),
      ∀ a a' : Fin (d₁.1 + 1), (a : ℕ) ∈ d₁.2.flatten → (a' : ℕ) ∈ d₁.2.flatten → a ≠ a' →
        IsTwin q a a' → (∀ i, q (Pi.single a 1) i ≠ 0 → z i ≠ 0) →
        g (P z) = edgeMiddle (f₁ a, f₁ a'))
    (hedge : ∀ z ∈ TriangleSurface.vertices (TriangleSurface.boundary T),
      ∀ z' ∈ TriangleSurface.vertices (TriangleSurface.boundary T),
        ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)) ∈ TriangleSurface.boundary T →
          ({g (P z), g (P z')} : Finset (Fin (dY.1 + 1) → ℝ)) ∈ TriangleSurface.boundary R) :
    ∃ A A' F π, IsSurfaceBinding w dY d Vd (placedBand Vd x {0}) d₁ q f₁ π₁ pos σ T R κ A A' F π ∧
      (∀ z ∈ TriangleSurface.vertices (TriangleSurface.boundary T), F z = g (P z)) ∧
      (∀ e ∈ TriangleSurface.boundary T, ∀ z ∈ e, ∀ z' ∈ e, z ≠ z' →
        π z z' = [g (P z), g (P z')]) ∧
      ∀ (u : List (Fin (d.1 + 1) → ℝ)) (z : Fin (d.1 + 1) → ℝ), u.head? = some z →
        u.getLast? = some z → triangleFill T z z z →
        u.IsChain (fun p q => triangleFill T p p q) →
        (∃ n, MovesWithin (triangleFill R) n (walkImage F π u) [F z]) →
        ∃ n, MovesWithin (triangleFill T) n u [z] := by
  classical
  have hd := hp.isList
  obtain ⟨-, hfr, -, -⟩ := hU.exists_frontierTrace hY hp hy
  obtain ⟨hjoin, hloc⟩ := hU.exists_sheetWalks hd hswap hside
  set U := placedBand Vd x {0} with hUdef
  set S := endSheet d₁ q U f₁ pos with hS
  -- the lifts
  have hlift : ∀ z, ∃ a a' : Fin (d₁.1 + 1), z ∈ U → (a : ℕ) ∈ d₁.2.flatten ∧
      (a' : ℕ) ∈ d₁.2.flatten ∧ a ≠ a' ∧ IsTwin q a a' ∧
      (Pi.single a 1 : Fin (d₁.1 + 1) → ℝ) ∈ S ∧ ∃ u ∈ S, q u = z ∧ u a ≠ 0 := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨u, ⟨huS, huz⟩, -⟩ := hU.existsUnique_endSheet hside hswap hz
      obtain ⟨m, hm, hu1, hsupp⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 huS.1
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu1.2.trans_ne one_ne_zero)
      have haf : (a : ℕ) ∈ d₁.2.flatten :=
        List.mem_flatten.2 ⟨m, hm, not_not.1 fun h => ha (hsupp a h)⟩
      have haq := hU.band_vertex huS.1 huS.2.1 ha
      obtain ⟨a', ha', hne, htw, -⟩ := hU.exists_twin_vertex haf haq
      refine ⟨a, a', fun _ => ⟨haf, ha', hne, htw,
        ⟨single_mem_tetrahedraSpace haf, haq, fun c c' hc => ?_⟩, u, huS, huz, ha⟩⟩
      obtain rfl : c = a := by
        by_contra h
        exact hc (Pi.single_eq_of_ne (M := fun _ => ℝ) h _)
      exact huS.2.2 c c' ha
    · exact ⟨0, 0, fun h => absurd h hz⟩
  choose A A' hA using hlift
  have hcross : ∀ {z}, z ∈ U → IsCrossed V y (f₁ (A z)) (f₁ (A' z)) ∧
      pos (f₁ (A z)) (f₁ (A' z)) := fun {z} hz => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hA z hz
    exact ⟨(hU.twin _ _ h1 h2 h3 h4).1, h5.2.2 _ _ (by simp) h3 h2 h4⟩
  set F : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ :=
    fun z => edgeMiddle (f₁ (A z), f₁ (A' z)) with hF
  have hκF : ∀ {z}, z ∈ U → κ (F z) = (f₁ (A z), f₁ (A' z)) := fun hz =>
    (hκ _ _ (hcross hz).1 (hcross hz).2).2
  have hFdiag : ∀ {z}, z ∈ U → triangleFill R (F z) (F z) (F z) := fun {z} hz => by
    obtain ⟨t, ht, hzt⟩ := TriangleSurface.mem_vertices.1 (hκ _ _ (hcross hz).1 (hcross hz).2).1
    exact ⟨t, ht, hzt, hzt, hzt⟩
  -- supports
  have hAsupp : ∀ {z}, z ∈ U → ∀ i, q (Pi.single (A z) 1) i ≠ 0 → z i ≠ 0 := fun {z} hz i hi => by
    obtain ⟨-, -, -, -, -, u, huS, huz, hua⟩ := hA z hz
    exact hU.support_of_lift huS.1 huz hua hi
  -- values of steps in the cut
  set ψ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → G := fun a b => walkProd σ (π₁ a b) with hψ
  have hπ₁ := hU.isWalkMap.of_offFaces
  have hψself : ∀ a, ψ a a = 1 := fun a => by simp [ψ, hU.isWalkMap.self, walkProd_singleton]
  have hψface : ∀ a b c, listFace d₁ a b c → ψ a b * ψ b c = ψ a c := fun a b c h => by
    have he := hσ.eq_of_moves (hπ₁.face a b c h)
    rwa [walkProd_join_tail σ (hπ₁.ends a b).2 (hπ₁.ends b c).1] at he
  have hψrev : ∀ v : List (Fin (d₁.1 + 1)), v.IsChain (fun i i' => listFace d₁ i i i') →
      walkProd ψ v.reverse = (walkProd ψ v)⁻¹ := by
    intro v
    induction v with
    | nil => simp [walkProd]
    | cons a v ih =>
      cases v with
      | nil => simp [walkProd_singleton]
      | cons b v =>
        intro hc
        obtain ⟨⟨m, hm, ha, -, hb⟩, hc'⟩ := List.isChain_cons_cons.1 hc
        rw [List.reverse_cons, walkProd_join ψ [a] (x := b) (by simp), ih hc', walkProd_cons_cons,
          walkProd_cons_cons, walkProd_singleton, mul_one, mul_inv_rev]
        refine congrArg _ (eq_inv_of_mul_eq_one_left ?_)
        rw [hψface b a b ⟨m, hm, hb, ha, hb⟩, hψself]
  -- sheet walks in one tetrahedron
  obtain ⟨G₁, _, σ₁, hσ₁⟩ := exists_walkValue (isFaceRel_listFace (c := d₁))
  have huniq : ∀ (t : Fin (tetraList d).length) {a b : Fin (d₁.1 + 1)} {v v' : List _},
      IsSheetWalk d₁ q U f₁ pos (range (Vd t)) v a b →
      IsSheetWalk d₁ q U f₁ pos (range (Vd t)) v' a b → walkProd ψ v = walkProd ψ v' := by
    intro t a b v v' hv hv'
    obtain ⟨n, hn⟩ := hloc t (v ++ v'.reverse.tail) a
      (by rw [List.head?_append, hv.head]; rfl)
      (getLast?_join hv.last (by rw [List.head?_reverse, hv'.last])
        (by rw [List.getLast?_reverse, hv'.head]))
      (isChain_join hv.chain hv.last
        (List.isChain_reverse.2 (hv'.chain.imp fun i i' h =>
          isFaceRel_listFace.dup (isFaceRel_listFace.swap (isFaceRel_listFace.rot h))))
        (by rw [List.head?_reverse, hv'.last]))
      fun c hc => by
        rcases List.mem_append.1 hc with hc | hc
        · exact ⟨hv.sheet c hc, hv.support c hc⟩
        · have hc' := List.mem_reverse.1 (List.mem_of_mem_tail hc)
          exact ⟨hv'.sheet c hc', hv'.support c hc'⟩
    obtain ⟨m, hm⟩ := hσ₁.moves_of_null (w := v) (w' := v') (b := b)
      (by
        obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 (show (a : ℕ) ∈ d₁.2.flatten by
          obtain ⟨l, hl, -, hsupp⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1
            (hv.sheet a (List.mem_of_head? hv.head)).1
          exact List.mem_flatten.2 ⟨l, hl, not_not.1 fun h => by simpa using hsupp a h⟩)
        exact ⟨l, hl, hal, hal, hal⟩)
      hv.head hv'.head hv.last hv'.last hv.chain hv'.chain ⟨n, hn⟩
    have he := hσ.eq_of_moves (hπ₁.movesWithin hm)
    rwa [walkProd_image_steps hπ₁, walkProd_image_steps hπ₁] at he
  have hconn : ∀ z ∈ U, ∀ z' ∈ U, segment ℝ z z' ⊆ U →
      ∃ v, IsSheetWalk d₁ q U f₁ pos {i | z i ≠ 0 ∨ z' i ≠ 0} v (A z) (A z') ∧
        v.length ≤ 4 * w + 2 := by
    intro z hz z' hz' hseg
    obtain ⟨-, -, -, -, -, u, hu, huz, hua⟩ := hA z hz
    obtain ⟨-, -, -, -, -, u', hu', huz', hua'⟩ := hA z' hz'
    obtain ⟨v, h₀, h₁, hc, hlen, hv⟩ := hjoin u hu u' hu' (by rwa [huz, huz']) _ _ hua hua'
    exact ⟨v, ⟨h₀, h₁, hc, fun c hc => (hv c hc).1,
      fun c hc i hi => by simpa [huz, huz'] using (hv c hc).2 i hi⟩, hlen⟩
  -- edges of the triangulation
  have hTU : ∀ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ⊆ U :=
    fun t ht z hz => hcover.subset (mem_biUnion ht hz)
  have hfill : ∀ {z z'}, triangleFill T z z z' → z ∈ U ∧ z' ∈ U ∧ segment ℝ z z' ⊆ U :=
    fun ⟨t, ht, hz, _, hz'⟩ =>
      ⟨hTU t ht (subset_convexHull ℝ _ hz), hTU t ht (subset_convexHull ℝ _ hz'),
        ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hz)
          (subset_convexHull ℝ _ hz')).trans (hTU t ht)⟩
  set ι : (Fin (dY.1 + 1) → ℝ) → (Fin (dY.1 + 1) → ℝ) → G :=
    fun a b => σ (κ a).1 (κ b).1 with hι
  have hιmap : ∀ W, walkProd σ (W.map fun r => (κ r).1) = walkProd ι W :=
    fun W => walkProd_map σ _ W
  have hπex : ∀ z z', ∃ p : List (Fin (dY.1 + 1) → ℝ), p.head? = some (F z) ∧
      p.getLast? = some (F z') ∧ (z = z' → p = [F z]) ∧
      (({z, z'} : Finset (Fin (d.1 + 1) → ℝ)) ∈ TriangleSurface.boundary T → z ≠ z' →
        p = [g (P z), g (P z')]) ∧
      (triangleFill T z z z' → p.IsChain (fun a b => triangleFill R a a b) ∧
        p.length ≤ (w + 1) * (4 * w + 2) + 1 ∧
        ∀ (t : Fin (tetraList d).length) (v : List (Fin (d₁.1 + 1))),
          (∀ i, z i ≠ 0 ∨ z' i ≠ 0 → i ∈ range (Vd t)) →
          IsSheetWalk d₁ q U f₁ pos (range (Vd t)) v (A z) (A z') →
            walkProd ι p = walkProd ψ v) := by
    intro z z'
    by_cases hzz : z = z'
    · subst hzz
      refine ⟨[F z], rfl, rfl, fun _ => rfl, fun _ h => absurd rfl h, fun h =>
        ⟨List.isChain_singleton _, by simp, fun t v hsupp hv => ?_⟩⟩
      rw [walkProd_singleton, huniq t hv (v' := [A z]) ⟨rfl, rfl, List.isChain_singleton _,
        fun c hc => by
          obtain rfl := List.mem_singleton.1 hc
          exact (hA z (hfill h).1).2.2.2.2.1,
        fun c hc i hi => by
          obtain rfl := List.mem_singleton.1 hc
          exact hsupp i (Or.inl (hAsupp (hfill h).1 i hi))⟩, walkProd_singleton]
    by_cases hbd : ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)) ∈ TriangleSurface.boundary T
    · -- on the boundary the steps are edges of the target
      have hv : ∀ a ∈ ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)),
          a ∈ TriangleSurface.vertices (TriangleSurface.boundary T) := fun a ha =>
        TriangleSurface.mem_vertices.2 ⟨_, hbd, ha⟩
      have he : ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)) ∈ edges T := (Finset.mem_filter.1 hbd).1
      obtain ⟨-, t₀, ht₀, hzt⟩ := TriangleSurface.mem_edges.1 he
      obtain ⟨hzU, hzU', hseg⟩ := hfill (z := z) (z' := z')
        ⟨t₀, ht₀, hzt (by simp), hzt (by simp), hzt (by simp)⟩
      have hFg : ∀ a ∈ ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)), F a = g (P a) := fun a ha => by
        have haU : a ∈ U := hTU t₀ ht₀ (subset_convexHull ℝ _ (hzt ha))
        obtain ⟨h1, h2, h3, h4, -⟩ := hA a haU
        exact (hmatch a (hv a ha) _ _ h1 h2 h3 h4 (hAsupp haU)).symm
      obtain ⟨-, r₀, hr₀, hzr⟩ := TriangleSurface.mem_edges.1
        (Finset.mem_filter.1 (hedge z (hv z (by simp)) z' (hv z' (by simp)) hbd)).1
      refine ⟨[g (P z), g (P z')], by rw [hFg z (by simp)]; rfl, by rw [hFg z' (by simp)]; rfl,
        fun h => absurd h hzz, fun _ _ => rfl, fun _ =>
        ⟨List.isChain_pair.2 ⟨r₀, hr₀, hzr (by simp), hzr (by simp), hzr (by simp)⟩, ?_,
          fun t v hsupp hvw => ?_⟩⟩
      · simp only [List.length_cons, List.length_nil]
        nlinarith
      obtain ⟨v₀, hv₀, -⟩ := hconn z hzU z' hzU' hseg
      rw [huniq t hvw ⟨hv₀.head, hv₀.last, hv₀.chain, hv₀.sheet,
        fun c hc i hi => hsupp i (hv₀.support c hc i hi)⟩]
      -- the middle of the edge carries both ends
      set m₀ : Fin (d.1 + 1) → ℝ := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z' with hm₀
      have hm₀e : m₀ ∈ edgeSet (tetrahedraSpace d) := hTb _ hbd (by
        rw [Finset.coe_pair, convexHull_pair]
        exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)
      have hm₀d := edgeSet_subset _ hm₀e
      have hm₀fr := (hfr _ hm₀d).1 hm₀e
      have hUnn : ∀ p ∈ U, ∀ i, 0 ≤ p i := fun p hp i => by
        obtain ⟨-, -, -, -, -, u, hu, hup, -⟩ := hA p hp
        obtain ⟨-, -, h, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1
          (hU.mapsTo_collapse hu.1)
        exact hup ▸ h.1 i
      have hsupp₀ : ∀ i, z i ≠ 0 ∨ z' i ≠ 0 → m₀ i ≠ 0 := fun i hi h0 => by
        have := hUnn z hzU i
        have := hUnn z' hzU' i
        simp only [m₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
        rcases hi with hi | hi <;> exact hi (by linarith)
      have hfront : ∀ u ∈ tetrahedraSpace d₁, (∀ i, q u i ≠ 0 → m₀ i ≠ 0) →
          P (L u) ∈ frontier X := fun u hu hq => by
        refine hp.frontier_faces m₀ hm₀d (L u) ?_ (fun i hi => ?_) hm₀fr
        · exact cutComplement_subset_space hd hU.label x (hU.image_place ▸ mem_image_of_mem L hu)
        · exact (hU.supp_collapse u hu i).1 (not_not.1 fun h => hq i h hi)
      obtain ⟨l, hl, -, hlsupp⟩ :=
        NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hp.map_mem_space hm₀fr)
      have hf₁ : ∀ c ∈ v₀, ((f₁ c : Fin (dY.1 + 1)) : ℕ) ∈ l := fun c hc => by
        have hcS := hv₀.sheet c hc
        obtain ⟨k, hk, -, hks⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hcS.1
        have hcf : (c : ℕ) ∈ d₁.2.flatten :=
          List.mem_flatten.2 ⟨k, hk, not_not.1 fun h => by simpa using hks c h⟩
        obtain ⟨i, hi, hfi⟩ := hU.approximates c hcf (hfront _ hcS.1
          fun i hi => hsupp₀ i (hv₀.support c hc i hi))
        have hiq : q (Pi.single c 1) i ≠ 0 := fun h =>
          hi ((hU.supp_collapse _ hcS.1 i).1 h)
        exact hfi ▸ not_not.1 fun h => hp.approximates m₀ hm₀d hm₀fr i
          (hsupp₀ i (hv₀.support c hc i hiq)) (hlsupp _ h)
      have hstepval : v₀.IsChain fun c c' => ψ c c' = σ (f₁ c) (f₁ c') := by
        refine (List.isChain_iff_forall_rel_of_append_cons_cons.2 fun {c c' l₁ l₂} he => ?_)
        have hc : c ∈ v₀ := by simp [he]
        have hc' : c' ∈ v₀ := by simp [he]
        by_cases hcc : c = c'
        · rw [← hcc, hψself, hσ.self]
        obtain ⟨k, hk, hck, -, hck'⟩ :=
          List.isChain_iff_forall_rel_of_append_cons_cons.1 hv₀.chain he
        set u : Fin (d₁.1 + 1) → ℝ := (1 / 2 : ℝ) • Pi.single c 1 + (1 / 2 : ℝ) • Pi.single c' 1
        have hu : u ∈ tetrahedraSpace d₁ := by
          refine NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨k, hk,
            convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ c) (single_mem_stdSimplex ℝ c')
              (by norm_num) (by norm_num) (by norm_num), fun i hi => ?_⟩
          simp [u, show i ≠ c from fun h => hi (h ▸ hck), show i ≠ c' from fun h => hi (h ▸ hck')]
        have hπe : π₁ c c' = [f₁ c, f₁ c'] := by
          refine hU.walk_frontier u hu (hfront u hu fun i hi => hsupp₀ i ?_) c c'
            (by simp [u, hcc]) (by simp [u, Ne.symm hcc]) hcc
          by_contra hboth
          push Not at hboth
          have h1 : q (Pi.single c 1) i = 0 :=
            not_not.1 fun h => (hv₀.support c hc i h).elim (· hboth.1) (· hboth.2)
          have h2 : q (Pi.single c' 1) i = 0 :=
            not_not.1 fun h => (hv₀.support c' hc' i h).elim (· hboth.1) (· hboth.2)
          simp [u, map_add, map_smul, h1, h2] at hi
        simp only [ψ, hπe, walkProd_cons_cons, walkProd_singleton, mul_one]
      rw [walkProd_eq_of_steps hstepval, ← walkProd_map σ f₁,
        hσ.eq_filled (S := {i | (i : ℕ) ∈ l}) (fun a ha b hb c hc => ⟨l, hl, ha, hb, hc⟩)
          (u := f₁ (A z)) (v := f₁ (A z')) (fun a ha => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
            exact hf₁ c hc)
          (by rw [List.head?_map, hv₀.head]; rfl) (by rw [List.getLast?_map, hv₀.last]; rfl),
        walkProd_cons_cons, walkProd_singleton, mul_one, ← hFg z (by simp), ← hFg z' (by simp)]
      simp only [ι, hκF hzU, hκF hzU']
    by_cases hfz : triangleFill T z z z'
    · obtain ⟨hzU, hzU', hseg⟩ := hfill hfz
      obtain ⟨v, hv, hlen⟩ := hconn z hzU z' hzU' hseg
      obtain ⟨h1, h2, h3, h4, -⟩ := hA z hzU
      obtain ⟨h1', h2', h3', h4', -⟩ := hA z' hzU'
      obtain ⟨W, hW₀, hW₁, hWc, hWl, hWv⟩ := hU.exists_surfaceWalk hσ hside
        (fun a b hc hp => (hκ a b hc hp).2) hstep hv.head hv.last hv.chain hv.sheet h1 h1' h2 h3 h4
        h2' h3' h4'
      refine ⟨W, hW₀, hW₁, fun h => absurd h hzz, fun h => absurd h hbd, fun _ =>
        ⟨hWc, (hWl.trans (Nat.mul_le_mul_left _ hlen)).trans (Nat.le_succ _), fun t v' hsupp hv' =>
          ?_⟩⟩
      rw [← hιmap, hWv]
      exact huniq t ⟨hv.head, hv.last, hv.chain, hv.sheet,
        fun c hc i hi => hsupp i (hv.support c hc i hi)⟩ hv'
    · exact ⟨[F z, F z'], rfl, rfl, fun h => absurd h hzz, fun h => absurd h hbd,
        fun h => absurd h hfz⟩
  choose π hπ₀ hπ₁' hπself hπbd hπT using hπex
  -- walks of the target with one value
  obtain ⟨GR, _, σR, hσR⟩ := exists_walkValue (isFaceRel_triangleFill R)
  have hκmove : ∀ {n : ℕ} {W W' : List _}, MovesWithin (triangleFill R) n W W' →
      walkProd ι W = walkProd ι W' := fun h => by
    rw [← hιmap, ← hιmap]
    exact hσ.eq_of_moves (h.map hface)
  have hback : ∀ {W W' : List _} {a b}, triangleFill R a a a → W.head? = some a →
      W'.head? = some a → W.getLast? = some b → W'.getLast? = some b →
      W.IsChain (fun p q => triangleFill R p p q) → W'.IsChain (fun p q => triangleFill R p p q) →
      walkProd ι W = walkProd ι W' → ∃ n, MovesWithin (triangleFill R) n W W' := by
    intro W W' a b ha h₀ h₀' h₁ h₁' hc hc' he
    have hrev : W'.reverse.IsChain fun p q => triangleFill R p p q :=
      List.isChain_reverse.2 (hc'.imp fun _ _ ⟨t, ht, hx, _, hy⟩ => ⟨t, ht, hy, hy, hx⟩)
    have hh : W'.reverse.head? = some b := by rw [List.head?_reverse, h₁']
    have hloop := isChain_join hc h₁ hrev hh
    have hl₀ : (W ++ W'.reverse.tail).head? = some a := by rw [List.head?_append, h₀]; rfl
    have hl₁ : (W ++ W'.reverse.tail).getLast? = some a :=
      getLast?_join h₁ hh (by rw [List.getLast?_reverse, h₀'])
    have hιinv : ∀ p q, ι q p = (ι p q)⁻¹ := fun p q => hσ.inv _ _
    refine hσR.moves_of_null ha h₀ h₀' h₁ h₁' hc hc' (hRnull _ a ha hl₀ hl₁ hloop
      (hσ.moves (a := (κ a).1) (b := (κ a).1) (hface a a a ha) ?_ rfl ?_ rfl ?_
        (List.isChain_singleton _) ?_))
    · rw [List.head?_map, hl₀]; rfl
    · rw [List.getLast?_map, hl₁]; rfl
    · exact List.isChain_map_of_isChain _ (fun p q h => hface p p q h) hloop
    · rw [hιmap, walkProd_join_tail ι h₁ hh, walkProd_reverse ι hιinv, he, mul_inv_cancel,
        walkProd_singleton]
  -- the faces
  have hfaces : ∀ a b c, triangleFill T a b c →
      ∃ n, MovesWithin (triangleFill R) n (π a b ++ (π b c).tail) (π a c) := by
    rintro a b c ⟨t, ht, ha, hb, hc⟩
    obtain ⟨u, hu⟩ := htetra t ht
    have hab : triangleFill T a a b := ⟨t, ht, ha, ha, hb⟩
    have hbc : triangleFill T b b c := ⟨t, ht, hb, hb, hc⟩
    have hac : triangleFill T a a c := ⟨t, ht, ha, ha, hc⟩
    have hwalk : ∀ {p r}, p ∈ t → r ∈ t → ∃ v, IsSheetWalk d₁ q U f₁ pos (range (Vd u)) v (A p)
        (A r) ∧ walkProd ι (π p r) = walkProd ψ v := fun {p r} hp hr => by
      have hpr : triangleFill T p p r := ⟨t, ht, hp, hp, hr⟩
      obtain ⟨h1, h2, h3⟩ := hfill hpr
      obtain ⟨v, hv, -⟩ := hconn p h1 r h2 h3
      have hsupp : ∀ i, p i ≠ 0 ∨ r i ≠ 0 → i ∈ range (Vd u) := fun i hi =>
        hi.elim (hu p hp i) (hu r hr i)
      have hv' : IsSheetWalk d₁ q U f₁ pos (range (Vd u)) v (A p) (A r) :=
        ⟨hv.head, hv.last, hv.chain, hv.sheet, fun e he i hi => hsupp i (hv.support e he i hi)⟩
      exact ⟨v, hv', (hπT p r hpr).2.2 u v hsupp hv'⟩
    obtain ⟨v₁, hv₁, e₁⟩ := hwalk ha hb
    obtain ⟨v₂, hv₂, e₂⟩ := hwalk hb hc
    obtain ⟨v₃, hv₃, e₃⟩ := hwalk ha hc
    refine hback (hFdiag (hfill hab).1) (by rw [List.head?_append, hπ₀]; rfl) (hπ₀ a c)
      (getLast?_join (hπ₁' a b) (hπ₀ b c) (hπ₁' b c)) (hπ₁' a c)
      (isChain_join (hπT a b hab).1 (hπ₁' a b) (hπT b c hbc).1 (hπ₀ b c)) (hπT a c hac).1 ?_
    rw [walkProd_join_tail ι (hπ₁' a b) (hπ₀ b c), e₁, e₂, e₃,
      ← walkProd_join_tail ψ hv₁.last hv₂.head]
    exact huniq u ⟨by rw [List.head?_append, hv₁.head]; rfl,
      getLast?_join hv₁.last hv₂.head hv₂.last,
      isChain_join hv₁.chain hv₁.last hv₂.chain hv₂.head,
      fun e he => (List.mem_append.1 he).elim (hv₁.sheet e)
        fun h => hv₂.sheet e (List.mem_of_mem_tail h),
      fun e he => (List.mem_append.1 he).elim (hv₁.support e)
        fun h => hv₂.support e (List.mem_of_mem_tail h)⟩ hv₃
  let cost : (Fin (d.1 + 1) → ℝ) × (Fin (d.1 + 1) → ℝ) × (Fin (d.1 + 1) → ℝ) → ℕ := fun p =>
    if h : triangleFill T p.1 p.2.1 p.2.2 then (hfaces _ _ _ h).choose else 0
  let verts := TriangleSurface.vertices T
  have hwm : IsWalkMap (triangleFill T) (triangleFill R) ((w + 1) * (4 * w + 2))
      ((verts ×ˢ verts ×ˢ verts).sup cost) F π := by
    refine ⟨fun a => hπself a a rfl, fun a b => ⟨hπ₀ a b, hπ₁' a b⟩,
      fun a b h => ⟨(hπT a b h).1, (hπT a b h).2.1⟩, fun a b c h => ?_⟩
    have hmem : ((a, b, c) : _ × _ × _) ∈ verts ×ˢ verts ×ˢ verts := by
      obtain ⟨t, ht, ha, hb, hc⟩ := h
      simp only [verts, Finset.mem_product, TriangleSurface.mem_vertices]
      exact ⟨⟨t, ht, ha⟩, ⟨t, ht, hb⟩, t, ht, hc⟩
    have hle := Finset.le_sup (f := cost) hmem
    simp only [cost, dif_pos h] at hle
    exact (hfaces a b c h).choose_spec.mono hle
  have hB : IsSurfaceBinding w dY d Vd U d₁ q f₁ π₁ pos σ T R κ A A' F π := by
    refine ⟨hA, fun c hc => ?_, fun z => rfl, fun z hz => hκF hz, ⟨_, hwm⟩,
      fun z z' h t v hsupp hv => (hιmap _).trans ((hπT z z' h).2.2 t v hsupp hv), hconn, hψrev⟩
    obtain ⟨-, -, -, -, -, u, huS, huz, hua⟩ := hA _ hc.2.1
    obtain ⟨v, -, huniq'⟩ := hU.existsUnique_endSheet hside hswap hc.2.1
    have he := (huniq' u ⟨huS, huz⟩).trans (huniq' _ ⟨hc, rfl⟩).symm
    by_contra hne
    exact hua (by rw [he]; exact Pi.single_eq_of_ne (M := fun _ => ℝ) hne _)
  refine ⟨A, A', F, π, hB, fun z hz => ?_, fun e he z hz z' hz' hne => ?_, ?_⟩
  · obtain ⟨e, he, hze⟩ := TriangleSurface.mem_vertices.1 hz
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1
    have hzU : z ∈ U := hTU t ht (subset_convexHull ℝ _ (het hze))
    obtain ⟨h1, h2, h3, h4, -⟩ := hA z hzU
    exact (hmatch z hz _ _ h1 h2 h3 h4 (hAsupp hzU)).symm
  · refine hπbd z z' ?_ hne
    obtain ⟨hcard, -⟩ := TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1
    have hsub : ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)) ⊆ e := by
      simp [Finset.insert_subset_iff, hz, hz']
    rwa [Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])]
  intro u z hu₀ hu₁ hz hu ⟨n, hn⟩
  exact hU.moves_of_null_image hd hσ hTP hcover htetra hface hB (fun _ h => hFdiag h) hu₀ hu₁ hz
    hu hn

end LowDimensionalTopology.Tower
