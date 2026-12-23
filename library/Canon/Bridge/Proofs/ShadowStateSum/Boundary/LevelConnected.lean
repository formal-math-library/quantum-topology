/-
The level set around a shadow of a connected manifold is connected.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Setting
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Level
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Transfer
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# Connectedness of the level set

An elementary collapse keeps the vertices of the smaller complex joined by its edges, so a
polyhedron onto which a connected one collapses is connected.  Around a connected subcomplex of
dimension at most two in a 4-manifold the level set is a union of slices of the top simplices with
a vertex in it, and neighbours among them share a point over a common facet.

## Main results

* `Canon.ShadowRow.isPreconnected_of_polyhedronCollapses`: collapses keep connectedness.
* `Canon.ShadowRow.isConnected_levelSet`: the level set is connected.
* `Canon.ShadowRow.IsSetting.isConnected_levelSet`: that of a shadow of a connected manifold.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Relation

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- Two points are vertices of one face. -/
def InFace (L : SimplicialComplex ℝ E) (x y : E) : Prop :=
  ∃ t ∈ L.faces, x ∈ t ∧ y ∈ t

omit [DecidableEq E] in
/-- An elementary collapse keeps the vertices that stay joined. -/
theorem reflTransGen_inFace_collapse {M N : SimplicialComplex ℝ E}
    (h : IsElementaryCollapse M N) {x y : E} (hx : {x} ∈ N.faces) (hy : {y} ∈ N.faces)
    (hxy : ReflTransGen (InFace M) x y) : ReflTransGen (InFace N) x y := by
  classical
  obtain ⟨σ, τ, hσ, hτ, hτσ, hc, -, hN⟩ := h
  obtain ⟨a, haσ, haτ⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : τ.card < σ.card)
  have hpos := (M.nonempty_of_mem_faces hτ).card_pos
  have hmem : ∀ t ∈ M.faces, t ≠ σ → t ≠ τ → t ∈ N.faces := fun t ht h1 h2 =>
    hN.superset ⟨ht, fun h => h.elim h1 fun h => h2 (mem_singleton_iff.1 h)⟩
  -- a free vertex goes to its neighbour
  let r : E → E := fun z => if τ = {z} then a else z
  have hr : ∀ z, {z} ∈ N.faces → r z = z := fun z hz => if_neg fun e =>
    (hN.subset hz).2 (.inr (mem_singleton_iff.2 e.symm))
  have key : ∀ x y, InFace M x y → ReflTransGen (InFace N) (r x) (r y) := by
    rintro x y ⟨t, ht, hxt, hyt⟩
    by_cases htN : t ∈ N.faces
    · have hv : ∀ z ∈ t, {z} ∈ N.faces := fun z hz =>
        N.down_closed htN (Finset.singleton_subset_iff.2 hz) (Finset.singleton_nonempty z)
      rw [hr x (hv x hxt), hr y (hv y hyt)]
      exact .single ⟨t, htN, hxt, hyt⟩
    have htσ : t ⊆ σ := by
      by_contra hts
      exact htN (hmem t ht (fun e => hts e.subset) fun e => hts (e ▸ hτσ))
    rcases Nat.lt_or_ge 1 τ.card with hτc | hτc
    · have hr' : ∀ z, r z = z := fun z => if_neg fun e => by simp [e] at hτc
      rw [hr', hr']
      have hedge : ∀ u ∈ σ, ∀ w ∈ σ, ({u, w} : Finset E) ≠ τ → InFace N u w := by
        refine fun u hu w hw hne => ⟨{u, w}, hmem _ (M.down_closed hσ
          (by simp [Finset.insert_subset_iff, hu, hw]) ⟨u, by simp⟩) (fun e => ?_) hne,
          by simp, by simp⟩
        have := Finset.card_le_two (a := u) (b := w)
        rw [e] at this
        omega
      by_cases he : ({x, y} : Finset E) = τ
      · exact .head (hedge x (htσ hxt) a haσ fun e => haτ (e.subset (by simp)))
          (.single (hedge a haσ y (htσ hyt) fun e => haτ (e.subset (by simp))))
      · exact .single (hedge x (htσ hxt) y (htσ hyt) he)
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (by omega : τ.card = 1)
      have hra : ∀ z ∈ σ, r z = a := fun z hz => by
        by_cases hzv : ({v} : Finset E) = {z}
        · exact if_pos hzv
        · refine (if_neg hzv).trans ?_
          have hσ2 : σ = {v, a} := (Finset.eq_of_subset_of_card_le
            (by simp [Finset.insert_subset_iff, haσ, hτσ (Finset.mem_singleton_self v)])
            (by rw [Finset.card_pair (fun e => haτ (Finset.mem_singleton.2 e.symm)), hc,
              Finset.card_singleton])).symm
          rw [hσ2, Finset.mem_insert, Finset.mem_singleton] at hz
          exact hz.resolve_left fun e => hzv (e ▸ rfl)
      rw [hra x (htσ hxt), hra y (htσ hyt)]
  rw [← hr x hx, ← hr y hy]
  exact hxy.lift' r key

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- A complex whose vertices are joined is connected. -/
theorem isPreconnected_space_of_inFace {L : SimplicialComplex ℝ E}
    (h : ∀ x y, {x} ∈ L.faces → {y} ∈ L.faces → ReflTransGen (InFace L) x y) :
    IsPreconnected L.space := by
  have hS : L.space = ⋃ t ∈ L.faces, convexHull ℝ (t : Set E) := rfl
  rw [hS]
  refine IsPreconnected.biUnion_of_reflTransGen
    (fun t _ => (convex_convexHull ℝ _).isPreconnected) fun s hs t ht => ?_
  obtain ⟨x, hx⟩ := L.nonempty_of_mem_faces hs
  obtain ⟨y, hy⟩ := L.nonempty_of_mem_faces ht
  have hvert : ∀ {t : Finset E}, t ∈ L.faces → ∀ {z}, z ∈ t → ({z} : Finset E) ∈ L.faces :=
    fun {t} ht {z} hz =>
      L.down_closed ht (Finset.singleton_subset_iff.2 hz) (Finset.singleton_nonempty z)
  let R := fun i j : Finset E =>
    (convexHull ℝ (i : Set E) ∩ convexHull ℝ (j : Set E)).Nonempty ∧ i ∈ L.faces
  have key : ∀ y, ReflTransGen (InFace L) x y →
      ∃ s' ∈ L.faces, y ∈ s' ∧ ReflTransGen R s s' := by
    intro y hxy
    induction hxy with
    | refl => exact ⟨s, hs, hx, .refl⟩
    | @tail u w _ huw ih =>
      obtain ⟨s', hs', hu, hchain⟩ := ih
      obtain ⟨t', ht', hu', hw⟩ := huw
      exact ⟨t', ht', hw, hchain.tail
        ⟨⟨u, subset_convexHull ℝ _ hu, subset_convexHull ℝ _ hu'⟩, hs'⟩⟩
  obtain ⟨s', hs', hy', hchain⟩ := key y (h x y (hvert hs hx) (hvert ht hy))
  exact hchain.tail ⟨⟨y, subset_convexHull ℝ _ hy', subset_convexHull ℝ _ hy⟩, hs'⟩

/-- A polyhedron onto which a connected one collapses is connected. -/
theorem isPreconnected_of_polyhedronCollapses {P Q : Set E} (hP : IsPreconnected P)
    (h : PolyhedronCollapses P Q) : IsPreconnected Q := by
  obtain ⟨S, L, hS, rfl, rfl, hSL⟩ := h
  refine isPreconnected_space_of_inFace ?_
  have hbase : ∀ x y, {x} ∈ S.faces → {y} ∈ S.faces → ReflTransGen (InFace S) x y :=
    fun x y hx hy => (HandleCalculus.reflTransGen_edge hS hP hx hy).lift id
      fun a b hab => ⟨_, hab.2, by simp, by simp⟩
  suffices H : L.faces ⊆ S.faces ∧
      ∀ x y, {x} ∈ L.faces → {y} ∈ L.faces → ReflTransGen (InFace L) x y from H.2
  induction hSL with
  | refl => exact ⟨subset_rfl, hbase⟩
  | @tail M N _ hstep ih =>
    have hsub : N.faces ⊆ M.faces := by
      obtain ⟨σ, τ, -, -, -, -, -, hN⟩ := hstep
      exact hN.subset.trans sdiff_subset
    exact ⟨hsub.trans ih.1, fun x y hx hy =>
      reflTransGen_inFace_collapse hstep hx hy (ih.2 x y (hsub hx) (hsub hy))⟩

variable {K : SimplicialComplex ℝ E} {X : Set E}

omit [DecidableEq E] in
/-- The slice of a simplex is convex. -/
theorem convex_slice {t : Finset E} (ht : t ∈ K.faces) :
    Convex ℝ (levelSet K X ∩ convexHull ℝ (t : Set E)) := by
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep ht) (X.indicator (1 : E → ℝ))
  have heq : levelSet K X ∩ convexHull ℝ (t : Set E) =
      g.toAffineMap ⁻¹' {1 / 2} ∩ convexHull ℝ (t : Set E) := by
    ext x
    refine ⟨fun h => ⟨(vertexMap_eq_affine ht h.2 hg).symm.trans h.1.2, h.2⟩,
      fun h => ⟨⟨K.convexHull_subset_space ht h.2, ?_⟩, h.2⟩⟩
    exact (vertexMap_eq_affine ht h.2 hg).trans h.1
  rw [heq]
  exact ((convex_singleton _).affine_preimage g.toAffineMap).inter (convex_convexHull ℝ _)

omit [DecidableEq E] in
/-- The midpoint of an edge leaving the subcomplex is in the level set. -/
theorem midpoint_mem_slice {t : Finset E} (ht : t ∈ K.faces) {u w : E} (hu : u ∈ t) (hw : w ∈ t)
    (huX : u ∈ X) (hwX : w ∉ X) :
    midpoint ℝ u w ∈ levelSet K X ∩ convexHull ℝ (t : Set E) := by
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep ht) (X.indicator (1 : E → ℝ))
  have hmem : midpoint ℝ u w ∈ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hw)
      (midpoint_mem_segment u w)
  refine ⟨⟨K.convexHull_subset_space ht hmem, (vertexMap_eq_affine ht hmem hg).trans ?_⟩, hmem⟩
  show g.toAffineMap (midpoint ℝ u w) = 1 / 2
  rw [g.toAffineMap.map_midpoint, ContinuousAffineMap.coe_toAffineMap, hg u hu, hg w hw,
    indicator_of_mem huX, indicator_of_notMem hwX, midpoint_eq_smul_add]
  norm_num

/-- **The level set around a connected subcomplex of dimension at most two is connected.** -/
theorem isConnected_levelSet (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hconn : IsConnected (restrict K X).space) :
    IsConnected (levelSet K X) := by
  classical
  have hKX : (restrict K X).faces.Finite := hK.1.subset fun _ hs => hs.1
  -- the top simplices at the vertices in `X`
  let S : Set (Finset E) := {t | t ∈ K.faces ∧ t.card = 5 ∧ ∃ u ∈ t, u ∈ X}
  have hout : ∀ t ∈ K.faces, 3 < t.card → ∃ w ∈ t, w ∉ X := fun t ht h3 => by
    by_contra! hall
    have := hcard t ⟨ht, hall⟩
    omega
  have hcover : levelSet K X = ⋃ t ∈ S, levelSet K X ∩ convexHull ℝ (t : Set E) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun t _ => inter_subset_left)
    obtain ⟨s, hs, hxs, hr, -⟩ := exists_carrier hx
    obtain ⟨u, hu⟩ := (restrict K X).nonempty_of_mem_faces hr
    obtain ⟨t, ht, hst, htc⟩ := HandleCalculus.exists_topFace hK hs
    exact mem_biUnion (x := t) ⟨ht, htc, u, hst (Finset.mem_filter.1 hu).1,
      (Finset.mem_filter.1 hu).2⟩
      ⟨hx, convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hxs)⟩
  refine ⟨?_, hcover ▸ IsPreconnected.biUnion_of_reflTransGen
    (fun t ht => (convex_slice ht.1).isPreconnected) fun s hs t ht => ?_⟩
  · obtain ⟨x, hx⟩ := hconn.nonempty
    obtain ⟨r, hr, -⟩ := mem_space_iff.1 hx
    obtain ⟨u, hu⟩ := (restrict K X).nonempty_of_mem_faces hr
    obtain ⟨t, ht, hrt, htc⟩ := HandleCalculus.exists_topFace hK hr.1
    obtain ⟨w, hw, hwX⟩ := hout t ht (by omega)
    exact ⟨_, (midpoint_mem_slice ht (hrt hu) hw (hr.2 hu) hwX).1⟩
  let R := fun i j : Finset E => ((levelSet K X ∩ convexHull ℝ (i : Set E)) ∩
    (levelSet K X ∩ convexHull ℝ (j : Set E))).Nonempty ∧ i ∈ S
  -- the simplices at one vertex
  have hstar : ∀ u ∈ X, ∀ a ∈ K.faces, ∀ b ∈ K.faces, a.card = 5 → b.card = 5 → u ∈ a → u ∈ b →
      ReflTransGen R a b := by
    intro u huX a ha b hb hac hbc hua hub
    have huK : ({u} : Finset E) ∈ K.faces :=
      K.down_closed ha (Finset.singleton_subset_iff.2 hua) (Finset.singleton_nonempty u)
    have hlink : ∀ r ∈ K.faces, u ∈ r → r.card = 5 → r.erase u ∈ (K.link {u}).faces := by
      intro r hr hur hrc
      refine ⟨K.down_closed hr (Finset.erase_subset u r) ?_,
        Finset.disjoint_singleton_left.2 (Finset.notMem_erase u r),
        by rwa [← Finset.insert_eq, Finset.insert_erase hur]⟩
      exact Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hur]; omega)
    have hfin := HandleCalculus.finite_link hK.1 {u}
    have hball := hK.2 u huK
    have hchain := HandleCalculus.reflTransGen_shareFacet (m := 2)
      (HandleCalculus.isCombinatorialManifoldWithBoundary_sphere_or_ball hfin hball)
      (HandleCalculus.isPreconnected_space_sphere_or_ball hfin hball)
      (hlink a ha hua hac) (by rw [Finset.card_erase_of_mem hua]; omega)
      (hlink b hb hub hbc) (by rw [Finset.card_erase_of_mem hub]; omega)
    refine (congrArg₂ (ReflTransGen R) (Finset.insert_erase hua) (Finset.insert_erase hub)).mp
      (hchain.lift (insert u) ?_)
    rintro p q ⟨⟨-, hup, hp⟩, ⟨-, huq, hq⟩, hpc, hqc, hpq⟩
    rw [Finset.disjoint_singleton_left] at hup huq
    rw [← Finset.insert_eq] at hp hq
    have hf : insert u (p ∩ q) ∈ K.faces := K.down_closed hp
      (Finset.insert_subset_insert u Finset.inter_subset_left) (Finset.insert_nonempty _ _)
    obtain ⟨w, hw, hwX⟩ := hout _ hf (by
      rw [Finset.card_insert_of_notMem fun h => hup (Finset.mem_inter.1 h).1]; omega)
    exact ⟨⟨midpoint ℝ u w,
      midpoint_mem_slice hp (Finset.mem_insert_self u p)
        (Finset.insert_subset_insert u Finset.inter_subset_left hw) huX hwX,
      midpoint_mem_slice hq (Finset.mem_insert_self u q)
        (Finset.insert_subset_insert u Finset.inter_subset_right hw) huX hwX⟩,
      hp, by rw [Finset.card_insert_of_notMem hup, hpc], u, Finset.mem_insert_self u p, huX⟩
  obtain ⟨hs, hsc, u, hus, huX⟩ := hs
  obtain ⟨ht, htc, w, hwt, hwX⟩ := ht
  have hvert : ∀ {a : Finset E}, a ∈ K.faces → ∀ {z}, z ∈ a → z ∈ X →
      ({z} : Finset E) ∈ (restrict K X).faces := fun {a} ha {z} hz hzX =>
    ⟨K.down_closed ha (Finset.singleton_subset_iff.2 hz) (Finset.singleton_nonempty z), by
      simpa using hzX⟩
  have key : ∀ z, ReflTransGen (fun x y => x ≠ y ∧ ({x, y} : Finset E) ∈ (restrict K X).faces)
      u z → ∀ a ∈ K.faces, a.card = 5 → z ∈ a → ReflTransGen R s a := by
    intro z huz
    induction huz with
    | refl => exact fun a ha hac hua => hstar u huX s hs a ha hsc hac hus hua
    | @tail y z _ hyz ih =>
      intro a ha hac hza
      obtain ⟨b, hb, hsub, hbc⟩ := HandleCalculus.exists_topFace hK hyz.2.1
      exact (ih b hb hbc (hsub (by simp))).trans
        (hstar z (hyz.2.2 (by simp)) b hb a ha hbc hac (hsub (by simp)) hza)
  exact key w (HandleCalculus.reflTransGen_edge hKX hconn.isPreconnected (hvert hs hus huX)
    (hvert ht hwt hwX)) t ht htc hwt

/-- **The level set of a shadow of a connected manifold is connected.** -/
theorem IsSetting.isConnected_levelSet {W T : SimplicialComplex ℝ E} {oW : W.Orientation 4}
    {g : E → (Fin 4 → ℝ) → E} (h : IsSetting oW X T K g) (hW : IsConnected W.space)
    (hX : X.Nonempty) (hcol : PolyhedronCollapses W.space X) :
    IsConnected (levelSet K X) :=
  ShadowRow.isConnected_levelSet h.isManifold h.card_le <| by
    rw [space_restrict, h.fullSet_eq]
    exact ⟨hX, isPreconnected_of_polyhedronCollapses hW.isPreconnected hcol⟩

end Canon.ShadowRow

end
