import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.FareySet.SurfaceFeed

/-!
# Diagonal exchanges in the saturated cluster modular groupoid

Every ideal triangulation on a Farey set has a feed, its signed adjacency matrix with multipliers
`1`. A diagonal exchange is a mutation of feeds and a re-indexing an isomorphism of feeds, so both
give morphisms of the saturated cluster modular groupoid. These satisfy the relations of diagonal
exchanges: the rectangle and pentagon relations are polygon relations of the groupoid. Hence they
extend to a unique transport between any two triangulations.

## Main definitions and results

* `FareySet.IdealTriangulation.flipTransport`, `FareySet.IdealTriangulation.reindexTransport`:
  the morphisms.
* `FareySet.IdealTriangulation.flipRelations_feed`: the relations.
* `FareySet.IdealTriangulation.existsUnique_feedTransport`: the transport.
-/

open CategoryTheory Cluster

namespace FareySet

namespace IdealTriangulation

universe u

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type u} [Finite ι]

/-- The feed of a triangulation, with its index set. -/
noncomputable abbrev indexedFeed (T : IdealTriangulation G p cusp ι) : IndexedFeed.{u} :=
  ⟨FintypeCat.of ι, T.surfaceFeed.toRationalFeed⟩

/-- The feed of a triangulation as an object of the saturated cluster modular groupoid. -/
noncomputable abbrev feedObject (T : IdealTriangulation G p cusp ι) :
    SaturatedModularGroupoid.{u} :=
  SaturatedModularGroupoid.of T.indexedFeed

variable {T T' T'' U U' : IdealTriangulation G p cusp ι}

/-- The morphism of the mutation of feeds at an edge. -/
noncomputable def mutationHom (k : ι) (μ : Equiv.Perm ι)
    (h : T.surfaceFeed.IsMutation T'.surfaceFeed.toRationalFeed k μ) : T.feedObject ⟶ T'.feedObject :=
  (Quotient.functor SaturatedRel.{u}).map
    (mutationPath (f := T.indexedFeed) (g := T'.indexedFeed) k μ h)

/-- The morphism of an isomorphism of feeds. -/
noncomputable def relabelHom (σ : Equiv.Perm ι)
    (h : T.surfaceFeed.IsIsomorphism T'.surfaceFeed.toRationalFeed σ) : T.feedObject ⟶ T'.feedObject :=
  (Quotient.functor SaturatedRel.{u}).map
    (isoPath (f := T.indexedFeed) (g := T'.indexedFeed) σ h)

/-- The morphism of a mutation depends only on the edge and the bijection. -/
theorem mutationHom_congr {k k' : ι} {μ μ' : Equiv.Perm ι} (hk : k = k') (hμ : μ = μ')
    (h : T.surfaceFeed.IsMutation T'.surfaceFeed.toRationalFeed k μ)
    (h' : T.surfaceFeed.IsMutation T'.surfaceFeed.toRationalFeed k' μ') :
    mutationHom k μ h = mutationHom k' μ' h' := by
  subst hk hμ
  rfl

/-- The morphism of an isomorphism of feeds depends only on the bijection. -/
theorem relabelHom_congr {σ σ' : Equiv.Perm ι} (hσ : σ = σ')
    (h : T.surfaceFeed.IsIsomorphism T'.surfaceFeed.toRationalFeed σ)
    (h' : T.surfaceFeed.IsIsomorphism T'.surfaceFeed.toRationalFeed σ') :
    relabelHom σ h = relabelHom σ' h' := by
  subst hσ
  rfl

/-- Two isomorphisms of feeds compose. -/
theorem relabelHom_comp {σ τ : Equiv.Perm ι}
    (hσ : T.surfaceFeed.IsIsomorphism T'.surfaceFeed.toRationalFeed σ)
    (hτ : T'.surfaceFeed.IsIsomorphism T''.surfaceFeed.toRationalFeed τ)
    (hστ : T.surfaceFeed.IsIsomorphism T''.surfaceFeed.toRationalFeed (σ.trans τ)) :
    relabelHom σ hσ ≫ relabelHom τ hτ = relabelHom (σ.trans τ) hστ := by
  rw [relabelHom, relabelHom, relabelHom, ← Functor.map_comp]
  exact CategoryTheory.Quotient.sound _ (Or.inl ⟨T'.indexedFeed, σ, τ, hσ, hτ, hστ, rfl, rfl⟩)

/-- The identity bijection gives the identity. -/
theorem relabelHom_refl (h : T.surfaceFeed.IsIsomorphism T.surfaceFeed.toRationalFeed (Equiv.refl ι)) :
    relabelHom (Equiv.refl ι) h = 𝟙 _ := by
  have := CategoryTheory.Quotient.sound SaturatedRel.{u} (f₁ := isoPath (f := T.indexedFeed)
    (g := T.indexedFeed) (Equiv.refl ι) h ≫ eqToHom rfl) (f₂ := eqToHom rfl)
    (Or.inr (Or.inl ⟨rfl, h, rfl, rfl⟩))
  simpa [relabelHom] using! this

/-- An isomorphism of feeds followed by a mutation is a mutation. -/
theorem relabelHom_mutationHom {σ μ : Equiv.Perm ι} {k : ι}
    (hσ : T.surfaceFeed.IsIsomorphism T'.surfaceFeed.toRationalFeed σ)
    (hμ : T'.surfaceFeed.IsMutation T''.surfaceFeed.toRationalFeed k μ)
    (h : T.surfaceFeed.IsMutation T''.surfaceFeed.toRationalFeed (σ.symm k) (σ.trans μ)) :
    relabelHom σ hσ ≫ mutationHom k μ hμ = mutationHom (σ.symm k) (σ.trans μ) h := by
  rw [relabelHom, mutationHom, mutationHom, ← Functor.map_comp]
  exact CategoryTheory.Quotient.sound _
    (Or.inr (Or.inr (Or.inl ⟨T'.indexedFeed, σ, k, μ, hσ, hμ, h, rfl, rfl⟩)))

/-- A mutation followed by an isomorphism of feeds is a mutation. -/
theorem mutationHom_relabelHom {σ μ : Equiv.Perm ι} {k : ι}
    (hμ : T.surfaceFeed.IsMutation T'.surfaceFeed.toRationalFeed k μ)
    (hσ : T'.surfaceFeed.IsIsomorphism T''.surfaceFeed.toRationalFeed σ)
    (h : T.surfaceFeed.IsMutation T''.surfaceFeed.toRationalFeed k (μ.trans σ)) :
    mutationHom k μ hμ ≫ relabelHom σ hσ = mutationHom k (μ.trans σ) h := by
  rw [relabelHom, mutationHom, mutationHom, ← Functor.map_comp]
  exact CategoryTheory.Quotient.sound _
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨T'.indexedFeed, k, μ, σ, hμ, hσ, h, rfl, rfl⟩))))

/-- The morphism of a diagonal exchange: the mutation at its edge. -/
noncomputable def feedFlipHom {i : ι} (h : T.IsFlip T' i) : T.feedObject ⟶ T'.feedObject :=
  mutationHom i (Equiv.refl ι) h.isMutation_surfaceFeed

/-- The morphism of a re-indexing: the isomorphism by the inverse permutation. -/
noncomputable def feedReindexHom {α : Equiv.Perm ι} (h : T' = T.reindex α) :
    T.feedObject ⟶ T'.feedObject :=
  relabelHom α.symm (isIsomorphism_surfaceFeed h)

/-- A diagonal exchange followed by the exchange back is the identity. -/
theorem feedFlipHom_flipHom {i : ι} (h : T.IsFlip T' i) (h' : T'.IsFlip T i) :
    feedFlipHom h ≫ feedFlipHom h' = 𝟙 _ := by
  have := CategoryTheory.Quotient.sound SaturatedRel.{u}
    (f₁ := mutationPath (f := T.indexedFeed) (g := T'.indexedFeed) i (Equiv.refl ι)
      h.isMutation_surfaceFeed ≫ mutationPath (f := T'.indexedFeed) (g := T.indexedFeed) i
      (Equiv.refl ι) h'.isMutation_surfaceFeed ≫ eqToHom rfl)
    (f₂ := eqToHom rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, T'.indexedFeed, i, Equiv.refl ι,
      h.isMutation_surfaceFeed, h'.isMutation_surfaceFeed, rfl, rfl⟩)))))
  simpa [feedFlipHom, mutationHom] using! this

/-- Re-indexings compose. -/
theorem feedReindexHom_trans {α β : Equiv.Perm ι} (h : T' = T.reindex α) (h' : T'' = T'.reindex β)
    (h'' : T'' = T.reindex (α * β)) :
    feedReindexHom h ≫ feedReindexHom h' = feedReindexHom h'' := by
  have e : α.symm.trans β.symm = (α * β).symm := Equiv.ext fun x => rfl
  rw [feedReindexHom, feedReindexHom, relabelHom_comp _ _ (e ▸ isIsomorphism_surfaceFeed h'')]
  exact relabelHom_congr e _ _

/-- A re-indexing and the re-indexing back are inverse to each other. -/
theorem feedReindexHom_comp_inv {α β : Equiv.Perm ι} (h : T' = T.reindex α) (h' : T = T'.reindex β)
    (hαβ : α * β = 1) : feedReindexHom h ≫ feedReindexHom h' = 𝟙 _ := by
  rw [feedReindexHom_trans h h' (by rw [hαβ]; exact (reindex_one T).symm)]
  refine (relabelHom_congr (σ' := Equiv.refl ι) ?_ _ ⟨fun _ _ => rfl, fun _ => rfl⟩).trans
    (relabelHom_refl _)
  rw [hαβ]
  rfl

/-- Diagonal exchanges commute with re-indexing. -/
theorem feedReindexHom_flipHom {i : ι} {α : Equiv.Perm ι} (h : T.IsFlip T' i) (hU : U = T.reindex α)
    (hU' : U' = T'.reindex α) (h' : U.IsFlip U' (α.symm i)) :
    feedReindexHom hU ≫ feedFlipHom h' = feedFlipHom h ≫ feedReindexHom hU' := by
  have e1 : α.symm.trans (Equiv.refl ι) = α.symm := Equiv.trans_refl _
  have e2 : (Equiv.refl ι).trans α.symm = α.symm := Equiv.refl_trans _
  have e3 : α.symm.symm (α.symm i) = i := α.apply_symm_apply i
  have hm : T.surfaceFeed.IsMutation U'.surfaceFeed.toRationalFeed i α.symm := by
    obtain ⟨a, b, c, d⟩ := h.isMutation_surfaceFeed
    obtain ⟨a', b'⟩ := isIsomorphism_surfaceFeed hU'
    exact ⟨fun x => (b' x).trans (a x), fun x y hxy => (a' x y).trans (b x y hxy),
      fun x y hx hy hle => (a' x y).trans (c x y hx hy hle),
      fun x y hx hy hlt => (a' x y).trans (d x y hx hy hlt)⟩
  rw [feedReindexHom, feedFlipHom, feedFlipHom, feedReindexHom,
    relabelHom_mutationHom _ _ (by rw [e1, e3]; exact hm),
    mutationHom_relabelHom _ _ (by rw [e2]; exact hm)]
  exact mutationHom_congr e3 (e1.trans e2.symm) _ _

variable [DecidableEq ι] {a b : ι}

/-- The empty polygon walk. -/
theorem isPolygonWalk_zero (T : IdealTriangulation G p cusp ι) :
    IsPolygonWalk (I := FintypeCat.of ι) a b 0 T.surfaceFeed.toRationalFeed T.surfaceFeed.toRationalFeed
      (eqToHom (rfl : (Paths.of IndexedFeed.{u}).obj T.indexedFeed = _)) :=
  ⟨rfl, rfl⟩

/-- Exchanging two indices is an isomorphism of feeds by their transposition. -/
theorem isIsomorphism_swap (h : T' = T.reindex (Equiv.swap a b)) :
    T.surfaceFeed.IsIsomorphism T'.surfaceFeed.toRationalFeed (Equiv.swap a b) := by
  have := isIsomorphism_surfaceFeed h
  rwa [Equiv.symm_swap] at this

/-- Exchanging two indices acts by their transposition. -/
theorem feedReindexHom_swap (h : T' = T.reindex (Equiv.swap a b)) :
    feedReindexHom h = relabelHom (Equiv.swap a b) (isIsomorphism_swap h) :=
  relabelHom_congr (Equiv.symm_swap a b) _ _

/-- One step of a polygon walk. -/
theorem isPolygonWalk_succ {n : ℕ} (h : T.IsFlip T' a)
    (h' : T'' = T'.reindex (Equiv.swap a b))
    {r : (Paths.of IndexedFeed.{u}).obj T''.indexedFeed ⟶
      (Paths.of IndexedFeed.{u}).obj U.indexedFeed}
    (hr : IsPolygonWalk (I := FintypeCat.of ι) a b n T''.surfaceFeed.toRationalFeed U.surfaceFeed.toRationalFeed r) :
    IsPolygonWalk (I := FintypeCat.of ι) a b (n + 1) T.surfaceFeed.toRationalFeed U.surfaceFeed.toRationalFeed
      (mutationPath (f := T.indexedFeed) (g := T'.indexedFeed) a (Equiv.refl ι)
          h.isMutation_surfaceFeed ≫
        isoPath (f := T'.indexedFeed) (g := T''.indexedFeed) (Equiv.swap a b)
          (isIsomorphism_swap h') ≫ r) :=
  ⟨T'.surfaceFeed.toRationalFeed, T''.surfaceFeed.toRationalFeed, h.isMutation_surfaceFeed, isIsomorphism_swap h', r,
    hr, rfl⟩

/-- A polygon walk with entries `p'` and `-1` at the start is the identity in the groupoid. -/
theorem map_polygonWalk (p' : Fin 4) (hε : T.signedAdjacency a b = -(p' : ℤ))
    (hε' : (p' : ℤ) * T.signedAdjacency b a = p')
    {w : (Paths.of IndexedFeed.{u}).obj T.indexedFeed ⟶
      (Paths.of IndexedFeed.{u}).obj T.indexedFeed}
    (hw : IsPolygonWalk (I := FintypeCat.of ι) a b (![2, 3, 4, 6] p' + 2) T.surfaceFeed.toRationalFeed
      T.surfaceFeed.toRationalFeed w) :
    (CategoryTheory.Quotient.functor SaturatedRel.{u}).map w = 𝟙 _ := by
  have := CategoryTheory.Quotient.sound SaturatedRel.{u} (f₁ := w ≫ eqToHom rfl)
    (f₂ := eqToHom rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, inferInstanceAs (DecidableEq ι), a, b, p', w,
      ⟨hε.trans (congrArg Neg.neg hε'.symm), hε⟩, hw, rfl, rfl⟩)))))
  simpa using! this

omit [Finite ι] in
/-- Exchanging two indices twice does nothing. -/
theorem reindex_swap_swap (T : IdealTriangulation G p cusp ι) (a b : ι) :
    T = (T.reindex (Equiv.swap a b)).reindex (Equiv.swap a b) := by
  rw [reindex_reindex, Equiv.swap_mul_self, reindex_one]

omit [Finite ι] in
/-- A diagonal exchange in `b` is one in `a` after exchanging the indices `a` and `b`. -/
theorem IsFlip.reindex_swap (h : T.IsFlip T' b) :
    (T.reindex (Equiv.swap a b)).IsFlip (T'.reindex (Equiv.swap a b)) a := by
  have := h.reindex (Equiv.swap a b)
  rwa [Equiv.symm_swap, Equiv.swap_apply_right] at this

/-- The naturality of a diagonal exchange in `b` under the exchange of `a` and `b`. -/
theorem feedFlipHom_reindex_swap (h : T.IsFlip T' b) :
    feedReindexHom (α := Equiv.swap a b) rfl ≫ feedFlipHom (h.reindex_swap (a := a)) ≫
      feedReindexHom (reindex_swap_swap T' a b) = feedFlipHom h := by
  have key : ∀ {k : ι} (hk : (T.reindex (Equiv.swap a b)).IsFlip (T'.reindex (Equiv.swap a b)) k),
      k = (Equiv.swap a b).symm b →
      feedReindexHom (α := Equiv.swap a b) rfl ≫ feedFlipHom hk ≫
        feedReindexHom (reindex_swap_swap T' a b) = feedFlipHom h := by
    rintro k hk rfl
    rw [← Category.assoc, feedReindexHom_flipHom h rfl rfl hk, Category.assoc,
      feedReindexHom_comp_inv rfl (reindex_swap_swap T' a b) (Equiv.swap_mul_self a b),
      Category.comp_id]
  exact key _ (by rw [Equiv.symm_swap, Equiv.swap_apply_right])

/-- **The rectangle.** Around two exchanges whose entries vanish, four exchanges compose to the
identity. -/
theorem feedFlipHom_rectangle {U₁ U₂ U₃ : IdealTriangulation G p cusp ι}
    (hε : T.signedAdjacency a b = 0) (hε' : T.signedAdjacency b a = 0) (h₁ : T.IsFlip U₁ a)
    (h₂ : U₁.IsFlip U₂ b) (h₃ : U₂.IsFlip U₃ a) (h₄ : U₃.IsFlip T b) :
    feedFlipHom h₁ ≫ feedFlipHom h₂ ≫ feedFlipHom h₃ ≫ feedFlipHom h₄ = 𝟙 _ := by
  have hrel := map_polygonWalk (T := T) 0 (by simpa using hε) (by simp [hε'])
    (isPolygonWalk_succ h₁ rfl (isPolygonWalk_succ (h₂.reindex_swap (a := a))
      (reindex_swap_swap U₂ a b) (isPolygonWalk_succ h₃ rfl
        (isPolygonWalk_succ (h₄.reindex_swap (a := a)) (reindex_swap_swap T a b)
          (isPolygonWalk_zero T)))))
  rw [← feedFlipHom_reindex_swap (a := a) h₂, ← feedFlipHom_reindex_swap (a := a) h₄]
  simpa [feedFlipHom, mutationHom, feedReindexHom_swap, relabelHom] using! hrel

/-- **The pentagon.** Around two exchanges with entries `-1` and `1`, five exchanges and one
exchange of the two indices compose to the identity. -/
theorem feedFlipHom_pentagon {U₁ U₂ U₃ U₃' U₄ : IdealTriangulation G p cusp ι}
    (hε : T.signedAdjacency a b = -1) (hε' : T.signedAdjacency b a = 1) (h₁ : T.IsFlip U₁ a)
    (h₂ : U₁.IsFlip U₂ b) (h₃ : U₂.IsFlip U₃ a)
    (hr : U₃' = U₃.reindex (Equiv.swap a b)) (h₄ : U₃'.IsFlip U₄ a) (h₅ : U₄.IsFlip T b) :
    feedFlipHom h₁ ≫ feedFlipHom h₂ ≫ feedFlipHom h₃ ≫ feedReindexHom hr ≫ feedFlipHom h₄ ≫
        feedFlipHom h₅ = 𝟙 _ := by
  subst hr
  have hrel := map_polygonWalk (T := T) 1 (by simpa using hε) (by simp [hε'])
    (isPolygonWalk_succ h₁ rfl (isPolygonWalk_succ (h₂.reindex_swap (a := a))
      (reindex_swap_swap U₂ a b) (isPolygonWalk_succ h₃ rfl (isPolygonWalk_succ h₄ rfl
        (isPolygonWalk_succ (h₅.reindex_swap (a := a)) (reindex_swap_swap T a b)
          (isPolygonWalk_zero T))))))
  rw [← feedFlipHom_reindex_swap (a := a) h₂, ← feedFlipHom_reindex_swap (a := a) h₅]
  simpa [feedFlipHom, mutationHom, feedReindexHom_swap, relabelHom] using! hrel

omit [DecidableEq ι]

/-- The isomorphism of a diagonal exchange. -/
noncomputable def flipTransport (T T' : IdealTriangulation G p cusp ι) (i : ι)
    (h : T.IsFlip T' i) : T.feedObject ≅ T'.feedObject where
  hom := feedFlipHom h
  inv := feedFlipHom h.symm
  hom_inv_id := feedFlipHom_flipHom h h.symm
  inv_hom_id := feedFlipHom_flipHom h.symm h

/-- The isomorphism of a re-indexing. -/
noncomputable def reindexTransport (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) : T.feedObject ≅ T'.feedObject where
  hom := feedReindexHom h
  inv := feedReindexHom (T := T') (T' := T) (α := α⁻¹)
    (by rw [h, reindex_reindex, mul_inv_cancel, reindex_one])
  hom_inv_id := feedReindexHom_comp_inv _ _ (mul_inv_cancel α)
  inv_hom_id := feedReindexHom_comp_inv _ _ (inv_mul_cancel α)

variable [DecidableEq ι]

/-- **The relations.** In the saturated cluster modular groupoid diagonal exchanges and re-indexings
satisfy the relations of diagonal exchanges. -/
theorem flipRelations_feed [IsFareyAction G C] :
    FlipRelations (fun T : IdealTriangulation G p cusp ι => T.feedObject) flipTransport
      reindexTransport where
  re_trans T T' T'' α β h h' h'' := Iso.ext (feedReindexHom_trans h h' h'')
  flip_symm T T' i h h' := Iso.ext (feedFlipHom_flipHom h h')
  flip_reindex T T' U U' i α h hU hU' h' := Iso.ext (feedReindexHom_flipHom h hU hU' h')
  flip_distant T T₁ T₂ T₁₂ i k h₁ h₂ h₁₂ h₂₁ _ hd := by
    obtain ⟨e, e'⟩ := signedAdjacency_of_distant h₂ h₁ hd
    have hR := feedFlipHom_rectangle e e' h₂ h₂₁ h₁₂.symm h₁.symm
    refine Iso.ext ?_
    change feedFlipHom h₁ ≫ feedFlipHom h₁₂ = feedFlipHom h₂ ≫ feedFlipHom h₂₁
    have := congrArg (· ≫ feedFlipHom h₁ ≫ feedFlipHom h₁₂) hR
    simp only [Category.assoc, Category.id_comp, reassoc_of% feedFlipHom_flipHom h₁.symm h₁,
      feedFlipHom_flipHom h₁₂.symm h₁₂, Category.comp_id] at this
    exact this.symm
  flip_pentagon T T₁ T₂ T₂₁ P P' i k p₁ p₂ p₃ p₄ p₅ h₁ h₂ h₁₂ h₂₁ hP h₃ _ hp := by
    subst hP
    refine Iso.ext ?_
    change feedFlipHom h₁ ≫ feedFlipHom h₁₂ ≫ feedReindexHom rfl =
        feedFlipHom h₂ ≫ feedFlipHom h₂₁ ≫ feedFlipHom h₃
    rcases signedAdjacency_of_pentagon h₂ h₁ hp with ⟨e, e'⟩ | ⟨e, e'⟩
    · -- the cycle starting in `k`
      have hs : Equiv.swap i k = Equiv.swap k i := Equiv.swap_comm i k
      have c : P.IsFlip (T₂₁.reindex (Equiv.swap k i)) k := by
        have := h₃.symm.reindex_swap (a := k) (b := i)
        rwa [hs, ← reindex_swap_swap P k i] at this
      have hr : T₂₁ = (T₂₁.reindex (Equiv.swap k i)).reindex (Equiv.swap k i) :=
        reindex_swap_swap T₂₁ k i
      have hR := feedFlipHom_pentagon e' e h₁ h₁₂ c hr h₂₁.symm h₂.symm
      have nat : feedReindexHom (T := P) (α := Equiv.swap i k) rfl ≫ feedFlipHom h₃.symm =
          feedFlipHom c ≫ feedReindexHom hr := by
        have hr' : T₂₁ = (T₂₁.reindex (Equiv.swap k i)).reindex (Equiv.swap i k) := by
          rw [hs]
          exact hr
        have hrr : feedReindexHom hr = feedReindexHom hr' := relabelHom_congr (by rw [hs]) _ _
        rw [hrr]
        have key : ∀ {l : ι} (hl : (P.reindex (Equiv.swap i k)).IsFlip T₂₁ l),
            l = (Equiv.swap i k).symm k →
            feedReindexHom (T := P) (α := Equiv.swap i k) rfl ≫ feedFlipHom hl =
              feedFlipHom c ≫ feedReindexHom hr' := by
          rintro l hl rfl
          exact feedReindexHom_flipHom c rfl hr' hl
        exact key _ (by rw [Equiv.symm_swap, Equiv.swap_apply_right])
      rw [← reassoc_of% nat] at hR
      have := congrArg (· ≫ feedFlipHom h₂ ≫ feedFlipHom h₂₁ ≫ feedFlipHom h₃) hR
      simp only [Category.assoc, Category.id_comp, reassoc_of% feedFlipHom_flipHom h₂.symm h₂,
        reassoc_of% feedFlipHom_flipHom h₂₁.symm h₂₁, feedFlipHom_flipHom h₃.symm h₃,
        Category.comp_id] at this
      exact this
    · -- the cycle starting in `i`
      have hR := feedFlipHom_pentagon e e' h₂ h₂₁ h₃ (reindex_swap_swap P i k) h₁₂.symm h₁.symm
      have := congrArg (· ≫ feedFlipHom h₁ ≫ feedFlipHom h₁₂ ≫ feedReindexHom (T := P)
        (α := Equiv.swap i k) rfl) hR
      simp only [Category.assoc, Category.id_comp, reassoc_of% feedFlipHom_flipHom h₁.symm h₁,
        reassoc_of% feedFlipHom_flipHom h₁₂.symm h₁₂,
        feedReindexHom_comp_inv (reindex_swap_swap P i k) rfl (Equiv.swap_mul_self i k),
        Category.comp_id] at this
      exact this.symm

/-- **The transport of feeds.** The morphisms of the diagonal exchanges and re-indexings extend in
exactly one way to a family of isomorphisms of the saturated cluster modular groupoid between the
feeds of any two triangulations that is compatible with composition. -/
theorem existsUnique_feedTransport [IsFareyAction G C] :
    ∃! Φ : ∀ T T' : IdealTriangulation G p cusp ι, T.feedObject ≅ T'.feedObject,
      (∀ T T' T'', Φ T T' ≪≫ Φ T' T'' = Φ T T'') ∧
      (∀ T T' i (h : T.IsFlip T' i), Φ T T' = flipTransport T T' i h) ∧
      (∀ T T' α (h : T' = T.reindex α), Φ T T' = reindexTransport T T' α h) :=
  existsUnique_holonomy flipRelations_feed

end IdealTriangulation

end FareySet
