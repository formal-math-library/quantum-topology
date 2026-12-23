/-
The exterior of a link as a polyhedron, and the sphere and the surgered sphere as unions.
-/
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.FurtherTheorems.TuraevShadow.Proofs.DiscCoordinates
import Canon.FurtherTheorems.TuraevShadow.Proofs.Exterior

/-!
# The exterior of solid tori in the sphere as a polyhedron

Let solid tori be embedded in the 3-sphere, with a manifold as exterior.  The exterior is a
polyhedron whose boundary is a family of standard tori, so that with the attaching regions of
handles of index two it is a sphere, and with their free regions it is the surgered sphere.

## Main definitions

* `FurtherTheorems.ShadowExistence.heights`: the heights at which the handles are placed.

## Main results

* `FurtherTheorems.ShadowExistence.exists_exteriorPolyhedron`
-/

open Set Filter Topology Metric PLBlob PLTopology Geometry.SimplicialComplex Kirby

noncomputable section

namespace FurtherTheorems.ShadowExistence

/-- The heights of `m` handles. -/
def heights (m : ℕ) : Set ℝ := range fun i : Fin m => ((i : ℕ) : ℝ)

/-- There are finitely many heights. -/
theorem finite_heights (m : ℕ) : (heights m).Finite := finite_range _

/-- The attaching regions of handles form a compact set. -/
theorem isCompact_attaching (m : ℕ) : IsCompact (prodSet (heights m) (attachingRegion 4 2)) :=
  isCompact_prodSet (finite_heights m).isCompact
    (isCompact_Icc.of_isClosed_subset isClosed_attachingRegion fun _ h => h.1)

/-- The tori where the attaching and the free regions of handles meet form a polyhedron. -/
theorem isCompactPolyhedron_tori (m : ℕ) :
    IsCompactPolyhedron (prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion)) := by
  have hV : ∀ p ∈ prodSet (heights m) (attachingRegion 4 2),
      IsLocallyCube 3 (prodSet (heights m) (attachingRegion 4 2)) p := fun p hp =>
    isLocallyCube_prodSet_finite (finite_heights m) hp (isLocallyCube_attachingRegion hp.2)
  rw [← boundarySet_attachingRegion, ← boundarySet_prodSet_finite (finite_heights m)]
  exact isCompactPolyhedron_of_isLocallyCube (isCompact_boundarySet (isCompact_attaching m) hV)
    fun p hp => isLocallyCube_boundarySet (hV p (boundarySet_subset _ hp)) hp

/-- Two compact pieces that are glued in the same way have homeomorphic unions. -/
theorem nonempty_homeomorph_of_pieces {A X X' : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace X'] [CompactSpace A] [T2Space X] [T2Space X'] {f : A → X} {f' : A → X'}
    (hf : Continuous f) (hf' : Continuous f') (hs : Function.Surjective f)
    (hs' : Function.Surjective f') (h : ∀ p q, f p = f q ↔ f' p = f' q) : Nonempty (X ≃ₜ X') :=
  ⟨(IsQuotientMap.of_compact_t2 hf hs).homeomorphOfKerEq (IsQuotientMap.of_compact_t2 hf' hs') h⟩

variable {m : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The inclusion of the circle in the disc. -/
def toDisc (a : Circle) : closedBall (0 : ℂ) 1 := ⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩

/-- The inclusion of the circle in the disc is continuous. -/
theorem continuous_toDisc : Continuous toDisc := continuous_subtype_val.subtype_mk _

/-- The point of the `i`-th handle with given disc coordinates. -/
def handlePoint (Φ : (Fin 4 → ℝ) ≃ₜ ℂ × ℂ) (i : Fin m) (a b : ℂ) : Fin 5 → ℝ :=
  Fin.cons ((i : ℕ) : ℝ) (Φ.symm (a, b))

/-- A point of the handles has one height and one pair of disc coordinates. -/
theorem handlePoint_injective {Φ : (Fin 4 → ℝ) ≃ₜ ℂ × ℂ} {i i' : Fin m} {a b a' b' : ℂ}
    (h : handlePoint Φ i a b = handlePoint Φ i' a' b') : i = i' ∧ a = a' ∧ b = b' := by
  obtain ⟨h1, h2⟩ := Fin.cons_inj.1 h
  exact ⟨Fin.ext (Nat.cast_injective h1), Prod.mk.inj (Φ.symm.injective h2)⟩

/-- Every point at the height of a handle has disc coordinates. -/
theorem exists_handlePoint (Φ : (Fin 4 → ℝ) ≃ₜ ℂ × ℂ) {P : Set (Fin 4 → ℝ)} {z : Fin 5 → ℝ}
    (hz : z ∈ prodSet (heights m) P) : ∃ (i : Fin m) (a b : ℂ), handlePoint Φ i a b = z := by
  obtain ⟨i, hi : ((i : ℕ) : ℝ) = z 0⟩ := hz.1
  refine ⟨i, (Φ (Fin.tail z)).1, (Φ (Fin.tail z)).2, ?_⟩
  rw [handlePoint, Prod.mk.eta, Φ.symm_apply_apply, hi, Fin.cons_self_tail]

/-- A point with given disc coordinates lies in a region of the handles when it does in one handle.
-/
theorem handlePoint_mem {Φ : (Fin 4 → ℝ) ≃ₜ ℂ × ℂ} {P : Set (Fin 4 → ℝ)} {i : Fin m} {a b : ℂ} :
    handlePoint Φ i a b ∈ prodSet (heights m) P ↔ Φ.symm (a, b) ∈ P :=
  and_iff_right (mem_range_self i)

/-- The point with given disc coordinates depends continuously on them. -/
theorem continuous_handlePoint (Φ : (Fin 4 → ℝ) ≃ₜ ℂ × ℂ) :
    Continuous fun p : Fin m × ℂ × ℂ => handlePoint Φ p.1 p.2.1 p.2.2 := by
  refine continuous_pi fun k => Fin.cases ?_ (fun k => ?_) k
  · exact (continuous_of_discreteTopology (f := fun i : Fin m => ((i : ℕ) : ℝ))).comp
      continuous_fst
  · exact (continuous_apply k).comp (Φ.symm.continuous.comp (continuous_snd (X := Fin m)))

/-- **The exterior as a polyhedron.**  The exterior of solid tori in the sphere, if it is a
manifold with the boundary tori as boundary, is a polyhedron in a product with `ℝ⁵`, bounded by the
tori where the attaching and the free regions of handles meet.  With the attaching regions it forms
a sphere, with the free regions the surgered sphere. -/
theorem exists_exteriorPolyhedron (ht : ∀ i, Continuous (t i))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) (hE : IsClosed (Trace.exterior t))
    (hX : TopManifold.IsTopologicalManifold 3 (Trace.exterior t))
    (hXb : TopManifold.boundary 3 (Trace.exterior t) =
      {x : Trace.exterior t | ∃ i a b, x.1 = t i (a, toDisc b)}) :
    ∃ (N : ℕ) (Q : Set ((Fin N → ℝ) × (Fin 5 → ℝ))), IsCompactPolyhedron Q ∧
      TopManifold.IsTopologicalManifold 3 Q ∧
      boundarySet 3 Q = Prod.mk 0 '' prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion) ∧
      (∀ z, (0, z) ∈ Q → z ∈ prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion)) ∧
      Nonempty (↥(Q ∪ Prod.mk 0 '' prodSet (heights m) (attachingRegion 4 2)) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      Nonempty (↥(Q ∪ Prod.mk 0 '' prodSet (heights m) freeRegion) ≃ₜ Trace.surgeredSphere t) := by
  obtain ⟨Φ, hΦ⟩ := exists_discCoordinates
  have : CompactSpace (Trace.exterior t) := isCompact_iff_compactSpace.1 hE.isCompact
  set Y : Set (Fin 5 → ℝ) := prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion) with hYdef
  have hΦY : ∀ {a b : ℂ}, Φ.symm (a, b) ∈ attachingRegion 4 2 ∩ freeRegion ↔
      ‖a‖ = 1 ∧ ‖b‖ = 1 := fun {a b} => by
    rw [mem_inter_iff, (hΦ _).2.1, (hΦ _).2.2, Φ.apply_symm_apply]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.1.le, h.2⟩⟩
  -- the boundary tori
  have hκ : ∀ p : Fin m × Circle × Circle, handlePoint Φ p.1 p.2.1 p.2.2 ∈ Y := fun p =>
    handlePoint_mem.2 (hΦY.2 ⟨p.2.1.norm_coe, p.2.2.norm_coe⟩)
  let κ : Fin m × Circle × Circle → Y := fun p => ⟨_, hκ p⟩
  have hκc : Continuous κ := ((continuous_handlePoint Φ).comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).subtype_mk _
  have hκb : Function.Bijective κ := by
    refine ⟨fun p q h => ?_, fun z => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := handlePoint_injective (congrArg Subtype.val h)
      exact Prod.ext h1 (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
    · obtain ⟨i, a, b, h⟩ := exists_handlePoint Φ z.2
      obtain ⟨ha, hb⟩ := hΦY.1 (handlePoint_mem.1 (h.symm ▸ z.2))
      exact ⟨(i, ⟨a, mem_sphere_zero_iff_norm.2 ha⟩, ⟨b, mem_sphere_zero_iff_norm.2 hb⟩),
        Subtype.ext h⟩
  let e : Fin m × Circle × Circle ≃ₜ Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ hκb) hκc
  let τ : Fin m × Circle × Circle → Trace.exterior t := fun p =>
    ⟨t p.1 (p.2.1, toDisc p.2.2), Trace.tube_mem_exterior t hinj _ _ p.2.2.norm_coe⟩
  have hτc : Continuous τ := Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i =>
    (ht i).comp (continuous_fst.prodMk (continuous_toDisc.comp continuous_snd))) _
  have hτi : Function.Injective τ := fun p q h => by
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ (congrArg Subtype.val h)
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    exact Prod.ext h1 (Prod.ext h2 (Subtype.ext (congrArg (fun b => (b.1 : ℂ)) h3)))
  let j : Y → Trace.exterior t := τ ∘ e.symm
  have hj : IsEmbedding j :=
    (hτc.isClosedEmbedding hτi).isEmbedding.comp e.symm.isEmbedding
  have hjκ : ∀ p, j (κ p) = τ p := fun p => congrArg τ (e.symm_apply_apply p)
  have hjb : range j = TopManifold.boundary 3 (Trace.exterior t) := by
    rw [hXb, EquivLike.range_comp]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, _, _, rfl⟩
    · rintro ⟨i, a, b, h⟩
      exact ⟨(i, a, b), Subtype.ext h.symm⟩
  have hYp : IsCompactPolyhedron Y := isCompactPolyhedron_tori m
  obtain ⟨N, g, hgc, hgi, hgp, hgj, hg0⟩ := exists_polyhedral_extension hX hYp hj hjb
  let eg : Trace.exterior t ≃ₜ range g := (hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph
  have hgτ : ∀ p : Fin m × Circle × Circle, g (τ p) = (0, handlePoint Φ p.1 p.2.1 p.2.2) :=
    fun p => (congrArg g (hjκ p).symm).trans (hgj (κ p))
  have key : ∀ (x : Trace.exterior t) (i : Fin m) (a b : ℂ), g x = (0, handlePoint Φ i a b) →
      ∃ a' b' : Circle, a = a' ∧ b = b' ∧ x = τ (i, a', b') := by
    intro x i a b h
    obtain ⟨y, rfl⟩ := hg0 x (congrArg Prod.fst h)
    obtain ⟨⟨i', a', b'⟩, rfl⟩ := hκb.2 y
    rw [hgj] at h
    obtain ⟨rfl, rfl, rfl⟩ := handlePoint_injective (congrArg Prod.snd h)
    exact ⟨a', b', rfl, rfl, hjκ _⟩
  refine ⟨N, range g, hgp, hX.of_homeomorph eg, ?_, ?_, ?_, ?_⟩
  · rw [boundarySet, ← eg.image_preimage (TopManifold.boundary 3 (range g)),
      TopManifold.preimage_boundary eg, ← hjb, ← range_comp, ← range_comp]
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, (hgj y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, hgj ⟨y, hy⟩⟩
  · rintro z ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hg0 x (congrArg Prod.fst hx)
    rw [hgj] at hx
    have hyz : (y : Fin 5 → ℝ) = z := congrArg Prod.snd hx
    exact hyz ▸ y.2
  · let f : Trace.exterior t ⊕ Fin m × Circle × closedBall (0 : ℂ) 1 →
        ↥(range g ∪ Prod.mk 0 '' prodSet (heights m) (attachingRegion 4 2)) :=
      Sum.elim (fun x => ⟨g x, .inl (mem_range_self x)⟩) fun p =>
        ⟨(0, handlePoint Φ p.1 p.2.1 p.2.2), .inr ⟨_, handlePoint_mem.2 ((hΦ _).2.1.2 (by
          rw [Φ.apply_symm_apply]
          exact ⟨p.2.1.norm_coe, mem_closedBall_zero_iff.1 p.2.2.2⟩)), rfl⟩⟩
    let f' : Trace.exterior t ⊕ Fin m × Circle × closedBall (0 : ℂ) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Sum.elim Subtype.val fun p => t p.1 p.2
    have hff : ∀ x p, f (.inl x) = f (.inr p) ↔ f' (.inl x) = f' (.inr p) := by
      rintro x ⟨i, a, b⟩
      constructor
      · intro h
        obtain ⟨a', b', ha, hb, rfl⟩ := key x i a b (congrArg Subtype.val h)
        have : toDisc b' = b := Subtype.ext hb.symm
        exact congrArg (t i) (Prod.ext (Subtype.ext ha.symm) this)
      · intro h
        have hb : ‖(b : ℂ)‖ = 1 := by
          by_contra hne
          exact x.2 i a b ((mem_closedBall_zero_iff.1 b.2).lt_of_ne hne) h.symm
        have : x = τ (i, a, ⟨b, mem_sphere_zero_iff_norm.2 hb⟩) := Subtype.ext h
        exact Subtype.ext ((congrArg g this).trans (hgτ _))
    refine nonempty_homeomorph_of_pieces (f := f) (f' := f') ?_ ?_ ?_ ?_ ?_
    · refine continuous_sum_dom.2 ⟨hgc.subtype_mk _, Continuous.subtype_mk ?_ _⟩
      exact continuous_const.prodMk ((continuous_handlePoint Φ).comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))
    · exact continuous_sum_dom.2 ⟨continuous_subtype_val, continuous_prod_of_discrete_left.2 ht⟩
    · rintro ⟨_, ⟨x, rfl⟩ | ⟨z, hz, rfl⟩⟩
      · exact ⟨.inl x, rfl⟩
      · obtain ⟨i, a, b, rfl⟩ := exists_handlePoint Φ hz
        have h := (hΦ _).2.1.1 (handlePoint_mem.1 hz)
        rw [Φ.apply_symm_apply] at h
        exact ⟨.inr (i, ⟨a, mem_sphere_zero_iff_norm.2 h.1⟩, ⟨b, mem_closedBall_zero_iff.2 h.2⟩),
          rfl⟩
    · intro x
      rcases Trace.mem_exterior_or_mem_range t x with hx | ⟨i, p, rfl⟩
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr (i, p), rfl⟩
    · rintro (x | p) (y | q)
      · exact ⟨fun h => congrArg Subtype.val (hgi (congrArg Subtype.val h)),
          fun h => congrArg (fun x => f (.inl x)) (Subtype.ext h)⟩
      · exact hff x q
      · rw [eq_comm, hff y p, eq_comm]
      · constructor
        · intro h
          obtain ⟨h1, h2, h3⟩ := handlePoint_injective (congrArg (fun q => q.1.2) h)
          exact congrArg (fun p : Fin m × Circle × closedBall (0 : ℂ) 1 => t p.1 p.2)
            (Prod.ext h1 (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))
        · intro h
          obtain ⟨h1, h2⟩ := hinj _ _ _ _ h
          exact congrArg (fun p => f (.inr p)) (Prod.ext h1 h2)
  · let G : Trace.exterior t ⊕ Fin m × closedBall (0 : ℂ) 1 × Circle →
        ↥(range g ∪ Prod.mk 0 '' prodSet (heights m) freeRegion) :=
      Sum.elim (fun x => ⟨g x, .inl (mem_range_self x)⟩) fun p =>
        ⟨(0, handlePoint Φ p.1 p.2.1 p.2.2), .inr ⟨_, handlePoint_mem.2 ((hΦ _).2.2.2 (by
          rw [Φ.apply_symm_apply]
          exact ⟨mem_closedBall_zero_iff.1 p.2.1.2, p.2.2.norm_coe⟩)), rfl⟩⟩
    refine ⟨(Trace.boundaryHomeomorph t ht hE hinj G ?_ ?_ ?_ ?_ ?_ ?_).symm⟩
    · refine continuous_sum_dom.2 ⟨hgc.subtype_mk _, Continuous.subtype_mk ?_ _⟩
      exact continuous_const.prodMk ((continuous_handlePoint Φ).comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))
    · rintro ⟨_, ⟨x, rfl⟩ | ⟨z, hz, rfl⟩⟩
      · exact ⟨.inl x, rfl⟩
      · obtain ⟨i, a, b, rfl⟩ := exists_handlePoint Φ hz
        have h := (hΦ _).2.2.1 (handlePoint_mem.1 hz)
        rw [Φ.apply_symm_apply] at h
        exact ⟨.inr (i, ⟨a, mem_closedBall_zero_iff.2 h.1⟩, ⟨b, mem_sphere_zero_iff_norm.2 h.2⟩),
          rfl⟩
    · exact fun x y h => hgi (congrArg Subtype.val h)
    · exact fun i a b hx => Subtype.ext (hgτ (i, a, b))
    · intro x i a b h
      obtain ⟨a', b', ha, hb, rfl⟩ := key x i a b (congrArg Subtype.val h)
      refine ⟨ha ▸ a'.norm_coe, congrArg (t i) (Prod.ext (Subtype.ext ha.symm) (Subtype.ext ?_))⟩
      exact hb.symm
    · intro p q h
      obtain ⟨h1, h2, h3⟩ := handlePoint_injective (congrArg (fun q => q.1.2) h)
      exact Prod.ext h1 (Prod.ext (Subtype.ext h2) (Subtype.ext h3))

end FurtherTheorems.ShadowExistence
