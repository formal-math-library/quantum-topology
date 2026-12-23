/-
The four faces of a bordism between bordisms as one map.
-/
import Canon.Lemmas.BordismPresentation.Model.Shape
import Canon.Lemmas.BordismPresentation.Model.GluingCriteria
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Bordism.Unoriented.TwoFaces

/-!
# The boundary of a bordism between bordisms as a space

The four faces of a bordism between bordisms are assembled in one map of their disjoint union.
Which points it identifies depends only on the bordisms at the ends, so the boundaries of two
bordisms between the same bordisms are homeomorphic by the map that matches the four faces.
Interior points are the points with a neighbourhood parametrised by an open set of the model
vector space, so a homeomorphism onto a subset of such a space sees the boundary.

## Main results

* `BordismPresentation.Model.faceMap_eq_iff`: the identifications are independent of the bordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold BordismB BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

/-- Two continuous maps from one compact space to Hausdorff spaces which identify the same points
have homeomorphic images, by a homeomorphism that matches the values. -/
theorem exists_homeomorph_range_of_eq_iff {F A B : Type*} [TopologicalSpace F] [CompactSpace F]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B] {f : F → A} {g : F → B}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ φ : range f ≃ₜ range g, ∀ a, (φ ⟨f a, mem_range_self a⟩ : B) = g a := by
  have hq : Topology.IsQuotientMap (rangeFactorization f) :=
    hf.rangeFactorization.isClosedMap.isQuotientMap hf.rangeFactorization
      rangeFactorization_surjective
  have key : ∀ x : range f, g (x.2.choose) ∈ range g := fun x => mem_range_self _
  have hval : ∀ a, g ((mem_range_self (f := f) a).choose) = g a := fun a =>
    (h _ _).1 (mem_range_self (f := f) a).choose_spec
  let e : range f ≃ range g := Equiv.ofBijective (fun x => ⟨g x.2.choose, key x⟩)
    ⟨fun x y hxy => Subtype.ext (x.2.choose_spec.symm.trans
      (((h _ _).2 (congrArg Subtype.val hxy)).trans y.2.choose_spec)),
    fun ⟨_, b, hb⟩ => ⟨⟨f b, mem_range_self b⟩, Subtype.ext ((hval b).trans hb)⟩⟩
  have he : Continuous e := hq.continuous_iff.2 <| by
    have : e ∘ rangeFactorization f = rangeFactorization g :=
      funext fun a => Subtype.ext (hval a)
    rw [this]
    exact hg.rangeFactorization
  have : CompactSpace (range f) := isCompact_iff_compactSpace.1 (isCompact_range hf)
  exact ⟨he.homeoOfEquivCompactToT2, hval⟩

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The disjoint union of the four faces of a bordism between bordisms from `S` to `T`: the two
bordisms and the two sides. -/
abbrev Faces (S T : BordismB M N) : Type :=
  (S.carrier ⊕ T.carrier) ⊕ ((Icc (0 : ℝ) 1 × M.carrier) ⊕ (Icc (0 : ℝ) 1 × N.carrier))

/-- The four faces of a bordism between bordisms, as one map of their disjoint union. -/
def faceMap (W : TwoBordism S T) : Faces S T → W.carrier :=
  Sum.elim (Sum.elim (fun p => W.sourceCollar (halfLineMk 0, p))
      fun q => W.targetCollar (halfLineMk 0, q))
    (Sum.elim (fun c => W.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm c))
      fun c => W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm c))

/-- The map of the four faces is continuous. -/
theorem continuous_faceMap (W : TwoBordism S T) : Continuous (faceMap W) := by
  refine Continuous.sumElim (Continuous.sumElim ?_ ?_) (Continuous.sumElim ?_ ?_)
  · exact W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  · exact W.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  · exact W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
      (continuous_const.prodMk (cylinderDiffeomorph M).symm.continuous)
  · exact W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_const.prodMk (cylinderDiffeomorph N).symm.continuous)

/-- The faces cover the boundary. -/
theorem range_faceMap (W : TwoBordism S T) :
    range (faceMap W) = ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier := by
  have hsym : ∀ {X : Type} (K : ClosedOrientedManifold m)
      (f : (BordismB.cylinder K).carrier → X),
      range (fun c => f ((cylinderDiffeomorph K).symm c)) = range f := fun K f =>
    (cylinderDiffeomorph K).symm.surjective.range_comp f
  rw [boundary_eq_faces, faceMap, Sum.elim_range, Sum.elim_range, Sum.elim_range]
  rw [hsym M fun c => W.inCollar (halfLineMk 0, c), hsym N fun c => W.outCollar (halfLineMk 0, c)]

/-- The points identified by the faces of one bordism from `S` to `T` are identified by those of
any other. -/
theorem faceMap_eq_of_eq {W : TwoBordism S T} (W' : TwoBordism S T) {a b : Faces S T}
    (h : faceMap W a = faceMap W b) : faceMap W' a = faceMap W' b := by
  have h0 : ∀ {ε : ℝ}, 0 < ε → (halfLineMk 0).1 0 < ε := fun hε =>
    by simpa [halfLineMk] using hε
  have hne : ∀ {X Y : Type} {c : EuclideanHalfSpace 1 × X → W.carrier}
      {d : EuclideanHalfSpace 1 × Y → W.carrier}, Disjoint (range c) (range d) →
      ∀ p q, c p ≠ d q := fun {X Y c d} hd p q e =>
    Set.disjoint_left.1 hd (mem_range_self p) ⟨q, e.symm⟩
  have sIn : ∀ p c, (shapeOf W).src p = (shapeOf W).inSide c →
      (shapeOf W').src p = (shapeOf W').inSide c := fun p c e => by
    obtain ⟨ε, hε, k⟩ := W.forget.exists_of_inCollar_eq_sourceCollar_zero
    obtain ⟨ε', hε', k'⟩ := W'.exists_sourceCollar_inCollar
    obtain ⟨x, hc, rfl⟩ := k _ _ p (h0 hε) e.symm
    show W'.sourceCollar _ = W'.inCollar (_, _)
    refine (k' _ _ x (h0 hε') (h0 hε')).trans ?_
    exact congrArg (fun z => W'.inCollar (halfLineMk 0, z)) hc.symm
  have sOut : ∀ p c, (shapeOf W).src p = (shapeOf W).outSide c →
      (shapeOf W').src p = (shapeOf W').outSide c := fun p c e => by
    obtain ⟨ε, hε, k⟩ := W.forget.exists_of_outCollar_eq_sourceCollar_zero
    obtain ⟨ε', hε', k'⟩ := W'.exists_sourceCollar_outCollar
    obtain ⟨x, hc, rfl⟩ := k _ _ p (h0 hε) e.symm
    show W'.sourceCollar _ = W'.outCollar (_, _)
    refine (k' _ _ x (h0 hε') (h0 hε')).trans ?_
    exact congrArg (fun z => W'.outCollar (halfLineMk 0, z)) hc.symm
  have tIn : ∀ p c, (shapeOf W).tgt p = (shapeOf W).inSide c →
      (shapeOf W').tgt p = (shapeOf W').inSide c := fun p c e => by
    obtain ⟨ε, hε, k⟩ := W.forget.exists_of_inCollar_eq_targetCollar_zero
    obtain ⟨ε', hε', k'⟩ := W'.exists_targetCollar_inCollar
    obtain ⟨x, hc, rfl⟩ := k _ _ p (h0 hε) e.symm
    show W'.targetCollar _ = W'.inCollar (_, _)
    refine (k' _ _ x (h0 hε') (h0 hε')).trans ?_
    exact congrArg (fun z => W'.inCollar (halfLineMk 0, z)) hc.symm
  have tOut : ∀ p c, (shapeOf W).tgt p = (shapeOf W).outSide c →
      (shapeOf W').tgt p = (shapeOf W').outSide c := fun p c e => by
    obtain ⟨ε, hε, k⟩ := W.forget.exists_of_outCollar_eq_targetCollar_zero
    obtain ⟨ε', hε', k'⟩ := W'.exists_targetCollar_outCollar
    obtain ⟨x, hc, rfl⟩ := k _ _ p (h0 hε) e.symm
    show W'.targetCollar _ = W'.outCollar (_, _)
    refine (k' _ _ x (h0 hε') (h0 hε')).trans ?_
    exact congrArg (fun z => W'.outCollar (halfLineMk 0, z)) hc.symm
  rcases a with (p | q) | (c | d) <;> rcases b with (p' | q') | (c' | d') <;>
    simp only [faceMap, Sum.elim_inl, Sum.elim_inr] at h ⊢
  · obtain rfl : p = p' := congrArg Prod.snd (W.injective_sourceCollar h)
    rfl
  · exact absurd h (hne W.disjoint_range_sourceCollar_targetCollar _ _)
  · exact sIn _ _ h
  · exact sOut _ _ h
  · exact absurd h.symm (hne W.disjoint_range_sourceCollar_targetCollar _ _)
  · obtain rfl : q = q' := congrArg Prod.snd (W.injective_targetCollar h)
    rfl
  · exact tIn _ _ h
  · exact tOut _ _ h
  · exact (sIn _ _ h.symm).symm
  · exact (tIn _ _ h.symm).symm
  · obtain rfl : c = c' := (cylinderDiffeomorph M).symm.injective
      (congrArg Prod.snd (W.injective_inCollar h))
    rfl
  · exact absurd h (hne W.disjoint_range_inCollar_outCollar _ _)
  · exact (sOut _ _ h.symm).symm
  · exact (tOut _ _ h.symm).symm
  · exact absurd h.symm (hne W.disjoint_range_inCollar_outCollar _ _)
  · obtain rfl : d = d' := (cylinderDiffeomorph N).symm.injective
      (congrArg Prod.snd (W.injective_outCollar h))
    rfl

/-- The identifications made by the four faces depend only on the bordisms at the ends. -/
theorem faceMap_eq_iff (W W' : TwoBordism S T) (a b : Faces S T) :
    faceMap W a = faceMap W b ↔ faceMap W' a = faceMap W' b :=
  ⟨faceMap_eq_of_eq W', faceMap_eq_of_eq W⟩

end BordismPresentation.Model
