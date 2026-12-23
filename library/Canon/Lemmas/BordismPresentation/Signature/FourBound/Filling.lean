/-
Open fillings of closed oriented 3-manifolds and the closed manifold glued from two of them.
-/
import Canon.Bordism.BordismGroup
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Open fillings of closed 3-manifolds

A filling of a closed oriented 3-manifold `Y` is an open oriented 4-manifold with an end
`ℝ × Y` outside of which it is compact.  Two fillings of `Y` glue along their ends, `t` to `-t`,
to a closed manifold, and its class in the bordism group is their difference.  No boundary and
no collar enters, so nothing is smoothed.

## Main definitions

* `BordismPresentation.Signature.Filling Y`: a filling of `Y`.
* `BordismPresentation.Signature.Filling.double A B`: the closed manifold made of `A` and of `B`
  reversed.
* `BordismPresentation.Signature.Filling.delta A B`: its class.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB

/-- An open oriented 4-manifold with an end `ℝ × Y`, compact off the end; the coordinate of the
line goes to `+∞` towards the end. -/
structure Filling (Y : ClosedOrientedManifold 3) where
  /-- The points of the filling. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 4)) carrier]
  [isManifold : IsManifold (𝓡 4) ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡 4) carrier
  /-- The end. -/
  endMap : ℝ × Y.carrier → carrier
  isLocalDiffeomorph_endMap :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ endMap
  injective_endMap : Injective endMap
  preserves_endMap : (Manifold.lineOrientation.prod Y.orientation).Preserves orientation endMap
  isClosed_image_ge : ∀ a : ℝ, IsClosed (endMap '' {p | a ≤ p.1})
  isCompact_compl : ∀ a : ℝ, IsCompact (endMap '' {p | a < p.1})ᶜ

namespace Filling

variable {Y : ClosedOrientedManifold 3} (A B : Filling Y)

instance : TopologicalSpace A.carrier := A.topologicalSpace

instance : T2Space A.carrier := A.t2Space

instance : ChartedSpace (EuclideanSpace ℝ (Fin 4)) A.carrier := A.chartedSpace

instance : IsManifold (𝓡 4) ∞ A.carrier := A.isManifold

/-- The end is an open embedding. -/
theorem isOpenEmbedding_endMap : Topology.IsOpenEmbedding A.endMap :=
  .of_continuous_injective_isOpenMap A.isLocalDiffeomorph_endMap.isLocalHomeomorph.continuous
    A.injective_endMap A.isLocalDiffeomorph_endMap.isLocalHomeomorph.isOpenMap

variable [Nonempty Y.carrier]

instance : Nonempty A.carrier := ⟨A.endMap (0, Classical.arbitrary _)⟩

/-- The coordinates on the end, extended arbitrarily. -/
def coord : A.carrier → ℝ × Y.carrier := invFun A.endMap

/-- The coordinates invert the end. -/
@[simp]
theorem coord_endMap (p : ℝ × Y.carrier) : A.coord (A.endMap p) = p :=
  leftInverse_invFun A.injective_endMap p

/-- The coordinates are smooth on the end. -/
theorem contMDiffAt_coord {x : A.carrier} (hx : x ∈ range A.endMap) :
    ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ A.coord x := by
  obtain ⟨p, rfl⟩ := hx
  have h := A.isLocalDiffeomorph_endMap p
  refine h.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with y hy
  conv_lhs => rw [← h.localInverse_right_inv hy, coord_endMap]

/-- The flip of the line in the product. -/
def flip (p : ℝ × Y.carrier) : ℝ × Y.carrier := (-p.1, p.2)

/-- The map which glues the end of `A` to that of `B`. -/
def flipMap (x : A.carrier) : B.carrier := B.endMap (flip (A.coord x))

/-- The gluing map at a point of the end. -/
@[simp]
theorem flipMap_endMap (t : ℝ) (y : Y.carrier) :
    A.flipMap B (A.endMap (t, y)) = B.endMap (-t, y) := by
  simp [flipMap, flip]

/-- The gluing data of the ends of two fillings. -/
def doubleGluing : Manifold.OpenGluing A.carrier B.carrier where
  U := ⟨range A.endMap, A.isOpenEmbedding_endMap.isOpen_range⟩
  V := ⟨range B.endMap, B.isOpenEmbedding_endMap.isOpen_range⟩
  σ := A.flipMap B
  τ := B.flipMap A
  σ_mem _ _ := mem_range_self _
  τ_mem _ _ := mem_range_self _
  τ_σ := by rintro _ ⟨⟨t, y⟩, rfl⟩; simp
  σ_τ := by rintro _ ⟨⟨t, y⟩, rfl⟩; simp
  continuousOn_σ x hx :=
    ((B.isOpenEmbedding_endMap.continuous.comp
      (continuous_fst.neg.prodMk continuous_snd)).continuousAt.comp
        (A.contMDiffAt_coord hx).continuousAt).continuousWithinAt
  continuousOn_τ x hx :=
    ((A.isOpenEmbedding_endMap.continuous.comp
      (continuous_fst.neg.prodMk continuous_snd)).continuousAt.comp
        (B.contMDiffAt_coord hx).continuousAt).continuousWithinAt

omit [Nonempty Y.carrier] in
/-- The flip is smooth. -/
theorem contMDiff_flip :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (flip : ℝ × Y.carrier → ℝ × Y.carrier) :=
  (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

/-- The gluing map is smooth on the end. -/
theorem contMDiffAt_flipMap {x : A.carrier} (hx : x ∈ range A.endMap) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (A.flipMap B) x :=
  (B.isLocalDiffeomorph_endMap.contMDiff.comp contMDiff_flip).contMDiffAt.comp x
    (A.contMDiffAt_coord hx)

/-- The gluing data are smooth. -/
theorem isSmooth_doubleGluing : (A.doubleGluing B).IsSmooth (𝓡 4) ∞ :=
  ⟨fun _ hx => A.contMDiffAt_flipMap B hx, fun _ hx => B.contMDiffAt_flipMap A hx⟩

omit [Nonempty Y.carrier] in
/-- The flip reverses orientation. -/
theorem reverses_flip :
    (Manifold.lineOrientation.prod Y.orientation).Reverses
      (Manifold.lineOrientation.prod Y.orientation)
      (flip : ℝ × Y.carrier → ℝ × Y.carrier) := by
  have h := Manifold.Orientation.Preserves.prodMap
    (o₁ := Manifold.lineOrientation) (o₁' := -Manifold.lineOrientation)
    (o₂ := Y.orientation) (o₂' := Y.orientation) (f := fun t : ℝ => -t) (g := id)
    (fun t => Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg
      (hasDerivAt_neg t) (by norm_num) _)
    (fun y => Manifold.Orientation.preservesAt_id _ y)
    (contDiff_neg.contMDiff.mdifferentiable (n := ∞) (by simp)) mdifferentiable_id
  rw [Manifold.Orientation.neg_prod] at h
  exact h

/-- The gluing map preserves orientation into the reversed orientation of `B`. -/
theorem preservesAt_flipMap {x : A.carrier} (hx : x ∈ range A.endMap) :
    A.orientation.PreservesAt (-B.orientation) (A.flipMap B) x := by
  obtain ⟨p, rfl⟩ := hx
  have h₁ : (Manifold.lineOrientation.prod Y.orientation).PreservesAt (-B.orientation)
      (A.flipMap B ∘ A.endMap) p := by
    have h₂ : A.flipMap B ∘ A.endMap = B.endMap ∘ flip := by
      funext q
      simp [flipMap]
    rw [h₂]
    exact ((Manifold.Orientation.preserves_neg_neg_iff.2 B.preserves_endMap) _).comp
      (reverses_flip p) ((B.isLocalDiffeomorph_endMap.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiff_flip p).mdifferentiableAt (by simp))
  exact Manifold.Orientation.PreservesAt.of_comp_right (A.preserves_endMap p) h₁
    ((A.contMDiffAt_flipMap B (mem_range_self p)).mdifferentiableAt (by simp))
    ((A.isLocalDiffeomorph_endMap.contMDiff p).mdifferentiableAt (by simp))

omit [Nonempty Y.carrier] in
/-- A point off the end has a neighbourhood which meets the end below any given height only. -/
theorem exists_core_nhd {x : A.carrier} (hx : x ∉ range A.endMap) (a : ℝ) :
    ∃ s : Set A.carrier, IsOpen s ∧ x ∈ s ∧ ∀ t y, A.endMap (t, y) ∈ s → t < a :=
  ⟨(A.endMap '' {p | a ≤ p.1})ᶜ, (A.isClosed_image_ge a).isOpen_compl,
    fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩,
    fun t y h => lt_of_not_ge fun ht => h (mem_image_of_mem _ (show a ≤ (t, y).1 from ht))⟩

instance : T2Space (A.doubleGluing B).Space := by
  refine Manifold.OpenGluing.t2Space _ fun x y hx hy => ?_
  obtain ⟨s, hs, hxs, hst⟩ := A.exists_core_nhd hx 0
  obtain ⟨u, hu, hyu, hut⟩ := B.exists_core_nhd hy 0
  refine ⟨s, u, hs, hu, hxs, hyu, ?_⟩
  rintro _ hs' ⟨⟨t, z⟩, rfl⟩ hu'
  have h₁ := hst t z hs'
  have h₂ := hut (-t) z (by simpa [doubleGluing] using hu')
  linarith

instance : CompactSpace (A.doubleGluing B).Space := by
  refine Manifold.OpenGluing.compactSpace _ (A.isCompact_compl 0) (B.isCompact_compl 0)
    (fun x => ?_) fun y => ?_
  · by_cases hx : x ∈ (A.endMap '' {p | 0 < p.1})ᶜ
    · exact .inl hx
    obtain ⟨⟨t, z⟩, ht, rfl⟩ := not_not.1 hx
    refine .inr ⟨mem_range_self _, ?_⟩
    rintro ⟨⟨u, w⟩, hu : (0 : ℝ) < u, he⟩
    simp only [doubleGluing, flipMap_endMap] at he
    cases B.injective_endMap he
    exact absurd (show (0 : ℝ) < t from ht) (by linarith)
  · by_cases hy : y ∈ (B.endMap '' {p | 0 < p.1})ᶜ
    · exact .inl hy
    obtain ⟨⟨t, z⟩, ht, rfl⟩ := not_not.1 hy
    refine .inr ⟨mem_range_self _, ?_⟩
    rintro ⟨⟨u, w⟩, hu : (0 : ℝ) < u, he⟩
    simp only [doubleGluing, flipMap_endMap] at he
    cases A.injective_endMap he
    exact absurd (show (0 : ℝ) < t from ht) (by linarith)

instance : IsManifold (𝓡 4) ∞ (A.doubleGluing B).Space :=
  Manifold.OpenGluing.isManifold (A.isSmooth_doubleGluing B)

/-- The double has an orientation which is that of `A` and the opposite of that of `B`. -/
theorem exists_doubleOrientation : ∃ o : Manifold.Orientation (𝓡 4) (A.doubleGluing B).Space,
    A.orientation.Preserves o (A.doubleGluing B).inl ∧
      (-B.orientation).Preserves o (A.doubleGluing B).inr :=
  Manifold.OpenGluing.exists_orientation
    ⟨fun x hx => ((A.isSmooth_doubleGluing B).1 x hx).of_le (by simp),
      fun x hx => ((A.isSmooth_doubleGluing B).2 x hx).of_le (by simp)⟩
    _ _ fun _ hx => A.preservesAt_flipMap B hx

/-- The closed manifold made of `A` and of `B` reversed, glued along the ends. -/
def double : ClosedOrientedManifold 4 where
  carrier := (A.doubleGluing B).Space
  orientation := (A.exists_doubleOrientation B).choose

/-- The inclusion of `A` into the double preserves orientation. -/
theorem preserves_inl_double :
    A.orientation.Preserves (A.double B).orientation (A.doubleGluing B).inl :=
  (A.exists_doubleOrientation B).choose_spec.1

/-- The inclusion of `B` into the double reverses orientation. -/
theorem preserves_inr_double :
    (-B.orientation).Preserves (A.double B).orientation (A.doubleGluing B).inr :=
  (A.exists_doubleOrientation B).choose_spec.2

/-- The difference of two fillings: the class of their double. -/
def delta : BordismGroup 4 := BordismGroup.mk (A.double B)

end Filling

end BordismPresentation.Signature
