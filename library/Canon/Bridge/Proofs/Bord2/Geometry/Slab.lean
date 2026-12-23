/-
Moore bordisms of signed points as collared bordisms.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Bridge.Proofs.Bord2.Geometry.BoxCharts
import Canon.Bridge.Proofs.Bord2.Geometry.CollarChart
import Canon.Bridge.Proofs.Bord2.Geometry.Normalised
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace

/-!
# Moore bordisms as collared bordisms

The part over `[0, 1]` of a normalised Moore bordism is a compact manifold with boundary, the
*slab*.  Near its ends it is the product of the interval with the source and with the target, and
this gives it two collars, so that it is a bordism between the two sets of points.

## Main definitions

* `Bridge.Bord2.pointManifold X`: the points as a closed manifold of dimension `0`.
* `Bridge.Bord2.Slab M`, `Bridge.Bord2.slabVal`, `Bridge.Bord2.slabPoint`: the slab, its inclusion
  and its map into the normalised curve.
* `Bridge.Bord2.slab M`: the slab as a bordism.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon

/-- The reflection `(t, v) ↦ (1 - t, v)` of the strip over `[0, 1]`. -/
def reflectLine (V : Type*) [TopologicalSpace V] : ℝ × V ≃ₜ ℝ × V where
  toFun q := (1 - q.1, q.2)
  invFun q := (1 - q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The reflection is smooth. -/
theorem contDiff_reflectLine (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ (reflectLine V) :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

variable {ε : Type} [InvolutiveNeg ε]

/-- The inclusion of the space of a signed submanifold is a smooth domain. -/
theorem isSmoothDomain_incl {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    (P : SignedSubmanifold ε d V) : IsSmoothDomain (𝓡 d) P.incl :=
  ⟨P.incl_injective, P.contMDiff_incl, by
    intro E' _ _ H' _ J Q _ _ f x hf
    exact P.contMDiffAt_of_incl hf⟩

/-- A signed set of points as a closed manifold of dimension `0`. -/
@[reducible]
def pointManifold (X : BordismPoints ε) : Unoriented.BordismB.ClosedManifold 0 where
  carrier := X.toSubmanifold.Space
  topologicalSpace := inferInstance
  t2Space := inferInstance
  compactSpace := isCompact_iff_compactSpace.1 X.isCompact
  chartedSpace := inferInstance
  isManifold := inferInstance

variable {X Y : BordismPoints ε}

/-- The part of a normalised Moore bordism over `[0, 1]`. -/
def slabSet (M : MooreBordism X Y) : Set (ℝ × BordismAmbient) :=
  (normalise M).toSubmanifold.carrier ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient)

/-- A normalised Moore bordism is cylindrical near its ends on intervals carried by a collar
profile. -/
theorem exists_slabProfile (M : MooreBordism X Y) : ∃ c σ, 0 < c ∧ c ≤ 1 / 4 ∧
    SignedSubmanifold.AgreeOn (Iio c ×ˢ univ) (normalise M).toSubmanifold
      X.toSubmanifold.cylinder ∧
    SignedSubmanifold.AgreeOn (Ioi (1 - c) ×ˢ univ) (normalise M).toSubmanifold
      Y.toSubmanifold.cylinder ∧ IsCollarProfile c σ := by
  obtain ⟨δ, hδ, hX, hY⟩ := (normalise M).exists_collar
  obtain ⟨c, σ, hc, hcδ, hσ⟩ :=
    exists_isCollarProfile (lt_min hδ (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨c, σ, hc, hcδ.trans (min_le_right _ _), hX.mono fun q hq => ⟨?_, trivial⟩,
    hY.mono fun q hq => ⟨?_, trivial⟩, hσ⟩
  · exact (mem_Iio.1 hq.1).trans_le (hcδ.trans (min_le_left _ _))
  · show (1 : ℝ) - δ < q.1
    linarith [mem_Ioi.1 hq.1, hcδ.trans (min_le_left δ (1 / 4))]

/-- The width of the collars of a slab. -/
def slabWidth (M : MooreBordism X Y) : ℝ :=
  (exists_slabProfile M).choose

/-- The profile of the collars of a slab. -/
def slabProfile (M : MooreBordism X Y) : ℝ → ℝ :=
  (exists_slabProfile M).choose_spec.choose

/-- The width of the collars of a slab is positive. -/
theorem slabWidth_pos (M : MooreBordism X Y) : 0 < slabWidth M :=
  (exists_slabProfile M).choose_spec.choose_spec.1

/-- The collars of a slab are at most a quarter wide. -/
theorem slabWidth_le (M : MooreBordism X Y) : slabWidth M ≤ 1 / 4 :=
  (exists_slabProfile M).choose_spec.choose_spec.2.1

/-- Over the collar of its source a normalised Moore bordism is a cylinder. -/
theorem agreeOn_slab_left (M : MooreBordism X Y) :
    SignedSubmanifold.AgreeOn (Iio (slabWidth M) ×ˢ univ) (normalise M).toSubmanifold
      X.toSubmanifold.cylinder :=
  (exists_slabProfile M).choose_spec.choose_spec.2.2.1

/-- Over the collar of its target a normalised Moore bordism is a cylinder. -/
theorem agreeOn_slab_right (M : MooreBordism X Y) :
    SignedSubmanifold.AgreeOn (Ioi (1 - slabWidth M) ×ˢ univ) (normalise M).toSubmanifold
      Y.toSubmanifold.cylinder :=
  (exists_slabProfile M).choose_spec.choose_spec.2.2.2.1

/-- The profile of the collars of a slab is one of their width. -/
theorem isCollarProfile_slab (M : MooreBordism X Y) :
    IsCollarProfile (slabWidth M) (slabProfile M) :=
  (exists_slabProfile M).choose_spec.choose_spec.2.2.2.2

/-- The points of a normalised Moore bordism in the collar of its source. -/
theorem mem_normalise_iff_left (M : MooreBordism X Y) {q : ℝ × BordismAmbient}
    (h : q.1 < slabWidth M) :
    q ∈ (normalise M).toSubmanifold.carrier ↔ q.2 ∈ X.toSubmanifold.carrier :=
  (agreeOn_slab_left M q ⟨h, trivial⟩).1.trans ⟨And.right, fun h => ⟨trivial, h⟩⟩

/-- The points of a normalised Moore bordism in the collar of its target. -/
theorem mem_normalise_iff_right (M : MooreBordism X Y) {q : ℝ × BordismAmbient}
    (h : 1 - slabWidth M < q.1) :
    q ∈ (normalise M).toSubmanifold.carrier ↔ q.2 ∈ Y.toSubmanifold.carrier :=
  (agreeOn_slab_right M q ⟨h, trivial⟩).1.trans ⟨And.right, fun h => ⟨trivial, h⟩⟩

/-- The slab of a Moore bordism has parametrisations by the half line. -/
theorem exists_slabChart (M : MooreBordism X Y) (x : slabSet M) :
    ∃ c : DomainChart (𝓡∂ 1) (slabSet M), (x : ℝ × BordismAmbient) ∈ c.source :=
  DomainChart.exists_of_curve (normalise M).toSubmanifold.isSubmanifold
    X.toSubmanifold.isSubmanifold Y.toSubmanifold.isSubmanifold (slabWidth_pos M)
    (fun _ h => mem_normalise_iff_left M h) (fun _ h => mem_normalise_iff_right M h) x

/-- The slab of a Moore bordism. -/
def Slab (M : MooreBordism X Y) : Type :=
  ↥(slabSet M)

variable {M : MooreBordism X Y}

instance : TopologicalSpace (Slab M) := inferInstanceAs (TopologicalSpace ↥(slabSet M))

instance : T2Space (Slab M) := inferInstanceAs (T2Space ↥(slabSet M))

instance : CompactSpace (Slab M) :=
  isCompact_iff_compactSpace.1 (show IsCompact (slabSet M) from (normalise M).isCompact_slab)

instance : ChartedSpace (EuclideanHalfSpace 1) (Slab M) :=
  DomainChart.chartedSpace (exists_slabChart M)

instance : IsManifold (𝓡∂ 1) ∞ (Slab M) :=
  DomainChart.isManifold (exists_slabChart M)

/-- The place of a point of a slab in the strip. -/
def slabVal (z : Slab M) : ℝ × BordismAmbient :=
  Subtype.val z

/-- The place of a point of a slab lies on the normalised curve, over `[0, 1]`. -/
theorem slabVal_mem (z : Slab M) : slabVal z ∈ slabSet M :=
  Subtype.property z

/-- The inclusion of a slab is a smooth domain. -/
theorem isSmoothDomain_slabVal : IsSmoothDomain (𝓡∂ 1) (slabVal (M := M)) :=
  DomainChart.isSmoothDomain (exists_slabChart M)

/-- A point of a slab as a point of the normalised curve. -/
def slabPoint (z : Slab M) : (normalise M).toSubmanifold.Space :=
  (normalise M).toSubmanifold.point (slabVal z) (slabVal_mem z).1

/-- The points `(σ r, x)` lie in the slab. -/
theorem inCollar_mem (p : EuclideanHalfSpace 1 × X.toSubmanifold.Space) :
    (slabProfile M (halfLineCoord p.1), X.toSubmanifold.incl p.2) ∈ slabSet M := by
  have h := (isCollarProfile_slab M).mem _ (halfLineCoord_nonneg p.1)
  exact ⟨(mem_normalise_iff_left M h.2).2 (X.toSubmanifold.incl_mem p.2),
    ⟨h.1, by linarith [h.2, slabWidth_le M]⟩, trivial⟩

/-- The points `(1 - σ r, y)` lie in the slab. -/
theorem outCollar_mem (p : EuclideanHalfSpace 1 × Y.toSubmanifold.Space) :
    (1 - slabProfile M (halfLineCoord p.1), Y.toSubmanifold.incl p.2) ∈ slabSet M := by
  have h := (isCollarProfile_slab M).mem _ (halfLineCoord_nonneg p.1)
  exact ⟨(mem_normalise_iff_right M (show 1 - slabWidth M < 1 - slabProfile M _ by
      linarith [h.2])).2 (Y.toSubmanifold.incl_mem p.2),
    ⟨by linarith [h.2, slabWidth_le M], by linarith [h.1]⟩, trivial⟩

/-- The collar `(r, x) ↦ (σ r, x)` of the source. -/
def slabInCollar (M : MooreBordism X Y) (p : EuclideanHalfSpace 1 × X.toSubmanifold.Space) :
    Slab M :=
  ⟨_, inCollar_mem p⟩

/-- The collar `(r, y) ↦ (1 - σ r, y)` of the target. -/
def slabOutCollar (M : MooreBordism X Y) (p : EuclideanHalfSpace 1 × Y.toSubmanifold.Space) :
    Slab M :=
  ⟨_, outCollar_mem p⟩

/-- Near the source a slab is a product. -/
theorem slab_product_left (k : Slab M)
    (hk : ((Homeomorph.refl (ℝ × BordismAmbient)).symm (slabVal k)).1 < slabWidth M) :
    0 ≤ ((Homeomorph.refl (ℝ × BordismAmbient)).symm (slabVal k)).1 ∧
      ((Homeomorph.refl (ℝ × BordismAmbient)).symm (slabVal k)).2 ∈
        range X.toSubmanifold.incl :=
  ⟨(slabVal_mem k).2.1.1, by
    rw [SignedSubmanifold.range_incl]
    exact (mem_normalise_iff_left M hk).1 (slabVal_mem k).1⟩

/-- Near the target a slab is a product. -/
theorem slab_product_right (k : Slab M)
    (hk : ((reflectLine BordismAmbient).symm (slabVal k)).1 < slabWidth M) :
    0 ≤ ((reflectLine BordismAmbient).symm (slabVal k)).1 ∧
      ((reflectLine BordismAmbient).symm (slabVal k)).2 ∈ range Y.toSubmanifold.incl := by
  have hk' : 1 - (slabVal k).1 < slabWidth M := hk
  refine ⟨sub_nonneg.2 (slabVal_mem k).2.1.2, ?_⟩
  rw [SignedSubmanifold.range_incl]
  exact (mem_normalise_iff_right M (show 1 - slabWidth M < (slabVal k).1 by linarith)).1
    (slabVal_mem k).1

/-- The collar of the source is an injective local diffeomorphism onto the part of the slab over
the first interval. -/
theorem slabInCollar_spec (M : MooreBordism X Y) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ (slabInCollar M) ∧
      Function.Injective (slabInCollar M) ∧
      range (slabInCollar M) = {k | (slabVal k).1 < slabWidth M} :=
  isLocalDiffeomorph_collar isSmoothDomain_slabVal (isSmoothDomain_incl _) (Homeomorph.refl _)
    contDiff_id contDiff_id (isCollarProfile_slab M) (fun _ => rfl) slab_product_left

/-- The collar of the target is an injective local diffeomorphism onto the part of the slab over
the last interval. -/
theorem slabOutCollar_spec (M : MooreBordism X Y) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ (slabOutCollar M) ∧
      Function.Injective (slabOutCollar M) ∧
      range (slabOutCollar M) = {k | 1 - (slabVal k).1 < slabWidth M} :=
  isLocalDiffeomorph_collar isSmoothDomain_slabVal (isSmoothDomain_incl _)
    (reflectLine BordismAmbient) (contDiff_reflectLine _) (contDiff_reflectLine _)
    (isCollarProfile_slab M) (fun _ => rfl) slab_product_right

/-- The bottom of the collar of the source is the part of the slab over `0`. -/
theorem image_slabInCollar_bottom (M : MooreBordism X Y) :
    slabInCollar M '' {p | p.1.1 0 = 0} = {k | (slabVal k).1 = 0} :=
  image_collar_bottom isSmoothDomain_slabVal.injective (Homeomorph.refl (ℝ × BordismAmbient))
    (slabWidth_pos M) (isCollarProfile_slab M) (fun _ => rfl) slab_product_left

/-- The bottom of the collar of the target is the part of the slab over `1`. -/
theorem image_slabOutCollar_bottom (M : MooreBordism X Y) :
    slabOutCollar M '' {p | p.1.1 0 = 0} = {k | (slabVal k).1 = 1} := by
  have h := image_collar_bottom isSmoothDomain_slabVal.injective (reflectLine BordismAmbient)
    (slabWidth_pos M) (isCollarProfile_slab M) (β := slabOutCollar M) (fun _ => rfl)
    slab_product_right
  refine h.trans (Set.ext fun k => ?_)
  show 1 - (slabVal k).1 = 0 ↔ (slabVal k).1 = 1
  constructor <;> intro hk <;> linarith

/-- The boundary of a slab is its part over the two ends of the interval. -/
theorem boundary_slab (M : MooreBordism X Y) :
    (𝓡∂ 1).boundary (Slab M) =
      slabInCollar M '' {p | p.1.1 0 = 0} ∪ slabOutCollar M '' {p | p.1.1 0 = 0} := by
  refine Subset.antisymm (fun k hk => ?_) ?_
  · rw [image_slabInCollar_bottom, image_slabOutCollar_bottom]
    by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or] at hne
    have hint : (𝓡∂ 1).IsInteriorPoint k := by
      refine DomainChart.isInteriorPoint_of_mem_interior (exists_slabChart M)
        (EuclideanSpace.equiv (Fin 1) ℝ) (normalise M).toSubmanifold.isSubmanifold k ?_
      rw [interior_prod_eq, interior_univ, interior_Icc]
      exact ⟨⟨lt_of_le_of_ne (slabVal_mem k).2.1.1 (Ne.symm hne.1),
        lt_of_le_of_ne (slabVal_mem k).2.1.2 hne.2⟩, trivial⟩
    exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint k).1 hint hk
  · rintro k (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact mem_boundary_collar (slabInCollar_spec M).1 hp
    · exact mem_boundary_collar (slabOutCollar_spec M).1 hp

/-- A Moore bordism as a collared bordism between its sets of points. -/
def slab (M : MooreBordism X Y) : Unoriented.BordismB (pointManifold X) (pointManifold Y) where
  carrier := Slab M
  chartedSpace := inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Slab M))
  isManifold := inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Slab M))
  inCollar := slabInCollar M
  outCollar := slabOutCollar M
  isLocalDiffeomorph_collar :=
    Manifold.isLocalDiffeomorph_elimCollar (K := 𝓡∂ 1) (slabInCollar_spec M).1
      (slabOutCollar_spec M).1
  injective_collar := Manifold.injective_elimCollar
      ((slabInCollar_spec M).2.1)
      ((slabOutCollar_spec M).2.1)
      (by
        show Disjoint (range (slabInCollar M)) (range (slabOutCollar M))
        rw [(slabInCollar_spec M).2.2, (slabOutCollar_spec M).2.2, Set.disjoint_left]
        intro k hk hk'
        simp only [mem_ofPred_eq] at hk hk'
        linarith [slabWidth_le M])
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      (by
        show (𝓡∂ 1).boundary (Slab M) = _
        exact boundary_slab M)

end Bridge.Bord2
