/-
The faces of a bordism between bordisms meet only at the corners.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoCollar
import Canon.Lemmas.Bordism.Unoriented.Cylinder
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The faces of a bordism between bordisms meet only at the corners

A bordism `W` between bordisms `S` and `T` from `M` to `N` has four faces: its source `S`, its
target `T`, and its sides, the cylinders over `M` and over `N`.  The structure asks that the
collars of opposite faces have disjoint images and that the collars of adjacent faces fit
together near the corners.  This file shows that adjacent faces meet only at the corners, and
more: near a side, the collar of the side meets a face of the first kind only along the collar
of the end of that face.

## Main results

* `Manifold.notMem_range_zero_of_isPreconnected`: the topological argument.  A point of one face
  which is not on the boundary of that face cannot lie on another face, as soon as it can be
  joined inside the first face, away from its boundary, to a point off the other face.
* `Unoriented.BordismB.exists_isPreconnected_cylinder`: in a cylinder, a point off the two ends
  lies on an open segment which reaches both collars.
* `Unoriented.BordismB.TwoBordism.exists_of_inCollar_eq_targetCollar_zero` and its three
  companions: if a point `W.inCollar (t, c)` of the collar of a side, with `t` small, lies on
  the target face at the point `q`, then `c` is the point over some `x` of the end `{1} × M` of
  the cylinder and `q = T.inCollar (t, x)`; likewise for the source face, and for the other
  side.
* `Unoriented.BordismB.TwoBordism.exists_of_sourceCollar_eq_outCollar_zero` and its three
  companions: the same with the two kinds of faces exchanged.  If a point `W.sourceCollar (t, p)`
  of the collar of the source, with `t` small, lies on the side over `N` at the point `c`, then
  `p` is the point over some `y` of the end of `S` over `N` and `c = (cylinder N).inCollar (t, y)`.
-/

open scoped Manifold ContDiff
open Topology Set Function

noncomputable section

namespace Manifold

section Boundary

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {X : Type} [TopologicalSpace X] [ChartedSpace G X]

/-- A point of `[0, ∞) × X` is a boundary point exactly when its half-line coordinate is `0` or
its second coordinate is a boundary point of `X`. -/
theorem mem_boundary_halfLine_prod_iff (p : EuclideanHalfSpace 1 × X) :
    p ∈ ((𝓡∂ 1).prod J).boundary (EuclideanHalfSpace 1 × X) ↔
      p.1.1 0 = 0 ∨ p.2 ∈ J.boundary X := by
  have h1 : p.1 ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ↔ p.1.1 0 = 0 := by
    show (𝓡∂ 1).IsBoundaryPoint p.1 ↔ _
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    simp [chartAt_self_eq, eq_comm]
  rw [ModelWithCorners.boundary_prod]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inr h
    · exact Or.inl (h1.1 h)
  · rintro (h | h)
    · exact Or.inr ⟨h1.2 h, mem_univ _⟩
    · exact Or.inl ⟨mem_univ _, h⟩

end Boundary

section Faces

variable {m : ℕ} {W C T : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W]
  [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace (m + 1)) C]
  [IsManifold (𝓡∂ (m + 1)) ∞ C]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace (m + 1)) T]
  [IsManifold (𝓡∂ (m + 1)) ∞ T]

/-- Two faces of a manifold with corners, given by collars `κ : [0, ∞) × C → W` and
`τ : [0, ∞) × T → W`, both local diffeomorphisms.  Suppose that the face of `τ` is closed, that
the face of `κ` meets the boundary of the face of `τ` only along its own boundary, and that every
point of `C` off the boundary lies in a connected subset of `C`, away from the boundary, some
point of which is not sent into the face of `τ`.  Then no point of `C` off the boundary is sent
into the face of `τ`. -/
theorem notMem_range_zero_of_isPreconnected {κ : EuclideanHalfSpace 1 × C → W}
    {τ : EuclideanHalfSpace 1 × T → W}
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ κ)
    (hτ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ τ)
    (hclosed : IsClosed (range fun q : T => τ (halfLineMk 0, q)))
    (hbd : ∀ c q, q ∈ (𝓡∂ (m + 1)).boundary T → κ (halfLineMk 0, c) = τ (halfLineMk 0, q) →
      c ∈ (𝓡∂ (m + 1)).boundary C)
    (hseg : ∀ c, c ∉ (𝓡∂ (m + 1)).boundary C → ∃ L : Set C, IsPreconnected L ∧ c ∈ L ∧
      L ⊆ ((𝓡∂ (m + 1)).boundary C)ᶜ ∧
      ∃ c' ∈ L, κ (halfLineMk 0, c') ∉ range fun q : T => τ (halfLineMk 0, q))
    {c : C} (hc : c ∉ (𝓡∂ (m + 1)).boundary C) :
    κ (halfLineMk 0, c) ∉ range fun q : T => τ (halfLineMk 0, q) := by
  intro hmem
  obtain ⟨L, hL, hcL, hLint, c', hc'L, hc'⟩ := hseg c hc
  have hzero : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hg : Continuous fun c : C => κ (halfLineMk 0, c) :=
    hκ.contMDiff.continuous.comp (Continuous.prodMk_right _)
  -- the part of `W` covered by the collar `τ` over the interior of `T`
  have hO : IsOpen (τ '' {p | p.2 ∉ (𝓡∂ (m + 1)).boundary T}) :=
    hτ.isOpenMap _ (((𝓡∂ (m + 1)).isClosed_boundary (M := T) (n := ∞)
      (by simp)).isOpen_compl.preimage continuous_snd)
  -- its boundary points lie on the face of `τ`
  have hOF : ∀ c : C, κ (halfLineMk 0, c) ∈ τ '' {p | p.2 ∉ (𝓡∂ (m + 1)).boundary T} →
      κ (halfLineMk 0, c) ∈ range fun q : T => τ (halfLineMk 0, q) := by
    rintro c ⟨⟨s, q⟩, hq, hsq⟩
    have hb : κ (halfLineMk 0, c) ∈
        ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W := by
      have h1 : ((halfLineMk 0, c) : EuclideanHalfSpace 1 × C) ∈
          κ ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W) := by
        rw [hκ.preimage_boundary (by simp), mem_boundary_halfLine_prod_iff]
        exact Or.inl hzero
      exact h1
    have h2 : ((s, q) : EuclideanHalfSpace 1 × T) ∈
        τ ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W) := by
      show τ (s, q) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W
      rw [hsq]
      exact hb
    rw [hτ.preimage_boundary (by simp), mem_boundary_halfLine_prod_iff] at h2
    rcases h2 with h2 | h2
    · refine ⟨q, ?_⟩
      show τ (halfLineMk 0, q) = _
      rw [← hsq]
      congr 2
      exact (halfLine_ext (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact h2)).symm
    · exact absurd h2 hq
  have hu : IsOpen {c : C | c ∉ (𝓡∂ (m + 1)).boundary C ∧
      κ (halfLineMk 0, c) ∈ τ '' {p | p.2 ∉ (𝓡∂ (m + 1)).boundary T}} :=
    (((𝓡∂ (m + 1)).isClosed_boundary (M := C) (n := ∞) (by simp)).isOpen_compl).inter
      (hO.preimage hg)
  have hv : IsOpen {c : C | κ (halfLineMk 0, c) ∉ range fun q : T => τ (halfLineMk 0, q)} :=
    hclosed.isOpen_compl.preimage hg
  have huv : Disjoint {c : C | c ∉ (𝓡∂ (m + 1)).boundary C ∧
      κ (halfLineMk 0, c) ∈ τ '' {p | p.2 ∉ (𝓡∂ (m + 1)).boundary T}}
      {c : C | κ (halfLineMk 0, c) ∉ range fun q : T => τ (halfLineMk 0, q)} := by
    rw [Set.disjoint_left]
    rintro c ⟨-, h1⟩ h2
    exact h2 (hOF c h1)
  have hmemu : ∀ c : C, c ∉ (𝓡∂ (m + 1)).boundary C →
      κ (halfLineMk 0, c) ∈ (range fun q : T => τ (halfLineMk 0, q)) →
      c ∈ {c : C | c ∉ (𝓡∂ (m + 1)).boundary C ∧
        κ (halfLineMk 0, c) ∈ τ '' {p | p.2 ∉ (𝓡∂ (m + 1)).boundary T}} := by
    rintro c hc ⟨q, hq⟩
    exact ⟨hc, (halfLineMk 0, q), fun hqb => hc (hbd c q hqb hq.symm), hq⟩
  have hLuv : L ⊆ {c : C | c ∉ (𝓡∂ (m + 1)).boundary C ∧
      κ (halfLineMk 0, c) ∈ τ '' {p | p.2 ∉ (𝓡∂ (m + 1)).boundary T}} ∪
      {c : C | κ (halfLineMk 0, c) ∉ range fun q : T => τ (halfLineMk 0, q)} := by
    intro c'' hc''
    by_cases h : κ (halfLineMk 0, c'') ∈ range fun q : T => τ (halfLineMk 0, q)
    · exact Or.inl (hmemu c'' (hLint hc'') h)
    · exact Or.inr h
  have hLu := hL.subset_left_of_subset_union hu hv huv hLuv ⟨c, hcL, hmemu c hc hmem⟩
  exact Set.disjoint_left.1 huv (hLu hc'L) hc'

end Faces

end Manifold

namespace Unoriented

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- In the cylinder over `M`, a point off the two ends lies on a connected set, away from the
two ends, which contains the points `(cylinder M).inCollar (s, x)` and
`(cylinder M).outCollar (s, x)` for all `s > 0` and one point `x` of `M`: the open segment
through the point. -/
theorem exists_isPreconnected_cylinder (M : ClosedManifold m) {c : (cylinder M).carrier}
    (hc : c ∉ (𝓡∂ (m + 1)).boundary (cylinder M).carrier) :
    ∃ (x : M.carrier) (L : Set (cylinder M).carrier), IsPreconnected L ∧ c ∈ L ∧
      L ⊆ ((𝓡∂ (m + 1)).boundary (cylinder M).carrier)ᶜ ∧
      (∀ s : ℝ, 0 < s → (cylinder M).inCollar (Manifold.halfLineMk s, x) ∈ L) ∧
      ∀ s : ℝ, 0 < s → (cylinder M).outCollar (Manifold.halfLineMk s, x) ∈ L := by
  set x : M.carrier := (cylinderDiffeomorph M c).2 with hx
  -- the boundary of the cylinder: first coordinate `0` or `1`
  have hbd : ∀ c' : (cylinder M).carrier, c' ∈ (𝓡∂ (m + 1)).boundary (cylinder M).carrier ↔
      ((cylinderDiffeomorph M c').1 : ℝ) = 0 ∨ ((cylinderDiffeomorph M c').1 : ℝ) = 1 := by
    intro c'
    rw [(cylinder M).boundary_eq]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · left
        rw [cylinderDiffeomorph_inCollar]
        exact (_root_.BordismB.cylinderInCollar_fst_eq_zero_iff p).2 hp
      · right
        rw [cylinderDiffeomorph_outCollar]
        exact (_root_.BordismB.cylinderOutCollar_fst_eq_one_iff p).2 hp
    · rintro (h | h)
      · left
        refine ⟨(Manifold.halfLineMk 0, (cylinderDiffeomorph M c').2),
          (halfLine_coord_eq_zero_iff _).2 rfl, ?_⟩
        refine (cylinderDiffeomorph M).injective ?_
        show cylinderDiffeomorph M ((cylinder M).inCollar (Manifold.halfLineMk 0, _)) =
          cylinderDiffeomorph M c'
        rw [cylinderDiffeomorph_inCollar_zero]
        exact Prod.ext (Subtype.ext h.symm) rfl
      · right
        refine ⟨(Manifold.halfLineMk 0, (cylinderDiffeomorph M c').2),
          (halfLine_coord_eq_zero_iff _).2 rfl, ?_⟩
        refine (cylinderDiffeomorph M).injective ?_
        show cylinderDiffeomorph M ((cylinder M).outCollar (Manifold.halfLineMk 0, _)) =
          cylinderDiffeomorph M c'
        rw [cylinderDiffeomorph_outCollar_zero]
        exact Prod.ext (Subtype.ext h.symm) rfl
  set γ : ℝ → (cylinder M).carrier := fun s =>
    (cylinderDiffeomorph M).symm (projIcc 0 1 zero_le_one s, x) with hγ
  have hγc : Continuous γ :=
    (cylinderDiffeomorph M).symm.continuous.comp
      (continuous_projIcc.prodMk continuous_const)
  have hγ1 : ∀ s ∈ Ioo (0 : ℝ) 1, ((cylinderDiffeomorph M (γ s)).1 : ℝ) = s := by
    intro s hs
    show ((cylinderDiffeomorph M ((cylinderDiffeomorph M).symm
      (projIcc 0 1 zero_le_one s, x))).1 : ℝ) = s
    rw [(cylinderDiffeomorph M).apply_symm_apply, projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.le⟩]
  have hmemL : ∀ c' : (cylinder M).carrier, (cylinderDiffeomorph M c').2 = x →
      0 < ((cylinderDiffeomorph M c').1 : ℝ) → ((cylinderDiffeomorph M c').1 : ℝ) < 1 →
      c' ∈ γ '' Ioo (0 : ℝ) 1 := by
    intro c' h2 h0 h1
    refine ⟨((cylinderDiffeomorph M c').1 : ℝ), ⟨h0, h1⟩, ?_⟩
    refine (cylinderDiffeomorph M).injective ?_
    show cylinderDiffeomorph M ((cylinderDiffeomorph M).symm
      (projIcc 0 1 zero_le_one ((cylinderDiffeomorph M c').1 : ℝ), x)) = cylinderDiffeomorph M c'
    rw [(cylinderDiffeomorph M).apply_symm_apply]
    refine Prod.ext ?_ h2.symm
    rw [projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩]
  refine ⟨x, γ '' Ioo (0 : ℝ) 1, isPreconnected_Ioo.image _ hγc.continuousOn, ?_, ?_, ?_, ?_⟩
  · have h0 : ((cylinderDiffeomorph M c).1 : ℝ) ≠ 0 := fun h => hc ((hbd c).2 (Or.inl h))
    have h1 : ((cylinderDiffeomorph M c).1 : ℝ) ≠ 1 := fun h => hc ((hbd c).2 (Or.inr h))
    exact hmemL c rfl (lt_of_le_of_ne (cylinderDiffeomorph M c).1.2.1 (Ne.symm h0))
      (lt_of_le_of_ne (cylinderDiffeomorph M c).1.2.2 h1)
  · rintro _ ⟨s, hs, rfl⟩ hb
    rw [hbd, hγ1 s hs] at hb
    rcases hb with hb | hb
    · exact absurd hb hs.1.ne'
    · exact absurd hb hs.2.ne
  · intro s hs
    have hp := _root_.BordismB.collarProfile_lt_half (t := s) hs.le
    have hp0 : 0 < _root_.BordismB.collarProfile s := by
      rcases (_root_.BordismB.collarProfile_nonneg hs.le).lt_or_eq with h | h
      · exact h
      · exact absurd ((_root_.BordismB.collarProfile_eq_zero_iff hs.le).1 h.symm) hs.ne'
    have hfst : ((cylinderDiffeomorph M ((cylinder M).inCollar (Manifold.halfLineMk s, x))).1 : ℝ)
        = _root_.BordismB.collarProfile s := by
      rw [cylinderDiffeomorph_inCollar, _root_.BordismB.cylinderInCollar_fst]
      simp only [Manifold.halfLineCoord_mk_of_nonneg hs.le]
    refine hmemL _ rfl ?_ ?_
    · rw [hfst]; exact hp0
    · rw [hfst]; linarith
  · intro s hs
    have hp := _root_.BordismB.collarProfile_lt_half (t := s) hs.le
    have hp0 : 0 < _root_.BordismB.collarProfile s := by
      rcases (_root_.BordismB.collarProfile_nonneg hs.le).lt_or_eq with h | h
      · exact h
      · exact absurd ((_root_.BordismB.collarProfile_eq_zero_iff hs.le).1 h.symm) hs.ne'
    have hfst : ((cylinderDiffeomorph M ((cylinder M).outCollar (Manifold.halfLineMk s, x))).1 : ℝ)
        = 1 - _root_.BordismB.collarProfile s := by
      rw [cylinderDiffeomorph_outCollar, _root_.BordismB.cylinderOutCollar_fst]
      simp only [Manifold.halfLineCoord_mk_of_nonneg hs.le]
    refine hmemL _ rfl ?_ ?_
    · rw [hfst]; linarith
    · rw [hfst]; linarith

namespace TwoBordism

variable {S T : BordismB M N} (W : TwoBordism S T)

/-- The half-line coordinate of the end point of the half line is below every positive number. -/
theorem halfLineMk_zero_coord_lt {ε : ℝ} (hε : 0 < ε) : (Manifold.halfLineMk 0).1 0 < ε := by
  rw [(halfLine_coord_eq_zero_iff _).2 rfl]
  exact hε

/-- The half-line coordinate of the point `ε / 2` of the half line is below `ε`. -/
theorem halfLineMk_half_coord_lt {ε : ℝ} (hε : 0 < ε) : (Manifold.halfLineMk (ε / 2)).1 0 < ε := by
  show Manifold.halfLineCoord (Manifold.halfLineMk (ε / 2)) < ε
  rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith)]
  linarith

/-- Near the side over `M`, the collar of that side meets the target face only along the collar
of the end of the target: if `W.inCollar (t, c)`, with `t` small, is the point `q` of the target
face, then `c` is the point over some `x` of the end `{1} × M` of the cylinder, and
`q = T.inCollar (t, x)`. -/
theorem exists_of_inCollar_eq_targetCollar_zero :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (c : (cylinder M).carrier) (q : T.carrier),
      t.1 0 < ε → W.inCollar (t, c) = W.targetCollar (Manifold.halfLineMk 0, q) →
      ∃ x : M.carrier, c = (cylinder M).outCollar (Manifold.halfLineMk 0, x) ∧
        q = T.inCollar (t, x) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := W.exists_targetCollar_inCollar
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t c q ht h => ?_⟩
  have ht₁ : t.1 0 < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : t.1 0 < ε₂ := lt_of_lt_of_le ht (min_le_right _ _)
  by_cases hc : c ∈ (𝓡∂ (m + 1)).boundary (cylinder M).carrier
  · rw [(cylinder M).boundary_eq] at hc
    rcases hc with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', x⟩, ht', rfl⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [← h₁ (Manifold.halfLineMk 0) t x (halfLineMk_zero_coord_lt hε₁) ht₁] at h
      exact absurd h (W.sourceCollar_ne_targetCollar _ _)
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [← h₂ (Manifold.halfLineMk 0) t x (halfLineMk_zero_coord_lt hε₂) ht₂] at h
      exact ⟨x, rfl, (Prod.mk.inj (W.injective_targetCollar h)).2.symm⟩
  · exfalso
    have hb : ((t, c) : EuclideanHalfSpace 1 × (cylinder M).carrier) ∈
        W.inCollar ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) := by
      show W.inCollar (t, c) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier
      rw [h, W.boundary_eq]
      exact Or.inl (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
    rw [W.isLocalDiffeomorph_inCollar.preimage_boundary (by simp),
      Manifold.mem_boundary_halfLine_prod_iff] at hb
    rcases hb with hb | hb
    · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hb
      refine Manifold.notMem_range_zero_of_isPreconnected W.isLocalDiffeomorph_inCollar
        W.isLocalDiffeomorph_targetCollar W.isClosedEmbedding_targetCollar_zero.isClosed_range
        ?_ ?_ hc ⟨q, h.symm⟩
      · intro c' q' hq' he
        rw [T.boundary_eq] at hq'
        rcases hq' with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
        · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
          rw [W.targetCollar_inCollar_zero] at he
          rw [(Prod.mk.inj (W.injective_inCollar he)).2, (cylinder M).boundary_eq]
          exact Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
        · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
          rw [W.targetCollar_outCollar_zero] at he
          exact absurd he (W.inCollar_ne_outCollar _ _)
      · intro c' hc'
        obtain ⟨x, L, hL, hc'L, hLb, hin, -⟩ := exists_isPreconnected_cylinder M hc'
        refine ⟨L, hL, hc'L, hLb, (cylinder M).inCollar (Manifold.halfLineMk (ε₁ / 2), x),
          hin _ (by linarith), ?_⟩
        rintro ⟨q', hq'⟩
        rw [← h₁ (Manifold.halfLineMk (ε₁ / 2)) (Manifold.halfLineMk 0) x
          (halfLineMk_half_coord_lt hε₁) (halfLineMk_zero_coord_lt hε₁)] at hq'
        exact W.sourceCollar_ne_targetCollar _ _ hq'.symm
    · exact hc hb

/-- Near the side over `M`, the collar of that side meets the source face only along the collar
of the end of the source: if `W.inCollar (t, c)`, with `t` small, is the point `p` of the source
face, then `c` is the point over some `x` of the end `{0} × M` of the cylinder, and
`p = S.inCollar (t, x)`. -/
theorem exists_of_inCollar_eq_sourceCollar_zero :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (c : (cylinder M).carrier) (p : S.carrier),
      t.1 0 < ε → W.inCollar (t, c) = W.sourceCollar (Manifold.halfLineMk 0, p) →
      ∃ x : M.carrier, c = (cylinder M).inCollar (Manifold.halfLineMk 0, x) ∧
        p = S.inCollar (t, x) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := W.exists_targetCollar_inCollar
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t c p ht h => ?_⟩
  have ht₁ : t.1 0 < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : t.1 0 < ε₂ := lt_of_lt_of_le ht (min_le_right _ _)
  by_cases hc : c ∈ (𝓡∂ (m + 1)).boundary (cylinder M).carrier
  · rw [(cylinder M).boundary_eq] at hc
    rcases hc with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', x⟩, ht', rfl⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [← h₁ (Manifold.halfLineMk 0) t x (halfLineMk_zero_coord_lt hε₁) ht₁] at h
      exact ⟨x, rfl, (Prod.mk.inj (W.injective_sourceCollar h)).2.symm⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [← h₂ (Manifold.halfLineMk 0) t x (halfLineMk_zero_coord_lt hε₂) ht₂] at h
      exact absurd h.symm (W.sourceCollar_ne_targetCollar _ _)
  · exfalso
    have hb : ((t, c) : EuclideanHalfSpace 1 × (cylinder M).carrier) ∈
        W.inCollar ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) := by
      show W.inCollar (t, c) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier
      rw [h, W.boundary_eq]
      exact Or.inl (Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
    rw [W.isLocalDiffeomorph_inCollar.preimage_boundary (by simp),
      Manifold.mem_boundary_halfLine_prod_iff] at hb
    rcases hb with hb | hb
    · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hb
      refine Manifold.notMem_range_zero_of_isPreconnected W.isLocalDiffeomorph_inCollar
        W.isLocalDiffeomorph_sourceCollar W.isClosedEmbedding_sourceCollar_zero.isClosed_range
        ?_ ?_ hc ⟨p, h.symm⟩
      · intro c' p' hp' he
        rw [S.boundary_eq] at hp'
        rcases hp' with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
        · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
          rw [W.sourceCollar_inCollar_zero] at he
          rw [(Prod.mk.inj (W.injective_inCollar he)).2, (cylinder M).boundary_eq]
          exact Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
        · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
          rw [W.sourceCollar_outCollar_zero] at he
          exact absurd he (W.inCollar_ne_outCollar _ _)
      · intro c' hc'
        obtain ⟨x, L, hL, hc'L, hLb, -, hout⟩ := exists_isPreconnected_cylinder M hc'
        refine ⟨L, hL, hc'L, hLb, (cylinder M).outCollar (Manifold.halfLineMk (ε₂ / 2), x),
          hout _ (by linarith), ?_⟩
        rintro ⟨p', hp'⟩
        rw [← h₂ (Manifold.halfLineMk (ε₂ / 2)) (Manifold.halfLineMk 0) x
          (halfLineMk_half_coord_lt hε₂) (halfLineMk_zero_coord_lt hε₂)] at hp'
        exact W.sourceCollar_ne_targetCollar _ _ hp'
    · exact hc hb

/-- Near the side over `N`, the collar of that side meets the target face only along the collar
of the end of the target: if `W.outCollar (t, c)`, with `t` small, is the point `q` of the
target face, then `c` is the point over some `y` of the end `{1} × N` of the cylinder, and
`q = T.outCollar (t, y)`. -/
theorem exists_of_outCollar_eq_targetCollar_zero :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (c : (cylinder N).carrier) (q : T.carrier),
      t.1 0 < ε → W.outCollar (t, c) = W.targetCollar (Manifold.halfLineMk 0, q) →
      ∃ y : N.carrier, c = (cylinder N).outCollar (Manifold.halfLineMk 0, y) ∧
        q = T.outCollar (t, y) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := W.exists_targetCollar_outCollar
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t c q ht h => ?_⟩
  have ht₁ : t.1 0 < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : t.1 0 < ε₂ := lt_of_lt_of_le ht (min_le_right _ _)
  by_cases hc : c ∈ (𝓡∂ (m + 1)).boundary (cylinder N).carrier
  · rw [(cylinder N).boundary_eq] at hc
    rcases hc with ⟨⟨t', y⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [← h₁ (Manifold.halfLineMk 0) t y (halfLineMk_zero_coord_lt hε₁) ht₁] at h
      exact absurd h (W.sourceCollar_ne_targetCollar _ _)
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [← h₂ (Manifold.halfLineMk 0) t y (halfLineMk_zero_coord_lt hε₂) ht₂] at h
      exact ⟨y, rfl, (Prod.mk.inj (W.injective_targetCollar h)).2.symm⟩
  · exfalso
    have hb : ((t, c) : EuclideanHalfSpace 1 × (cylinder N).carrier) ∈
        W.outCollar ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) := by
      show W.outCollar (t, c) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier
      rw [h, W.boundary_eq]
      exact Or.inl (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
    rw [W.isLocalDiffeomorph_outCollar.preimage_boundary (by simp),
      Manifold.mem_boundary_halfLine_prod_iff] at hb
    rcases hb with hb | hb
    · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hb
      refine Manifold.notMem_range_zero_of_isPreconnected W.isLocalDiffeomorph_outCollar
        W.isLocalDiffeomorph_targetCollar W.isClosedEmbedding_targetCollar_zero.isClosed_range
        ?_ ?_ hc ⟨q, h.symm⟩
      · intro c' q' hq' he
        rw [T.boundary_eq] at hq'
        rcases hq' with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
        · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
          rw [W.targetCollar_inCollar_zero] at he
          exact absurd he.symm (W.inCollar_ne_outCollar _ _)
        · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
          rw [W.targetCollar_outCollar_zero] at he
          rw [(Prod.mk.inj (W.injective_outCollar he)).2, (cylinder N).boundary_eq]
          exact Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
      · intro c' hc'
        obtain ⟨y, L, hL, hc'L, hLb, hin, -⟩ := exists_isPreconnected_cylinder N hc'
        refine ⟨L, hL, hc'L, hLb, (cylinder N).inCollar (Manifold.halfLineMk (ε₁ / 2), y),
          hin _ (by linarith), ?_⟩
        rintro ⟨q', hq'⟩
        rw [← h₁ (Manifold.halfLineMk (ε₁ / 2)) (Manifold.halfLineMk 0) y
          (halfLineMk_half_coord_lt hε₁) (halfLineMk_zero_coord_lt hε₁)] at hq'
        exact W.sourceCollar_ne_targetCollar _ _ hq'.symm
    · exact hc hb

/-- Near the side over `N`, the collar of that side meets the source face only along the collar
of the end of the source: if `W.outCollar (t, c)`, with `t` small, is the point `p` of the
source face, then `c` is the point over some `y` of the end `{0} × N` of the cylinder, and
`p = S.outCollar (t, y)`. -/
theorem exists_of_outCollar_eq_sourceCollar_zero :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (c : (cylinder N).carrier) (p : S.carrier),
      t.1 0 < ε → W.outCollar (t, c) = W.sourceCollar (Manifold.halfLineMk 0, p) →
      ∃ y : N.carrier, c = (cylinder N).inCollar (Manifold.halfLineMk 0, y) ∧
        p = S.outCollar (t, y) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := W.exists_targetCollar_outCollar
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t c p ht h => ?_⟩
  have ht₁ : t.1 0 < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : t.1 0 < ε₂ := lt_of_lt_of_le ht (min_le_right _ _)
  by_cases hc : c ∈ (𝓡∂ (m + 1)).boundary (cylinder N).carrier
  · rw [(cylinder N).boundary_eq] at hc
    rcases hc with ⟨⟨t', y⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [← h₁ (Manifold.halfLineMk 0) t y (halfLineMk_zero_coord_lt hε₁) ht₁] at h
      exact ⟨y, rfl, (Prod.mk.inj (W.injective_sourceCollar h)).2.symm⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [← h₂ (Manifold.halfLineMk 0) t y (halfLineMk_zero_coord_lt hε₂) ht₂] at h
      exact absurd h.symm (W.sourceCollar_ne_targetCollar _ _)
  · exfalso
    have hb : ((t, c) : EuclideanHalfSpace 1 × (cylinder N).carrier) ∈
        W.outCollar ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) := by
      show W.outCollar (t, c) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier
      rw [h, W.boundary_eq]
      exact Or.inl (Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
    rw [W.isLocalDiffeomorph_outCollar.preimage_boundary (by simp),
      Manifold.mem_boundary_halfLine_prod_iff] at hb
    rcases hb with hb | hb
    · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hb
      refine Manifold.notMem_range_zero_of_isPreconnected W.isLocalDiffeomorph_outCollar
        W.isLocalDiffeomorph_sourceCollar W.isClosedEmbedding_sourceCollar_zero.isClosed_range
        ?_ ?_ hc ⟨p, h.symm⟩
      · intro c' p' hp' he
        rw [S.boundary_eq] at hp'
        rcases hp' with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
        · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
          rw [W.sourceCollar_inCollar_zero] at he
          exact absurd he.symm (W.inCollar_ne_outCollar _ _)
        · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
          rw [W.sourceCollar_outCollar_zero] at he
          rw [(Prod.mk.inj (W.injective_outCollar he)).2, (cylinder N).boundary_eq]
          exact Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
      · intro c' hc'
        obtain ⟨y, L, hL, hc'L, hLb, -, hout⟩ := exists_isPreconnected_cylinder N hc'
        refine ⟨L, hL, hc'L, hLb, (cylinder N).outCollar (Manifold.halfLineMk (ε₂ / 2), y),
          hout _ (by linarith), ?_⟩
        rintro ⟨p', hp'⟩
        rw [← h₂ (Manifold.halfLineMk (ε₂ / 2)) (Manifold.halfLineMk 0) y
          (halfLineMk_half_coord_lt hε₂) (halfLineMk_zero_coord_lt hε₂)] at hp'
        exact W.sourceCollar_ne_targetCollar _ _ hp'
    · exact hc hb

/-- Near the source face, the collar of the source meets the side over `N` only along the
collar of the end of that side: if `W.sourceCollar (t, p)`, with `t` small, is the point `c` of
the side over `N`, then `p` is the point over some `y` of the end of `S` over `N`, and
`c = (cylinder N).inCollar (t, y)`. -/
theorem exists_of_sourceCollar_eq_outCollar_zero :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (p : S.carrier) (c : (cylinder N).carrier),
      t.1 0 < ε → W.sourceCollar (t, p) = W.outCollar (Manifold.halfLineMk 0, c) →
      ∃ y : N.carrier, p = S.outCollar (Manifold.halfLineMk 0, y) ∧
        c = (cylinder N).inCollar (t, y) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨ε₃, hε₃, h₃⟩ := W.exists_of_outCollar_eq_sourceCollar_zero
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t p c ht h => ?_⟩
  have ht₁ : t.1 0 < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : t.1 0 < ε₂ := lt_of_lt_of_le ht (min_le_right _ _)
  have hb : ((t, p) : EuclideanHalfSpace 1 × S.carrier) ∈
      W.sourceCollar ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) := by
    show W.sourceCollar (t, p) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier
    rw [h, W.boundary_eq]
    exact Or.inr (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
  rw [W.isLocalDiffeomorph_sourceCollar.preimage_boundary (by simp),
    Manifold.mem_boundary_halfLine_prod_iff] at hb
  rcases hb with hb | hb
  · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hb
    obtain ⟨y, rfl, rfl⟩ := h₃ _ c p (halfLineMk_zero_coord_lt hε₃) h.symm
    exact ⟨y, rfl, rfl⟩
  · rw [S.boundary_eq] at hb
    rcases hb with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [h₁ t (Manifold.halfLineMk 0) x ht₁ (halfLineMk_zero_coord_lt hε₁)] at h
      exact absurd h (W.inCollar_ne_outCollar _ _)
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [h₂ t (Manifold.halfLineMk 0) y ht₂ (halfLineMk_zero_coord_lt hε₂)] at h
      exact ⟨y, rfl, (Prod.mk.inj (W.injective_outCollar h)).2.symm⟩

/-- Near the source face, the collar of the source meets the side over `M` only along the
collar of the end of that side: if `W.sourceCollar (t, p)`, with `t` small, is the point `c` of
the side over `M`, then `p` is the point over some `x` of the end of `S` over `M`, and
`c = (cylinder M).inCollar (t, x)`. -/
theorem exists_of_sourceCollar_eq_inCollar_zero :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (p : S.carrier) (c : (cylinder M).carrier),
      t.1 0 < ε → W.sourceCollar (t, p) = W.inCollar (Manifold.halfLineMk 0, c) →
      ∃ x : M.carrier, p = S.inCollar (Manifold.halfLineMk 0, x) ∧
        c = (cylinder M).inCollar (t, x) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨ε₃, hε₃, h₃⟩ := W.exists_of_inCollar_eq_sourceCollar_zero
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t p c ht h => ?_⟩
  have ht₁ : t.1 0 < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : t.1 0 < ε₂ := lt_of_lt_of_le ht (min_le_right _ _)
  have hb : ((t, p) : EuclideanHalfSpace 1 × S.carrier) ∈
      W.sourceCollar ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) := by
    show W.sourceCollar (t, p) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier
    rw [h, W.boundary_eq]
    exact Or.inr (Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
  rw [W.isLocalDiffeomorph_sourceCollar.preimage_boundary (by simp),
    Manifold.mem_boundary_halfLine_prod_iff] at hb
  rcases hb with hb | hb
  · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hb
    obtain ⟨x, rfl, rfl⟩ := h₃ _ c p (halfLineMk_zero_coord_lt hε₃) h.symm
    exact ⟨x, rfl, rfl⟩
  · rw [S.boundary_eq] at hb
    rcases hb with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [h₁ t (Manifold.halfLineMk 0) x ht₁ (halfLineMk_zero_coord_lt hε₁)] at h
      exact ⟨x, rfl, (Prod.mk.inj (W.injective_inCollar h)).2.symm⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [h₂ t (Manifold.halfLineMk 0) y ht₂ (halfLineMk_zero_coord_lt hε₂)] at h
      exact absurd h.symm (W.inCollar_ne_outCollar _ _)

/-- Near the target face, the collar of the target meets the side over `N` only along the
collar of the end of that side: if `W.targetCollar (t, q)`, with `t` small, is the point `c` of
the side over `N`, then `q` is the point over some `y` of the end of `T` over `N`, and
`c = (cylinder N).outCollar (t, y)`. -/
theorem exists_of_targetCollar_eq_outCollar_zero :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (q : T.carrier) (c : (cylinder N).carrier),
      t.1 0 < ε → W.targetCollar (t, q) = W.outCollar (Manifold.halfLineMk 0, c) →
      ∃ y : N.carrier, q = T.outCollar (Manifold.halfLineMk 0, y) ∧
        c = (cylinder N).outCollar (t, y) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := W.exists_targetCollar_inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := W.exists_targetCollar_outCollar
  obtain ⟨ε₃, hε₃, h₃⟩ := W.exists_of_outCollar_eq_targetCollar_zero
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t q c ht h => ?_⟩
  have ht₁ : t.1 0 < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : t.1 0 < ε₂ := lt_of_lt_of_le ht (min_le_right _ _)
  have hb : ((t, q) : EuclideanHalfSpace 1 × T.carrier) ∈
      W.targetCollar ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) := by
    show W.targetCollar (t, q) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier
    rw [h, W.boundary_eq]
    exact Or.inr (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
  rw [W.isLocalDiffeomorph_targetCollar.preimage_boundary (by simp),
    Manifold.mem_boundary_halfLine_prod_iff] at hb
  rcases hb with hb | hb
  · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hb
    obtain ⟨y, rfl, rfl⟩ := h₃ _ c q (halfLineMk_zero_coord_lt hε₃) h.symm
    exact ⟨y, rfl, rfl⟩
  · rw [T.boundary_eq] at hb
    rcases hb with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [h₁ t (Manifold.halfLineMk 0) x ht₁ (halfLineMk_zero_coord_lt hε₁)] at h
      exact absurd h (W.inCollar_ne_outCollar _ _)
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [h₂ t (Manifold.halfLineMk 0) y ht₂ (halfLineMk_zero_coord_lt hε₂)] at h
      exact ⟨y, rfl, (Prod.mk.inj (W.injective_outCollar h)).2.symm⟩

/-- Near the target face, the collar of the target meets the side over `M` only along the
collar of the end of that side: if `W.targetCollar (t, q)`, with `t` small, is the point `c` of
the side over `M`, then `q` is the point over some `x` of the end of `T` over `M`, and
`c = (cylinder M).outCollar (t, x)`. -/
theorem exists_of_targetCollar_eq_inCollar_zero :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (q : T.carrier) (c : (cylinder M).carrier),
      t.1 0 < ε → W.targetCollar (t, q) = W.inCollar (Manifold.halfLineMk 0, c) →
      ∃ x : M.carrier, q = T.inCollar (Manifold.halfLineMk 0, x) ∧
        c = (cylinder M).outCollar (t, x) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := W.exists_targetCollar_inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := W.exists_targetCollar_outCollar
  obtain ⟨ε₃, hε₃, h₃⟩ := W.exists_of_inCollar_eq_targetCollar_zero
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t q c ht h => ?_⟩
  have ht₁ : t.1 0 < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : t.1 0 < ε₂ := lt_of_lt_of_le ht (min_le_right _ _)
  have hb : ((t, q) : EuclideanHalfSpace 1 × T.carrier) ∈
      W.targetCollar ⁻¹' (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) := by
    show W.targetCollar (t, q) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier
    rw [h, W.boundary_eq]
    exact Or.inr (Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
  rw [W.isLocalDiffeomorph_targetCollar.preimage_boundary (by simp),
    Manifold.mem_boundary_halfLine_prod_iff] at hb
  rcases hb with hb | hb
  · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hb
    obtain ⟨x, rfl, rfl⟩ := h₃ _ c q (halfLineMk_zero_coord_lt hε₃) h.symm
    exact ⟨x, rfl, rfl⟩
  · rw [T.boundary_eq] at hb
    rcases hb with ⟨⟨t', x⟩, ht', rfl⟩ | ⟨⟨t', y⟩, ht', rfl⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [h₁ t (Manifold.halfLineMk 0) x ht₁ (halfLineMk_zero_coord_lt hε₁)] at h
      exact ⟨x, rfl, (Prod.mk.inj (W.injective_inCollar h)).2.symm⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff t').1 ht'
      rw [h₂ t (Manifold.halfLineMk 0) y ht₂ (halfLineMk_zero_coord_lt hε₂)] at h
      exact absurd h.symm (W.inCollar_ne_outCollar _ _)

end TwoBordism

end BordismB

end Unoriented
