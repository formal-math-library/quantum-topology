/-
A compact region of a manifold with a bicollared frontier, as a bordism.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Unbend

/-!
# Compact regions with a bicollared frontier

Let `X` be an oriented manifold, `g` a continuous function on `X` and `β : ℝ × L → X` a bicollar
of the level set `g = 0`: an injective local diffeomorphism on `(-δ, δ) × L` with
`g (β (s, y)) = s`, which covers `|g| < δ`.  Suppose that the region `0 ≤ g` is compact and that
`X` has no boundary points where `0 < g`.  This file makes the region into a bordism from `L` to
the empty manifold, and, with the opposite orientation of the collar, into a bordism from the
empty manifold to `L`.  The manifold `X` itself need not be compact: this is how a compact piece
is cut out of an open surface.

The construction is the one that cuts a bordism along a bicollared level set
(`BordismB.BicollarCut`), with the ambient bordism replaced by a manifold: the region is the union
of the open subset `0 < g` of `X` and of the collar `(t, y) ↦ β (κ t, y)` of its end, where the
profile `κ` is the identity near `0` and squeezes `[0, ∞)` into `[0, δ)`; its charts are pushed
forward along the map from the disjoint union of these two pieces.

## Main definitions

* `BordismB.BicollarRegion o L`: the data `g`, `β`, `δ` and the profile `κ`.
* `BordismB.BicollarRegion.Carrier`, `BordismB.BicollarRegion.bordism`: the region `0 ≤ g`, as a
  manifold with boundary and as a bordism from `L` to an empty manifold.

## Main results

* `BordismB.BicollarRegion.contMDiff_incl`, `BordismB.BicollarRegion.isLocalDiffeomorphAt_incl`,
  `BordismB.BicollarRegion.preservesAt_incl`: the inclusion of the region into `X` is smooth, and
  an orientation-preserving local diffeomorphism off the end.
* `BordismB.exists_incoming_of_bicollar`, `BordismB.exists_outgoing_of_bicollar`: the statements
  without the auxiliary profile, with the end of the region incoming and outgoing.
* `BordismB.exists_continuous_height`: a compact set whose frontier has a bicollar is the region
  `0 ≤ g` of a height function which is the bicollar coordinate near the frontier.
* `BordismB.exists_of_bicollars`: a compact set `P` whose frontier is covered by two bicollars
  `β₁ : ℝ × L₁ → X` and `β₂ : ℝ × L₂ → X` pointing into `P` is a bordism from `L₁` to `L₂`.
  No height function is asked for, and either end may be empty.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

noncomputable section

namespace BordismB

variable {m : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {L : ClosedOrientedManifold m}

/-- Data for making the region `0 ≤ g` of an oriented manifold `X` into a bordism: a height
function `g` on `X` whose region `0 ≤ g` is compact and has no boundary point of `X` off the
level set `g = 0`, a bicollar `β : ℝ × L → X` of that level set, defined and injective for
`|s| < δ`, on which `g` is the first coordinate, and a profile `κ`, the identity near `0` and
with values less than `δ`, which reparametrises the collar of the region. -/
structure BicollarRegion (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    (L : ClosedOrientedManifold m) where
  /-- The bicollar of the level set. -/
  β : ℝ × L.carrier → X
  /-- The height function. -/
  g : X → ℝ
  /-- The half width of the bicollar. -/
  δ : ℝ
  /-- The profile of the collar of the region. -/
  κ : ℝ → ℝ
  /-- The profile is the identity up to this time. -/
  a : ℝ
  δ_pos : 0 < δ
  continuous_g : Continuous g
  isCompact : IsCompact {x | 0 ≤ g x}
  isInteriorPoint : ∀ x, 0 < g x → (𝓡∂ (m + 1)).IsInteriorPoint x
  isLocalDiffeomorphAt_β : ∀ p : ℝ × L.carrier, |p.1| < δ →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p
  injOn_β : Set.InjOn β {p | |p.1| < δ}
  preservesAt_β : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
    (halfLine.prod L.orientation).PreservesAt o
      (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p
  g_β : ∀ p : ℝ × L.carrier, |p.1| < δ → g (β p) = p.1
  cover : ∀ x, |g x| < δ → x ∈ β '' {p | |p.1| < δ}
  contDiff_κ : ContDiff ℝ ∞ κ
  deriv_κ_pos : ∀ t, 0 < deriv κ t
  a_pos : 0 < a
  κ_of_le : ∀ t, t ≤ a → κ t = t
  κ_lt : ∀ t, κ t < δ

namespace BicollarRegion

open Manifold

open BicollarCut (Collar collarDiffeo)

variable (D : BicollarRegion o L)

/-- The profile is strictly increasing. -/
theorem strictMono_κ : StrictMono D.κ := strictMono_of_deriv_pos D.deriv_κ_pos

/-- The profile vanishes at `0`. -/
theorem κ_zero : D.κ 0 = 0 := D.κ_of_le 0 D.a_pos.le

/-- The profile is nonnegative on `[0, ∞)`. -/
theorem κ_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D.κ t := by
  rw [← D.κ_zero]
  exact D.strictMono_κ.monotone ht

/-- The profile is positive exactly at positive times. -/
theorem κ_pos_iff {t : ℝ} : 0 < D.κ t ↔ 0 < t := by
  have h := D.strictMono_κ.lt_iff_lt (a := 0) (b := t)
  rw [D.κ_zero] at h
  exact h

/-- On `[0, ∞)` the profile takes values in the domain of the bicollar. -/
theorem abs_κ_lt {t : ℝ} (ht : 0 ≤ t) : |D.κ t| < D.δ := by
  rw [abs_of_nonneg (D.κ_nonneg ht)]
  exact D.κ_lt t

/-- The underlying space of the region: the points of `X` with `0 ≤ g`. -/
def Carrier : Type := {x : X // 0 ≤ D.g x}

/-- The region carries the topology induced from the manifold. -/
instance : TopologicalSpace D.Carrier := instTopologicalSpaceSubtype

/-- The region is a Hausdorff space when the manifold is. -/
instance [T2Space X] : T2Space D.Carrier := inferInstanceAs (T2Space {x : X // 0 ≤ D.g x})

/-- The region is compact. -/
instance : CompactSpace D.Carrier := isCompact_iff_compactSpace.1 D.isCompact

/-- The inclusion of the region into the manifold. -/
def incl (x : D.Carrier) : X := Subtype.val x

/-- The point of the region given by a point of the manifold with `0 ≤ g`. -/
def point (w : X) (h : 0 ≤ D.g w) : D.Carrier := ⟨w, h⟩

/-- The inclusion of the region sends a point to itself. -/
theorem incl_point (w : X) (h : 0 ≤ D.g w) : D.incl (D.point w h) = w := rfl

/-- The height function is nonnegative on the region. -/
theorem g_incl_nonneg (x : D.Carrier) : 0 ≤ D.g (D.incl x) := Subtype.property x

/-- The inclusion of the region is injective. -/
theorem injective_incl : Injective D.incl := Subtype.val_injective

/-- The inclusion of the region is continuous. -/
theorem continuous_incl : Continuous D.incl := continuous_subtype_val

/-- The inclusion of the region is a topological embedding. -/
theorem isEmbedding_incl : IsEmbedding D.incl := IsEmbedding.subtypeVal

/-- The image of the region is the set where the height function is nonnegative. -/
theorem range_incl : range D.incl = {x | 0 ≤ D.g x} := Subtype.range_coe

/-- A map into the region is continuous when its composite with the inclusion is. -/
theorem continuous_of_incl {A : Type*} [TopologicalSpace A] {f : A → D.Carrier}
    (h : Continuous fun a => D.incl (f a)) : Continuous f :=
  D.isEmbedding_incl.continuous_iff.2 h

/-- The bicollar, restricted to `[0, ∞) × L` and reparametrised by the profile:
`(t, y) ↦ β (κ t, y)`. -/
def halfCollar (p : EuclideanHalfSpace 1 × L.carrier) : X :=
  D.β (D.κ (halfLineCoord p.1), p.2)

/-- The height of a point of the reparametrised collar. -/
theorem g_halfCollar (p : EuclideanHalfSpace 1 × L.carrier) :
    D.g (D.halfCollar p) = D.κ (halfLineCoord p.1) :=
  D.g_β _ (D.abs_κ_lt (halfLineCoord_nonneg p.1))

/-- The reparametrised collar is injective. -/
theorem injective_halfCollar : Injective D.halfCollar := by
  intro p q h
  have h1 := D.injOn_β (D.abs_κ_lt (halfLineCoord_nonneg p.1))
    (D.abs_κ_lt (halfLineCoord_nonneg q.1)) h
  exact Prod.ext (halfLine_ext (D.strictMono_κ.injective (Prod.mk.inj h1).1)) (Prod.mk.inj h1).2

/-- Near the boundary the reparametrised collar is the bicollar. -/
theorem halfCollar_of_le {p : EuclideanHalfSpace 1 × L.carrier} (h : halfLineCoord p.1 ≤ D.a) :
    D.halfCollar p = D.β (p.1.1 0, p.2) := by
  rw [halfCollar, D.κ_of_le _ h]
  rfl

/-- The reparametrised collar is the bicollar after the squeeze of `[0, ∞) × L`. -/
theorem halfCollar_eq_comp : D.halfCollar =
    (fun q : EuclideanHalfSpace 1 × L.carrier => D.β (q.1.1 0, q.2)) ∘
      Prod.map (halfLineMap D.κ) id := by
  funext p
  change _ = D.β (halfLineCoord (halfLineMk (D.κ (halfLineCoord p.1))), p.2)
  rw [halfLineCoord_mk_of_nonneg (D.κ_nonneg (halfLineCoord_nonneg p.1))]
  rfl

/-- The bicollar is smooth on `[0, δ) × L`. -/
theorem contMDiffAt_β_halfLine {p : EuclideanHalfSpace 1 × L.carrier}
    (hp : halfLineCoord p.1 < D.δ) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (fun q : EuclideanHalfSpace 1 × L.carrier => D.β (q.1.1 0, q.2)) p := by
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (fun q : EuclideanHalfSpace 1 × L.carrier => (halfLineCoord q.1, q.2)) :=
    (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 : |halfLineCoord p.1| < D.δ := by
    rw [abs_of_nonneg (halfLineCoord_nonneg p.1)]
    exact hp
  exact (D.isLocalDiffeomorphAt_β (halfLineCoord p.1, p.2) h2).contMDiffAt.comp p (h1 p)

/-- The reparametrised collar is smooth. -/
theorem contMDiff_halfCollar :
    ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.halfCollar := by
  intro p
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (fun q : EuclideanHalfSpace 1 × L.carrier => (D.κ (halfLineCoord q.1), q.2)) :=
    (D.contDiff_κ.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk
      contMDiff_snd
  exact (D.isLocalDiffeomorphAt_β (D.κ (halfLineCoord p.1), p.2)
    (D.abs_κ_lt (halfLineCoord_nonneg p.1))).contMDiffAt.comp p (h1 p)

/-- Away from the boundary the reparametrised collar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_halfCollar {p : EuclideanHalfSpace 1 × L.carrier}
    (hp : 0 < halfLineCoord p.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.halfCollar p :=
  IsLocalDiffeomorphAt.comp _ _
    (isLocalDiffeomorphAt_prod_comp_halfLineCoord D.contDiff_κ D.deriv_κ_pos hp)
    (D.isLocalDiffeomorphAt_β (D.κ (halfLineCoord p.1), p.2)
      (D.abs_κ_lt (halfLineCoord_nonneg p.1)))

/-- The reparametrised collar preserves orientation. -/
theorem preserves_halfCollar :
    (halfLine.prod L.orientation).Preserves o D.halfCollar := by
  intro p
  rw [D.halfCollar_eq_comp]
  have hσ : halfLineCoord (Prod.map (halfLineMap D.κ) (id : L.carrier → L.carrier) p).1 < D.δ := by
    change halfLineCoord (halfLineMk (D.κ (halfLineCoord p.1))) < D.δ
    rw [halfLineCoord_mk_of_nonneg (D.κ_nonneg (halfLineCoord_nonneg p.1))]
    exact D.κ_lt _
  exact Orientation.PreservesAt.comp (D.preservesAt_β _ hσ)
    (Orientation.preserves_prodMap_halfLineMap L.orientation D.contDiff_κ D.deriv_κ_pos
      D.a_pos D.κ_of_le p)
    ((D.contMDiffAt_β_halfLine hσ).mdifferentiableAt (by simp))
    (((isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos D.contDiff_κ D.deriv_κ_pos
      D.κ_zero).contMDiff p).mdifferentiableAt (by simp))

/-- The open part of the manifold where the height function is positive. -/
def upper : TopologicalSpace.Opens X :=
  ⟨{x | 0 < D.g x}, isOpen_lt continuous_const D.continuous_g⟩

/-- The inclusion of the open part `0 < g` into the region. -/
def upperMap (u : D.upper) : D.Carrier := D.point u.1 (le_of_lt u.2)

/-- The inclusion of the open part `0 < g`, followed by the inclusion into the manifold. -/
theorem incl_upperMap (u : D.upper) : D.incl (D.upperMap u) = u.1 := rfl

/-- The collar of the new end of the region, on the space charted over the half
space. -/
def collarMap (c : Collar L) : D.Carrier :=
  D.point (D.halfCollar ((collarDiffeo L).symm c)) (by
    rw [D.g_halfCollar]
    exact D.κ_nonneg (halfLineCoord_nonneg _))

/-- The collar of the new end, followed by the inclusion into the manifold. -/
theorem incl_collarMap (c : Collar L) :
    D.incl (D.collarMap c) = D.halfCollar ((collarDiffeo L).symm c) := rfl

/-- The inclusion of the open part `0 < g` is injective. -/
theorem injective_upperMap : Injective D.upperMap := fun _ _ h =>
  Subtype.ext (congrArg D.incl h)

/-- The collar of the new end is injective. -/
theorem injective_collarMap : Injective D.collarMap := fun _ _ h =>
  (collarDiffeo L).symm.injective (D.injective_halfCollar (congrArg D.incl h))

/-- The inclusion of the open part `0 < g` is continuous. -/
theorem continuous_upperMap : Continuous D.upperMap :=
  D.continuous_of_incl continuous_subtype_val

/-- The collar of the new end is continuous. -/
theorem continuous_collarMap : Continuous D.collarMap :=
  D.continuous_of_incl
    (D.contMDiff_halfCollar.continuous.comp (collarDiffeo L).symm.continuous)

/-- The inclusion of the open part `0 < g` into the region is an open embedding. -/
theorem isOpenEmbedding_upperMap : IsOpenEmbedding D.upperMap := by
  have h1 : IsOpenEmbedding (D.incl ∘ D.upperMap) := D.upper.isOpen.isOpenEmbedding_subtypeVal
  refine (isOpenEmbedding_iff _).2
    ⟨IsEmbedding.of_comp D.continuous_upperMap D.continuous_incl h1.isEmbedding, ?_⟩
  have hr : range D.upperMap = {x | 0 < D.g (D.incl x)} := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact u.2
    · intro hx
      exact ⟨⟨D.incl x, hx⟩, D.injective_incl rfl⟩
  rw [hr]
  exact isOpen_lt continuous_const (D.continuous_g.comp D.continuous_incl)

/-- The collar of the new end is an open map. -/
theorem isOpenMap_collarMap : IsOpenMap D.collarMap := by
  refine isOpenMap_of_local_sections fun c₀ => ?_
  set p₀ : EuclideanHalfSpace 1 × L.carrier := (collarDiffeo L).symm c₀ with hp₀
  have hq₀ : |D.κ (halfLineCoord p₀.1)| < D.δ := D.abs_κ_lt (halfLineCoord_nonneg p₀.1)
  have hβ := D.isLocalDiffeomorphAt_β (D.κ (halfLineCoord p₀.1), p₀.2) hq₀
  have hΛ₀ : hβ.localInverse (D.incl (D.collarMap c₀)) = (D.κ (halfLineCoord p₀.1), p₀.2) :=
    hβ.localInverse_left_inv hβ.localInverse_mem_target
  have hg₀ : D.g (D.incl (D.collarMap c₀)) = D.κ (halfLineCoord p₀.1) := D.g_halfCollar p₀
  have hΛc : ContinuousAt (fun x : D.Carrier => hβ.localInverse (D.incl x)) (D.collarMap c₀) :=
    ContinuousAt.comp (g := hβ.localInverse) hβ.localInverse_contMDiffAt.continuousAt
      D.continuous_incl.continuousAt
  have hgc : Continuous fun x : D.Carrier => D.g (D.incl x) :=
    D.continuous_g.comp D.continuous_incl
  refine ⟨fun x => collarDiffeo L (halfLineMk (Function.invFun D.κ (D.g (D.incl x))),
    (hβ.localInverse (D.incl x)).2), ?_, ?_, ?_⟩
  · have h1 : ContinuousAt (fun x : D.Carrier => Function.invFun D.κ (D.g (D.incl x)))
        (D.collarMap c₀) := by
      refine ContinuousAt.comp (g := Function.invFun D.κ) ?_ hgc.continuousAt
      rw [hg₀]
      exact (MonotoneInterpolation.contDiffAt_invFun D.contDiff_κ D.deriv_κ_pos
        (mem_range_self _)).continuousAt
    exact (collarDiffeo L).continuous.continuousAt.comp
      ((continuous_halfLineMk.continuousAt.comp h1).prodMk
        (continuous_snd.continuousAt.comp hΛc))
  · change collarDiffeo L (halfLineMk (Function.invFun D.κ (D.g (D.incl (D.collarMap c₀)))),
      (hβ.localInverse (D.incl (D.collarMap c₀))).2) = c₀
    rw [hg₀, hΛ₀, MonotoneInterpolation.invFun_apply D.deriv_κ_pos, halfLineMk_coord]
    exact (collarDiffeo L).apply_symm_apply c₀
  · have e0 : ∀ᶠ y in 𝓝 (D.incl (D.collarMap c₀)), D.β (hβ.localInverse y) = y :=
      hβ.localInverse_eventuallyEq_right
    have e1 : ∀ᶠ x in 𝓝 (D.collarMap c₀), D.β (hβ.localInverse (D.incl x)) = D.incl x :=
      D.continuous_incl.continuousAt.eventually e0
    have e2 : ∀ᶠ x in 𝓝 (D.collarMap c₀), |(hβ.localInverse (D.incl x)).1| < D.δ := by
      have hopen : IsOpen {q : ℝ × L.carrier | |q.1| < D.δ} :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      have hmem : hβ.localInverse (D.incl (D.collarMap c₀)) ∈
          {q : ℝ × L.carrier | |q.1| < D.δ} := by
        rw [hΛ₀]
        exact hq₀
      exact hΛc.eventually (hopen.mem_nhds hmem)
    have e3 : ∀ᶠ x in 𝓝 (D.collarMap c₀), D.g (D.incl x) ∈ range D.κ := by
      have hmem : D.g (D.incl (D.collarMap c₀)) ∈ range D.κ := by
        rw [hg₀]
        exact mem_range_self _
      exact hgc.continuousAt.eventually
        ((MonotoneInterpolation.isOpen_range_of_deriv_pos D.contDiff_κ
          D.deriv_κ_pos).mem_nhds hmem)
    filter_upwards [e1, e2, e3] with x hx1 hx2 hx3
    have hs : D.g (D.incl x) = (hβ.localInverse (D.incl x)).1 := by
      rw [← D.g_β _ hx2, hx1]
    have hκ : D.κ (Function.invFun D.κ (D.g (D.incl x))) = D.g (D.incl x) :=
      MonotoneInterpolation.apply_invFun hx3
    have ht : 0 ≤ Function.invFun D.κ (D.g (D.incl x)) := by
      by_contra hcon
      have h1 := D.strictMono_κ (not_le.1 hcon)
      rw [hκ, D.κ_zero] at h1
      exact absurd (D.g_incl_nonneg x) (not_le.2 h1)
    apply D.injective_incl
    rw [incl_collarMap, Diffeomorph.symm_apply_apply]
    change D.β (D.κ (halfLineCoord (halfLineMk (Function.invFun D.κ (D.g (D.incl x))))),
      (hβ.localInverse (D.incl x)).2) = D.incl x
    rw [halfLineCoord_mk_of_nonneg ht, hκ, hs]
    exact hx1

/-- The collar of the new end is an open embedding into the region. -/
theorem isOpenEmbedding_collarMap : IsOpenEmbedding D.collarMap :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap D.continuous_collarMap
    D.injective_collarMap D.isOpenMap_collarMap

/-- The map from the disjoint union of the open part `0 < g` and of the collar of the new end
onto the region. -/
def pieceMap : D.upper ⊕ Collar L → D.Carrier :=
  Sum.elim D.upperMap D.collarMap

/-- A point of the region at height `0` is a boundary point of the collar of the new end. -/
theorem exists_collarMap_eq {x : D.Carrier} (hx : D.g (D.incl x) = 0) :
    ∃ y : L.carrier, D.collarMap (collarDiffeo L (halfLineMk 0, y)) = x := by
  have h1 : |D.g (D.incl x)| < D.δ := by
    rw [hx, abs_zero]
    exact D.δ_pos
  obtain ⟨q, hq, hqx⟩ := D.cover _ h1
  have h2 : q.1 = 0 := by
    rw [← D.g_β q hq, hqx, hx]
  refine ⟨q.2, D.injective_incl ?_⟩
  rw [incl_collarMap, Diffeomorph.symm_apply_apply, ← hqx]
  change D.β (D.κ (halfLineCoord (halfLineMk 0)), q.2) = D.β q
  rw [halfLineCoord_mk_of_nonneg le_rfl, D.κ_zero, ← h2]

/-- The pieces cover the region. -/
theorem surjective_pieceMap : Surjective D.pieceMap := by
  intro x
  rcases (D.g_incl_nonneg x).lt_or_eq with hx | hx
  · exact ⟨Sum.inl ⟨D.incl x, hx⟩, D.injective_incl rfl⟩
  · obtain ⟨y, hy⟩ := D.exists_collarMap_eq hx.symm
    exact ⟨Sum.inr _, hy⟩

/-- The map from the pieces onto the region is a local homeomorphism. -/
theorem isLocalHomeomorph_pieceMap : IsLocalHomeomorph D.pieceMap :=
  isLocalHomeomorph_sumElim D.isOpenEmbedding_upperMap.isLocalHomeomorph
    D.isOpenEmbedding_collarMap.isLocalHomeomorph

/-- The map from the pieces onto the region, followed by the inclusion into the manifold,
is smooth. -/
theorem contMDiff_incl_pieceMap :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) := by
  have h : D.incl ∘ D.pieceMap = Sum.elim (Subtype.val : D.upper → X)
      (D.halfCollar ∘ (collarDiffeo L).symm) := by
    funext z
    cases z <;> rfl
  rw [h]
  exact ContMDiff.sumElim contMDiff_subtype_val
    (D.contMDiff_halfCollar.comp (collarDiffeo L).symm.contMDiff)

/-- On the open part `0 < g`, the map from the pieces into the manifold is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl_pieceMap_inl (u : D.upper) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) (Sum.inl u) :=
  (isLocalDiffeomorphAt_comp_inl_iff (f := D.incl ∘ D.pieceMap) (x := u)).1
    (isLocalDiffeomorph_subtype_val D.upper u)

/-- Off the boundary of the collar of the new end, the map from the pieces into the manifold is
a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl_pieceMap_inr {c : Collar L}
    (hc : 0 < halfLineCoord ((collarDiffeo L).symm c).1) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) (Sum.inr c) :=
  (isLocalDiffeomorphAt_comp_inr_iff (f := D.incl ∘ D.pieceMap) (x := c)).1
    (IsLocalDiffeomorphAt.comp _ _ ((collarDiffeo L).symm.isLocalDiffeomorph c)
      (D.isLocalDiffeomorphAt_halfCollar hc))

/-- At two distinct points of the pieces with the same image, the map from the pieces into the
manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl_pieceMap_of_ne {x y : D.upper ⊕ Collar L}
    (h : D.pieceMap x = D.pieceMap y) (hne : x ≠ y) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) x := by
  rcases x with u | c
  · exact D.isLocalDiffeomorphAt_incl_pieceMap_inl u
  · rcases y with u | c'
    · refine D.isLocalDiffeomorphAt_incl_pieceMap_inr ?_
      have h1 : D.g (D.incl (D.pieceMap (Sum.inr c))) =
          D.κ (halfLineCoord ((collarDiffeo L).symm c).1) := D.g_halfCollar _
      rw [h] at h1
      have h2 : 0 < D.g (D.incl (D.pieceMap (Sum.inl u))) := u.2
      rw [h1] at h2
      exact D.κ_pos_iff.1 h2
    · exact absurd (congrArg Sum.inr (D.injective_collarMap h)) hne

/-- The orientation of the pieces: the orientation of the manifold on the open part `0 < g`, and
the product orientation on the collar of the new end. -/
def pieceOrientation : Orientation (𝓡∂ (m + 1)) (D.upper ⊕ Collar L) :=
  (o.restrictOpens D.upper).sum
    (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation))

/-- The map from the pieces into the manifold preserves orientation. -/
theorem preserves_incl_pieceMap :
    D.pieceOrientation.Preserves o (D.incl ∘ D.pieceMap) := by
  refine (Orientation.preserves_sum_iff _ _ _ _).2 ⟨?_, ?_⟩
  · exact o.restrictOpens_preserves D.upper
  · intro c
    have h1 : (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation)).PreservesAt
        (halfLine.prod L.orientation) (collarDiffeo L).symm c :=
      ModelChange.preserves_equiv_symm _ _ _ c
    exact Orientation.PreservesAt.comp (g := D.halfCollar) (f := (collarDiffeo L).symm)
      (D.preserves_halfCollar _) h1 ((D.contMDiff_halfCollar _).mdifferentiableAt (by simp))
      (((collarDiffeo L).symm.contMDiff c).mdifferentiableAt (by simp))

/-- The identifications made by the map from the pieces onto the region are smooth and
preserve orientation. -/
theorem exists_transition_pieceMap {x y : D.upper ⊕ Collar L} (h : D.pieceMap x = D.pieceMap y) :
    ∃ φ : D.upper ⊕ Collar L → D.upper ⊕ Collar L,
      ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ x ∧ φ x = y ∧
        (∀ᶠ z in 𝓝 x, D.pieceMap (φ z) = D.pieceMap z) ∧
          D.pieceOrientation.PreservesAt D.pieceOrientation φ x := by
  classical
  by_cases hne : x = y
  · subst hne
    exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl,
      Orientation.preservesAt_id _ _⟩
  · let ι : X → D.Carrier := fun w =>
      if hw : 0 ≤ D.g w then D.point w hw else D.pieceMap x
    have hι : ∀ z, D.pieceMap z = ι ((D.incl ∘ D.pieceMap) z) := fun z => by
      simp only [ι, comp_apply, dif_pos (D.g_incl_nonneg _)]
      rfl
    exact exists_preservesAt_transition (by simp)
      (D.isLocalDiffeomorphAt_incl_pieceMap_of_ne h hne)
      (D.isLocalDiffeomorphAt_incl_pieceMap_of_ne h.symm (Ne.symm hne))
      (congrArg D.incl h) hι (D.preserves_incl_pieceMap x) (D.preserves_incl_pieceMap y)

/-- The identifications made by the map from the pieces onto the region are smooth. -/
theorem hasContMDiffTransitions_pieceMap :
    HasContMDiffTransitions (𝓡∂ (m + 1)) ∞ D.pieceMap := fun _ _ h => by
  obtain ⟨φ, h1, h2, h3, -⟩ := D.exists_transition_pieceMap h
  exact ⟨φ, h1, h2, h3⟩

/-- The charts of the region: those of the open part `0 < g` of the manifold and
those of the collar of the new end. -/
instance : ChartedSpace (EuclideanHalfSpace (m + 1)) D.Carrier :=
  D.isLocalHomeomorph_pieceMap.chartedSpace D.surjective_pieceMap

/-- With the charts of its open part and of the collar of the new end, the region is a smooth
manifold with boundary. -/
instance : IsManifold (𝓡∂ (m + 1)) ∞ D.Carrier :=
  isManifold_chartedSpace _ _ D.hasContMDiffTransitions_pieceMap

/-- The map from the pieces onto the region is a local diffeomorphism. -/
theorem isLocalDiffeomorph_pieceMap :
    IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.pieceMap :=
  isLocalDiffeomorph_chartedSpace _ _ D.hasContMDiffTransitions_pieceMap

/-- The orientation of the region: the one which restricts to the orientation of
the manifold on the open part `0 < g` and to the product orientation on the collar of the new
end. -/
def orientation : Orientation (𝓡∂ (m + 1)) D.Carrier :=
  (Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    D.pieceOrientation D.isLocalDiffeomorph_pieceMap D.surjective_pieceMap fun x y h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := D.exists_transition_pieceMap h
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩).exists.choose

/-- The map from the pieces onto the region preserves orientation. -/
theorem preserves_pieceMap : D.pieceOrientation.Preserves D.orientation D.pieceMap :=
  (Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    D.pieceOrientation D.isLocalDiffeomorph_pieceMap D.surjective_pieceMap fun x y h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := D.exists_transition_pieceMap h
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩).exists.choose_spec

/-- The inclusion of the region into the manifold is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.incl :=
  (D.isLocalDiffeomorph_pieceMap.contMDiff_comp_iff D.surjective_pieceMap).1
    D.contMDiff_incl_pieceMap

/-- Where the height function is positive, the inclusion of the region into the
manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl {x : D.Carrier} (hx : 0 < D.g (D.incl x)) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.incl x :=
  isLocalDiffeomorphAt_of_comp_right (j := D.pieceMap) (ψ := D.incl)
    (w := Sum.inl ⟨D.incl x, hx⟩) (D.isLocalDiffeomorph_pieceMap _)
    (D.isLocalDiffeomorphAt_incl_pieceMap_inl _)

/-- Where the height function is positive, the inclusion of the region into the
manifold preserves orientation. -/
theorem preservesAt_incl {x : D.Carrier} (hx : 0 < D.g (D.incl x)) :
    D.orientation.PreservesAt o D.incl x :=
  Orientation.PreservesAt.of_comp_right (j := D.pieceMap) (ψ := D.incl)
    (w := Sum.inl ⟨D.incl x, hx⟩) (D.preserves_pieceMap _) (D.preserves_incl_pieceMap _)
    ((D.contMDiff_incl _).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_pieceMap.contMDiff _).mdifferentiableAt (by simp))

/-- The collar of the new end of the region: `(t, y) ↦ β (κ t, y)`. -/
def inCollar (p : EuclideanHalfSpace 1 × L.carrier) : D.Carrier :=
  D.collarMap (collarDiffeo L p)

/-- The collar of the new end, seen in the manifold. -/
theorem incl_inCollar (p : EuclideanHalfSpace 1 × L.carrier) :
    D.incl (D.inCollar p) = D.halfCollar p := by
  rw [inCollar, incl_collarMap, Diffeomorph.symm_apply_apply]

/-- The collar of the new end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.inCollar := fun p =>
  IsLocalDiffeomorphAt.comp _ _ ((collarDiffeo L).isLocalDiffeomorph p)
    ((isLocalDiffeomorphAt_comp_inr_iff (f := D.pieceMap) (x := collarDiffeo L p)).2
      (D.isLocalDiffeomorph_pieceMap _))

/-- The collar of the new end is injective. -/
theorem injective_inCollar : Injective D.inCollar :=
  D.injective_collarMap.comp (collarDiffeo L).injective

/-- The collar of the new end preserves orientation. -/
theorem preserves_inCollar : (halfLine.prod L.orientation).Preserves D.orientation D.inCollar := by
  intro p
  have h1 : (halfLine.prod L.orientation).PreservesAt
      (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation)) (collarDiffeo L) p :=
    ModelChange.preserves_equiv _ _ _ p
  have h2 : (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation)).PreservesAt
      D.orientation D.collarMap (collarDiffeo L p) :=
    ((Orientation.preserves_sum_iff _ _ _ _).1 D.preserves_pieceMap).2 (collarDiffeo L p)
  have h3 : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.collarMap (collarDiffeo L p) :=
    (isLocalDiffeomorphAt_comp_inr_iff (f := D.pieceMap) (x := collarDiffeo L p)).2
      (D.isLocalDiffeomorph_pieceMap _)
  exact Orientation.PreservesAt.comp (g := D.collarMap) (f := collarDiffeo L) h2 h1
    (h3.mdifferentiableAt (by simp))
    (((collarDiffeo L).contMDiff p).mdifferentiableAt (by simp))


/-- A point of the region at height `0` is a boundary point of the collar of the new end. -/
theorem exists_inCollar_eq {x : D.Carrier} (hx : D.g (D.incl x) = 0) :
    ∃ y : L.carrier, D.inCollar (halfLineMk 0, y) = x :=
  D.exists_collarMap_eq hx

/-- The height of a boundary point of the collar of the new end is `0`. -/
theorem g_inCollar_zero {p : EuclideanHalfSpace 1 × L.carrier} (hp : p.1.1 0 = 0) :
    D.g (D.incl (D.inCollar p)) = 0 := by
  rw [incl_inCollar, g_halfCollar]
  change D.κ (p.1.1 0) = 0
  rw [hp, D.κ_zero]

/-- The boundary of the region is its new end. -/
theorem boundary_eq :
    (𝓡∂ (m + 1)).boundary D.Carrier = D.inCollar '' {p | p.1.1 0 = 0} := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  ext x
  rcases (D.g_incl_nonneg x).lt_or_eq with hx | hx
  · have hiff := (D.isLocalDiffeomorphAt_incl hx).isBoundaryPoint_iff hn
    change (𝓡∂ (m + 1)).IsBoundaryPoint x ↔ _
    rw [hiff]
    constructor
    · intro h
      exact absurd h (((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (D.isInteriorPoint _ hx))
    · rintro ⟨p, hp, rfl⟩
      rw [D.g_inCollar_zero hp] at hx
      exact absurd hx (lt_irrefl _)
  · obtain ⟨y, rfl⟩ := D.exists_inCollar_eq hx.symm
    have h0 : ((halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = 0 :=
      halfLineCoord_mk_of_nonneg le_rfl
    have hiff := (D.isLocalDiffeomorph_inCollar (halfLineMk 0, y)).isBoundaryPoint_iff hn
    constructor
    · intro _
      exact ⟨_, h0, rfl⟩
    · intro _
      exact hiff.1 (isBoundaryPoint_halfLine_prod h0)

/-- The region `0 ≤ g`, as a bordism from its end `L` to an empty manifold `N`. -/
def bordism [T2Space X] (N : ClosedOrientedManifold m) [IsEmpty N.carrier] : BordismB L N where
  carrier := D.Carrier
  orientation := D.orientation
  inCollar := D.inCollar
  outCollar p := isEmptyElim p.2
  isLocalDiffeomorph_inCollar := D.isLocalDiffeomorph_inCollar
  injective_inCollar := D.injective_inCollar
  preserves_inCollar := D.preserves_inCollar
  isLocalDiffeomorph_outCollar p := isEmptyElim p.2
  injective_outCollar p := isEmptyElim p.2
  reverses_outCollar p := isEmptyElim p.2
  disjoint_range := by
    rw [Set.disjoint_right]
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2
  boundary_eq := by
    rw [D.boundary_eq]
    refine (union_eq_left.2 ?_).symm
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2

/-- Near the boundary, the collar of the new end is the bicollar. -/
theorem incl_inCollar_of_le {p : EuclideanHalfSpace 1 × L.carrier}
    (h : halfLineCoord p.1 ≤ D.a) : D.incl (D.inCollar p) = D.β (p.1.1 0, p.2) := by
  rw [incl_inCollar, D.halfCollar_of_le h]

/-- A point of the region off the new end has positive height. -/
theorem g_pos_of_notMem {w : D.Carrier} (hw : w ∉ D.inCollar '' {p | p.1.1 0 = 0}) :
    0 < D.g (D.incl w) := by
  refine lt_of_le_of_ne (D.g_incl_nonneg w) fun h => hw ?_
  obtain ⟨y, rfl⟩ := D.exists_inCollar_eq h.symm
  exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- The points of the region with positive height are its interior points. -/
theorem g_pos_iff_mem_interior {w : D.Carrier} :
    0 < D.g (D.incl w) ↔ w ∈ (𝓡∂ (m + 1)).interior D.Carrier := by
  rw [← (𝓡∂ (m + 1)).compl_boundary, mem_compl_iff, D.boundary_eq]
  refine ⟨fun h hw => ?_, D.g_pos_of_notMem⟩
  obtain ⟨p, hp, rfl⟩ := hw
  rw [D.g_inCollar_zero hp] at h
  exact lt_irrefl _ h

end BicollarRegion

/-- **A compact region with a bicollared frontier is a bordism (incoming end).**  Let `X` be an
oriented manifold, `g` a continuous function on `X` and `β : ℝ × L → X` a bicollar of the level
set `g = 0`: for `|s| < δ` it is an injective local diffeomorphism with `g (β (s, y)) = s`, which
covers the set `|g| < δ` and whose restriction to `[0, δ) × L` preserves orientation.  If the
region `0 ≤ g` is compact and contains no boundary point of `X` off the level set, then it is a
bordism `W` from `L` to any empty manifold `N`: the inclusion of `W` into `X` is smooth and
injective with image `0 ≤ g`, an orientation-preserving local diffeomorphism off the end of `W`,
the interior points of `W` are those with `0 < g`, and the collar of the end is
`(t, y) ↦ β (t, y)` near the end. -/
theorem exists_incoming_of_bicollar [T2Space X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    (L N : ClosedOrientedManifold m) [IsEmpty N.carrier] (β : ℝ × L.carrier → X) (g : X → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hg : Continuous g) (hK : IsCompact {x | 0 ≤ g x})
    (hint : ∀ x, 0 < g x → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p)
    (hβinj : Set.InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
      (BordismB.halfLine.prod L.orientation).PreservesAt o
        (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p)
    (hgβ : ∀ p : ℝ × L.carrier, |p.1| < δ → g (β p) = p.1)
    (hcover : ∀ x, |g x| < δ → x ∈ β '' {p | |p.1| < δ}) :
    ∃ (W : BordismB L N) (j : W.carrier → X),
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j ∧ Function.Injective j ∧
      Set.range j = {x | 0 ≤ g x} ∧
      (∀ w, w ∉ W.inCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w ∧
          W.orientation.PreservesAt o j w) ∧
      (∀ w, 0 < g (j w) ↔ w ∈ (𝓡∂ (m + 1)).interior W.carrier) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        j (W.inCollar p) = β (p.1.1 0, p.2) := by
  obtain ⟨κ, hκ, hd, hκ0, hκlt⟩ := Manifold.exists_contDiff_squeeze hδ
  have ha : 0 < δ / 4 := by positivity
  let D : BicollarRegion o L :=
    { β := β
      g := g
      δ := δ
      κ := κ
      a := δ / 4
      δ_pos := hδ
      continuous_g := hg
      isCompact := hK
      isInteriorPoint := hint
      isLocalDiffeomorphAt_β := hβ
      injOn_β := hβinj
      preservesAt_β := hβo
      g_β := hgβ
      cover := hcover
      contDiff_κ := hκ
      deriv_κ_pos := hd
      a_pos := ha
      κ_of_le := hκ0
      κ_lt := hκlt }
  refine ⟨D.bordism N, D.incl, D.contMDiff_incl, D.injective_incl, D.range_incl, ?_,
    fun w => D.g_pos_iff_mem_interior, ?_⟩
  · intro w hw
    exact ⟨D.isLocalDiffeomorphAt_incl (D.g_pos_of_notMem hw),
      D.preservesAt_incl (D.g_pos_of_notMem hw)⟩
  · exact ⟨D.a, D.a_pos, fun p hp => D.incl_inCollar_of_le (le_of_lt hp)⟩

/-- **A compact region with a bicollared frontier is a bordism (outgoing end).**  Let `X` be an
oriented manifold, `g` a continuous function on `X` and `β : ℝ × L → X` a bicollar of the level
set `g = 0`: for `|s| < δ` it is an injective local diffeomorphism with `g (β (s, y)) = s`, which
covers the set `|g| < δ` and whose restriction to `[0, δ) × L` reverses orientation.  If the
region `0 ≤ g` is compact and contains no boundary point of `X` off the level set, then it is a
bordism `W` from any empty manifold `N` to `L`: the inclusion of `W` into `X` is smooth and
injective with image `0 ≤ g`, an orientation-preserving local diffeomorphism off the end of `W`,
the interior points of `W` are those with `0 < g`, and the collar of the end is
`(t, y) ↦ β (t, y)` near the end. -/
theorem exists_outgoing_of_bicollar [T2Space X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    (L N : ClosedOrientedManifold m) [IsEmpty N.carrier] (β : ℝ × L.carrier → X) (g : X → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hg : Continuous g) (hK : IsCompact {x | 0 ≤ g x})
    (hint : ∀ x, 0 < g x → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p)
    (hβinj : Set.InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
      (BordismB.halfLine.prod L.orientation).PreservesAt (-o)
        (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p)
    (hgβ : ∀ p : ℝ × L.carrier, |p.1| < δ → g (β p) = p.1)
    (hcover : ∀ x, |g x| < δ → x ∈ β '' {p | |p.1| < δ}) :
    ∃ (W : BordismB N L) (j : W.carrier → X),
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j ∧ Function.Injective j ∧
      Set.range j = {x | 0 ≤ g x} ∧
      (∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w ∧
          W.orientation.PreservesAt o j w) ∧
      (∀ w, 0 < g (j w) ↔ w ∈ (𝓡∂ (m + 1)).interior W.carrier) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        j (W.outCollar p) = β (p.1.1 0, p.2) := by
  obtain ⟨W, j, h1, h2, h3, h4, h5, h6⟩ :=
    exists_incoming_of_bicollar (-o) L N β g hδ hg hK hint hβ hβinj hβo hgβ hcover
  refine ⟨W.reverse, j, h1, h2, h3, fun w hw => ⟨(h4 w hw).1, ?_⟩, h5, h6⟩
  have h7 := (h4 w hw).2.neg
  rwa [Manifold.Orientation.neg_neg] at h7

omit [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- **A height function for a closed set with a bicollared frontier.**  Let `P` be a closed
subset of `X` and `β : ℝ × L → X` a map which for `|s| < δ` is an injective local diffeomorphism
with `β (s, y) ∈ P` exactly when `0 ≤ s`, and whose level `s = 0` contains the frontier of `P`.
Then there is a continuous function `g` on `X` with `P` as its region `0 ≤ g`, which is the
first coordinate of `β` for `|s| < δ / 2`, and for which `|g| < δ / 2` only on that part of the
bicollar. -/
theorem exists_continuous_height [T2Space X] (L : ClosedOrientedManifold m)
    (β : ℝ × L.carrier → X) (P : Set X) {δ : ℝ} (hδ : 0 < δ) (hP : IsClosed P)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p)
    (hβinj : Set.InjOn β {p | |p.1| < δ})
    (hβP : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ P ↔ 0 ≤ p.1))
    (hfr : frontier P ⊆ β '' {p | p.1 = 0}) :
    ∃ g : X → ℝ, Continuous g ∧ {x | 0 ≤ g x} = P ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ / 2 → g (β p) = p.1) ∧
      ∀ x, |g x| < δ / 2 → x ∈ β '' {p | |p.1| < δ / 2} := by
  classical
  have hδ' : 0 < δ / 2 := by positivity
  have hδlt : δ / 2 < δ := half_lt_self hδ
  let S : Set (ℝ × L.carrier) := {p | |p.1| < δ}
  let s : X → ℝ := fun x => if h : x ∈ β '' S then (Classical.choose h).1 else 0
  have hs : ∀ p ∈ S, s (β p) = p.1 := by
    intro p hp
    have h : β p ∈ β '' S := mem_image_of_mem β hp
    simp only [s, dif_pos h]
    obtain ⟨hq, hqp⟩ := Classical.choose_spec h
    rw [hβinj hq hp hqp]
  let clamp : ℝ → ℝ := fun t => max (-(δ / 2)) (min (δ / 2) t)
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let g : X → ℝ := fun x =>
    if x ∈ β '' S then clamp (s x) else if x ∈ P then δ / 2 else -(δ / 2)
  have hgβ : ∀ p ∈ S, g (β p) = clamp p.1 := by
    intro p hp
    simp only [g, if_pos (mem_image_of_mem β hp), hs p hp]
  have hCclosed : IsClosed (β '' {p : ℝ × L.carrier | |p.1| ≤ δ / 2}) := by
    have h1 : IsCompact {p : ℝ × L.carrier | |p.1| ≤ δ / 2} := by
      have h2 : {p : ℝ × L.carrier | |p.1| ≤ δ / 2} =
          Icc (-(δ / 2)) (δ / 2) ×ˢ (univ : Set L.carrier) := by
        ext p
        simp [abs_le]
      rw [h2]
      exact isCompact_Icc.prod isCompact_univ
    exact (h1.image_of_continuousOn fun p hp =>
      (hβ p (lt_of_le_of_lt hp hδlt)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hoff : ∀ x, x ∉ β '' {p : ℝ × L.carrier | |p.1| ≤ δ / 2} →
      g x = if x ∈ P then δ / 2 else -(δ / 2) := by
    intro x hx
    by_cases hxO : x ∈ β '' S
    · obtain ⟨q, hq, rfl⟩ := hxO
      have hq' : δ / 2 < |q.1| := by
        by_contra hcon
        exact hx ⟨q, not_lt.1 hcon, rfl⟩
      rw [hgβ q hq]
      rcases lt_abs.1 hq' with h | h
      · have hmem : β q ∈ P := (hβP q hq).2 (by linarith)
        rw [if_pos hmem]
        change max (-(δ / 2)) (min (δ / 2) q.1) = δ / 2
        rw [min_eq_left h.le, max_eq_right (by linarith)]
      · have hmem : β q ∉ P := fun hmem => by
          have h0 := (hβP q hq).1 hmem
          linarith
        rw [if_neg hmem]
        change max (-(δ / 2)) (min (δ / 2) q.1) = -(δ / 2)
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · simp only [g, if_neg hxO]
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxO : x ∈ β '' S
    · obtain ⟨p, hp, rfl⟩ := hxO
      have hloc := hβ p hp
      have hΛ₀ : hloc.localInverse (β p) = p :=
        hloc.localInverse_left_inv hloc.localInverse_mem_target
      have hΛc : ContinuousAt hloc.localInverse (β p) :=
        hloc.localInverse_contMDiffAt.continuousAt
      have hSopen : IsOpen S := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      have e1 : ∀ᶠ y in 𝓝 (β p), β (hloc.localInverse y) = y :=
        hloc.localInverse_eventuallyEq_right
      have e2 : ∀ᶠ y in 𝓝 (β p), hloc.localInverse y ∈ S :=
        hΛc.eventually (hSopen.mem_nhds (by rw [hΛ₀]; exact hp))
      have heq : (fun y => clamp (hloc.localInverse y).1) =ᶠ[𝓝 (β p)] g := by
        filter_upwards [e1, e2] with y hy1 hy2
        rw [← hgβ _ hy2, hy1]
      exact (ContinuousAt.comp (g := clamp) hclamp.continuousAt
        (continuous_fst.continuousAt.comp hΛc)).congr heq
    · have hxC : x ∉ β '' {p : ℝ × L.carrier | |p.1| ≤ δ / 2} := fun ⟨q, hq, hqx⟩ =>
        hxO ⟨q, lt_of_le_of_lt hq hδlt, hqx⟩
      have hV : ∀ᶠ y in 𝓝 x, y ∉ β '' {p : ℝ × L.carrier | |p.1| ≤ δ / 2} :=
        hCclosed.isOpen_compl.mem_nhds hxC
      by_cases hxP : x ∈ P
      · have hxint : x ∈ interior P := by
          by_contra hcon
          obtain ⟨q, hq, hqx⟩ := hfr ⟨subset_closure hxP, hcon⟩
          refine hxC ⟨q, ?_, hqx⟩
          change |q.1| ≤ δ / 2
          rw [show q.1 = 0 from hq, abs_zero]
          exact hδ'.le
        have hPn : ∀ᶠ y in 𝓝 x, y ∈ P :=
          mem_of_superset (isOpen_interior.mem_nhds hxint) interior_subset
        have heq : (fun _ => δ / 2) =ᶠ[𝓝 x] g := by
          filter_upwards [hV, hPn] with y hy1 hy2
          rw [hoff y hy1, if_pos hy2]
        exact continuousAt_const.congr heq
      · have hPn : ∀ᶠ y in 𝓝 x, y ∉ P := hP.isOpen_compl.mem_nhds hxP
        have heq : (fun _ => -(δ / 2)) =ᶠ[𝓝 x] g := by
          filter_upwards [hV, hPn] with y hy1 hy2
          rw [hoff y hy1, if_neg hy2]
        exact continuousAt_const.congr heq
  refine ⟨g, hcont, ?_, ?_, ?_⟩
  · ext x
    change 0 ≤ g x ↔ x ∈ P
    by_cases hxO : x ∈ β '' S
    · obtain ⟨q, hq, rfl⟩ := hxO
      rw [hgβ q hq, hβP q hq]
      change 0 ≤ max (-(δ / 2)) (min (δ / 2) q.1) ↔ 0 ≤ q.1
      constructor
      · intro h
        by_contra hcon
        have h1 : min (δ / 2) q.1 < 0 := lt_of_le_of_lt (min_le_right _ _) (not_le.1 hcon)
        have h2 : max (-(δ / 2)) (min (δ / 2) q.1) < 0 := max_lt (by linarith) h1
        linarith
      · intro h
        exact le_max_of_le_right (le_min hδ'.le h)
    · simp only [g, if_neg hxO]
      by_cases hxP : x ∈ P
      · simp [hxP, hδ'.le]
      · simp [hxP, hδ']
  · intro p hp
    have hpS : p ∈ S := lt_trans hp hδlt
    rw [hgβ p hpS]
    change max (-(δ / 2)) (min (δ / 2) p.1) = p.1
    rw [abs_lt] at hp
    rw [min_eq_right hp.2.le, max_eq_right hp.1.le]
  · intro x hx
    by_cases hxO : x ∈ β '' S
    · obtain ⟨q, hq, rfl⟩ := hxO
      refine ⟨q, ?_, rfl⟩
      rw [hgβ q hq] at hx
      change |max (-(δ / 2)) (min (δ / 2) q.1)| < δ / 2 at hx
      change |q.1| < δ / 2
      rw [abs_lt] at hx ⊢
      constructor
      · by_contra hcon
        have h1 : min (δ / 2) q.1 ≤ -(δ / 2) := (min_le_right _ _).trans (not_lt.1 hcon)
        rw [max_eq_left h1] at hx
        exact lt_irrefl _ hx.1
      · by_contra hcon
        rw [min_eq_left (not_lt.1 hcon), max_eq_right (by linarith)] at hx
        exact lt_irrefl _ hx.2
    · exfalso
      simp only [g, if_neg hxO] at hx
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, abs_of_pos hδ'] at hx
        exact lt_irrefl _ hx
      · rw [if_neg hxP, abs_neg, abs_of_pos hδ'] at hx
        exact lt_irrefl _ hx

/-- **A compact set with a bicollared frontier is a bordism (incoming end).**  Let `X` be an
oriented manifold, `P` a compact subset without boundary points of `X`, and `β : ℝ × L → X` a
bicollar of the frontier of `P`: for `|s| < δ` it is an injective local diffeomorphism with
`β (s, y) ∈ P` exactly when `0 ≤ s`, its level `s = 0` contains the frontier of `P`, and its
restriction to `[0, δ) × L` preserves orientation.  Then `P` is a bordism `W` from `L` to any
empty manifold `N`: the inclusion of `W` into `X` is smooth and injective with image `P`, it is
an orientation-preserving local diffeomorphism at the interior points of `W`, which it maps
onto the interior of `P`, and the collar of the end is `(t, y) ↦ β (t, y)` near the end. -/
theorem exists_incoming_of_bicollar_set [T2Space X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    (L N : ClosedOrientedManifold m) [IsEmpty N.carrier] (β : ℝ × L.carrier → X) (P : Set X)
    {δ : ℝ} (hδ : 0 < δ) (hP : IsCompact P)
    (hint : ∀ x ∈ P, (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p)
    (hβinj : Set.InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
      (BordismB.halfLine.prod L.orientation).PreservesAt o
        (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p)
    (hβP : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ P ↔ 0 ≤ p.1))
    (hfr : frontier P ⊆ β '' {p | p.1 = 0}) :
    ∃ (W : BordismB L N) (j : W.carrier → X),
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j ∧ Function.Injective j ∧ Set.range j = P ∧
      (∀ w ∈ (𝓡∂ (m + 1)).interior W.carrier,
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w ∧
          W.orientation.PreservesAt o j w) ∧
      j '' (𝓡∂ (m + 1)).interior W.carrier = interior P ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        j (W.inCollar p) = β (p.1.1 0, p.2) := by
  have hδ' : 0 < δ / 2 := by positivity
  have hδlt : δ / 2 < δ := half_lt_self hδ
  obtain ⟨g, hg, hgP, hgβ, hcover⟩ :=
    exists_continuous_height L β P hδ hP.isClosed hβ hβinj hβP hfr
  obtain ⟨W, j, h1, h2, h3, h4, h5, h6⟩ :=
    exists_incoming_of_bicollar o L N β g hδ' hg (hgP ▸ hP)
      (fun x hx => hint x (hgP ▸ (show x ∈ {x | 0 ≤ g x} from le_of_lt hx)))
      (fun p hp => hβ p (hp.trans hδlt))
      (hβinj.mono fun p hp => lt_trans (show |p.1| < δ / 2 from hp) hδlt)
      (fun p hp => hβo p (hp.trans hδlt)) hgβ hcover
  refine ⟨W, j, h1, h2, h3.trans hgP, fun w hw => h4 w fun hmem => ?_, ?_, h6⟩
  · have hb : w ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
      rw [W.boundary_eq]
      exact Or.inl hmem
    exact (Set.disjoint_left.1 (𝓡∂ (m + 1)).disjoint_interior_boundary) hw hb
  · have hopen : IsOpen {x | 0 < g x} := isOpen_lt continuous_const hg
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      refine interior_maximal (fun x hx => ?_) hopen ((h5 w).2 hw)
      rw [← hgP]
      exact le_of_lt (show 0 < g x from hx)
    · intro x hx
      have hxP : x ∈ P := interior_subset hx
      rw [← h3.trans hgP] at hxP
      obtain ⟨w, rfl⟩ := hxP
      refine ⟨w, (h5 w).1 ?_, rfl⟩
      by_contra hcon
      have h0 : g (j w) = 0 :=
        le_antisymm (not_lt.1 hcon) (show j w ∈ {x | 0 ≤ g x} from h3 ▸ mem_range_self w)
      obtain ⟨q, hq, hqx⟩ := hcover (j w) (by rw [h0, abs_zero]; exact hδ')
      have hq0 : q.1 = 0 := by rw [← hgβ q hq, hqx, h0]
      have hqδ : |q.1| < δ := lt_trans (show |q.1| < δ / 2 from hq) hδlt
      have hline : ContinuousAt (fun t : ℝ => β (t, q.2)) 0 := by
        have h7 : ContinuousAt β ((0 : ℝ), q.2) := by
          have h8 := (hβ q hqδ).contMDiffAt.continuousAt
          rwa [show q = ((0 : ℝ), q.2) from Prod.ext hq0 rfl] at h8
        exact ContinuousAt.comp (g := β) (f := fun t : ℝ => (t, q.2)) h7
          (continuousAt_id.prodMk continuousAt_const)
      have hx0 : β ((0 : ℝ), q.2) = j w := by
        rw [← hqx, show q = ((0 : ℝ), q.2) from Prod.ext hq0 rfl]
      have e1 : ∀ᶠ t : ℝ in 𝓝 0, β (t, q.2) ∈ P :=
        hline.eventually (mem_of_superset
          (isOpen_interior.mem_nhds (show β ((0 : ℝ), q.2) ∈ interior P from hx0 ▸ hx))
          interior_subset)
      have e2 : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds
          (show |(0 : ℝ)| < δ by rw [abs_zero]; exact hδ)
      have e3 : ∀ᶠ t : ℝ in 𝓝[<] 0, 0 ≤ t :=
        ((e1.and e2).filter_mono nhdsWithin_le_nhds).mono fun t ht =>
          (hβP (t, q.2) ht.2).1 ht.1
      obtain ⟨t, ht0, ht⟩ := (e3.and self_mem_nhdsWithin).exists
      exact absurd ht (not_lt.2 ht0)

/-- **A compact set with a bicollared frontier is a bordism.**  Let `X` be an oriented manifold,
`P` a compact subset without boundary points of `X`, and `β₁ : ℝ × L₁ → X`, `β₂ : ℝ × L₂ → X`
two bicollars which together cover the frontier of `P`: for `|s| < δ` they are injective local
diffeomorphisms with disjoint images, a point `β₁ (s, y)` or `β₂ (s, y)` lies in `P` exactly
when `0 ≤ s`, and the frontier of `P` is contained in the union of their levels `s = 0`.  If
the restriction of `β₁` to `[0, δ) × L₁` preserves orientation and that of `β₂` to
`[0, δ) × L₂` reverses it, then `P` is a bordism `W` from `L₁` to `L₂`: the inclusion of `W`
into `X` is smooth and injective with image `P`, it is an orientation-preserving local
diffeomorphism at the interior points of `W`, which it maps onto the interior of `P`, and the
collars of the two ends are `(t, y) ↦ β₁ (t, y)` and `(t, y) ↦ β₂ (t, y)` near the ends. -/
theorem exists_of_bicollars [T2Space X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    (L₁ L₂ : ClosedOrientedManifold m) (β₁ : ℝ × L₁.carrier → X) (β₂ : ℝ × L₂.carrier → X)
    (P : Set X) {δ : ℝ} (hδ : 0 < δ) (hP : IsCompact P)
    (hint : ∀ x ∈ P, (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hβ₁ : ∀ p : ℝ × L₁.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β₁ p)
    (hβ₂ : ∀ p : ℝ × L₂.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β₂ p)
    (hinj₁ : Set.InjOn β₁ {p | |p.1| < δ}) (hinj₂ : Set.InjOn β₂ {p | |p.1| < δ})
    (hdisj : Disjoint (β₁ '' {p | |p.1| < δ}) (β₂ '' {p | |p.1| < δ}))
    (ho₁ : ∀ p : EuclideanHalfSpace 1 × L₁.carrier, p.1.1 0 < δ →
      (BordismB.halfLine.prod L₁.orientation).PreservesAt o
        (fun q : EuclideanHalfSpace 1 × L₁.carrier => β₁ (q.1.1 0, q.2)) p)
    (ho₂ : ∀ p : EuclideanHalfSpace 1 × L₂.carrier, p.1.1 0 < δ →
      (BordismB.halfLine.prod L₂.orientation).PreservesAt (-o)
        (fun q : EuclideanHalfSpace 1 × L₂.carrier => β₂ (q.1.1 0, q.2)) p)
    (hP₁ : ∀ p : ℝ × L₁.carrier, |p.1| < δ → (β₁ p ∈ P ↔ 0 ≤ p.1))
    (hP₂ : ∀ p : ℝ × L₂.carrier, |p.1| < δ → (β₂ p ∈ P ↔ 0 ≤ p.1))
    (hfr : frontier P ⊆ β₁ '' {p | p.1 = 0} ∪ β₂ '' {p | p.1 = 0}) :
    ∃ (W : BordismB L₁ L₂) (j : W.carrier → X),
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j ∧ Function.Injective j ∧ Set.range j = P ∧
      (∀ w ∈ (𝓡∂ (m + 1)).interior W.carrier,
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w ∧
          W.orientation.PreservesAt o j w) ∧
      j '' (𝓡∂ (m + 1)).interior W.carrier = interior P ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × L₁.carrier, p.1.1 0 < ε →
          j (W.inCollar p) = β₁ (p.1.1 0, p.2)) ∧
        ∀ p : EuclideanHalfSpace 1 × L₂.carrier, p.1.1 0 < ε →
          j (W.outCollar p) = β₂ (p.1.1 0, p.2) := by
  let β : ℝ × (L₂.reverse.sum L₁).carrier → X := Manifold.elimCollar β₂ β₁
  have hβ : ∀ p : ℝ × (L₂.reverse.sum L₁).carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p := by
    rintro ⟨s, y | y⟩ h
    · exact Manifold.isLocalDiffeomorphAt_elimCollar_inl (M := L₂.carrier) (M' := L₁.carrier)
        (f := β₂) (g := β₁) (hβ₂ (s, y) h)
    · exact Manifold.isLocalDiffeomorphAt_elimCollar_inr (M := L₂.carrier) (M' := L₁.carrier)
        (f := β₂) (g := β₁) (hβ₁ (s, y) h)
  have hβinj : Set.InjOn β {p | |p.1| < δ} := by
    rintro ⟨s, y | y⟩ hp ⟨s', y' | y'⟩ hq h
    · have h1 : ((s, y) : ℝ × L₂.carrier) = (s', y') := hinj₂ hp hq h
      rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
    · exact absurd (⟨(s', y'), hq, h.symm⟩ : β₂ (s, y) ∈ β₁ '' {p | |p.1| < δ})
        (Set.disjoint_right.1 hdisj ⟨(s, y), hp, rfl⟩)
    · exact absurd (⟨(s', y'), hq, h.symm⟩ : β₁ (s, y) ∈ β₂ '' {p | |p.1| < δ})
        (Set.disjoint_left.1 hdisj ⟨(s, y), hp, rfl⟩)
    · have h1 : ((s, y) : ℝ × L₁.carrier) = (s', y') := hinj₁ hp hq h
      rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
  have hβo : ∀ p : EuclideanHalfSpace 1 × (L₂.reverse.sum L₁).carrier, p.1.1 0 < δ →
      (BordismB.halfLine.prod (L₂.reverse.sum L₁).orientation).PreservesAt o
        (fun q : EuclideanHalfSpace 1 × (L₂.reverse.sum L₁).carrier => β (q.1.1 0, q.2)) p := by
    rintro ⟨t, y | y⟩ h
    · refine (Manifold.Orientation.preservesAt_prod_sum_inl_iff halfLine (-L₂.orientation)
        L₁.orientation o _ t y).2 ?_
      rw [Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.preservesAt_neg_left_iff.2 (ho₂ (t, y) h)
    · exact (Manifold.Orientation.preservesAt_prod_sum_inr_iff halfLine (-L₂.orientation)
        L₁.orientation o _ t y).2 (ho₁ (t, y) h)
  have hβP : ∀ p : ℝ × (L₂.reverse.sum L₁).carrier, |p.1| < δ → (β p ∈ P ↔ 0 ≤ p.1) := by
    rintro ⟨s, y | y⟩ h
    · exact hP₂ (s, y) h
    · exact hP₁ (s, y) h
  have hfr' : frontier P ⊆ β '' {p | p.1 = 0} := by
    intro x hx
    rcases hfr hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨(q.1, Sum.inr q.2), hq, rfl⟩
    · exact ⟨(q.1, Sum.inl q.2), hq, rfl⟩
  obtain ⟨V, j, h1, h2, h3, h4, h5, ε, hε, h6⟩ :=
    exists_incoming_of_bicollar_set o (L₂.reverse.sum L₁) (ClosedOrientedManifold.empty m) β P
      hδ hP hint hβ hβinj hβo hβP hfr'
  exact ⟨V.unbendOut, j, h1, h2, h3, h4, h5, ε, hε,
    fun p hp => h6 (p.1, Sum.inr p.2) hp, fun p hp => h6 (p.1, Sum.inl p.2) hp⟩

end BordismB
