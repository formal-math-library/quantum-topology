/-
Torus ends of a space, from collars of boundary tori.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Circle
import Canon.Lemmas.Manifold3.BoundaryComponent

/-!
# Torus ends

An end of a space `X` of the form torus times half-line is given by an open embedding `e` of
`T² × ℝ` in `X` whose parts `t ≤ s` are closed in `X`; so the points `e (x, s)` leave every
compact set as `s` tends to infinity. A boundary torus of a 3-manifold `N` has a collar, and the
collar gives such an end of the interior of `N`.

## Main definitions

* `Manifold3.IsTorusEnd`: open embeddings of `T² × ℝ` with closed upper parts.
* `Manifold3.collarHeight`: the height in the collar of the level `t` of the end.

## Main results

* `Manifold3.exists_collar_of_torus`: an embedded torus in the boundary has a collar.
* `Manifold3.exists_isTorusEnd_of_collar`: a collar of a boundary torus gives a torus end of the
  interior.
* `Manifold3.IsTorusEnd.exists_disjoint_of_isCompact`: a torus end leaves every compact set.
-/

noncomputable section

open Set Topology

namespace Manifold3

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]

/-- An open embedding of `T² × ℝ` whose upper parts `t ≤ s` are closed: a torus end. -/
structure IsTorusEnd (e : (Circle × Circle) × ℝ → X) : Prop where
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding e
  /-- The upper parts are closed in the whole space. -/
  isClosed_image_Ici : ∀ t : ℝ, IsClosed (e '' {q | t ≤ q.2})

namespace IsTorusEnd

variable {e : (Circle × Circle) × ℝ → X}

/-- A torus end leaves every compact set. -/
theorem exists_disjoint_of_isCompact (he : IsTorusEnd e) {K : Set X} (hK : IsCompact K) :
    ∃ t : ℝ, Disjoint (e '' {q | t < q.2}) K := by
  have hK' : IsCompact (K ∩ e '' {q | 0 ≤ q.2}) := hK.inter_right (he.isClosed_image_Ici 0)
  have hpre : IsCompact (e ⁻¹' (K ∩ e '' {q | 0 ≤ q.2})) :=
    he.isOpenEmbedding.isEmbedding.isInducing.isCompact_preimage' hK'
      (inter_subset_right.trans (image_subset_range _ _))
  obtain ⟨b, hb⟩ := (hpre.image continuous_snd).bddAbove
  refine ⟨max 0 b, disjoint_left.2 ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hqK
  have h0 : 0 ≤ q.2 := (le_max_left _ _).trans (le_of_lt hq)
  have := hb ⟨q, ⟨hqK, q, h0, rfl⟩, rfl⟩
  exact absurd ((le_max_right 0 b).trans_lt hq) (not_lt.2 this)

/-- The part of a torus end above a level is open. -/
theorem isOpen_image_Ioi (he : IsTorusEnd e) (t : ℝ) : IsOpen (e '' {q | t < q.2}) :=
  he.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)

/-- The part of a torus end above a level is preconnected. -/
theorem isPreconnected_image_Ioi (he : IsTorusEnd e) (t : ℝ) :
    IsPreconnected (e '' {q | t < q.2}) := by
  have h : {q : (Circle × Circle) × ℝ | t < q.2} = univ ×ˢ Ioi t := by ext q; simp
  rw [h]
  have : ConnectedSpace (Circle × Circle) := connectedSpace_torus
  exact (isPreconnected_univ.prod isPreconnected_Ioi).image _
    he.isOpenEmbedding.continuous.continuousOn

/-- The part of a torus end above a level is not empty. -/
theorem nonempty_image_Ioi (_he : IsTorusEnd e) (t : ℝ) : (e '' {q | t < q.2}).Nonempty :=
  ⟨e ((1, 1), t + 1), ((1, 1), t + 1), by simp, rfl⟩

/-- A level of a torus end is compact. -/
theorem isCompact_level (he : IsTorusEnd e) (t : ℝ) : IsCompact (e '' {q | q.2 = t}) := by
  have h : {q : (Circle × Circle) × ℝ | q.2 = t} = univ ×ˢ {t} := by ext q; simp
  rw [h]
  exact (isCompact_univ.prod isCompact_singleton).image he.isOpenEmbedding.continuous

/-- The part of a torus end above a level, reparametrised by `t ↦ t₀ + exp t`, is a torus end. -/
theorem tail (he : IsTorusEnd e) (t₀ : ℝ) :
    IsTorusEnd fun q : (Circle × Circle) × ℝ => e (q.1, t₀ + Real.exp q.2) := by
  have hexp : IsOpenEmbedding fun t : ℝ => t₀ + Real.exp t :=
    (Homeomorph.addLeft t₀).isOpenEmbedding.comp Real.isOpenEmbedding_exp
  refine ⟨he.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hexp), fun t => ?_⟩
  have h : (fun q : (Circle × Circle) × ℝ => e (q.1, t₀ + Real.exp q.2)) '' {q | t ≤ q.2} =
      e '' {q | t₀ + Real.exp t ≤ q.2} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, by simpa using hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hpos : 0 < q.2 - t₀ := by
        have := Real.exp_pos t
        have hq' : t₀ + Real.exp t ≤ q.2 := hq
        linarith
      refine ⟨(q.1, Real.log (q.2 - t₀)), ?_, ?_⟩
      · have hq' : Real.exp t ≤ q.2 - t₀ := by
          have : t₀ + Real.exp t ≤ q.2 := hq
          linarith
        exact (Real.le_log_iff_exp_le hpos).2 hq'
      · simp [Real.exp_log hpos]
  rw [h]
  exact he.isClosed_image_Ici _

/-- The range of the tail of a torus end is the part above the level. -/
theorem range_tail (_he : IsTorusEnd e) (t₀ : ℝ) :
    (range fun q : (Circle × Circle) × ℝ => e (q.1, t₀ + Real.exp q.2)) =
      e '' {q | t₀ < q.2} := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, by simp [Real.exp_pos], rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.1, Real.log (q.2 - t₀)), ?_⟩
    have : 0 < q.2 - t₀ := sub_pos.2 hq
    simp [Real.exp_log this]

end IsTorusEnd

/-- The height in a collar `T² × [0, 1)` of the level `t` of the torus end that it gives. -/
def collarHeight (t : ℝ) : Ico (0 : ℝ) 1 :=
  ⟨(1 + Real.exp t)⁻¹, by positivity,
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos t))⟩

/-- The collar heights of the levels are positive. -/
theorem collarHeight_pos (t : ℝ) : 0 < (collarHeight t : ℝ) :=
  inv_pos.2 (by positivity)

/-- A positive height in the collar is that of a level. -/
theorem collarHeight_log {r : Ico (0 : ℝ) 1} (hr : 0 < (r : ℝ)) :
    collarHeight (Real.log ((r : ℝ)⁻¹ - 1)) = r := by
  have h : 0 < (r : ℝ)⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hr).2 r.2.2)
  exact Subtype.ext (by simp [collarHeight, Real.exp_log h])

/-- Higher levels lie lower in the collar. -/
theorem collarHeight_le_iff {s t : ℝ} :
    (collarHeight t : ℝ) ≤ collarHeight s ↔ s ≤ t := by
  simp only [collarHeight]
  rw [inv_le_inv₀ (by positivity) (by positivity), add_le_add_iff_left, Real.exp_le_exp]

/-- The collar heights are an open embedding of the line in `[0, 1)`. -/
theorem isOpenEmbedding_collarHeight : IsOpenEmbedding collarHeight := by
  have hc : Continuous collarHeight :=
    ((continuous_const.add Real.continuous_exp).inv₀
      fun t => (add_pos one_pos (Real.exp_pos t)).ne').subtype_mk _
  let g : {r : Ico (0 : ℝ) 1 // 0 < (r : ℝ)} → ℝ := fun r => Real.log ((r.1 : ℝ)⁻¹ - 1)
  have hg : Continuous g := by
    refine Continuous.log (((continuous_subtype_val.comp continuous_subtype_val).inv₀
      fun r => r.2.ne').sub continuous_const) fun r => ?_
    exact (sub_pos.2 ((one_lt_inv₀ r.2).2 r.1.2.2)).ne'
  let H : ℝ ≃ₜ {r : Ico (0 : ℝ) 1 // 0 < (r : ℝ)} :=
    { toFun := fun t => ⟨collarHeight t, collarHeight_pos t⟩
      invFun := g
      left_inv := fun t => by simp [g, collarHeight]
      right_inv := fun r => Subtype.ext (collarHeight_log r.2)
      continuous_toFun := hc.subtype_mk _
      continuous_invFun := hg }
  exact (isOpen_lt continuous_const continuous_subtype_val).isOpenEmbedding_subtypeVal.comp
    H.isOpenEmbedding

/-- An embedded torus in the boundary of a 3-manifold is open in the boundary. -/
theorem exists_isOpen_inter_boundary_eq {τ : Circle × Circle → N} (hτ : IsEmbedding τ)
    (hsub : range τ ⊆ TopManifold.boundary 3 N) :
    ∃ V, IsOpen V ∧ V ∩ TopManifold.boundary 3 N = range τ := by
  let ψ : Circle × Circle → TopManifold.boundary 3 N := fun p => ⟨τ p, hsub (mem_range_self p)⟩
  have hopen : IsOpenMap ψ :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id Function.injective_id
      TopManifold.exists_chart_circle_prod_circle
      (fun q => TopManifold.exists_chart_boundary (n := 2) q) (hτ.continuous.subtype_mk _)
      fun p q h => hτ.injective (congrArg Subtype.val h)
  obtain ⟨V, hV, hVψ⟩ := isOpen_induced_iff.1 hopen.isOpen_range
  refine ⟨V, hV, Subset.antisymm (fun y ⟨hyV, hyB⟩ => ?_) ?_⟩
  · obtain ⟨p, hp⟩ := hVψ.subset (show (⟨y, hyB⟩ : TopManifold.boundary 3 N) ∈ _ from hyV)
    exact ⟨p, congrArg Subtype.val hp⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨hVψ.superset (mem_range_self p), hsub (mem_range_self p)⟩

/-- An embedded torus in the boundary of a 3-manifold has a collar: an open embedding of
`T² × [0, 1)` that is the torus at height `0` and meets the boundary only there. -/
theorem exists_collar_of_torus (hN : TopManifold.IsTopologicalManifold 3 N)
    {τ : Circle × Circle → N} (hτ : IsEmbedding τ)
    (hsub : range τ ⊆ TopManifold.boundary 3 N) :
    ∃ c : (Circle × Circle) × Ico (0 : ℝ) 1 → N, IsOpenEmbedding c ∧
      (∀ x, c (x, ⟨0, le_rfl, one_pos⟩) = τ x) ∧
      ∀ q, c q ∈ TopManifold.boundary 3 N ↔ (q.2 : ℝ) = 0 := by
  have : T2Space N := hN.toOther.t2Space
  have hopen := exists_isOpen_inter_boundary_eq hτ hsub
  have hb := hN.boundary_eq_other
  obtain ⟨U, c, hUo, hCU, hc, hc0, hcb, -⟩ :=
    hN.toOther.exists_collar (isCompact_range hτ.continuous)
  rw [hb] at hsub hopen ⊢
  let φ : Circle × Circle → U := fun x =>
    ⟨⟨τ x, hsub (mem_range_self x)⟩, hCU ⟨τ x, hsub (mem_range_self x)⟩ (mem_range_self x)⟩
  have hφe : IsEmbedding φ :=
    IsEmbedding.of_comp ((hτ.continuous.subtype_mk _).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val) hτ
  obtain ⟨V, hV, hVτ⟩ := hopen
  have hφr : range φ = (fun u : U => (u : N)) ⁻¹' V := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact (hVτ.superset (mem_range_self x)).1
    · intro hu
      obtain ⟨x, hx⟩ := hVτ.subset ⟨hu, u.1.2⟩
      exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
  have hφ : IsOpenEmbedding φ :=
    ⟨hφe, by rw [hφr]; exact hV.preimage (continuous_subtype_val.comp continuous_subtype_val)⟩
  refine ⟨fun q => c (φ q.1, q.2), hc.comp (hφ.prodMap IsOpenEmbedding.id), fun x => hc0 (φ x),
    fun q => ⟨hcb _, fun h => ?_⟩⟩
  have h' : (φ q.1, q.2) = (φ q.1, (⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1)) := by
    rw [show q.2 = ⟨0, le_rfl, one_pos⟩ from Subtype.ext h]
  show c (φ q.1, q.2) ∈ _
  rw [h', hc0]
  exact hsub (mem_range_self _)

/-- A collar of a boundary torus gives a torus end of the interior: the level `t` is the torus
at height `collarHeight t` of the collar. -/
theorem exists_isTorusEnd_of_collar [T2Space N] {ι : X → N} (hι : IsEmbedding ι) {B : Set N}
    (hr : range ι = Bᶜ) {c : (Circle × Circle) × Ico (0 : ℝ) 1 → N} (hc : IsOpenEmbedding c)
    (hcB : ∀ q, c q ∈ B ↔ (q.2 : ℝ) = 0) :
    ∃ e : (Circle × Circle) × ℝ → X, IsTorusEnd e ∧
      ∀ q, ι (e q) = c (q.1, collarHeight q.2) := by
  have hmem : ∀ q : (Circle × Circle) × ℝ, ∃ x, ι x = c (q.1, collarHeight q.2) := fun q =>
    hr.superset fun h => (collarHeight_pos q.2).ne' ((hcB _).1 h)
  choose e he using hmem
  have hcomp : IsOpenEmbedding (ι ∘ e) := by
    rw [show ι ∘ e = fun q => c (q.1, collarHeight q.2) from funext he]
    exact hc.comp (IsOpenEmbedding.id.prodMap isOpenEmbedding_collarHeight)
  have heo : IsOpenEmbedding e := by
    refine ⟨(IsEmbedding.of_comp_iff hι).1 hcomp.isEmbedding, ?_⟩
    have : range e = ι ⁻¹' range (ι ∘ e) := by
      rw [range_comp, preimage_image_eq _ hι.injective]
    rw [this]
    exact hcomp.isOpen_range.preimage hι.continuous
  refine ⟨e, ⟨heo, fun t => ?_⟩, he⟩
  have hcpt : IsCompact (c '' (univ ×ˢ {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ collarHeight t})) := by
    refine (isCompact_univ.prod ?_).image hc.continuous
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have : ((↑) : Ico (0 : ℝ) 1 → ℝ) '' {r | (r : ℝ) ≤ collarHeight t} =
        Icc (0 : ℝ) (collarHeight t) := by
      ext r
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r.2.1, hr⟩
      · intro hr
        exact ⟨⟨r, hr.1, hr.2.trans_lt (collarHeight t).2.2⟩, hr.2, rfl⟩
    rw [this]
    exact isCompact_Icc
  have : e '' {q | t ≤ q.2} =
      ι ⁻¹' (c '' (univ ×ˢ {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ collarHeight t})) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, collarHeight q.2), ⟨trivial, collarHeight_le_iff.2 hq⟩, (he q).symm⟩
    · rintro ⟨q, ⟨-, hq⟩, hqx⟩
      have hpos : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.2.1 fun h => by
        have h1 : c q ∈ B := (hcB q).2 h.symm
        exact hr.subset ⟨x, rfl⟩ (hqx ▸ h1)
      refine ⟨(q.1, Real.log ((q.2 : ℝ)⁻¹ - 1)), ?_, hι.injective ?_⟩
      · refine collarHeight_le_iff.1 ?_
        rw [collarHeight_log hpos]
        exact hq
      · rw [he, collarHeight_log hpos]
        exact hqx
  rw [this]
  exact hcpt.isClosed.preimage hι.continuous

end Manifold3
