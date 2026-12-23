/-
A collar of the boundary of a surface and the push of the surface off it.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.Bordism.CompactSurface
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.DefectTQFT.Manifold.HalfLineRate
import Canon.Lemmas.DefectTQFT.FRS.Net.Polar

/-!
# Collars with a push

A collar of the boundary of a compact surface gives a depth and a projection as the prescription
of world sheets asks for, and an embedding of the surface onto the points of depth at least `1`
which carries the boundary to depth `1` and fixes what is far from it.

## Main definitions

* `DefectTQFT.FRS.BoundaryCollar X`: collars, with `depth`, `proj`, `push`.

## Main results

* `DefectTQFT.FRS.BoundaryCollar.exists_avoiding`: collars away from a closed set in the interior.
* `DefectTQFT.FRS.BoundaryCollar.isCollar`: the depth and the projection form a collar.
* `DefectTQFT.FRS.BoundaryCollar.range_push`: the image of the push.
-/

open Set Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A collar of the whole boundary of a surface. -/
structure BoundaryCollar (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] where
  /-- The bottom. -/
  base : BordismB.ClosedOrientedManifold 1
  /-- The collar. -/
  map : EuclideanHalfSpace 1 × base.carrier → X
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ map
  injective : Function.Injective map
  boundary_eq : (𝓡∂ 2).boundary X = map '' {p | halfLineCoord p.1 = 0}

namespace BoundaryCollar

/-- **Collars avoiding a closed set of interior points exist.** -/
theorem exists_avoiding [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]
    (o : Manifold.Orientation (𝓡∂ 2) X) {K : Set X} (hK : IsClosed K)
    (hKi : K ⊆ (𝓡∂ 2).interior X) :
    ∃ c : BoundaryCollar X, ∀ p, c.map p ∉ K := by
  obtain ⟨M, c, hc, hinj, -, hbd⟩ := BordismB.exists_collar_of_compact o
  have h0 : ∀ m, ((halfLineMk 0, m) : EuclideanHalfSpace 1 × M.carrier) ∈ c ⁻¹' Kᶜ := fun m hm => by
    have hb : c (halfLineMk 0, m) ∈ (𝓡∂ 2).boundary X :=
      hbd ▸ mem_image_of_mem c (show halfLineCoord (halfLineMk 0) = 0 by simp)
    rw [← (𝓡∂ 2).compl_interior] at hb
    exact hb (hKi hm)
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (halfLineMk 0 : EuclideanHalfSpace 1)))
    (isCompact_univ (X := M.carrier)) (hK.isOpen_compl.preimage hc.contMDiff.continuous) (by
      rintro ⟨t, m⟩ ⟨ht, -⟩
      obtain rfl : t = halfLineMk 0 := ht
      exact h0 m)
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hu0 rfl)
  set κ : ℝ → ℝ := fun t => ε / 2 * Real.arctan t with hκ
  have hκs : ContDiff ℝ ∞ κ := contDiff_const.mul Real.contDiff_arctan
  have hκd : ∀ t, 0 < deriv κ t := fun t => by
    rw [hκ, deriv_const_mul_field, Real.deriv_arctan]
    positivity
  have hκ0 : κ 0 = 0 := by simp [hκ]
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hcoord : ∀ t : EuclideanHalfSpace 1,
      halfLineCoord (halfLineMap κ t) = κ (halfLineCoord t) := fun t =>
    halfLineCoord_map (hκ0 ▸ hκm.monotone (halfLineCoord_nonneg t))
  refine ⟨⟨M, c ∘ Prod.map (halfLineMap κ) id, fun p => IsLocalDiffeomorphAt.comp _ _
      (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκs hκd hκ0).prodMap
        (Diffeomorph.refl (𝓡 1) M.carrier ∞).isLocalDiffeomorph) p) (hc _),
      hinj.comp (injective_prodMap_halfLineMap hκm hκ0), ?_⟩,
    fun p => huv ⟨hεu _ ?_, hv (mem_univ _)⟩⟩
  · rw [hbd, image_comp]
    refine congrArg (c '' ·) (Subset.antisymm (fun p hp => ?_) ?_)
    · have hp0 : halfLineCoord p.1 = 0 := hp
      refine ⟨p, hp0, Prod.ext (halfLine_ext ?_) rfl⟩
      rw [Prod.map_fst, hcoord, hp0, hκ0]
    · rintro _ ⟨p, hp, rfl⟩
      show halfLineCoord (halfLineMap κ p.1) = 0
      rw [hcoord, show halfLineCoord p.1 = 0 from hp, hκ0]
  · rw [Prod.map_fst, hcoord]
    calc ε / 2 * Real.arctan (halfLineCoord p.1) < ε / 2 * 2 := by
          gcongr
          linarith [Real.arctan_lt_pi_div_two (halfLineCoord p.1), Real.pi_lt_four]
      _ = ε := by ring

variable (c : BoundaryCollar X)

/-- The point of depth `t` over the point `m` of the bottom. -/
def point (t : ℝ) (m : c.base.carrier) : X := c.map (halfLineMk t, m)

/-- The depth at the collar parameter, less `3`. -/
def depthProfile (t : ℝ) : ℝ := (t - 3) * (1 - Real.smoothTransition (t - 2))

/-- The depth of the collar. -/
def depth : X → ℝ := fun x => 3 + collarFun c.map depthProfile x

open Classical in
/-- The projection of the collar; the identity outside it. -/
def proj (x : X) : X :=
  if h : ∃ p, c.map p = x then c.point 0 h.choose.2 else x

/-- The shift of the collar parameter. -/
def shift : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  (exists_diffeomorph_shift_eq_id zero_lt_one).choose

theorem strictMono_shift : StrictMono (shift : ℝ → ℝ) :=
  (exists_diffeomorph_shift_eq_id zero_lt_one).choose_spec.1

theorem shift_of_le {t : ℝ} (ht : t ≤ 1) : shift t = t + 1 :=
  (exists_diffeomorph_shift_eq_id zero_lt_one).choose_spec.2.1 t ht

theorem shift_of_ge {t : ℝ} (ht : 3 ≤ t) : shift t = t :=
  (exists_diffeomorph_shift_eq_id zero_lt_one).choose_spec.2.2 t (by linarith)

theorem one_le_shift {t : ℝ} (ht : 0 ≤ t) : 1 ≤ shift t :=
  ((shift_of_le zero_le_one).trans (zero_add 1)).ge.trans (strictMono_shift.monotone ht)

/-- The embedding onto the points of depth at least `1`. -/
def push : X → X := collarTwist c.map shift

theorem depth_map (p : EuclideanHalfSpace 1 × c.base.carrier) :
    c.depth (c.map p) = 3 + depthProfile (halfLineCoord p.1) :=
  congrArg (3 + ·) (collarFun_apply c.injective _ p)

theorem depth_of_notMem_range {x : X} (hx : x ∉ range c.map) : c.depth x = 3 := by
  rw [depth, collarFun_of_notMem_range hx, add_zero]

theorem depth_point {t : ℝ} (ht : 0 ≤ t) (h2 : t ≤ 2) (m : c.base.carrier) :
    c.depth (c.point t m) = t := by
  rw [point, depth_map, depthProfile, halfLineCoord_mk_of_nonneg ht,
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem two_le_three_add_depthProfile {t : ℝ} (ht : 2 ≤ t) : 2 ≤ 3 + depthProfile t := by
  rcases le_total t 3 with h | h
  · have h1 := Real.smoothTransition.nonneg (t - 2)
    have h2 : 0 ≤ (3 - t) * Real.smoothTransition (t - 2) := mul_nonneg (by linarith) h1
    unfold depthProfile
    nlinarith
  · rw [depthProfile, Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

theorem lt_depth_map {p : EuclideanHalfSpace 1 × c.base.carrier} {a : ℝ} (ha : a < 2)
    (hp : a < halfLineCoord p.1) : a < c.depth (c.map p) := by
  rcases le_total (halfLineCoord p.1) 2 with h | h
  · rwa [← show c.point (halfLineCoord p.1) p.2 = c.map p from
      congrArg c.map (Prod.ext (halfLineMk_coord _) rfl), c.depth_point (halfLineCoord_nonneg _) h]
  · rw [depth_map]
    exact ha.trans_le (two_le_three_add_depthProfile h)

/-- The points of small depth are those of the collar. -/
theorem exists_point_eq {x : X} {a : ℝ} (ha : a < 2) (hx : c.depth x ≤ a) :
    ∃ t ∈ Icc 0 a, ∃ m, c.point t m = x := by
  by_cases h : x ∈ range c.map
  · obtain ⟨p, rfl⟩ := h
    refine ⟨_, ⟨halfLineCoord_nonneg p.1, not_lt.1 fun h => ?_⟩, p.2,
      congrArg c.map (Prod.ext (halfLineMk_coord _) rfl)⟩
    exact absurd hx (not_le.2 (c.lt_depth_map ha h))
  · rw [c.depth_of_notMem_range h] at hx
    linarith

theorem mem_boundary_iff {x : X} : x ∈ (𝓡∂ 2).boundary X ↔ ∃ m, c.point 0 m = x := by
  rw [c.boundary_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, congrArg c.map (Prod.ext (halfLine_ext (by simpa using hp.symm)) rfl)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨(halfLineMk 0, m), by simp, rfl⟩

theorem proj_map (p : EuclideanHalfSpace 1 × c.base.carrier) :
    c.proj (c.map p) = c.point 0 p.2 := by
  have h : ∃ q, c.map q = c.map p := ⟨p, rfl⟩
  rw [proj, dif_pos h, c.injective h.choose_spec]

theorem proj_point (t : ℝ) (m : c.base.carrier) : c.proj (c.point t m) = c.point 0 m :=
  c.proj_map _

theorem point_injective {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {m n : c.base.carrier}
    (h : c.point s m = c.point t n) : s = t ∧ m = n := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (c.injective h)
  exact ⟨by simpa [hs, ht] using congrArg halfLineCoord h1, h2⟩

theorem push_point {t : ℝ} (ht : 0 ≤ t) (m : c.base.carrier) :
    c.push (c.point t m) = c.point (shift t) m := by
  rw [push, point, collarTwist_apply c.injective, halfLineMap_mk _ ht]
  rfl

theorem push_point_of_le {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (m : c.base.carrier) :
    c.push (c.point t m) = c.point (t + 1) m := by
  rw [c.push_point ht, shift_of_le h1]

theorem push_eq_self {x : X} (h : ∀ p, halfLineCoord p.1 ≤ 4 → c.map p ≠ x) : c.push x = x :=
  collarTwist_of_notMem_image c.injective (R := 4) (fun _ ht => shift_of_ge (by linarith))
    fun ⟨p, hp, he⟩ => h p hp he

theorem injective_push : Function.Injective c.push :=
  injective_collarTwist c.injective (fun _ ht => zero_le_one.trans (one_le_shift ht))
    (strictMono_shift.injective.injOn)

theorem range_push : range c.push = {x | 1 ≤ c.depth x} := by
  rw [push, range_collarTwist_of_strictMono c.injective shift strictMono_shift
    (zero_le_one.trans (one_le_shift le_rfl)), shift_of_le zero_le_one, zero_add]
  ext x
  simp only [mem_compl_iff, mem_image, mem_ofPred_eq, not_exists, not_and]
  constructor
  · intro h
    by_contra hx
    obtain ⟨t, ht, m, rfl⟩ := c.exists_point_eq one_lt_two (not_le.1 hx).le
    rw [c.depth_point ht.1 (ht.2.trans one_le_two), not_le] at hx
    exact h (halfLineMk t, m) (by simpa [ht.1] using hx) rfl
  · rintro h p hp rfl
    rw [depth_map, depthProfile, Real.smoothTransition.zero_of_nonpos (by linarith)] at h
    linarith

theorem push_boundary {x : X} (hx : x ∈ (𝓡∂ 2).boundary X) :
    c.depth (c.push x) = 1 ∧ c.proj (c.push x) = x := by
  obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hx
  rw [c.push_point_of_le le_rfl zero_le_one, zero_add]
  exact ⟨c.depth_point zero_le_one one_le_two m, c.proj_point 1 m⟩

theorem one_lt_depth_push {x : X} (hx : x ∉ (𝓡∂ 2).boundary X) : 1 < c.depth (c.push x) := by
  refine (show 1 ≤ c.depth (c.push x) from c.range_push.le (mem_range_self x)).lt_of_ne fun h => ?_
  obtain ⟨t, ht, m, he⟩ := c.exists_point_eq one_lt_two h.ge
  rw [← he, c.depth_point ht.1 (ht.2.trans one_le_two)] at h
  have hb : c.push (c.point 0 m) = c.push x := by
    rw [c.push_point_of_le le_rfl zero_le_one, ← he, ← h, zero_add]
  exact hx (c.injective_push hb ▸ c.mem_boundary_iff.2 ⟨m, rfl⟩)

section smooth

variable [T2Space X]

omit [T2Space X] in
theorem contDiff_depthProfile : ContDiff ℝ ∞ depthProfile :=
  (contDiff_id.sub contDiff_const).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem contMDiff_depth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c.depth :=
  (contDiff_const.add contDiff_id).contMDiff.comp (contMDiff_collarFun c.isLocalDiffeomorph
    c.injective contDiff_depthProfile (R := 3) fun t ht => by
      rw [depthProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero])

theorem contMDiff_push : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ c.push :=
  contMDiff_collarTwist c.isLocalDiffeomorph c.injective shift.contMDiff.contDiff
    (fun _ ht => zero_le_one.trans (one_le_shift ht)) (R := 3) fun _ ht => shift_of_ge ht

theorem isLocalDiffeomorphAt_push {x : X} (hx : x ∉ (𝓡∂ 2).boundary X) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ c.push x :=
  isLocalDiffeomorphAt_collarTwist_of_notMem_zero c.isLocalDiffeomorph c.injective shift
    strictMono_shift (zero_le_one.trans (one_le_shift le_rfl)) (R := 3)
    (fun _ ht => shift_of_ge ht) (c.boundary_eq ▸ hx)

omit [T2Space X] in
/-- Near a point of the collar the projection is smooth. -/
theorem contMDiffAt_proj (p : EuclideanHalfSpace 1 × c.base.carrier) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ c.proj (c.map p) := by
  have hp := c.isLocalDiffeomorph p
  have h0 : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun q : EuclideanHalfSpace 1 × c.base.carrier =>
        ((halfLineMk 0 : EuclideanHalfSpace 1), q.2)) :=
    contMDiff_const.prodMk contMDiff_snd
  refine (((c.isLocalDiffeomorph.contMDiff.comp h0).contMDiffAt).comp
    (c.map p) hp.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source] with y hy
  conv_lhs => rw [← hp.localInverse_right_inv hy, c.proj_map]
  rfl

/-- The depth and the projection form a collar. -/
theorem isCollar : IsCollar c.depth c.proj := by
  have hdef : IsBoundaryDefining c.depth := by
    refine ⟨c.contMDiff_depth, fun x => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x hx h => ?_⟩
    · by_contra hx
      obtain ⟨t, ht, m, rfl⟩ := c.exists_point_eq two_pos (not_le.1 hx).le
      exact hx ((c.depth_point ht.1 (ht.2.trans two_pos.le) m).ge.trans' ht.1)
    · obtain ⟨t, ht, m, rfl⟩ := c.exists_point_eq two_pos h.le
      exact c.mem_boundary_iff.2 ⟨m, by rw [le_antisymm ht.2 ht.1]⟩
    · obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 h
      exact c.depth_point le_rfl two_pos.le m
    · obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hx
      have h1 := ((c.contMDiff_depth.mdifferentiableAt (by simp)
        (x := c.point 0 m)).hasMFDerivAt.comp (halfLineMk 0, m)
        ((c.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
          (x := ((halfLineMk 0, m) : EuclideanHalfSpace 1 × c.base.carrier))).hasMFDerivAt)
        ).comp_hasMFDerivWithinAt 0
        (hasMFDerivWithinAt_halfLineMk_prod (I := 𝓡 1) (le_refl (0 : ℝ)) m)
      have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
          ((c.depth ∘ c.map) ∘ fun t => (halfLineMk t, m)) (Icc 0 1) 0
            (ContinuousLinearMap.id ℝ ℝ) :=
        (hasMFDerivWithinAt_id (Icc (0 : ℝ) 1) 0).congr_mono
          (fun t ht => (c.depth_point ht.1 (ht.2.trans one_le_two) m))
          (c.depth_point le_rfl two_pos.le m) Subset.rfl
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) 0 :=
        uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
          (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))
      have h3 := congrArg (fun L => L (1 : ℝ)) (hu.eq h2 (h1.mono Icc_subset_Ici_self))
      refine one_ne_zero (α := ℝ) (h3.trans ?_)
      set v := ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) 1
      exact congrArg (fun L : TangentSpace (𝓡∂ 2) (c.point 0 m) →L[ℝ] TangentSpace 𝓘(ℝ, ℝ)
        (c.depth (c.point 0 m)) => L (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c.map
          (halfLineMk 0, m) v)) h
  refine ⟨hdef, fun x hx => ?_, fun x hx => ?_, fun x hx v hd hπ => ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, -, m, rfl⟩ := c.exists_point_eq one_lt_two hx
    exact c.contMDiffAt_proj _
  · obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hx
    exact c.proj_point 0 m
  · obtain ⟨t, ht, m, rfl⟩ := c.exists_point_eq one_lt_two hx
    set p : EuclideanHalfSpace 1 × c.base.carrier := (halfLineMk t, m) with hp
    set p₀ : EuclideanHalfSpace 1 × c.base.carrier := (halfLineMk 0, m)
    obtain ⟨⟨a, b⟩, rfl⟩ := ((c.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
      (by simp)).surjective v
    have hc := fun q => (c.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
      (x := q)).hasMFDerivAt
    -- the depth is the collar parameter
    have hev : c.depth ∘ c.map =ᶠ[𝓝 p] fun q => halfLineCoord q.1 := by
      filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds (show halfLineCoord p.1 < 2 by
          rw [hp, halfLineCoord_mk_of_nonneg ht.1]; linarith [ht.2])] with q hq
      rw [Function.comp_apply, depth_map, depthProfile,
        Real.smoothTransition.zero_of_nonpos (by linarith [show halfLineCoord q.1 < 2 from hq])]
      ring
    have e1 := (((c.contMDiff_depth.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hc p)).congr_of_eventuallyEq hev.symm).mfderiv.symm.trans
      ((contMDiff_halfLineCoord.mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt.comp p
        (hasMFDerivAt_fst p)).mfderiv
    have ha : a = 0 := by
      have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p.1 a = 0 :=
        (congrArg (fun L => L ((a, b) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
          e1).symm.trans hd
      have h4 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p.1
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
          |>.hasMFDerivAt).comp p.1 (𝓡∂ 1).hasMFDerivAt
      rw [h4.mfderiv] at h1
      ext i
      rw [Subsingleton.elim i 0]
      exact h1
    subst ha
    -- the projection is the projection to the bottom
    have hev' : c.proj ∘ c.map = fun q => c.map (halfLineMk 0, q.2) := funext c.proj_map
    have e2 := ((c.contMDiffAt_proj p).mdifferentiableAt (by simp)).hasMFDerivAt.comp p (hc p)
    rw [hev'] at e2
    have e3 := (hc p₀).comp p
      ((hasMFDerivAt_const (I := (𝓡∂ 1).prod (𝓡 1)) (I' := 𝓡∂ 1)
        (halfLineMk 0 : EuclideanHalfSpace 1) p).prodMk (hasMFDerivAt_snd p))
    have h2 := (congrArg (fun L => L ((0, b) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (e2.mfderiv.symm.trans e3.mfderiv)).symm.trans hπ
    have h3 := ((c.isLocalDiffeomorph p₀).mfderivToContinuousLinearEquiv
      (by simp)).map_eq_zero_iff.1 h2
    rw [show b = 0 from congrArg Prod.snd h3]
    exact map_zero _
  · intro x hx
    obtain ⟨t, ht, m, rfl⟩ := c.exists_point_eq one_lt_two (show c.depth x ≤ 1 from hx)
    refine ⟨c.mem_boundary_iff.2 ⟨m, (c.proj_point t m).symm⟩, ?_⟩
    show c.depth (c.point t m) ∈ Icc (0 : ℝ) 1
    rwa [c.depth_point ht.1 (ht.2.trans one_le_two) m]
  · intro x hx y hy h
    obtain ⟨t, ht, m, rfl⟩ := c.exists_point_eq one_lt_two (show c.depth x ≤ 1 from hx)
    obtain ⟨s, hs, n, rfl⟩ := c.exists_point_eq one_lt_two (show c.depth y ≤ 1 from hy)
    simp only [c.proj_point, c.depth_point ht.1 (ht.2.trans one_le_two),
      c.depth_point hs.1 (hs.2.trans one_le_two), Prod.mk.injEq] at h
    rw [h.2, (c.point_injective le_rfl le_rfl h.1).2]
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hy
    exact ⟨c.point t m, (c.depth_point ht.1 (ht.2.trans one_le_two) m).trans_le ht.2,
      Prod.ext (c.proj_point t m) (c.depth_point ht.1 (ht.2.trans one_le_two) m)⟩

end smooth

end BoundaryCollar

end DefectTQFT.FRS

end
