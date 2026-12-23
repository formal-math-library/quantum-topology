/-
One half of the collar of the target of a fold, in a glued carrier.
-/
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Sides
import Canon.Lemmas.BordismPresentation.Model.FoldExists.TopSlab
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# One half of the collar of the target

A carrier of a fold is a manifold with maps of the three pieces which agree exactly along the
gluing maps.  In such a carrier each of the two halves of the target has a collar: over the
middle piece the slab at the end of the segment, over the two ends the slabs of the squares.

## Main definitions

* `BordismPresentation.Fold.IsCarrier S kIn kCore kOut`: the three maps of the pieces present
  their target as the gluing of the pieces.
* `BordismPresentation.Fold.IsTopSide S slab e g`: the data of a half of the upper edges.
* `BordismPresentation.Fold.topMap`: the collar of this half.

## Main results

* `topMap_inCollar`, `topMap_outCollar`, `topMap_of_notMem`: its values in the three pieces.
* `topMap_eq_topMap`: when two values of such collars agree.
* `isLocalDiffeomorphAt_topMap`: it is a local diffeomorphism away from the outgoing end.
-/

open Set Filter Topology Function BordismB
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The collar of the source is outside the U-turn of radius `1/4`. -/
theorem quarter_le_bendRadius_endSource
    (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) :
    1 / 4 ≤ bendRadius (squarePos (endSource M p)) := by
  by_contra! h
  have h₁ := five_eighths_lt_of_bendRadius_lt h
  have h₂ : (squarePos (endSource M p)).1 < 1 / 8 := range_endSource_subset M (mem_range_self p)
  linarith

variable (S : BordismB M N) {W : Type}

/-- The maps of the three pieces present `W` as the gluing of the pieces: local diffeomorphisms,
injective, agreeing exactly along the gluing maps on the bands. -/
structure IsCarrier [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W]
    (kIn : foldInEnd M → W) (kCore : foldCore S → W) (kOut : foldOutEnd N → W) : Prop where
  isLocalDiffeomorph_in :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ kIn
  isLocalDiffeomorph_core :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ kCore
  isLocalDiffeomorph_out :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ kOut
  injective_in : Injective kIn
  injective_core : Injective kCore
  injective_out : Injective kOut
  in_eq_core_iff : ∀ a b, kIn a = kCore b ↔ squarePos a.1 ∈ bendBand ∧ inShift S a.1 = b.1
  out_eq_core_iff : ∀ a b, kOut a = kCore b ↔ squarePos a.1 ∈ bendBand ∧ outShift S a.1 = b.1
  in_ne_out : ∀ a c, kIn a ≠ kOut c

/-- The data of one half of the target: the slab at one end of the middle piece and the
parametrisations of the halves of the upper edges of the two squares which go to it. -/
structure IsTopSide (slab : EuclideanHalfSpace 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier)
    (e : EuclideanHalfSpace 1 × M.carrier → (BordismB.cylinder M).carrier)
    (g : EuclideanHalfSpace 1 × N.carrier → (BordismB.cylinder N).carrier) : Prop where
  isLocalDiffeomorph_slab :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ slab
  injective_slab : Injective slab
  slab_snd : ∀ p, (slab p).2 = p.2
  isLocalDiffeomorph_e : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ e
  injective_e : Injective e
  injective_g : Injective g
  bendRadius_e : ∀ t q, bendRadius (squarePos (endTop M (t, e q))) =
    1 / 2 - collarProfile (halfLineCoord q.1)
  bendRadius_g : ∀ t q, bendRadius (squarePos (endTop N (t, g q))) =
    Real.arctan (halfLineCoord q.1) / Real.pi
  inShift_e : ∀ t q, inShift S (endTop M (t, e q)) = slab (t, S.inCollar q)
  outShift_g : ∀ t q, 0 < halfLineCoord q.1 →
    outShift S (endTop N (t, g q)) = slab (t, S.outCollar q)

variable {S}

/-- The part of the upper edge near an end of `M` lies in the piece over `M`. -/
theorem mem_foldInEnd_of_collarProfile_lt
    {slab : EuclideanHalfSpace 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier}
    {e : EuclideanHalfSpace 1 × M.carrier → (BordismB.cylinder M).carrier}
    {g : EuclideanHalfSpace 1 × N.carrier → (BordismB.cylinder N).carrier}
    (hs : IsTopSide S slab e g) (t : EuclideanHalfSpace 1)
    {q : EuclideanHalfSpace 1 × M.carrier} (hq : collarProfile (halfLineCoord q.1) < 7 / 16) :
    endTop M (t, e q) ∈ foldInEnd M := by
  show 1 / 16 < bendRadius (squarePos (endTop M (t, e q)))
  rw [hs.bendRadius_e]
  linarith

/-- The part of the upper edge near the middle lies in the piece over `N`. -/
theorem mem_foldOutEnd_of_arctan_lt
    {slab : EuclideanHalfSpace 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier}
    {e : EuclideanHalfSpace 1 × M.carrier → (BordismB.cylinder M).carrier}
    {g : EuclideanHalfSpace 1 × N.carrier → (BordismB.cylinder N).carrier}
    (hs : IsTopSide S slab e g) (t : EuclideanHalfSpace 1)
    {q : EuclideanHalfSpace 1 × N.carrier} (hq : Real.arctan (halfLineCoord q.1) < Real.pi / 4) :
    endTop N (t, g q) ∈ foldOutEnd N := by
  show bendRadius (squarePos (endTop N (t, g q))) < 1 / 4
  rw [hs.bendRadius_g, div_lt_iff₀ Real.pi_pos]
  linarith

/-- A point of the incoming collar beyond its cap is outside both caps. -/
theorem notMem_caps_inCollar {q : EuclideanHalfSpace 1 × M.carrier}
    (hq : 1 / 4 < collarProfile (halfLineCoord q.1)) :
    S.inCollar q ∉ inCap S ∪ outCap S := by
  rintro (⟨q', hq', he⟩ | ⟨q', -, he⟩)
  · obtain rfl := S.injective_inCollar he
    exact absurd hq' (not_le.2 hq)
  · exact disjoint_left.1 S.disjoint_range (mem_range_self q) (he ▸ mem_range_self q')

/-- A point of the outgoing collar beyond its cap is outside both caps. -/
theorem notMem_caps_outCollar {q : EuclideanHalfSpace 1 × N.carrier}
    (hq : Real.pi / 16 < Real.arctan (halfLineCoord q.1)) :
    S.outCollar q ∉ inCap S ∪ outCap S := by
  rintro (⟨q', -, he⟩ | ⟨q', hq', he⟩)
  · exact disjoint_left.1 S.disjoint_range (mem_range_self q') (he.symm ▸ mem_range_self q)
  · obtain rfl := S.injective_outCollar he
    exact absurd hq' (not_le.2 hq)

/-- The two caps are disjoint. -/
theorem notMem_inCap_of_mem_outCap {p : S.carrier} (hp : p ∈ outCap S) : p ∉ inCap S := by
  rintro ⟨q, -, rfl⟩
  obtain ⟨q', -, he⟩ := hp
  exact disjoint_left.1 S.disjoint_range (mem_range_self q) (he ▸ mem_range_self q')

section TopMap

variable {slab : EuclideanHalfSpace 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier}
  {e : EuclideanHalfSpace 1 × M.carrier → (BordismB.cylinder M).carrier}
  {g : EuclideanHalfSpace 1 × N.carrier → (BordismB.cylinder N).carrier}
  (kIn : foldInEnd M → W) (kCore : foldCore S → W) (kOut : foldOutEnd N → W)

open Classical in
/-- The collar of one half of the target. -/
def topMap (hs : IsTopSide S slab e g) (p : EuclideanHalfSpace 1 × S.carrier) : W :=
  if hi : p.2 ∈ inCap S then
    kIn ⟨endTop M (p.1, e hi.choose), mem_foldInEnd_of_collarProfile_lt hs p.1
      (lt_of_le_of_lt hi.choose_spec.1 (by norm_num))⟩
  else if ho : p.2 ∈ outCap S then
    kOut ⟨endTop N (p.1, g ho.choose), mem_foldOutEnd_of_arctan_lt hs p.1
      (lt_of_le_of_lt ho.choose_spec.1 (by linarith [Real.pi_pos]))⟩
  else kCore ⟨slab p, fun h => (Or.elim (hs.slab_snd p ▸ h) hi ho)⟩

variable {kIn kCore kOut}

/-- Outside the caps the half collar is the slab of the middle piece. -/
theorem topMap_of_notMem (hs : IsTopSide S slab e g) {p : EuclideanHalfSpace 1 × S.carrier}
    (hp : p.2 ∉ inCap S ∪ outCap S) :
    topMap kIn kCore kOut hs p = kCore ⟨slab p, fun h => hp (hs.slab_snd p ▸ h)⟩ := by
  rw [topMap, dif_neg fun h => hp (Or.inl h), dif_neg fun h => hp (Or.inr h)]

variable [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W]

/-- Near the incoming end the half collar is the slab of the square over `M`. -/
theorem topMap_inCollar (hk : IsCarrier S kIn kCore kOut) (hs : IsTopSide S slab e g)
    (t : EuclideanHalfSpace 1) {q : EuclideanHalfSpace 1 × M.carrier}
    (hq : collarProfile (halfLineCoord q.1) < 7 / 16) :
    topMap kIn kCore kOut hs (t, S.inCollar q) =
      kIn ⟨endTop M (t, e q), mem_foldInEnd_of_collarProfile_lt hs t hq⟩ := by
  by_cases hi : S.inCollar q ∈ inCap S
  · rw [topMap, dif_pos hi]
    exact congrArg kIn (Subtype.ext (congrArg (fun z => endTop M (t, e z))
      (S.injective_inCollar hi.choose_spec.2)))
  · have hq' : 1 / 4 < collarProfile (halfLineCoord q.1) :=
      not_le.1 fun h => hi ⟨q, h, rfl⟩
    rw [topMap_of_notMem hs (p := (t, S.inCollar q)) (notMem_caps_inCollar hq')]
    symm
    rw [hk.in_eq_core_iff]
    refine ⟨?_, hs.inShift_e t q⟩
    show bendRadius (squarePos (endTop M (t, e q))) ∈ Ioo (1 / 16 : ℝ) (1 / 4)
    rw [hs.bendRadius_e]
    constructor <;> linarith

/-- Near the outgoing end the half collar is the slab of the square over `N`. -/
theorem topMap_outCollar (hk : IsCarrier S kIn kCore kOut) (hs : IsTopSide S slab e g)
    (t : EuclideanHalfSpace 1) {q : EuclideanHalfSpace 1 × N.carrier}
    (hq : Real.arctan (halfLineCoord q.1) < Real.pi / 4) :
    topMap kIn kCore kOut hs (t, S.outCollar q) =
      kOut ⟨endTop N (t, g q), mem_foldOutEnd_of_arctan_lt hs t hq⟩ := by
  by_cases ho : S.outCollar q ∈ outCap S
  · rw [topMap, dif_neg (notMem_inCap_of_mem_outCap ho), dif_pos ho]
    exact congrArg kOut (Subtype.ext (congrArg (fun z => endTop N (t, g z))
      (S.injective_outCollar ho.choose_spec.2)))
  · have hq' : Real.pi / 16 < Real.arctan (halfLineCoord q.1) :=
      not_le.1 fun h => ho ⟨q, h, rfl⟩
    rw [topMap_of_notMem hs (p := (t, S.outCollar q)) (notMem_caps_outCollar hq')]
    have hpos : 0 < halfLineCoord q.1 := by
      refine lt_of_le_of_ne (Manifold.halfLineCoord_nonneg q.1) fun h => ?_
      rw [← h, Real.arctan_zero] at hq'
      linarith [Real.pi_pos]
    symm
    rw [hk.out_eq_core_iff]
    refine ⟨?_, hs.outShift_g t q hpos⟩
    show bendRadius (squarePos (endTop N (t, g q))) ∈ Ioo (1 / 16 : ℝ) (1 / 4)
    rw [hs.bendRadius_g]
    constructor
    · rw [lt_div_iff₀ Real.pi_pos]; linarith
    · rw [div_lt_iff₀ Real.pi_pos]; linarith

/-- Two values of half collars agree only in one piece. -/
theorem topMap_eq_topMap (hk : IsCarrier S kIn kCore kOut)
    {slab' : EuclideanHalfSpace 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier}
    {e' : EuclideanHalfSpace 1 × M.carrier → (BordismB.cylinder M).carrier}
    {g' : EuclideanHalfSpace 1 × N.carrier → (BordismB.cylinder N).carrier}
    (hs : IsTopSide S slab e g) (hs' : IsTopSide S slab' e' g')
    {p p' : EuclideanHalfSpace 1 × S.carrier}
    (h : topMap kIn kCore kOut hs p = topMap kIn kCore kOut hs' p') :
    p.1 = p'.1 ∧ (∃ q q', p.2 = S.inCollar q ∧ p'.2 = S.inCollar q' ∧ e q = e' q') ∨
      p.1 = p'.1 ∧ (∃ q q', p.2 = S.outCollar q ∧ p'.2 = S.outCollar q' ∧ g q = g' q') ∨
      slab p = slab' p' := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', x'⟩ := p'
  have hT := injective_endTop M
  have hT' := injective_endTop N
  rcases em (x ∈ inCap S ∪ outCap S) with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | hx <;>
    rcases em (x' ∈ inCap S ∪ outCap S) with (⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩) | hx'
  · rw [topMap_inCollar hk hs t (lt_of_le_of_lt hq (by norm_num)),
      topMap_inCollar hk hs' t' (lt_of_le_of_lt hq' (by norm_num))] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hT (congrArg Subtype.val (hk.injective_in h)))
    exact Or.inl ⟨h₁, q, q', rfl, rfl, h₂⟩
  · rw [topMap_inCollar hk hs t (lt_of_le_of_lt hq (by norm_num)),
      topMap_outCollar hk hs' t' (lt_of_le_of_lt hq' (by linarith [Real.pi_pos]))] at h
    exact absurd h (hk.in_ne_out _ _)
  · rw [topMap_inCollar hk hs t (lt_of_le_of_lt hq (by norm_num)),
      topMap_of_notMem hs' hx', hk.in_eq_core_iff, hs.inShift_e] at h
    have h' := congrArg Prod.snd h.2
    rw [hs.slab_snd, hs'.slab_snd] at h'
    exact absurd (Or.inl ⟨q, hq, h'⟩) hx'
  · rw [topMap_outCollar hk hs t (lt_of_le_of_lt hq (by linarith [Real.pi_pos])),
      topMap_inCollar hk hs' t' (lt_of_le_of_lt hq' (by norm_num))] at h
    exact absurd h.symm (hk.in_ne_out _ _)
  · rw [topMap_outCollar hk hs t (lt_of_le_of_lt hq (by linarith [Real.pi_pos])),
      topMap_outCollar hk hs' t' (lt_of_le_of_lt hq' (by linarith [Real.pi_pos]))] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hT' (congrArg Subtype.val (hk.injective_out h)))
    exact Or.inr (Or.inl ⟨h₁, q, q', rfl, rfl, h₂⟩)
  · rw [topMap_outCollar hk hs t (lt_of_le_of_lt hq (by linarith [Real.pi_pos])),
      topMap_of_notMem hs' hx', hk.out_eq_core_iff] at h
    have hband : 1 / 16 < bendRadius (squarePos (endTop N (t, g q))) := h.1.1
    rw [hs.bendRadius_g, lt_div_iff₀ Real.pi_pos] at hband
    linarith [show Real.arctan (halfLineCoord q.1) ≤ Real.pi / 16 from hq]
  · rw [topMap_of_notMem hs hx,
      topMap_inCollar hk hs' t' (lt_of_le_of_lt hq' (by norm_num))] at h
    rw [eq_comm, hk.in_eq_core_iff, hs'.inShift_e] at h
    have h' := congrArg Prod.snd h.2
    rw [hs.slab_snd, hs'.slab_snd] at h'
    exact absurd (Or.inl ⟨q', hq', h'⟩) hx
  · rw [topMap_of_notMem hs hx,
      topMap_outCollar hk hs' t' (lt_of_le_of_lt hq' (by linarith [Real.pi_pos]))] at h
    rw [eq_comm, hk.out_eq_core_iff] at h
    have hband : 1 / 16 < bendRadius (squarePos (endTop N (t', g' q'))) := h.1.1
    rw [hs'.bendRadius_g, lt_div_iff₀ Real.pi_pos] at hband
    linarith [show Real.arctan (halfLineCoord q'.1) ≤ Real.pi / 16 from hq']
  · rw [topMap_of_notMem hs hx, topMap_of_notMem hs' hx'] at h
    exact Or.inr (Or.inr (congrArg Subtype.val (hk.injective_core h)))

/-- The half collar is injective. -/
theorem injective_topMap (hk : IsCarrier S kIn kCore kOut) (hs : IsTopSide S slab e g) :
    Injective (topMap kIn kCore kOut hs) := fun p p' h => by
  rcases topMap_eq_topMap hk hs hs h with ⟨h₁, q, q', hp, hp', he⟩ | ⟨h₁, q, q', hp, hp', he⟩ | he
  · exact Prod.ext h₁ (by rw [hp, hp', hs.injective_e he])
  · exact Prod.ext h₁ (by rw [hp, hp', hs.injective_g he])
  · exact hs.injective_slab he

/-- A map on an open set which is a local diffeomorphism is the restriction of a map of the whole
space which is one at the points of the set. -/
theorem exists_extension_of_opens {P : Type} [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) P]
    {U : TopologicalSpace.Opens P} {k : U → W}
    (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ k)
    (u : U) :
    ∃ K : P → W, (∀ a : U, K a = k a) ∧ ∀ a : U,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ K a := by
  refine ⟨Function.extend Subtype.val k fun _ => k u,
    fun a => Subtype.val_injective.extend_apply _ _ a, fun a => ?_⟩
  refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (Manifold.isLocalDiffeomorph_subtype_val U a) (hk a) (Eventually.of_forall fun b => ?_)
  exact Subtype.val_injective.extend_apply _ _ b

/-- Away from the outgoing cap the half collar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_topMap (hk : IsCarrier S kIn kCore kOut)
    (hs : IsTopSide S slab e g) {p : EuclideanHalfSpace 1 × S.carrier} (hp : p.2 ∉ outCap S) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (topMap kIn kCore kOut hs) p := by
  by_cases hi : p.2 ∈ inCap S
  · obtain ⟨t, x⟩ := p
    obtain ⟨q, hq, rfl⟩ := hi
    have hq7 : collarProfile (halfLineCoord q.1) < 7 / 16 := lt_of_le_of_lt hq (by norm_num)
    obtain ⟨K, hK, hKd⟩ := exists_extension_of_opens hk.isLocalDiffeomorph_in
      ⟨endTop M (t, e q), mem_foldInEnd_of_collarProfile_lt hs t hq7⟩
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id S.inCollar) (w := (t, q))
      (j' := K ∘ (endTop M ∘ Prod.map id e))
      (IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t)
        (S.isLocalDiffeomorph_inCollar q)) ?_ ?_
    · refine IsLocalDiffeomorphAt.comp _ W (IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.prodMap
          ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t)
          (hs.isLocalDiffeomorph_e q)) (isLocalDiffeomorph_endTop M _)) ?_
      exact hKd ⟨_, mem_foldInEnd_of_collarProfile_lt hs t hq7⟩
    · have hopen : IsOpen {z : EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × M.carrier) |
          endTop M (z.1, e z.2) ∈ foldInEnd M ∧ halfLineCoord z.2.1 < 3} :=
        ((foldInEnd M).2.preimage ((isLocalDiffeomorph_endTop M).contMDiff.continuous.comp
          (continuous_fst.prodMk
            (hs.isLocalDiffeomorph_e.contMDiff.continuous.comp continuous_snd)))).inter
          (isOpen_lt (Manifold.continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd))
            continuous_const)
      have hmem : halfLineCoord q.1 < 3 := by
        have := (collarProfile_le_quarter_iff (Manifold.halfLineCoord_nonneg q.1)).1 hq
        linarith
      filter_upwards [hopen.mem_nhds ⟨mem_foldInEnd_of_collarProfile_lt hs t hq7, hmem⟩] with z hz
      have hz7 : collarProfile (halfLineCoord z.2.1) < 7 / 16 := by
        have hr : 1 / 16 < bendRadius (squarePos (endTop M (z.1, e z.2))) := hz.1
        rw [hs.bendRadius_e] at hr
        linarith
      exact (topMap_inCollar hk hs z.1 hz7).trans (hK ⟨_, hz.1⟩).symm
  · have hcap : p.2 ∉ inCap S ∪ outCap S := fun h => h.elim hi hp
    have hmem : ∀ {z : EuclideanHalfSpace 1 × S.carrier}, z.2 ∉ inCap S ∪ outCap S →
        slab z ∈ foldCore S := fun {z} hz h => hz (hs.slab_snd z ▸ h)
    obtain ⟨K, hK, hKd⟩ := exists_extension_of_opens hk.isLocalDiffeomorph_core ⟨_, hmem hcap⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (f := K ∘ slab)
      (IsLocalDiffeomorphAt.comp _ W (hs.isLocalDiffeomorph_slab p) (hKd ⟨_, hmem hcap⟩)) ?_
    filter_upwards [(((isClosed_inCap S).union (isClosed_outCap S)).isOpen_compl.preimage
      continuous_snd).mem_nhds hcap] with z hz
    exact (hK ⟨_, hmem hz⟩).trans (topMap_of_notMem hs hz).symm

end TopMap

/-- The left half of the target. -/
theorem isTopSide_left :
    IsTopSide S (highSlab S.carrier) (BordismB.cylinder M).inCollar
      (fun q => seamPoint (-halfLineCoord q.1, q.2)) where
  isLocalDiffeomorph_slab :=
    Manifold.isLocalDiffeomorph_shrunkCollar isLocalDiffeomorph_cylinderOutCollar (by norm_num)
  injective_slab := Manifold.injective_shrunkCollar injective_cylinderOutCollar (by norm_num)
  slab_snd _ := rfl
  isLocalDiffeomorph_e := (BordismB.cylinder M).isLocalDiffeomorph_inCollar
  injective_e := (BordismB.cylinder M).injective_inCollar
  injective_g q q' h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injective_seamPoint h)
    exact Prod.ext (Manifold.halfLine_ext (neg_injective h₁)) h₂
  bendRadius_e := bendRadius_endTop_inCollar
  bendRadius_g t q := by
    rw [bendRadius_endTop_seamPoint, Real.arctan_neg, abs_neg, abs_of_nonneg]
    exact Real.arctan_nonneg.2 (Manifold.halfLineCoord_nonneg q.1)
  inShift_e := inShift_endTop_inCollar S
  outShift_g t q hq := by
    rw [outShift_endTop_seamPoint_of_neg S t (p := (-halfLineCoord q.1, q.2))
      (neg_neg_of_pos hq)]
    simp [Manifold.halfLineMk_coord]

/-- The right half of the target. -/
theorem isTopSide_right :
    IsTopSide S (lowSlab S.carrier) (BordismB.cylinder M).outCollar
      (fun q => seamPoint (halfLineCoord q.1, q.2)) where
  isLocalDiffeomorph_slab :=
    Manifold.isLocalDiffeomorph_shrunkCollar isLocalDiffeomorph_cylinderInCollar (by norm_num)
  injective_slab := Manifold.injective_shrunkCollar injective_cylinderInCollar (by norm_num)
  slab_snd _ := rfl
  isLocalDiffeomorph_e := (BordismB.cylinder M).isLocalDiffeomorph_outCollar
  injective_e := (BordismB.cylinder M).injective_outCollar
  injective_g q q' h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injective_seamPoint h)
    exact Prod.ext (Manifold.halfLine_ext h₁) h₂
  bendRadius_e := bendRadius_endTop_outCollar
  bendRadius_g t q := by
    rw [bendRadius_endTop_seamPoint, abs_of_nonneg]
    exact Real.arctan_nonneg.2 (Manifold.halfLineCoord_nonneg q.1)
  inShift_e := inShift_endTop_outCollar S
  outShift_g t q hq := by
    rw [outShift_endTop_seamPoint_of_pos S t (p := (halfLineCoord q.1, q.2)) hq]
    simp [Manifold.halfLineMk_coord]

end BordismPresentation.Fold
