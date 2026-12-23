/-
The upper factor left by a cobordism embedded along the bottom of another.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnits
import Canon.Lemmas.FiniteTypeFoundations.Topology.HalfSpaceInvariance
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior

/-!
# Splitting off a lower factor

A cobordism `N` embedded in `M` along the bottom and the lower half of the side, with a collar of
its top surface running up the side, is the lower factor of `M`: what is left of `M` is a
cobordism whose composite with `N` is `M`.  The collar makes the seam tame.

## Main definitions and results

* `FiniteTypeFoundations.Cobordism.IsLowerFactor`: the embedding with its collar.
* `FiniteTypeFoundations.Cobordism.IsLowerFactor.exists_upper`: the upper factor.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g h f : ℕ}

/-- `J` embeds `N` in `M` along the bottom and the lower half of the side, and `H` embeds a
collar of its top surface, with the next quarter of the side. -/
structure IsLowerFactor (M : Cobordism g f) (N : Cobordism h f) (J : C(N.carrier, M.carrier))
    (H : C((identity h).carrier, M.carrier)) : Prop where
  /-- The lower factor is embedded. -/
  injective_lower : Function.Injective J
  /-- The collar is embedded. -/
  injective_collar : Function.Injective H
  /-- The collar starts at the top of the lower factor. -/
  collar_bottom : ∀ x, H ((identity h).bottom x) = J (N.top x)
  /-- It meets the lower factor only there. -/
  meet : ∀ u a, H u = J a → ∃ x, u = (identity h).bottom x ∧ a = N.top x
  /-- The bottom goes to the bottom. -/
  bottom : ∀ x, J (N.bottom x) = M.bottom x
  /-- The side goes to the lower half of the side. -/
  side : ∀ q : sideFaces, J (N.side q) = M.side (sideAt q (((q : Space) 2 - 1) / 2))
  /-- The side of the collar goes to the next quarter of the side. -/
  collar_side : ∀ q : sideFaces,
    H ((identity h).side q) = M.side (sideAt q (((q : Space) 2 + 1) / 4))
  /-- Nothing else of the lower factor is on the boundary. -/
  lower_boundary : ∀ a, J a ∈ boundary 3 M.carrier → a ∈ range N.bottom ∪ range N.side
  /-- Nothing else of the collar is on the boundary. -/
  collar_boundary : ∀ u, H u ∈ boundary 3 M.carrier → u ∈ range (identity h).side

namespace IsLowerFactor

variable {M : Cobordism g f} {N : Cobordism h f} {J : C(N.carrier, M.carrier)}
  {H : C((identity h).carrier, M.carrier)} (hJ : IsLowerFactor M N J H)

/-- The open part of the collar. -/
def collarPart (h : ℕ) : Set (identity h).carrier :=
  {u | (u.2 : ℝ) ≠ 1}

theorem isOpen_collarPart (h : ℕ) : IsOpen (collarPart h) :=
  isOpen_ne_fun (continuous_subtype_val.comp continuous_snd) continuous_const

/-- The bottom of the product is below. -/
theorem bottom_mem_collarPart (x : standardSurface h) :
    (identity h).bottom x ∈ collarPart h := by
  show (((productParam h (modelBottom h h x)).2 : Icc (-1 : ℝ) 1) : ℝ) ≠ 1
  rw [productParam_bottom]
  norm_num

/-- The boundary of the product below its top: the bottom and the side. -/
theorem mem_boundary_collarPart {u : (identity h).carrier} (hu : u ∈ collarPart h)
    (hb : u ∈ boundary 3 (identity h).carrier) :
    u ∈ range (identity h).bottom ∪ range (identity h).side := by
  obtain ⟨c, rfl⟩ := (identity h).range_param.ge hb
  rcases modelSurface_cases' c with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · exact absurd (congrArg (fun z : standardSurface h × Icc (-1 : ℝ) 1 => (z.2 : ℝ))
      (productParam_top x)) hu
  · exact Or.inr ⟨y, rfl⟩
  · exact Or.inl ⟨x, rfl⟩

/-- The rim of the bottom surface is on the side. -/
theorem bottom_mem_range_side {K : Cobordism g f} {x : standardSurface f}
    (hx : x ∈ boundary 2 (standardSurface f)) : K.bottom x ∈ range K.side :=
  ⟨⟨!₂[(x : Space) 0, (x : Space) 1, -1], by simpa using (boundary_standardSurface f).subset hx,
    by simp⟩, congrArg K.param (modelBottom_eq_modelSide_iff.2 ⟨by simp, by simp, by simp⟩).symm⟩

/-- The rim of the top surface is on the side. -/
theorem top_mem_range_side {K : Cobordism g f} {x : standardSurface g}
    (hx : x ∈ boundary 2 (standardSurface g)) : K.top x ∈ range K.side :=
  ⟨⟨!₂[(x : Space) 0, (x : Space) 1, 1], by simpa using (boundary_standardSurface g).subset hx,
    by simp⟩, congrArg K.param (modelTop_eq_modelSide_iff.2 ⟨by simp, by simp, by simp⟩).symm⟩

/-- An interior point of the bottom surface is on none of the side. -/
theorem mem_boundary_of_bottom_mem_side {K : Cobordism g f} {x : standardSurface f}
    (hx : K.bottom x ∈ range K.side) : x ∈ boundary 2 (standardSurface f) := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨e0, e1, -⟩ := modelBottom_eq_modelSide_iff.1 (K.isEmbedding_param.injective hy.symm)
  rw [boundary_standardSurface, mem_ofPred_eq, e0, e1]
  exact y.2.1

/-- An interior point of the top surface is on none of the side. -/
theorem mem_boundary_of_top_mem_side {K : Cobordism g f} {x : standardSurface g}
    (hx : K.top x ∈ range K.side) : x ∈ boundary 2 (standardSurface g) := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨e0, e1, -⟩ := modelTop_eq_modelSide_iff.1 (K.isEmbedding_param.injective hy.symm)
  rw [boundary_standardSurface, mem_ofPred_eq, e0, e1]
  exact y.2.1

/-- The part of `M` over the lower factor. -/
def upperSet (J : C(N.carrier, M.carrier)) : Set M.carrier :=
  (J '' (range N.top)ᶜ)ᶜ

theorem mem_upperSet_iff (hinj : Function.Injective J) (a : N.carrier) :
    J a ∈ upperSet J ↔ a ∈ range N.top := by
  simp only [upperSet, mem_compl_iff, hinj.mem_set_image, not_not]

include hJ

/-- The collar with the lower factor is open below the top of the collar. -/
theorem isOpen_union : IsOpen (range J ∪ H '' collarPart h) := by
  have := M.isTopologicalManifold.t2Space
  have := N.compactSpace
  have := (identity h).compactSpace
  let Q : Set M.carrier := range J ∪ range H
  let jA : C(N.carrier, Q) :=
    ⟨fun a => ⟨J a, Or.inl ⟨a, rfl⟩⟩, J.continuous.subtype_mk _⟩
  let jB : C((identity h).carrier, Q) :=
    ⟨fun u => ⟨H u, Or.inr ⟨u, rfl⟩⟩, H.continuous.subtype_mk _⟩
  have hQ : IsSeamGluing N.top (identity h).bottom jA jB :=
    { left := N.isSeamSide_top
      right := (identity h).isSeamSide_bottom
      t2Space := inferInstance
      injective_left := fun a b e => hJ.injective_lower (congrArg Subtype.val e)
      injective_right := fun a b e => hJ.injective_collar (congrArg Subtype.val e)
      range_union := eq_univ_of_forall fun z => z.2.imp (fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩)
        fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩
      glue := fun x => Subtype.ext (hJ.collar_bottom x).symm
      meet := fun a u e => (hJ.meet u a (congrArg Subtype.val e).symm).imp fun _ h => h.symm }
  obtain ⟨hQm, hQb⟩ := hQ.isTopologicalManifold
  let O : Set Q := (jB '' (collarPart h)ᶜ)ᶜ
  have hO : IsOpen O :=
    (hQ.isClosedEmbedding_right.isClosedMap _ (isOpen_collarPart h).isClosed_compl).isOpen_compl
  have hOv : Subtype.val '' O = range J ∪ H '' collarPart h := by
    ext z
    constructor
    · rintro ⟨⟨_, ⟨a, rfl⟩ | ⟨u, rfl⟩⟩, hz, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨u, by_contra fun hu => hz ⟨u, hu, rfl⟩, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨u, hu, rfl⟩)
      · refine ⟨jA a, fun ⟨u, hu, e⟩ => hu ?_, rfl⟩
        obtain ⟨x, rfl, -⟩ := hJ.meet u a (congrArg Subtype.val e)
        exact bottom_mem_collarPart x
      · exact ⟨jB u, fun ⟨u', hu', e⟩ => hu' (hQ.injective_right e ▸ hu), rfl⟩
  have key : IsOpenMap (fun z : O => ((z : Q) : M.carrier)) := by
    refine isOpenMap_of_injective_of_boundary (n := 3)
      (hQm.of_isOpen hO).exists_halfSpace_chart M.isTopologicalManifold.exists_halfSpace_chart
      (continuous_subtype_val.comp continuous_subtype_val)
      (fun y y' e => Subtype.ext (Subtype.ext e)) fun z => ?_
    rw [boundary_subtype_of_isOpen hO, mem_preimage, hQb]
    obtain ⟨⟨w, hw⟩, hz⟩ := z
    rcases hw with ⟨a, rfl⟩ | ⟨u, rfl⟩
    · constructor
      · intro hb
        have ha := hJ.lower_boundary a hb
        refine Or.inl ⟨a, ⟨?_, fun ⟨x, hx, e⟩ => hx ?_⟩, rfl⟩
        · rcases ha with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> exact N.param_mem_boundary _
        · rcases ha with ⟨x', rfl⟩ | ha
          · exact absurd (N.isEmbedding_param.injective e) (modelTop_ne_modelBottom x x')
          · exact mem_boundary_of_top_mem_side (e.symm ▸ ha)
      · rintro (⟨a', ⟨hb, hn⟩, e⟩ | ⟨u, ⟨hb, hn⟩, e⟩)
        · obtain rfl : a' = a := hJ.injective_lower (congrArg Subtype.val e)
          obtain ⟨c, rfl⟩ := N.range_param.ge hb
          rcases modelSurface_cases' c with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
          · obtain ⟨y, hy⟩ := top_mem_range_side (K := N) (x := x)
              (by_contra fun hx => hn ⟨x, hx, rfl⟩)
            show J (N.top x) ∈ _
            rw [← hy, hJ.side]
            exact M.param_mem_boundary _
          · show J (N.side y) ∈ _
            rw [hJ.side]
            exact M.param_mem_boundary _
          · show J (N.bottom x) ∈ _
            rw [hJ.bottom]
            exact M.param_mem_boundary _
        · obtain ⟨x, rfl, rfl⟩ := hJ.meet u a (congrArg Subtype.val e)
          obtain ⟨y, hy⟩ := bottom_mem_range_side (K := identity h) (x := x)
            (by_contra fun hx => hn ⟨x, hx, rfl⟩)
          show J (N.top x) ∈ _
          rw [← hJ.collar_bottom, ← hy, hJ.collar_side]
          exact M.param_mem_boundary _
    · have hu : u ∈ collarPart h := by_contra fun hu => hz ⟨u, hu, rfl⟩
      constructor
      · intro hb
        obtain ⟨y, rfl⟩ := hJ.collar_boundary u hb
        exact Or.inr ⟨_, ⟨(identity h).param_mem_boundary _, fun ⟨x, hx, e⟩ =>
          hx (mem_boundary_of_bottom_mem_side (K := identity h) ⟨y, e.symm⟩)⟩, rfl⟩
      · rintro (⟨a, ⟨hb, hn⟩, e⟩ | ⟨u', ⟨hb, hn⟩, e⟩)
        · obtain ⟨x, rfl, rfl⟩ := hJ.meet u a (congrArg Subtype.val e).symm
          obtain ⟨y, hy⟩ := top_mem_range_side (K := N) (x := x)
            (by_contra fun hx => hn ⟨x, hx, rfl⟩)
          show H ((identity h).bottom x) ∈ _
          rw [hJ.collar_bottom, ← hy, hJ.side]
          exact M.param_mem_boundary _
        · obtain rfl : u' = u := hJ.injective_collar (congrArg Subtype.val e)
          rcases mem_boundary_collarPart hu hb with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · obtain ⟨y, hy⟩ := bottom_mem_range_side (K := identity h) (x := x)
              (by_contra fun hx => hn ⟨x, hx, rfl⟩)
            show H ((identity h).bottom x) ∈ _
            rw [← hy, hJ.collar_side]
            exact M.param_mem_boundary _
          · show H ((identity h).side y) ∈ _
            rw [hJ.collar_side]
            exact M.param_mem_boundary _
  have := key univ isOpen_univ
  rwa [image_univ, range_comp' (fun z : Q => (z : M.carrier)), Subtype.range_coe, hOv] at this

/-- The upper part is closed. -/
theorem isClosed_upperSet : IsClosed (upperSet J) := by
  have := M.isTopologicalManifold.t2Space
  have := (identity h).compactSpace
  refine isClosed_compl_iff.2 ?_
  have e : J '' (range N.top)ᶜ = (range J ∪ H '' collarPart h) \ range H := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨Or.inl ⟨a, rfl⟩, fun ⟨u, hu⟩ => ha ?_⟩
      obtain ⟨x, -, rfl⟩ := hJ.meet u a hu
      exact ⟨x, rfl⟩
    · rintro ⟨⟨a, rfl⟩ | ⟨u, -, rfl⟩, hn⟩
      · exact ⟨a, fun ⟨x, hx⟩ => hn ⟨_, (hJ.collar_bottom x).trans (congrArg J hx)⟩, rfl⟩
      · exact absurd ⟨u, rfl⟩ hn
  rw [e]
  exact hJ.isOpen_union.sdiff (isCompact_range H.continuous).isClosed

/-- The collar is in the upper part. -/
theorem collar_mem_upperSet (u : (identity h).carrier) : H u ∈ upperSet J := by
  rintro ⟨a, ha, e⟩
  obtain ⟨x, -, rfl⟩ := hJ.meet u a e.symm
  exact ha ⟨x, rfl⟩

/-- A point of the upper part is off the lower factor or below the top of the collar. -/
theorem upperSet_cases {z : M.carrier} (hz : z ∈ upperSet J) :
    z ∉ range J ∨ z ∈ H '' collarPart h := by
  by_cases hr : z ∈ range J
  · obtain ⟨a, rfl⟩ := hr
    obtain ⟨x, rfl⟩ := (mem_upperSet_iff hJ.injective_lower a).1 hz
    exact Or.inr ⟨_, bottom_mem_collarPart x, hJ.collar_bottom x⟩
  · exact Or.inl hr

/-- The upper part has charts, and its boundary is that of `M` and the seam. -/
theorem exists_chart_upperSet (z : upperSet J) :
    (∃ Φ : OpenPartialHomeomorph (upperSet J) (EuclideanHalfSpace 3), z ∈ Φ.source) ∧
      (z ∈ boundary 3 (upperSet J) ↔
        (z : M.carrier) ∈ boundary 3 M.carrier ∨ (z : M.carrier) ∈ range J) := by
  have := M.isTopologicalManifold.t2Space
  have := N.compactSpace
  have := (identity h).compactSpace
  rcases hJ.upperSet_cases z.2 with hz | ⟨u, hu, hzu⟩
  · have hU : IsOpen (range J)ᶜ := (isCompact_range J.continuous).isClosed.isOpen_compl
    have hsub : (range J)ᶜ ⊆ upperSet J := compl_subset_compl.2 (image_subset_range _ _)
    have hin : IsOpenEmbedding (inclusion hsub) :=
      IsOpenEmbedding.inclusion hsub (hU.preimage continuous_subtype_val)
    refine ⟨(M.isTopologicalManifold.of_isOpen hU).exists_halfSpace_chart_apply hin ⟨z, hz⟩, ?_⟩
    rw [show z = inclusion hsub ⟨z, hz⟩ from rfl, mem_boundary_iff_of_isOpenEmbedding hin,
      boundary_subtype_of_isOpen hU]
    exact ⟨fun h => Or.inl h, fun h => h.resolve_right hz⟩
  · let φ : collarPart h → upperSet J := fun v => ⟨H v, hJ.collar_mem_upperSet v⟩
    have hφ : IsOpenEmbedding φ := by
      refine ⟨IsEmbedding.of_comp ((H.continuous.comp continuous_subtype_val).subtype_mk _)
        continuous_subtype_val
        ((H.continuous.isClosedEmbedding hJ.injective_collar).isEmbedding.comp
          IsEmbedding.subtypeVal), ?_⟩
      have e : range φ = Subtype.val ⁻¹' (range J ∪ H '' collarPart h) := by
        ext w
        constructor
        · rintro ⟨v, rfl⟩
          exact Or.inr ⟨v, v.2, rfl⟩
        · intro hw
          rcases hJ.upperSet_cases w.2 with hn | ⟨v, hv, e⟩
          · obtain ⟨v, hv, e⟩ := hw.resolve_left hn
            exact ⟨⟨v, hv⟩, Subtype.ext e⟩
          · exact ⟨⟨v, hv⟩, Subtype.ext e⟩
      rw [e]
      exact hJ.isOpen_union.preimage continuous_subtype_val
    have hzφ : φ ⟨u, hu⟩ = z := Subtype.ext hzu
    rw [← hzφ, mem_boundary_iff_of_isOpenEmbedding hφ,
      boundary_subtype_of_isOpen (isOpen_collarPart h)]
    refine ⟨(((identity h).isTopologicalManifold).of_isOpen (isOpen_collarPart h)
      ).exists_halfSpace_chart_apply hφ ⟨u, hu⟩, ?_⟩
    show u ∈ boundary 3 (identity h).carrier ↔ H u ∈ boundary 3 M.carrier ∨ H u ∈ range J
    constructor
    · intro hb
      rcases mem_boundary_collarPart hu hb with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inr ⟨_, (hJ.collar_bottom x).symm⟩
      · rw [hJ.collar_side]
        exact Or.inl (M.param_mem_boundary _)
    · rintro (hb | ⟨a, e⟩)
      · obtain ⟨y, rfl⟩ := hJ.collar_boundary u hb
        exact (identity h).param_mem_boundary _
      · obtain ⟨x, rfl, -⟩ := hJ.meet u a e.symm
        exact (identity h).param_mem_boundary _

/-- The upper part is connected. -/
theorem connectedSpace_upperSet : ConnectedSpace (upperSet J) := by
  have := M.isTopologicalManifold.t2Space
  have := N.compactSpace
  have := M.connectedSpace
  have hS : upperSet J ∩ range J = range (J ∘ N.top) := by
    ext z
    constructor
    · rintro ⟨hz, a, rfl⟩
      obtain ⟨x, rfl⟩ := (mem_upperSet_iff hJ.injective_lower a).1 hz
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(mem_upperSet_iff hJ.injective_lower _).2 ⟨x, rfl⟩, _, rfl⟩
  refine isConnected_iff_connectedSpace.1
    ⟨⟨_, (hS.symm.subset ⟨surfaceBasepoint h, rfl⟩).1⟩, ?_⟩
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed hJ.isClosed_upperSet).2
    fun A B hA hB hsub hd => ?_
  have hseam : IsPreconnected (range (J ∘ N.top)) :=
    isPreconnected_range (J.continuous.comp N.top.continuous)
  have hR : IsClosed (range J) := (isCompact_range J.continuous).isClosed
  have key : ∀ A B : Set M.carrier, IsClosed A → IsClosed B → upperSet J ⊆ A ∪ B → Disjoint A B →
      range (J ∘ N.top) ⊆ A → upperSet J ⊆ A := by
    intro A B hA hB hsub hd hSA
    by_contra hn
    obtain ⟨z, hz, hzA⟩ := not_subset.1 hn
    have hzB : z ∈ upperSet J ∩ B := ⟨hz, (hsub hz).resolve_left hzA⟩
    have huniv : upperSet J ∩ B = univ := by
      refine IsClopen.eq_univ ⟨hJ.isClosed_upperSet.inter hB, ?_⟩ ⟨z, hzB⟩
      rw [← isClosed_compl_iff, show (upperSet J ∩ B)ᶜ = range J ∪ (upperSet J ∩ A) from ?_]
      · exact hR.union (hJ.isClosed_upperSet.inter hA)
      ext w
      constructor
      · intro hw
        by_cases hwU : w ∈ upperSet J
        · exact Or.inr ⟨hwU, (hsub hwU).resolve_right fun hb => hw ⟨hwU, hb⟩⟩
        · obtain ⟨a, -, rfl⟩ := not_not.1 hwU
          exact Or.inl ⟨a, rfl⟩
      · rintro (hw | ⟨-, hwA⟩) ⟨hwU, hwB⟩
        · exact disjoint_left.1 hd (hSA (hS.subset ⟨hwU, hw⟩)) hwB
        · exact disjoint_left.1 hd hwA hwB
    have h0 := huniv.symm.subset (mem_univ (J (N.top (surfaceBasepoint h))))
    exact disjoint_left.1 hd (hSA ⟨_, rfl⟩) h0.2
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed
    (hS ▸ hJ.isClosed_upperSet.inter hR)).1 hseam A B hA hB
      ((hS ▸ inter_subset_left).trans hsub) hd with h' | h'
  · exact Or.inl (key A B hA hB hsub hd h')
  · exact Or.inr (key B A hB hA (union_comm A B ▸ hsub) hd.symm h')

/-- Where the boundary of `M` meets the lower factor: the bottom and the lower half of the
side. -/
theorem param_mem_range {c : modelSurface g f} (hc : M.param c ∈ range J) :
    (∃ x, c = modelBottom g f x) ∨ ∃ q : sideFaces,
      c = modelSide g f (sideAt q (((q : Space) 2 - 1) / 2)) := by
  obtain ⟨a, ha⟩ := hc
  rcases hJ.lower_boundary a (ha ▸ M.param_mem_boundary c) with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl ⟨x, M.isEmbedding_param.injective (ha.symm.trans (hJ.bottom x))⟩
  · exact Or.inr ⟨q, M.isEmbedding_param.injective (ha.symm.trans (hJ.side q))⟩

/-- **The upper factor exists**: what is left of `M` is a cobordism, and with `J` it makes `M` a
composite. -/
theorem exists_upper : ∃ (M' : Cobordism g h) (i : C(M'.carrier, M.carrier)),
    IsEmbedding i ∧ range i ∪ range J = univ ∧
      (∀ a b, i a = J b ↔ ∃ x, a = M'.bottom x ∧ b = N.top x) ∧
      (∀ x, M.top x = i (M'.top x)) ∧
      ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
        (q : Space) 2 = 2 * (p : Space) 2 - 1 → M.side p = i (M'.side q) := by
  have := M.isTopologicalManifold.t2Space
  have := M.compactSpace
  have := hJ.connectedSpace_upperSet
  have : CompactSpace (upperSet J) := isCompact_iff_compactSpace.1 hJ.isClosed_upperSet.isCompact
  have hlow : ∀ q : sideFaces, (sideAt q (((q : Space) 2 - 1) / 2) : Space) 2 ≤ 0 := fun q => by
    rw [(coe_sideAt q ⟨by linarith [(abs_le.1 q.2.2).1], by linarith [(abs_le.1 q.2.2).2]⟩).2.2]
    linarith [(abs_le.1 q.2.2).2]
  have hup : ∀ y : sideFaces, 0 ≤ (sideAt y (((y : Space) 2 + 1) / 2) : Space) 2 ∧
      (sideAt y (((y : Space) 2 + 1) / 2) : Space) 0 = (y : Space) 0 ∧
      (sideAt y (((y : Space) 2 + 1) / 2) : Space) 1 = (y : Space) 1 ∧
      (sideAt y (((y : Space) 2 + 1) / 2) : Space) 2 = ((y : Space) 2 + 1) / 2 := fun y => by
    obtain ⟨a0, a1, a2⟩ := coe_sideAt y (c := ((y : Space) 2 + 1) / 2)
      ⟨by linarith [(abs_le.1 y.2.2).1], by linarith [(abs_le.1 y.2.2).2]⟩
    exact ⟨by rw [a2]; linarith [(abs_le.1 y.2.2).1], a0, a1, a2⟩
  -- the parts of the new boundary lie in the upper part
  have htopU : ∀ x, M.top x ∈ upperSet J := fun x => by
    rintro ⟨a, -, e⟩
    rcases hJ.param_mem_range ⟨a, e⟩ with ⟨x', h'⟩ | ⟨q, h'⟩
    · exact modelTop_ne_modelBottom x x' h'
    · linarith [hlow q, (modelTop_eq_modelSide_iff.1 h').2.2]
  have hsideU : ∀ y : sideFaces, M.side (sideAt y (((y : Space) 2 + 1) / 2)) ∈ upperSet J :=
    fun y => by
    rintro ⟨a, ha, e⟩
    obtain ⟨h0, -⟩ := hup y
    rcases hJ.lower_boundary a (e ▸ M.param_mem_boundary _) with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · have := (modelBottom_eq_modelSide_iff.1
        (M.isEmbedding_param.injective ((hJ.bottom x).symm.trans e))).2.2
      linarith
    · have hb := (coe_sideAt q (c := ((q : Space) 2 - 1) / 2)
        ⟨by linarith [(abs_le.1 q.2.2).1], by linarith [(abs_le.1 q.2.2).2]⟩).2.2
      rw [modelSide_injective (M.isEmbedding_param.injective ((hJ.side q).symm.trans e))] at hb
      refine ha ⟨⟨!₂[(q : Space) 0, (q : Space) 1, 0], rim_mem_standardSurface q.2.1⟩, ?_⟩
      exact congrArg N.param (modelTop_eq_modelSide_iff.2 ⟨by simp, by simp,
        by linarith [(abs_le.1 q.2.2).2]⟩)
  let u : C(standardSurface g, upperSet J) :=
    ⟨fun x => ⟨M.top x, htopU x⟩, M.top.continuous.subtype_mk _⟩
  let s : C(sideFaces, upperSet J) :=
    ⟨fun y => ⟨M.side (sideAt y (((y : Space) 2 + 1) / 2)), hsideU y⟩,
      (M.side.continuous.comp (continuous_sideAt.comp (continuous_id.prodMk
        ((((continuous_coord 2).comp continuous_subtype_val).add
          continuous_const).div_const _)))).subtype_mk _⟩
  let w : C(standardSurface h, upperSet J) :=
    ⟨fun x => ⟨J (N.top x), (mem_upperSet_iff hJ.injective_lower _).2 ⟨x, rfl⟩⟩,
      (J.continuous.comp N.top.continuous).subtype_mk _⟩
  obtain ⟨m, hmt, hms, hmb⟩ := exists_map_modelSurface u s w
    (fun x y e0 e1 e2 => by
      obtain ⟨-, a0, a1, a2⟩ := hup y
      exact Subtype.ext (congrArg M.param (modelTop_eq_modelSide_iff.2
        ⟨e0.trans a0.symm, e1.trans a1.symm, by rw [a2, e2]; norm_num⟩)))
    fun x y e0 e1 e2 => by
      let q : sideFaces := ⟨!₂[(y : Space) 0, (y : Space) 1, 1], by simpa using y.2.1, by simp⟩
      have eN : N.top x = N.side q := congrArg N.param
        (modelTop_eq_modelSide_iff.2 ⟨by simpa [q] using e0, by simpa [q] using e1, by simp [q]⟩)
      refine Subtype.ext ?_
      show J (N.top x) = M.side _
      rw [eN, hJ.side]
      obtain ⟨-, a0, a1, a2⟩ := hup y
      obtain ⟨b0, b1, b2⟩ := coe_sideAt q (c := ((q : Space) 2 - 1) / 2)
        ⟨by simp [q], by simp [q]⟩
      exact congrArg M.side (Subtype.ext (eq_iff_coord.2 ⟨by rw [a0, b0]; simp [q],
        by rw [a1, b1]; simp [q], by rw [a2, b2, e2]; simp [q]⟩))
  have hm1 : ∀ x, (m (modelTop g h x) : M.carrier) = M.top x := fun x =>
    congrArg Subtype.val (hmt x)
  have hm2 : ∀ y, (m (modelSide g h y) : M.carrier) =
      M.side (sideAt y (((y : Space) 2 + 1) / 2)) := fun y => congrArg Subtype.val (hms y)
  have hm3 : ∀ x, (m (modelBottom g h x) : M.carrier) = J (N.top x) := fun x =>
    congrArg Subtype.val (hmb x)
  have htb : ∀ x x', M.top x ≠ J (N.top x') := fun x x' e => by
    rcases hJ.param_mem_range ⟨_, e.symm⟩ with ⟨z, hz⟩ | ⟨q, hq⟩
    · exact modelTop_ne_modelBottom x z hz
    · linarith [hlow q, (modelTop_eq_modelSide_iff.1 hq).2.2]
  have hts : ∀ x y, M.top x = M.side (sideAt y (((y : Space) 2 + 1) / 2)) →
      modelTop g h x = modelSide g h y := fun x y e => by
    obtain ⟨-, a0, a1, a2⟩ := hup y
    obtain ⟨e0, e1, e2⟩ := modelTop_eq_modelSide_iff.1 (M.isEmbedding_param.injective e)
    exact modelTop_eq_modelSide_iff.2 ⟨e0.trans a0, e1.trans a1, by linarith⟩
  have hbs : ∀ x y, J (N.top x) = M.side (sideAt y (((y : Space) 2 + 1) / 2)) →
      modelBottom g h x = modelSide g h y := fun x y e => by
    obtain ⟨h0, a0, a1, a2⟩ := hup y
    rcases hJ.lower_boundary _ (e ▸ M.param_mem_boundary _) with ⟨z, hz⟩ | hz
    · exact absurd (N.isEmbedding_param.injective hz.symm) (modelTop_ne_modelBottom x z)
    obtain ⟨q, hq⟩ := hz
    obtain ⟨c0, c1, c2⟩ := modelTop_eq_modelSide_iff.1 (N.isEmbedding_param.injective hq.symm)
    rw [← hq, hJ.side] at e
    have e' := modelSide_injective (M.isEmbedding_param.injective e)
    obtain ⟨b0, b1, b2⟩ := coe_sideAt q (c := ((q : Space) 2 - 1) / 2)
      ⟨by linarith, by linarith⟩
    rw [e'] at b0 b1 b2
    exact modelBottom_eq_modelSide_iff.2 ⟨by rw [c0, ← b0, a0], by rw [c1, ← b1, a1],
      by rw [a2, c2] at b2; linarith⟩
  have hinj : Function.Injective m := by
    intro p p' e
    have e' := congrArg Subtype.val e
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases modelSurface_cases' p' with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hm1, hm1] at e'
      exact congrArg _ (modelTop_injective (M.isEmbedding_param.injective e'))
    · rw [hm1, hm2] at e'; exact hts x y e'
    · rw [hm1, hm3] at e'; exact absurd e' (htb x y)
    · rw [hm1, hm2] at e'; exact (hts y x e'.symm).symm
    · rw [hm2, hm2] at e'
      have e'' := modelSide_injective (M.isEmbedding_param.injective e')
      obtain ⟨-, a0, a1, a2⟩ := hup x
      obtain ⟨-, b0, b1, b2⟩ := hup y
      rw [e''] at a0 a1 a2
      exact congrArg _ (Subtype.ext (eq_iff_coord.2
        ⟨a0.symm.trans b0, a1.symm.trans b1, by linarith [a2.symm.trans b2]⟩))
    · rw [hm2, hm3] at e'; exact (hbs y x e'.symm).symm
    · rw [hm1, hm3] at e'; exact absurd e'.symm (htb y x)
    · rw [hm2, hm3] at e'; exact hbs x y e'
    · rw [hm3, hm3] at e'
      exact congrArg _ (modelTop_injective (N.isEmbedding_param.injective
        (hJ.injective_lower e')))
  have hrange : range m = boundary 3 (upperSet J) := by
    ext z
    rw [(hJ.exists_chart_upperSet z).2]
    constructor
    · rintro ⟨p, rfl⟩
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl (hm1 x ▸ M.param_mem_boundary _)
      · exact Or.inl (hm2 x ▸ M.param_mem_boundary _)
      · exact Or.inr ⟨_, (hm3 x).symm⟩
    · intro hz
      by_cases hr : (z : M.carrier) ∈ range J
      · obtain ⟨a, ha⟩ := hr
        obtain ⟨x, rfl⟩ := (mem_upperSet_iff hJ.injective_lower a).1 (ha.symm ▸ z.2)
        exact ⟨modelBottom g h x, Subtype.ext ((hm3 x).trans ha)⟩
      · obtain ⟨c, hc⟩ := M.range_param.ge (hz.resolve_right hr)
        rcases modelSurface_cases' c with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
        · exact ⟨modelTop g h x, Subtype.ext ((hm1 x).trans hc)⟩
        · have hpos : 0 < (y : Space) 2 := by
            by_contra hn
            obtain ⟨b0, b1, b2⟩ := coe_sideAt y (c := 2 * (y : Space) 2 + 1)
              ⟨by linarith [(abs_le.1 y.2.2).1], by linarith⟩
            refine hr ⟨N.side (sideAt y (2 * (y : Space) 2 + 1)), ?_⟩
            rw [hJ.side, b2]
            obtain ⟨c0, c1, c2⟩ := coe_sideAt (sideAt y (2 * (y : Space) 2 + 1))
              (c := (2 * (y : Space) 2 + 1 - 1) / 2)
              ⟨by linarith [(abs_le.1 y.2.2).1], by linarith⟩
            refine (congrArg M.side (Subtype.ext (eq_iff_coord.2
              ⟨c0.trans b0, c1.trans b1, c2.trans (by ring)⟩))).trans hc
          obtain ⟨b0, b1, b2⟩ := coe_sideAt y (c := 2 * (y : Space) 2 - 1)
            ⟨by linarith, by linarith [(abs_le.1 y.2.2).2]⟩
          obtain ⟨-, a0, a1, a2⟩ := hup (sideAt y (2 * (y : Space) 2 - 1))
          exact ⟨modelSide g h (sideAt y (2 * (y : Space) 2 - 1)), Subtype.ext ((hm2 _).trans
            ((congrArg M.side (Subtype.ext (eq_iff_coord.2 ⟨a0.trans b0, a1.trans b1,
              by rw [a2, b2]; ring⟩))).trans hc))⟩
        · exact absurd ⟨N.bottom x, (hJ.bottom x).trans hc⟩ hr
  have := M.isTopologicalManifold.secondCountableTopology
  have hm : IsTopologicalManifold 3 (upperSet J) :=
    isTopologicalManifold_of_forall_exists_chart fun z => (hJ.exists_chart_upperSet z).1
  have hme : IsEmbedding m := (m.continuous.isClosedEmbedding hinj).isEmbedding
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation hm hme hrange
    (nonempty_orientation_of_injective hm M.isTopologicalManifold M.orientation
      continuous_subtype_val Subtype.val_injective)
  refine ⟨⟨upperSet J, hm, inferInstance, inferInstance, o, m, hme, hrange, ho⟩,
    ⟨Subtype.val, continuous_subtype_val⟩, IsEmbedding.subtypeVal, ?_, ?_,
    fun x => (hm1 x).symm, ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ upperSet J
    · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
    · obtain ⟨a, -, rfl⟩ := not_not.1 hz
      exact Or.inr ⟨a, rfl⟩
  · refine fun a b => ⟨fun e => ?_, fun ⟨x, ea, eb⟩ => ?_⟩
    · obtain ⟨x, rfl⟩ := (mem_upperSet_iff hJ.injective_lower b).1
        ((show J b = (a : M.carrier) from e.symm) ▸ a.2)
      exact ⟨x, Subtype.ext (e.trans (hm3 x).symm), rfl⟩
    · rw [ea, eb]
      exact hm3 x
  · intro p q e0 e1 e2
    obtain ⟨-, a0, a1, a2⟩ := hup q
    refine (congrArg M.side (Subtype.ext (eq_iff_coord.2
      ⟨(a0.trans e0).symm, (a1.trans e1).symm, ?_⟩))).trans (hm2 q).symm
    rw [a2, e2]
    ring

end IsLowerFactor

end FiniteTypeFoundations.Cobordism

end
