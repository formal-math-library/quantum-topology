/-
Bordisms between bordisms whose space is a product over the source are mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Model.CollarStraighten
import Canon.Lemmas.BordismPresentation.Model.FaceMaps
import Canon.Lemmas.BordismPresentation.Model.ShapeReverseSum
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoEquiv
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscParam

/-!
# A product over the source is a mapping cylinder

Let `W` be a bordism between two bordisms of surfaces `S` and `T`, each component of `S` with a
point of an end, whose space is homeomorphic to `[0, 1] × S` so that the source and the two sides
go to the corresponding products and the target goes into the top.  The map so defined from `T` to
`S` is then isotopic, relative to the ends, to an isomorphism of bordisms: it is made equal to the
collars near the ends and smoothed away from them.  So `W` is equivalent to a mapping cylinder.

## Main results

* `BordismPresentation.Model.exists_collarDiffeo_isotopic`: a homeomorphism of bordisms which
  fixes the ends is isotopic to an isomorphism.
* `BordismPresentation.Model.exists_isotopic_ofDiffeo_of_product`: the recognition of mapping
  cylinders, with the map of the target up to isotopy.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter Manifold Topology BordismB BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

variable {M N : ClosedOrientedManifold 1} {S T : BordismB M N}

/-- The two collars of a bordism, as one map. -/
def endsCollar (S : BordismB M N) :
    EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → S.carrier :=
  fun p => Sum.elim (fun x => S.inCollar (p.1, x)) (fun y => S.outCollar (p.1, y)) p.2

/-- The two collars together are an open embedding. -/
theorem isOpenEmbedding_endsCollar (S : BordismB M N) : IsOpenEmbedding (endsCollar S) := by
  have h : endsCollar S = Sum.elim S.inCollar S.outCollar ∘
      (Homeomorph.prodSumDistrib (X := EuclideanHalfSpace 1) (Y := M.carrier)
        (Z := N.carrier)) := by
    funext ⟨t, z⟩
    cases z <;> rfl
  rw [h]
  refine IsOpenEmbedding.comp ?_ (Homeomorph.isOpenEmbedding _)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (S.isOpenEmbedding_inCollar.continuous.sumElim S.isOpenEmbedding_outCollar.continuous)
    (S.injective_inCollar.sumElim S.injective_outCollar fun a b => S.inCollar_ne_outCollar a b)
    (S.isOpenEmbedding_inCollar.isOpenMap.sumElim S.isOpenEmbedding_outCollar.isOpenMap)

/-- The boundary of a bordism consists of the points of the collars at height zero. -/
theorem boundary_eq_range_endsCollar (S : BordismB M N) :
    (𝓡∂ 2).boundary S.carrier = range fun z => endsCollar S (halfLineMk 0, z) := by
  rw [S.boundary_eq]
  ext x
  constructor
  · rintro (⟨⟨t, z⟩, ht, rfl⟩ | ⟨⟨t, z⟩, ht, rfl⟩)
    · exact ⟨Sum.inl z, congrArg (fun t => S.inCollar (t, z))
        (halfLine_ext (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact ht.symm))⟩
    · exact ⟨Sum.inr z, congrArg (fun t => S.outCollar (t, z))
        (halfLine_ext (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact ht.symm))⟩
  · rintro ⟨z | z, rfl⟩
    · exact Or.inl ⟨(halfLineMk 0, z), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · exact Or.inr ⟨(halfLineMk 0, z), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- Below a level, a collar is open. -/
theorem eventually_halfLineCoord_lt {X : Type*} [TopologicalSpace X] {ε : ℝ}
    {p : EuclideanHalfSpace 1 × X} (hp : halfLineCoord p.1 < ε) :
    ∀ᶠ q in 𝓝 p, halfLineCoord q.1 < ε :=
  (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds hp

/-- A map which matches the collars below a level is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_eq_endsCollar {g : T.carrier → S.carrier} {ε : ℝ}
    (hg : ∀ p : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier),
      halfLineCoord p.1 < ε → g (endsCollar T p) = endsCollar S p)
    {p : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier)} (hp : halfLineCoord p.1 < ε) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g (endsCollar T p) := by
  obtain ⟨t, z | z⟩ := p
  · show IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g (T.inCollar (t, z))
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (T.isLocalDiffeomorph_inCollar (t, z))
      (S.isLocalDiffeomorph_inCollar (t, z))
      ((eventually_halfLineCoord_lt (p := (t, z)) hp).mono fun q hq => hg (q.1, Sum.inl q.2) hq)
  · show IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g (T.outCollar (t, z))
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (T.isLocalDiffeomorph_outCollar (t, z))
      (S.isLocalDiffeomorph_outCollar (t, z))
      ((eventually_halfLineCoord_lt (p := (t, z)) hp).mono fun q hq => hg (q.1, Sum.inr q.2) hq)

/-- **Smoothing relative to the ends.**  A homeomorphism between two bordisms of surfaces which
matches the ends, each component of the second meeting an end, is isotopic relative to the ends to
an isomorphism of bordisms. -/
theorem exists_collarDiffeo_isotopic (g : T.carrier ≃ₜ S.carrier)
    (hg : ∀ z, g (endsCollar T (halfLineMk 0, z)) = endsCollar S (halfLineMk 0, z))
    (hconn : ∀ p : S.carrier, ∃ z, endsCollar S (halfLineMk 0, z) ∈ connectedComponent p) :
    ∃ (p : CollarDiffeo S T) (G : I → T.carrier → S.carrier),
      Continuous (fun q : I × T.carrier => G q.1 q.2) ∧ (∀ s, Bijective (G s)) ∧
      (∀ x, G 0 x = g x) ∧ (∀ x, G 1 x = p.symm x) ∧
      ∀ s z, G s (endsCollar T (halfLineMk 0, z)) = endsCollar S (halfLineMk 0, z) := by
  have hc := isOpenEmbedding_endsCollar T
  have hd := isOpenEmbedding_endsCollar S
  obtain ⟨G, hG, hGb, hG0, hGe, hG1⟩ := exists_isotopy_eq_collar hc hd g hg
  let b : T.carrier ≃ₜ S.carrier := (show Continuous (Equiv.ofBijective _ (hGb 1)) from
    hG.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2
  have hb : ∀ p : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier),
      halfLineCoord p.1 < 1 / 2 → b (endsCollar T p) = endsCollar S p := fun p hp => hG1 p hp.le
  -- a closed and an open collar, and the rest
  set K : Set T.carrier := endsCollar T '' {p | halfLineCoord p.1 ≤ 1 / 4}
  set O : Set T.carrier := endsCollar T '' {p | halfLineCoord p.1 < 1 / 4}
  set L : Set T.carrier := endsCollar T '' {p | halfLineCoord p.1 ≤ 1 / 8}
  have hOo : IsOpen O :=
    hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hclosed : ∀ a : ℝ, IsClosed (endsCollar T '' {p | halfLineCoord p.1 ≤ a}) := fun a => by
    have : IsCompact {p : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) |
        halfLineCoord p.1 ≤ a} := by
      have e : {p : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) | halfLineCoord p.1 ≤ a} =
          {t | halfLineCoord t ≤ a} ×ˢ univ := by ext q; simp
      rw [e]
      exact (isCompact_halfLineCoord_le a).prod isCompact_univ
    exact (this.image hc.continuous).isClosed
  have hLO : L ⊆ O := image_mono fun p (hp : halfLineCoord p.1 ≤ 1 / 8) =>
    (lt_of_le_of_lt hp (by norm_num) : halfLineCoord p.1 < 1 / 4)
  have hend : ∀ z, endsCollar T (halfLineMk 0, z) ∈ L := fun z =>
    ⟨_, by show halfLineCoord (halfLineMk 0) ≤ 1 / 8
           rw [halfLineCoord_mk_of_nonneg le_rfl]; norm_num, rfl⟩
  have hint : ∀ x ∈ Oᶜ, (𝓡∂ 2).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => by
      have h' : x ∈ (𝓡∂ 2).boundary T.carrier := h
      rw [boundary_eq_range_endsCollar] at h'
      obtain ⟨z, rfl⟩ := h'
      exact hx (hLO (hend z))
  obtain ⟨F, hF, hFb, hF0, hFU, hFd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡∂ 2) b
    (K := K) (C := Oᶜ) (U := Lᶜ) (hclosed _)
    (fun x ⟨p, hp, hpx⟩ => hpx ▸ isLocalDiffeomorphAt_of_eq_endsCollar hb
      (lt_of_le_of_lt (show halfLineCoord p.1 ≤ 1 / 4 from hp) (by norm_num)))
    hOo.isClosed_compl.isCompact
    (fun x hx => by
      obtain ⟨Φ, hΦ⟩ := Canon.exists_planeDiffeomorph (hint x hx)
      let e := Φ.toOpenPartialHomeomorph.restr Lᶜ
      refine ⟨{ toPartialEquiv := e.toPartialEquiv
                open_source := e.open_source
                open_target := e.open_target
                contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
                contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left },
        ⟨hΦ, ?_⟩, fun y hy => interior_subset hy.2⟩
      rw [(hclosed _).isOpen_compl.interior_eq]
      exact fun h => hx (hLO h))
    (fun x hx => Canon.exists_planeDiffeomorph
      ((Brouwer.isInteriorPoint_iff_of_isOpenEmbedding _ _ b.isOpenEmbedding x).2 (hint x hx)))
  have hloc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ F 1) := fun x => hFd x (by
    by_cases h : x ∈ O
    · obtain ⟨p, hp, rfl⟩ := h
      exact Or.inl ⟨p, (show halfLineCoord p.1 ≤ 1 / 4 from le_of_lt hp), rfl⟩
    · exact Or.inr h)
  let ψ := hloc.diffeomorphOfBijective (b.bijective.comp (hFb 1))
  have hψc : ∀ p : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier),
      halfLineCoord p.1 ≤ 1 / 8 → ψ (endsCollar T p) = endsCollar S p := fun p hp => by
    show b (F 1 (endsCollar T p)) = _
    rw [hFU 1 _ fun h => h ⟨p, hp, rfl⟩]
    exact hb p (lt_of_le_of_lt hp (by norm_num))
  have hψi : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 8 →
      ψ (T.inCollar p) = S.inCollar p := fun p hp => hψc (p.1, Sum.inl p.2) (le_of_lt hp)
  have hψo : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 / 8 →
      ψ (T.outCollar p) = S.outCollar p := fun p hp => hψc (p.1, Sum.inr p.2) (le_of_lt hp)
  have h0 : (halfLineMk 0).1 0 < 1 / 8 := by
    show halfLineCoord (halfLineMk 0) < 1 / 8
    rw [halfLineCoord_mk_of_nonneg le_rfl]; norm_num
  -- orientation is preserved at the ends, so everywhere
  have hψ0 : ∀ z, T.orientation.PreservesAt S.orientation ψ (endsCollar T (halfLineMk 0, z)) := by
    rintro (z | z)
    · show T.orientation.PreservesAt S.orientation ψ (T.inCollar (halfLineMk 0, z))
      exact Orientation.PreservesAt.of_comp_right (T.preserves_inCollar _)
        ((S.preserves_inCollar _).congr_of_eventuallyEq
          ((eventually_halfLineCoord_lt (p := (halfLineMk 0, z)) h0).mono
            fun q hq => (hψi q hq).symm))
        (ψ.mdifferentiable (by simp) _)
        ((T.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
    · show T.orientation.PreservesAt S.orientation ψ (T.outCollar (halfLineMk 0, z))
      exact Orientation.preservesAt_neg_neg_iff.1 (Orientation.PreservesAt.of_comp_right
        (T.reverses_outCollar _)
        ((S.reverses_outCollar _).congr_of_eventuallyEq
          ((eventually_halfLineCoord_lt (p := (halfLineMk 0, z)) h0).mono
            fun q hq => (hψo q hq).symm))
        (ψ.mdifferentiable (by simp) _)
        ((T.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)))
  have hψ : T.orientation.Preserves S.orientation ψ := fun x => by
    obtain ⟨z, hz⟩ := hconn (g x)
    have hx : endsCollar T (halfLineMk 0, z) ∈ connectedComponent x := by
      have := g.symm.continuous.image_connectedComponent_subset (g x) ⟨_, hz, rfl⟩
      rwa [← hg z, g.symm_apply_apply, g.symm_apply_apply] at this
    exact (hψ0 z).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_connectedComponent (fun y _ => ψ.isLocalDiffeomorph y) hx
      mem_connectedComponent
  let q : CollarDiffeo T S := ⟨ψ, hψ, ⟨1 / 8, by norm_num, hψi⟩, ⟨1 / 8, by norm_num, hψo⟩⟩
  -- the two motions, one after the other, at the same time
  refine ⟨q.symm, fun s x => G s (F s x), hG.comp (continuous_fst.prodMk hF),
    fun s => (hGb s).comp (hFb s), fun x => (congrArg (G 0) (hF0 x)).trans (hG0 x),
    fun x => rfl, fun s z => ?_⟩
  show G s (F s (endsCollar T (halfLineMk 0, z))) = _
  rw [hFU s _ fun h => h (hend z), hGe]

/-- The map `g` from `T` to `S` is isotopic, through bijections which match the ends, to the
inverse of `p`. -/
def IsotopicToInverse (g : T.carrier → S.carrier) (p : CollarDiffeo S T) : Prop :=
  ∃ G : I → T.carrier → S.carrier, Continuous (fun q : I × T.carrier => G q.1 q.2) ∧
    (∀ s, Bijective (G s)) ∧ (∀ x, G 0 x = g x) ∧ (∀ x, G 1 x = p.symm x) ∧
    ∀ s z, G s (endsCollar T (halfLineMk 0, z)) = endsCollar S (halfLineMk 0, z)

/-- An isomorphism carries the ends to the ends. -/
theorem apply_endsCollar_zero (p : CollarDiffeo S T) (z : M.carrier ⊕ N.carrier) :
    p (endsCollar S (halfLineMk 0, z)) = endsCollar T (halfLineMk 0, z) := by
  rcases z with x | y
  · obtain ⟨ε, hε, h⟩ := p.inCollar
    exact h (halfLineMk 0, x) (by simpa [halfLineMk] using hε)
  · obtain ⟨ε, hε, h⟩ := p.outCollar
    exact h (halfLineMk 0, y) (by simpa [halfLineMk] using hε)

/-- Isotopy to the inverse passes through isomorphisms on both sides. -/
theorem IsotopicToInverse.conj {S' T' : BordismB M N} {g : T.carrier → S.carrier}
    {p : CollarDiffeo S T} (h : IsotopicToInverse g p) (a : CollarDiffeo S' S)
    (b : CollarDiffeo T T') :
    IsotopicToInverse (fun q => a.symm (g (b.symm q))) (a.trans (p.trans b)) := by
  obtain ⟨G, hG, hGb, hG0, hG1, hGe⟩ := h
  refine ⟨fun s x => a.symm (G s (b.symm x)), ?_, fun s => ?_, fun x => ?_, fun x => ?_,
    fun s z => ?_⟩
  · exact a.symm.toDiffeomorph.continuous.comp (hG.comp (continuous_fst.prodMk
      (b.symm.toDiffeomorph.continuous.comp continuous_snd)))
  · exact a.symm.toDiffeomorph.bijective.comp ((hGb s).comp b.symm.toDiffeomorph.bijective)
  · simp only [hG0]
  · simp only [hG1]
    rfl
  · simp only [apply_endsCollar_zero, hGe]

/-- **Products over the source are mapping cylinders.**  If the space of `W` is `[0, 1] × S`, the
source and the sides being the products and the target lying in the top, and every component of `S`
meets an end, then `W` is equivalent to a mapping cylinder of an isomorphism whose inverse is
isotopic, keeping the ends, to the map of the target into the top. -/
theorem exists_isotopic_ofDiffeo_of_product {W : TwoBordism S T}
    (hconn : ∀ p : S.carrier, ∃ z, endsCollar S (halfLineMk 0, z) ∈ connectedComponent p)
    (h : W.carrier ≃ₜ Icc (0 : ℝ) 1 × S.carrier)
    (hs : ∀ p, h ((shapeOf W).src p) = (⟨0, left_mem_Icc.2 zero_le_one⟩, p))
    (ht : ∀ q, ((h ((shapeOf W).tgt q)).1 : ℝ) = 1)
    (hi : ∀ c, h ((shapeOf W).inSide c) = (c.1, S.inCollar (halfLineMk 0, c.2)))
    (ho : ∀ c, h ((shapeOf W).outSide c) = (c.1, S.outCollar (halfLineMk 0, c.2))) :
    ∃ p : CollarDiffeo S T, Class.mk W = Class.ofDiffeo p ∧
      IsotopicToInverse (fun q => (h ((shapeOf W).tgt q)).2) p := by
  set one : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  set g₀ : T.carrier → S.carrier := fun q => (h ((shapeOf W).tgt q)).2
  have htg : ∀ q, h ((shapeOf W).tgt q) = (one, g₀ q) := fun q =>
    Prod.ext (Subtype.ext (ht q)) rfl
  have hcont : Continuous g₀ := continuous_snd.comp (h.continuous.comp
    (W.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)))
  -- the corners of the target
  have hcorI : ∀ x, (shapeOf W).inSide (one, x) =
      (shapeOf W).tgt (T.inCollar (halfLineMk 0, x)) := fun x => by
    obtain ⟨ε, hε, k⟩ := W.exists_targetCollar_inCollar
    have h0 : (halfLineMk 0).1 0 < ε := by simpa [halfLineMk] using hε
    show W.inCollar (halfLineMk 0, _) = W.targetCollar (halfLineMk 0, _)
    rw [k _ _ x h0 h0]
    exact congrArg (fun c => W.inCollar (halfLineMk 0, c)) (cylinderOutCollar_zero x).symm
  have hcorO : ∀ x, (shapeOf W).outSide (one, x) =
      (shapeOf W).tgt (T.outCollar (halfLineMk 0, x)) := fun x => by
    obtain ⟨ε, hε, k⟩ := W.exists_targetCollar_outCollar
    have h0 : (halfLineMk 0).1 0 < ε := by simpa [halfLineMk] using hε
    show W.outCollar (halfLineMk 0, _) = W.targetCollar (halfLineMk 0, _)
    rw [k _ _ x h0 h0]
    exact congrArg (fun c => W.outCollar (halfLineMk 0, c)) (cylinderOutCollar_zero x).symm
  have hends : ∀ z, g₀ (endsCollar T (halfLineMk 0, z)) = endsCollar S (halfLineMk 0, z) := by
    rintro (x | x)
    · have := hi (one, x)
      rw [hcorI, htg] at this
      exact congrArg Prod.snd this
    · have := ho (one, x)
      rw [hcorO, htg] at this
      exact congrArg Prod.snd this
  have hinj : Injective g₀ := fun a a' e => by
    have : (shapeOf W).tgt a = (shapeOf W).tgt a' := h.injective (by rw [htg, htg, e])
    exact congrArg Prod.snd (W.injective_targetCollar this)
  have hsurj : Surjective g₀ := fun p => by
    let W₀ : TwoBordism S S :=
      mappingCylinder (CollarDiffeo.refl S).toDiffeomorph (CollarDiffeo.refl S).preserves
        (CollarDiffeo.refl S).inCollar (CollarDiffeo.refl S).outCollar
    let h₀ : W.carrier ≃ₜ W₀.carrier := h
    have hb : h₀.symm (one, p) ∈ ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier := by
      have hp : ((one, p) : W₀.carrier) ∈ ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W₀.carrier := by
        rw [boundary_eq_faces W₀]
        exact Or.inl (Or.inr ⟨p, cylinderOutCollar_zero p⟩)
      rw [← Brouwer.image_boundary_of_homeomorph ((𝓡∂ 1).prod (𝓡∂ 2)) _ h₀] at hp
      obtain ⟨w, hw, hwe⟩ := hp
      rwa [← hwe, h₀.symm_apply_apply]
    have he : h (h₀.symm (one, p)) = (one, p) := h.apply_symm_apply _
    rw [← range_faceMap W] at hb
    obtain ⟨a, ha⟩ := hb
    have he' : h (faceMap W a) = (one, p) := (congrArg h ha).trans he
    rcases a with (s | q) | (c | c)
    · exact absurd (congrArg (fun z => (z.1 : ℝ)) ((hs s).symm.trans he')) zero_ne_one
    · exact ⟨q, congrArg Prod.snd ((htg q).symm.trans he')⟩
    · obtain ⟨u, x⟩ := c
      have e := (hi (u, x)).symm.trans he'
      obtain rfl : u = one := congrArg Prod.fst e
      exact ⟨T.inCollar (halfLineMk 0, x), by
        rw [show g₀ (T.inCollar (halfLineMk 0, x)) = _ from hends (Sum.inl x)]
        exact congrArg Prod.snd e⟩
    · obtain ⟨u, x⟩ := c
      have e := (ho (u, x)).symm.trans he'
      obtain rfl : u = one := congrArg Prod.fst e
      exact ⟨T.outCollar (halfLineMk 0, x), by
        rw [show g₀ (T.outCollar (halfLineMk 0, x)) = _ from hends (Sum.inr x)]
        exact congrArg Prod.snd e⟩
  let g : T.carrier ≃ₜ S.carrier := (show Continuous (Equiv.ofBijective g₀ ⟨hinj, hsurj⟩) from
    hcont).homeoOfEquivCompactToT2
  obtain ⟨p, G, hG, hGb, hG0, hG1, hGe⟩ := exists_collarDiffeo_isotopic g hends hconn
  -- the track of the isotopy
  let K : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier :=
    fun z => (z.1, G z.1 (g.symm z.2))
  have hK : Bijective K := by
    refine ⟨fun a a' e => ?_, fun a => ?_⟩
    · have e₁ : a.1 = a'.1 := (congrArg Prod.fst e :)
      have e₂ : G a.1 (g.symm a.2) = G a'.1 (g.symm a'.2) := (congrArg Prod.snd e :)
      rw [← e₁] at e₂
      exact Prod.ext e₁ (g.symm.injective ((hGb a.1).1 e₂))
    · obtain ⟨x, hx⟩ := (hGb a.1).2 a.2
      exact ⟨(a.1, g x), Prod.ext rfl
        (by show G a.1 (g.symm (g x)) = a.2; rwa [g.symm_apply_apply])⟩
  let k : Icc (0 : ℝ) 1 × S.carrier ≃ₜ Icc (0 : ℝ) 1 × S.carrier :=
    (show Continuous (Equiv.ofBijective K hK) from continuous_fst.prodMk
      (hG.comp (continuous_fst.prodMk
        (g.symm.continuous.comp continuous_snd)))).homeoOfEquivCompactToT2
  have hend' : ∀ z, g.symm (endsCollar S (halfLineMk 0, z)) = endsCollar T (halfLineMk 0, z) :=
    fun z => g.symm_apply_eq.2 (hends z).symm
  have hW : HasShape (Class.mk W) (cylinderShape p.symm) := by
    refine ⟨W, rfl, h.trans k, fun x => ?_, fun q => ?_, fun c => ?_, fun c => ?_⟩
    · show K (h _) = _
      rw [show h (W.sourceCollar (halfLineMk 0, x)) = _ from hs x]
      exact Prod.ext rfl ((hG0 _).trans (g.apply_symm_apply x))
    · show K (h _) = _
      rw [show h (W.targetCollar (halfLineMk 0, q)) = _ from htg q]
      exact Prod.ext rfl (show G one (g.symm (g q)) = p.symm q by
        rw [g.symm_apply_apply]; exact hG1 q)
    · show K (h _) = _
      rw [show h (W.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm c)) = _ from hi c]
      exact Prod.ext rfl (show G c.1 (g.symm (endsCollar S (halfLineMk 0, Sum.inl c.2))) = _ by
        rw [hend']; exact hGe _ _)
    · show K (h _) = _
      rw [show h (W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm c)) = _ from ho c]
      exact Prod.ext rfl (show G c.1 (g.symm (endsCollar S (halfLineMk 0, Sum.inr c.2))) = _ by
        rw [hend']; exact hGe _ _)
  refine ⟨p, hW.eq (hasShape_ofDiffeo p) fun x => ⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, x.2),
    Or.inl (Or.inl ⟨x.2, rfl⟩), ?_⟩, G, hG, hGb, hG0, hG1, hGe⟩
  exact ((isPreconnected_range (continuous_id.prodMk continuous_const :
    Continuous fun u : Icc (0 : ℝ) 1 => (u, x.2))).subset_connectedComponent
      ⟨x.1, rfl⟩) ⟨_, rfl⟩

/-- Products over the source are mapping cylinders. -/
theorem exists_ofDiffeo_of_product {W : TwoBordism S T}
    (hconn : ∀ p : S.carrier, ∃ z, endsCollar S (halfLineMk 0, z) ∈ connectedComponent p)
    (h : W.carrier ≃ₜ Icc (0 : ℝ) 1 × S.carrier)
    (hs : ∀ p, h ((shapeOf W).src p) = (⟨0, left_mem_Icc.2 zero_le_one⟩, p))
    (ht : ∀ q, ((h ((shapeOf W).tgt q)).1 : ℝ) = 1)
    (hi : ∀ c, h ((shapeOf W).inSide c) = (c.1, S.inCollar (halfLineMk 0, c.2)))
    (ho : ∀ c, h ((shapeOf W).outSide c) = (c.1, S.outCollar (halfLineMk 0, c.2))) :
    ∃ p : CollarDiffeo S T, Class.mk W = Class.ofDiffeo p :=
  (exists_isotopic_ofDiffeo_of_product hconn h hs ht hi ho).imp fun _ => And.left

/-- The target of a product over the source lies in the top, so it need not be looked at. -/
theorem exists_isotopic_ofDiffeo_of_homeomorph {W : TwoBordism S T}
    (hconn : ∀ p : S.carrier, ∃ z, endsCollar S (halfLineMk 0, z) ∈ connectedComponent p)
    (h : W.carrier ≃ₜ Icc (0 : ℝ) 1 × S.carrier)
    (hs : ∀ p, h ((shapeOf W).src p) = (⟨0, left_mem_Icc.2 zero_le_one⟩, p))
    (hi : ∀ c, h ((shapeOf W).inSide c) = (c.1, S.inCollar (halfLineMk 0, c.2)))
    (ho : ∀ c, h ((shapeOf W).outSide c) = (c.1, S.outCollar (halfLineMk 0, c.2))) :
    ∃ p : CollarDiffeo S T, Class.mk W = Class.ofDiffeo p ∧
      IsotopicToInverse (fun q => (h ((shapeOf W).tgt q)).2) p := by
  refine exists_isotopic_ofDiffeo_of_product hconn h hs (fun q => ?_) hi ho
  let W₀ : TwoBordism S S :=
    mappingCylinder (CollarDiffeo.refl S).toDiffeomorph (CollarDiffeo.refl S).preserves
      (CollarDiffeo.refl S).inCollar (CollarDiffeo.refl S).outCollar
  let h₀ : W.carrier ≃ₜ W₀.carrier := h
  have hmem : h₀ ((shapeOf W).tgt q) ∈ range (faceMap W₀) := by
    rw [range_faceMap, ← Brouwer.image_boundary_of_homeomorph ((𝓡∂ 1).prod (𝓡∂ 2)) _ h₀]
    refine mem_image_of_mem _ ?_
    rw [← range_faceMap]
    exact ⟨Sum.inl (Sum.inr q), rfl⟩
  obtain ⟨a, ha⟩ := hmem
  have h0 : ∀ {ε : ℝ}, 0 < ε → (halfLineMk 0).1 0 < ε := fun hε => by
    simpa [halfLineMk] using hε
  rcases a with (p | p) | (c | c)
  · have e : h ((shapeOf W).src p) = h ((shapeOf W).tgt q) :=
      ((hs p).trans (cylinderInCollar_zero p).symm).trans ha
    exact absurd (h.injective e) fun e' =>
      Set.disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar (mem_range_self _) ⟨_, e'.symm⟩
  · rw [show h ((shapeOf W).tgt q) = _ from ((cylinderOutCollar_zero p).symm.trans ha).symm]
  · have e : h ((shapeOf W).inSide c) = h ((shapeOf W).tgt q) := (hi c).trans ha
    obtain ⟨ε, hε, k⟩ := W.forget.exists_of_inCollar_eq_targetCollar_zero
    obtain ⟨x, hc, -⟩ := k _ _ q (h0 hε) (h.injective e)
    have hc' : c = (⟨1, right_mem_Icc.2 zero_le_one⟩, x) :=
      (cylinderDiffeomorph M).symm.injective
        (hc.trans (cylinderOutCollar_zero x))
    rw [← e, hi, hc']
  · have e : h ((shapeOf W).outSide c) = h ((shapeOf W).tgt q) := (ho c).trans ha
    obtain ⟨ε, hε, k⟩ := W.forget.exists_of_outCollar_eq_targetCollar_zero
    obtain ⟨x, hc, -⟩ := k _ _ q (h0 hε) (h.injective e)
    have hc' : c = (⟨1, right_mem_Icc.2 zero_le_one⟩, x) :=
      (cylinderDiffeomorph N).symm.injective
        (hc.trans (cylinderOutCollar_zero x))
    rw [← e, ho, hc']

end BordismPresentation.Model
