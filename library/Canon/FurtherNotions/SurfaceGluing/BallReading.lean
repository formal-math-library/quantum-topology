/-
Round balls with bands along their axes.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.OutwardArcBalls
import Canon.FurtherNotions.SurfaceGluing.AxisBands
import Canon.FurtherNotions.SurfaceGluing.ForkBall
import Mathlib.Analysis.Convex.PathConnected

/-!
# Round balls with bands along their axes

A filling of a surface may be a union of round balls, each with two bands that run out along the
`z`-axis and one coupon.

## Main definitions

* `FurtherNotions.SurfaceGluing.IsBallReading sphere U U' label shape B Ψ`: in the coordinates `Ψ` the
  filling `B` is such balls, with coupons of a given label and shape.

## Main results

* `FurtherNotions.SurfaceGluing.IsBallReading.isSpheres`: the marked points of the surface.
* `FurtherNotions.SurfaceGluing.IsBallReading.exists_coupon`: the coupons, if they are sectors.
* `FurtherNotions.SurfaceGluing.IsBallReading.sum`: two families of balls side by side.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Manifold
open DefectTQFT.FRS DefectTQFT DefectTQFT.ArcBall DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint ofSpace_spacePoint toE3_spacePoint)
open FurtherTheory.FRSGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- In the coordinates `Ψ` the filling `B` consists of round balls, with a band along each half of
their `z`-axes and one coupon of the given shape and label. -/
structure IsBallReading {H : DecoratedSurface C} {ι : Type} (sphere : ι → S2 → H.surface.carrier)
    (U U' : ι → C) (label : ι → Arrow C) (shape : unitSquare → ℝ × ℝ × ℝ)
    (B : DecoratedCobordism DecoratedSurface.empty H)
    (Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)) : Prop where
  isOpen : ∀ i, IsOpen {x | (Ψ x).1 = i}
  injective : Function.Injective Ψ
  range_eq : range Ψ = univ ×ˢ roundBall
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x => (Ψ x).2)
  preserves : B.toBordismB.orientation.Preserves
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fun x => (Ψ x).2)
  outEnd : ∀ i u, Ψ (B.toBordismB.outEnd (sphere i u)) = (i, spacePoint u)
  figure_fst : B.graph.figure.1 =
    {z | ∃ (i : ι) (b : Bool), ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ),
      ∃ c : ℝ, Ψ z.1 = (i, (0, 0, side b * r)) ∧ z.2.2.2 = (if b then U' i else U i) ∧
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.1 =
          ((0 : ℝ), (0 : ℝ), a * side b) ∧
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.2.1 = ((0 : ℝ), d, c)}
  figure_snd : B.graph.figure.2 =
    {w | ∃ i, w.2 = label i ∧ IsSameCoupon (fun q => (i, shape q)) (Ψ ∘ w.1)}

/-! ### Coordinates in balls -/

section

variable {ι : Type}

/-- The balls are closed. -/
theorem isClosed_ball {X : Type*} [TopologicalSpace X] {Ψ : X → ι × (ℝ × ℝ × ℝ)}
    (h : ∀ i, IsOpen {x | (Ψ x).1 = i}) (i : ι) : IsClosed {x | (Ψ x).1 = i} := by
  have h1 : {x | (Ψ x).1 = i}ᶜ = ⋃ j ∈ {j | j ≠ i}, {x | (Ψ x).1 = j} := by
    ext x
    simp
  exact ⟨h1 ▸ isOpen_biUnion fun j _ => h j⟩

/-- The round ball is connected. -/
theorem isPreconnected_roundBall : _root_.IsPreconnected roundBall := by
  refine ((starConvex_zero_iff.2 ?_).isPathConnected
    (by simp [roundBall])).isConnected.isPreconnected
  rintro ⟨x, y, z⟩ hp a h0 h1
  simp only [roundBall, mem_ofPred_eq, Prod.smul_mk, smul_eq_mul] at hp ⊢
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg x, sq_nonneg y, sq_nonneg z]

/-- A point of a compact union of balls is a limit where its coordinates are. -/
theorem tendsto_of_tendsto_ball {α X : Type*} [TopologicalSpace X] [CompactSpace X]
    {Ψ : X → ι × (ℝ × ℝ × ℝ)} (h : ∀ i, IsOpen {x | (Ψ x).1 = i}) (hinj : Function.Injective Ψ)
    (hc : Continuous fun x => (Ψ x).2) {l : Filter α} {f : α → X} {x : X}
    (h1 : ∀ᶠ a in l, (Ψ (f a)).1 = (Ψ x).1)
    (h2 : Tendsto (fun a => (Ψ (f a)).2) l (𝓝 (Ψ x).2)) : Tendsto f l (𝓝 x) := by
  let S : Set X := {y | (Ψ y).1 = (Ψ x).1}
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isClosed_ball h _).isCompact
  have hS : Topology.IsClosedEmbedding fun y : S => (Ψ y).2 :=
    (hc.comp continuous_subtype_val).isClosedEmbedding fun y z hyz =>
      Subtype.ext (hinj (Prod.ext (y.2.trans z.2.symm) hyz))
  refine tendsto_def.2 fun V hV => ?_
  have hV' : Subtype.val ⁻¹' V ∈ 𝓝 (⟨x, rfl⟩ : S) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hV
  rw [hS.isInducing.nhds_eq_comap] at hV'
  obtain ⟨W, hW, hWV⟩ := hV'
  filter_upwards [h1, h2 hW] with a ha haW
  exact hWV (show (⟨f a, ha⟩ : S) ∈ _ from haW)

/-- The sector lies in the round ball. -/
theorem sector_mem_roundBall (q : unitSquare) : sector q ∈ roundBall := by
  obtain ⟨-, h3, h4⟩ := q.2
  rw [sector_eq]
  show ((3 + (q : ℝ × ℝ).2) / 16 * Real.cos _) ^ 2 + (0 : ℝ) ^ 2 +
    ((3 + (q : ℝ × ℝ).2) / 16 * Real.sin _) ^ 2 ≤ 1
  rw [mul_pow, mul_pow, zero_pow two_ne_zero, add_zero, ← mul_add, Real.cos_sq_add_sin_sq]
  nlinarith

end

/-! ### The balls -/

namespace IsBallReading

variable {H : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C}
  {label : ι → Arrow C} {shape : unitSquare → ℝ × ℝ × ℝ}
  {B : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)}

/-- There is a marked point at each pole of the spheres. -/
theorem exists_mark (h : IsBallReading sphere U U' label shape B Ψ) (i : ι) (b : Bool) :
    ∃ m ∈ H.marks, m.pt = sphere i (ofSpace (pole b)) := by
  obtain ⟨hopen, hinj, hr, hsm, hP, hout, hfig, -⟩ := h
  obtain ⟨ε, hε, hsup, -, -⟩ := B.graph.exists_isStraightBelow_outCollar
  have hs : side b * side b = 1 := by cases b <;> norm_num [side]
  let p := B.toBordismB.outEnd (sphere i (ofSpace (pole b)))
  have hpole : Ψ p = (i, (0, 0, side b * 1)) := by
    have h0 : sqLength (pole b) = 1 := by cases b <;> simp [pole, sqLength]
    rw [hout, toE3_injective ((toE3_spacePoint _).trans (val_ofSpace_of_sqLength h0)), mul_one]
    rfl
  have : Nonempty B.toBordismB.carrier := ⟨p⟩
  have hmem : ∀ r ∈ Ioo (1 / 4 : ℝ) 1, ∃ x, Ψ x = (i, (0, 0, side b * r)) := fun r hr' => by
    refine hr.superset ⟨mem_univ _, ?_⟩
    show (0 : ℝ) ^ 2 + 0 ^ 2 + (side b * r) ^ 2 ≤ 1
    have h2 : (side b * r) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * hs
    nlinarith [hr'.1, hr'.2]
  choose! f hf using hmem
  have hI : Ioo (1 / 4 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 p) := by
    refine tendsto_of_tendsto_ball hopen hinj hsm.continuous ?_ ?_ <;> rw [hpole]
    · filter_upwards [hI] with r hr'
      rw [hf r hr']
    · refine Tendsto.congr' ?_ (((by fun_prop : Continuous fun r : ℝ =>
        ((0 : ℝ), (0 : ℝ), side b * r)).tendsto 1).mono_left nhdsWithin_le_nhds)
      filter_upwards [hI] with r hr'
      rw [hf r hr']
  by_contra! hm
  let O : Set B.toBordismB.carrier := B.toBordismB.outCollar '' ({q | halfLineCoord q.1 < ε} ∩
    Prod.snd ⁻¹' (MarkedPoint.pt '' H.marks)ᶜ)
  have hO : IsOpen O := B.toBordismB.isOpenEmbedding_outCollar.isOpenMap _
    ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
      ((H.finite_marks.image _).isClosed.isOpen_compl.preimage continuous_snd))
  have hp : p ∈ O := ⟨(halfLineMk 0, sphere i (ofSpace (pole b))),
    ⟨(halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε, fun ⟨m, hm1, hm2⟩ => hm m hm1 hm2⟩, rfl⟩
  obtain ⟨r, hrO, hr'⟩ := ((hlim.eventually_mem (hO.mem_nhds hp)).and hI).exists
  obtain ⟨q, ⟨hq, hqm⟩, hqr⟩ := hrO
  obtain ⟨L, hL, -⟩ := hP (f r)
  refine hqm ((hsup q hq).1 (hqr ▸ (B.graph.fst_mem_of_mem_figure (z := ⟨f r,
    L.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ) * side b), L.symm ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
      if b then U' i else U i⟩) (hfig.superset ⟨i, b, r, ⟨hr'.1.le, hr'.2⟩, 1, one_pos, 1, one_pos,
        0, hf r hr', rfl, (hL _).symm.trans (L.apply_symm_apply _),
          (hL _).symm.trans (L.apply_symm_apply _)⟩)).1))

/-- The bands run outwards along the axes. -/
theorem isAxisReading (h : IsBallReading sphere U U' label shape B Ψ) :
    IsAxisReading sphere (fun i b => if b then U' i else U i) 1 1 B Ψ where
  isOpen := h.isOpen
  contMDiff := h.contMDiff
  preserves := h.preserves
  outEnd := h.outEnd
  figure_fst z hz := by simpa using h.figure_fst.subset hz

/-- **The marked points.**  If the surface consists of the spheres, there are no others than those
at the poles: of the colour `U' i` in the north and `U i` in the south, positive and framed by the
direction of `y`. -/
theorem isSpheres (h : IsBallReading sphere U U' label shape B Ψ)
    (ho : ∀ i u, IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := H.surface) (sphere i) u)
    (hs : ∀ y, ∃ i u, sphere i u = y) : IsSpheres sphere U U' := by
  have key := fun m hm => h.isAxisReading.mark (Or.inl rfl) hs (m := m) hm
  have hinj : ∀ i j u v, sphere i u = sphere j v → i = j ∧ u = v := fun i j u v huv => by
    have h1 := (h.outEnd i u).symm.trans ((congrArg _ (congrArg _ huv)).trans (h.outEnd j v))
    refine ⟨congrArg Prod.fst h1, ?_⟩
    rw [← ofSpace_spacePoint u, ← ofSpace_spacePoint v]
    exact congrArg ofSpace (congrArg Prod.snd h1 :)
  refine ⟨ho, hinj, hs, fun i b => ?_, fun m hm => ?_⟩
  · obtain ⟨m, hm, hmp⟩ := h.exists_mark i b
    obtain ⟨hpos, j, b', hp, hc⟩ := key m hm
    obtain ⟨rfl, hb⟩ := hinj _ _ _ _ (hmp.symm.trans hp)
    have hq : ∀ b, sqLength (pole b) = 1 := fun b => by cases b <;> simp [pole, sqLength]
    obtain rfl : b = b' := by
      have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (ofSpace_injOn (hq b) (hq b') hb)
      revert h1
      cases b <;> cases b' <;> norm_num [pole]
    obtain ⟨d, hd, hv⟩ := h.isAxisReading.vec_eq (one_mul 1)
      (fun i u => (ho i u).1.mdifferentiableAt (by simp)) hs hm hp
    refine ⟨m, hm, hmp, ?_, hc, d, hd, by rwa [one_mul] at hv⟩
    revert hpos
    cases m.positive <;> norm_num [outward]
  · obtain ⟨-, i, b, hp, -⟩ := key m hm
    exact ⟨i, b, hp⟩

/-- **The coupons**, if they are sectors: each ball has its own.  The band of `U i` starts on the
left of its top base and that of `U' i` on the right, and it meets no band elsewhere. -/
theorem exists_coupon (h : IsBallReading sphere U U' label sector B Ψ) (i : ι) (u : S2) :
    ∃ w ∈ B.graph.figure.2, w.2 = label i ∧
      (∀ q, w.1 q ∈ connectedComponent (B.toBordismB.outEnd (sphere i u))) ∧
      ∀ (q : unitSquare) (X : C), (∃ z ∈ B.graph.figure.1, z.1 = w.1 q ∧ z.2.2.2 = X) ↔
        (q : ℝ × ℝ) = (1 / 6, 1) ∧ X = U i ∨ (q : ℝ × ℝ) = (5 / 6, 1) ∧ X = U' i := by
  obtain ⟨hop, hinj, hr, hsm, hP, hout, hfig, hc⟩ := h
  have hmem : ∀ q : unitSquare, ((i, sector q) : ι × (ℝ × ℝ × ℝ)) ∈ range Ψ := fun q =>
    hr.superset ⟨mem_univ _, sector_mem_roundBall q⟩
  choose w hw using hmem
  refine ⟨(w, label i), hc.symm.subset ⟨i, rfl, Homeomorph.refl _, fun q => hw q,
    fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩, rfl, fun q => ?_, fun q X => ?_⟩
  · let S : Set B.toBordismB.carrier := {x | (Ψ x).1 = i}
    have : CompactSpace S := isCompact_iff_compactSpace.1 (isClosed_ball hop i).isCompact
    have h1 : Continuous fun x : S => (Ψ x).2 := hsm.continuous.comp continuous_subtype_val
    have h2 : Function.Injective fun x : S => (Ψ x).2 := fun x y hxy =>
      Subtype.ext (hinj (Prod.ext (x.2.trans y.2.symm) hxy))
    have h3 : range (fun x : S => (Ψ x).2) = roundBall := by
      ext p
      refine ⟨?_, fun hp => ?_⟩
      · rintro ⟨x, rfl⟩
        exact (hr.subset (mem_range_self x.1)).2
      · obtain ⟨x, hx⟩ := hr.superset (show (i, p) ∈ univ ×ˢ roundBall from ⟨trivial, hp⟩)
        exact ⟨⟨x, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
    have hS : _root_.IsPreconnected S := by
      refine isPreconnected_iff_preconnectedSpace.2 ⟨?_⟩
      rw [← (h1.isClosedEmbedding h2).isInducing.isPreconnected_image, image_univ, h3]
      exact isPreconnected_roundBall
    exact hS.subset_connectedComponent (congrArg Prod.fst (hout i u)) (congrArg Prod.fst (hw q))
  · constructor
    · rintro ⟨z, hz, hzq, rfl⟩
      obtain ⟨j, b, r, hr', -, -, -, -, -, hp, hX, -⟩ := hfig.subset hz
      rw [hzq, hw, Prod.mk.injEq] at hp
      obtain ⟨rfl, hp⟩ := hp
      obtain ⟨-, hq⟩ := (sector_eq_iff hr'.1).1 hp
      rw [hq, hX]
      cases b
      · left
        norm_num [side]
      · right
        norm_num [side]
    · have key : ∀ b : Bool, (q : ℝ × ℝ) = (1 / 2 + side b / 3, 1) → X = (if b then U' i else U i) →
          ∃ z ∈ B.graph.figure.1, z.1 = w q ∧ z.2.2.2 = X := fun b hq hX => by
        obtain ⟨L, hL, -⟩ := hP (w q)
        exact ⟨⟨w q, L.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ) * side b),
          L.symm ((0 : ℝ), (1 : ℝ), (0 : ℝ)), X⟩, hfig.superset ⟨i, b, 1 / 4,
            ⟨le_rfl, by norm_num⟩, 1, one_pos, 1, one_pos, 0,
            (hw q).trans (congrArg _ ((sector_eq_iff le_rfl).2 ⟨rfl, hq⟩)), hX,
            (hL _).symm.trans (L.apply_symm_apply _), (hL _).symm.trans (L.apply_symm_apply _)⟩,
          rfl, rfl⟩
      rintro (⟨hq, hX⟩ | ⟨hq, hX⟩)
      · exact key false (hq.trans (by norm_num [side])) hX
      · exact key true (hq.trans (by norm_num [side])) hX

end IsBallReading

section

variable {H H' : DecoratedSurface C} {ι ι' : Type} {sphere : ι → S2 → H.surface.carrier}
  {sphere' : ι' → S2 → H'.surface.carrier} {U V : ι ⊕ ι' → C} {label : ι ⊕ ι' → Arrow C}
  {shape : unitSquare → ℝ × ℝ × ℝ} {B : DecoratedCobordism DecoratedSurface.empty H}
  {B' : DecoratedCobordism DecoratedSurface.empty H'}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {Ψ' : B'.toBordismB.carrier → ι' × (ℝ × ℝ × ℝ)}

/-- Two families of balls side by side. -/
theorem IsBallReading.sum (h : IsBallReading sphere (fun i => U (.inl i)) (fun i => V (.inl i))
      (fun i => label (.inl i)) shape B Ψ)
    (h' : IsBallReading sphere' (fun i => U (.inr i)) (fun i => V (.inr i))
      (fun i => label (.inr i)) shape B' Ψ') :
    IsBallReading (H := H.sum H') (Sum.elim (fun i u => Sum.inl (sphere i u))
      fun i u => Sum.inr (sphere' i u)) U V label shape (unionFilling B B')
      (sumReading Ψ Ψ') where
  isOpen := by
    rintro (i | i)
    · exact (congrArg IsOpen (sumReading_fst_eq_inl i)).mpr (isOpenMap_inl _ (h.isOpen i))
    · exact (congrArg IsOpen (sumReading_fst_eq_inr i)).mpr (isOpenMap_inr _ (h'.isOpen i))
  injective := by
    rintro (x | x) (y | y) e <;> simp only [sumReading, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
    · exact congrArg Sum.inl (h.injective (Prod.ext e.1 e.2))
    · exact congrArg Sum.inr (h'.injective (Prod.ext e.1 e.2))
  range_eq := by
    ext ⟨i, p⟩
    constructor
    · rintro ⟨x | x, e⟩
      · exact ⟨trivial, (congrArg Prod.snd e :) ▸ (h.range_eq.subset (mem_range_self x)).2⟩
      · exact ⟨trivial, (congrArg Prod.snd e :) ▸ (h'.range_eq.subset (mem_range_self x)).2⟩
    · rintro ⟨-, hp⟩
      rcases i with i | i
      · obtain ⟨x, hx⟩ := h.range_eq.superset (show (i, p) ∈ univ ×ˢ roundBall from ⟨trivial, hp⟩)
        exact ⟨Sum.inl x, by simp [sumReading, hx]⟩
      · obtain ⟨x, hx⟩ := h'.range_eq.superset (show (i, p) ∈ univ ×ˢ roundBall from ⟨trivial, hp⟩)
        exact ⟨Sum.inr x, by simp [sumReading, hx]⟩
  contMDiff := by
    refine (h.contMDiff.sumElim h'.contMDiff).congr ?_
    rintro (x | x) <;> rfl
  preserves := by
    exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨h.preserves, h'.preserves⟩
  outEnd := by
    rintro (i | i) u
    · have e := h.outEnd i u
      exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst e)) (congrArg Prod.snd e :)
    · have e := h'.outEnd i u
      exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst e)) (congrArg Prod.snd e :)
  figure_fst := by
    have hl : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x),
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (sumReading Ψ Ψ' z).2) (Sum.inl x) v =
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (Ψ z).2) x v := fun x v =>
      (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡∂ (2 + 1)) (I₂ := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (fun z => (sumReading Ψ Ψ' z).2) x) v).symm
    have hr' : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x),
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (sumReading Ψ Ψ' z).2) (Sum.inr x) v =
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (Ψ' z).2) x v := fun x v =>
      (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡∂ (2 + 1)) (I₂ := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (fun z => (sumReading Ψ Ψ' z).2) x) v).symm
    have il : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inl : B.toBordismB.carrier → B.toBordismB.carrier ⊕ B'.toBordismB.carrier) x v = v :=
      fun x v => by
        have e := Manifold.mfderiv_inl_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1))
          (M := B.toBordismB.carrier) (M' := B'.toBordismB.carrier) id x
        rw [mfderiv_id] at e
        exact DFunLike.congr_fun e v
    have ir : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inr : B'.toBordismB.carrier → B.toBordismB.carrier ⊕ B'.toBordismB.carrier) x v = v :=
      fun x v => by
        have e := Manifold.mfderiv_inr_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1))
          (M := B.toBordismB.carrier) (M' := B'.toBordismB.carrier) id x
        rw [mfderiv_id] at e
        exact DFunLike.congr_fun e v
    refine (CobordismGraph.figure_juxtapose_fst (δ := 1 / 8) (hδ := ⟨by norm_num, le_rfl⟩)
      B.graph B'.graph).trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro (⟨⟨x, τ, n, X⟩, hz, rfl⟩ | ⟨⟨x, τ, n, X⟩, hz, rfl⟩)
      · rw [h.figure_fst] at hz
        obtain ⟨i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hn⟩ := hz
        refine ⟨Sum.inl i, b, r, hr, a, ha, d, hd, c, Prod.ext (congrArg Sum.inl
          (congrArg Prod.fst hp)) (congrArg Prod.snd hp :), hX, ?_, ?_⟩
        · exact (congrArg _ (il x τ)).trans ((hl x τ).trans hτ)
        · exact (congrArg _ (il x n)).trans ((hl x n).trans hn)
      · rw [h'.figure_fst] at hz
        obtain ⟨i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hn⟩ := hz
        refine ⟨Sum.inr i, b, r, hr, a, ha, d, hd, c, Prod.ext (congrArg Sum.inr
          (congrArg Prod.fst hp)) (congrArg Prod.snd hp :), hX, ?_, ?_⟩
        · exact (congrArg _ (ir x τ)).trans ((hr' x τ).trans hτ)
        · exact (congrArg _ (ir x n)).trans ((hr' x n).trans hn)
    · obtain ⟨x | x, τ, n, X⟩ := z
      · rintro ⟨i | i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hn⟩
        · refine Or.inl ⟨⟨x, τ, n, X⟩, ?_, figurePoint_ext rfl (il x τ) (il x n) X⟩
          rw [h.figure_fst]
          exact ⟨i, b, r, hr, a, ha, d, hd, c, Prod.ext (Sum.inl_injective (congrArg Prod.fst hp))
            (congrArg Prod.snd hp :), hX, (hl x τ).symm.trans hτ, (hl x n).symm.trans hn⟩
        · exact (Sum.inl_ne_inr (congrArg Prod.fst hp)).elim
      · rintro ⟨i | i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hn⟩
        · exact (Sum.inr_ne_inl (congrArg Prod.fst hp)).elim
        · refine Or.inr ⟨⟨x, τ, n, X⟩, ?_, figurePoint_ext rfl (ir x τ) (ir x n) X⟩
          rw [h'.figure_fst]
          exact ⟨i, b, r, hr, a, ha, d, hd, c, Prod.ext (Sum.inr_injective (congrArg Prod.fst hp))
            (congrArg Prod.snd hp :), hX, (hr' x τ).symm.trans hτ, (hr' x n).symm.trans hn⟩
  figure_snd := by
    refine (CobordismGraph.figure_juxtapose_snd (δ := 1 / 8) (hδ := ⟨by norm_num, le_rfl⟩)
      B.graph B'.graph).trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [h.figure_snd] at hw
        obtain ⟨i, hi, ρ, hρ, e⟩ := hw
        exact ⟨Sum.inl i, hi, ρ, fun q => Prod.ext (congrArg Sum.inl (congrArg Prod.fst (hρ q)))
          (congrArg Prod.snd (hρ q) :), e⟩
      · rw [h'.figure_snd] at hw
        obtain ⟨i, hi, ρ, hρ, e⟩ := hw
        exact ⟨Sum.inr i, hi, ρ, fun q => Prod.ext (congrArg Sum.inr (congrArg Prod.fst (hρ q)))
          (congrArg Prod.snd (hρ q) :), e⟩
    · obtain ⟨w, X⟩ := z
      rintro ⟨i | i, hi, ρ, hρ, e⟩
      · have hw : ∀ q, ∃ x, Sum.inl x = w q := fun q => by
          have hq := congrArg Prod.fst (hρ q)
          obtain ⟨x, -, hx⟩ := (sumReading_fst_eq_inl (Ψ := Ψ) (Ψ' := Ψ') i).subset hq
          exact ⟨x, hx⟩
        choose w' hw' using hw
        obtain rfl : Sum.inl ∘ w' = w := funext hw'
        refine Or.inl ⟨(w', X), ?_, rfl⟩
        rw [h.figure_snd]
        exact ⟨i, hi, ρ, fun q => Prod.ext (Sum.inl_injective (congrArg Prod.fst (hρ q)))
          (congrArg Prod.snd (hρ q) :), e⟩
      · have hw : ∀ q, ∃ x, Sum.inr x = w q := fun q => by
          have hq := congrArg Prod.fst (hρ q)
          obtain ⟨x, -, hx⟩ := (sumReading_fst_eq_inr (Ψ := Ψ) (Ψ' := Ψ') i).subset hq
          exact ⟨x, hx⟩
        choose w' hw' using hw
        obtain rfl : Sum.inr ∘ w' = w := funext hw'
        refine Or.inr ⟨(w', X), ?_, rfl⟩
        rw [h'.figure_snd]
        exact ⟨i, hi, ρ, fun q => Prod.ext (Sum.inr_injective (congrArg Prod.fst (hρ q)))
          (congrArg Prod.snd (hρ q) :), e⟩

end

/-- Balls with other names. -/
theorem IsBallReading.congr {H : DecoratedSurface C} {α β : Type} (e : α ≃ β) {U V : β → C}
    {label : β → Arrow C} {shape : unitSquare → ℝ × ℝ × ℝ} {sphere : α → S2 → H.surface.carrier}
    {B : DecoratedCobordism DecoratedSurface.empty H}
    {Ψ : B.toBordismB.carrier → α × (ℝ × ℝ × ℝ)}
    (h : IsBallReading sphere (fun i => U (e i)) (fun i => V (e i)) (fun i => label (e i)) shape B
      Ψ) :
    IsBallReading (fun i => sphere (e.symm i)) U V label shape B
      (fun x => (e (Ψ x).1, (Ψ x).2)) where
  isOpen i := by
    obtain ⟨i, rfl⟩ := e.surjective i
    simpa using h.isOpen i
  injective x y hxy := h.injective (Prod.ext (e.injective (congrArg Prod.fst hxy))
    (congrArg Prod.snd hxy :))
  range_eq := by
    ext ⟨i, p⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    refine Iff.trans ⟨?_, ?_⟩ (Set.ext_iff.1 h.range_eq (i, p))
    · rintro ⟨x, hx⟩
      exact ⟨x, Prod.ext (e.injective (congrArg Prod.fst hx)) (congrArg Prod.snd hx :)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Prod.ext (congrArg e (congrArg Prod.fst hx)) (congrArg Prod.snd hx :)⟩
  contMDiff := h.contMDiff
  preserves := h.preserves
  outEnd i u := by
    have := h.outEnd (e.symm i) u
    rw [this, e.apply_symm_apply]
  figure_fst := by
    refine h.figure_fst.trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨i, b, r, hr, a, ha, d, hd, c, hp, h⟩
      exact ⟨e i, b, r, hr, a, ha, d, hd, c, Prod.ext (congrArg e (congrArg Prod.fst hp))
        (congrArg Prod.snd hp :), h⟩
    · rintro ⟨i, b, r, hr, a, ha, d, hd, c, hp, h⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      exact ⟨i, b, r, hr, a, ha, d, hd, c, Prod.ext (e.injective (congrArg Prod.fst hp))
        (congrArg Prod.snd hp :), h⟩
  figure_snd := by
    refine h.figure_snd.trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨i, hi, ρ, hρ, h⟩
      exact ⟨e i, hi, ρ, fun q => Prod.ext (congrArg e (congrArg Prod.fst (hρ q)))
        (congrArg Prod.snd (hρ q) :), h⟩
    · rintro ⟨i, hi, ρ, hρ, h⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      exact ⟨i, hi, ρ, fun q => Prod.ext (e.injective (congrArg Prod.fst (hρ q)))
        (congrArg Prod.snd (hρ q) :), h⟩

end FurtherNotions.SurfaceGluing

end
