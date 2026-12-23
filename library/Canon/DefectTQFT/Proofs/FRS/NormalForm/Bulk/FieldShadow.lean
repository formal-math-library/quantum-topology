/-
The shadow of a network next to the field of a bulk insertion.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Moved
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.ClearPlane
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.EndGraph
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart

/-!
# The shadow next to a field

In the chart of a bulk insertion of a network of the prescription the shadow is, near the square
of the field, that square and two graphs over the verticals, which are the ends of the middle and
of the outgoing ribbon; nothing else of the network is near, and all is deeper than the collar.

## Main results

* `DefectTQFT.FRS.Network.exists_fieldShadow`: this neighbourhood.
-/

open CategoryTheory Set Function
open RibbonGraphB (unitSquare level outward)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- A linear map to the tangent plane which takes the axes to a positive pair is bijective. -/
theorem bijective_of_isPositivePair {p : X.carrier} {L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsPositivePair X.orientation p (L (1, 0)) (L (0, 1))) : Bijective L := by
  obtain ⟨e, he, -⟩ := h
  have hli : LinearIndependent ℝ ![L (1, 0), L (0, 1)] :=
    (linearIndependent_equiv (finCongr finrank_euclideanSpace_fin)).1
      ((funext he : ⇑e = _) ▸ e.linearIndependent)
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by simp
    rw [e, map_add, map_smul, map_smul] at hv
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli v.1 v.2 hv
    exact Prod.ext h1 h2
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) ?_).1 hinj⟩
  simp

omit [RightRigidCategory C] in
/-- A curve of the world sheet in a chart at one of its points. -/
theorem exists_chartCurve {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hinj : InjOn Φ O) (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O)
    (hpos : ∀ q ∈ O, IsPositivePair X.orientation (Φ q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (0, 1)))
    {f : ℝ → X.carrier} (hf : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ O) (he : f t = Φ q) :
    ∃ ε > (0 : ℝ), ∀ a b, a < b → t ∈ Icc a b → Icc a b ⊆ Icc 0 1 →
      Icc a b ⊆ Icc (t - ε) (t + ε) → ∃ ζ : ℝ → ℝ × ℝ,
        ContDiffOn ℝ ∞ ζ (Icc a b) ∧ ζ t = q ∧ (∀ s ∈ Icc a b, ζ s ∈ O ∧ Φ (ζ s) = f s) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (derivWithin ζ (Icc a b) t) =
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  have hbij : ∀ x ∈ O, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ x) := fun x hx =>
    bijective_of_isPositivePair (hpos x hx)
  have hOi : O ⊆ (𝓘(ℝ, ℝ × ℝ)).interior (ℝ × ℝ) := fun x _ =>
    BoundarylessManifold.isInteriorPoint
  obtain ⟨hopen, -⟩ :=
    Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv (I := 𝓡∂ 2) hO hOi hsm hbij
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hf.continuousOn t ht).preimage_mem_nhdsWithin
      (hopen.mem_nhds (he ▸ mem_image_of_mem Φ hq)))
  refine ⟨ε / 2, half_pos hε, fun a b hab htab hsub hnear => ?_⟩
  have hin : ∀ s ∈ Icc a b, f s ∈ Φ '' O := fun s hs => hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(hnear hs).1, (hnear hs).2], hsub hs⟩
  set ζ : ℝ → ℝ × ℝ := fun s => invFunOn Φ O (f s)
  have hval : ∀ s ∈ Icc a b, ζ s ∈ O ∧ Φ (ζ s) = f s := fun s hs =>
    ⟨invFunOn_mem (hin s hs), invFunOn_eq (hin s hs)⟩
  have hζt : ζ t = q := by
    show invFunOn Φ O (f t) = q
    rw [he, hinj.leftInvOn_invFunOn hq]
  have hζ : ContDiffOn ℝ ∞ ζ (Icc a b) := contMDiffOn_iff_contDiffOn.1 fun s hs => by
    have h1 := Clasper.SupportedIsotopy.contMDiffAt_invFunOn (I := 𝓡∂ 2) hO hOi hsm hinj hbij
      (hval s hs).1
    rw [(hval s hs).2] at h1
    exact h1.comp_contMDiffWithinAt s ((hf s (hsub hs)).mono hsub)
  refine ⟨ζ, hζ, hζt, hval, ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) t :=
    (uniqueDiffOn_Icc hab t htab).uniqueMDiffWithinAt
  have hdf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) t :=
    (hf t ht).mdifferentiableWithinAt (by simp)
  rw [← mfderivWithin_subset hsub hu hdf,
    mfderivWithin_congr (f := Φ ∘ ζ) (f₁ := f) (fun s hs => (hval s hs).2.symm)
      (hval t htab).2.symm]
  have h1 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡∂ 2)
    (f := ζ) (g := Φ) (s := Icc a b) t
    ((hsm.contMDiffAt (hO.mem_nhds (hval t htab).1)).mdifferentiableAt (by simp))
    ((hζ t htab).differentiableWithinAt (by simp)).mdifferentiableWithinAt hu
  rw [h1, hζt, mfderivWithin_eq_fderivWithin]
  rfl

namespace Network

variable {N : Network X}

/-- At a square which is affine in a chart an attached ribbon crosses the horizontals. -/
theorem climb_of_isAttachedAt {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O) {c : Fin N.graph.coupons}
    (hpl : ∀ q ∈ unitSquare, N.plaque c q = Φ (4 * q.1, 1 + q.2))
    {f : ℝ → X.carrier × ℝ} (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {e top : Bool} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hmem : (4 * x, 1 + level top) ∈ O)
    (h : IsAttachedAt f ν (N.plaque c) e top x) {v : ℝ × ℝ}
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (4 * x, 1 + level top)))
    (hv : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (4 * x, 1 + level top) v =
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => (f s).1) (Icc 0 1) (level e) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))) :
    0 < -outward e * outward top * v.2 := by
  obtain ⟨-, ⟨a, β, hβ, hvel⟩, -⟩ := h
  set p : ℝ × ℝ := (x, level top)
  have hp : p ∈ unitSquare := ⟨hx, by cases top <;> simp [p, level]⟩
  have hlev : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have haff : HasFDerivAt (fun q : ℝ × ℝ => ((4 * q.1, 1 + q.2) : ℝ × ℝ)) A p :=
    (hasFDerivAt_fst.const_mul 4).prodMk (hasFDerivAt_snd.const_add 1)
  have hup : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare p :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) p hp).uniqueMDiffWithinAt
  have hsq : ∀ w : ℝ × ℝ, squareDeriv (N.plaque c) p w =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (4 * x, 1 + level top) (4 * w.1, w.2) :
        EuclideanSpace ℝ (Fin 2)) := fun w => by
    have h1 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡∂ 2)
      (f := fun q : ℝ × ℝ => ((4 * q.1, 1 + q.2) : ℝ × ℝ)) (g := Φ) (s := unitSquare) p
      ((hsm.contMDiffAt (hO.mem_nhds hmem)).mdifferentiableAt (by simp))
      haff.hasFDerivWithinAt.hasMFDerivWithinAt.mdifferentiableWithinAt hup
    rw [haff.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hup] at h1
    exact congrArg (fun L => L w) ((mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ 2)
      (f := Φ ∘ fun q : ℝ × ℝ => ((4 * q.1, 1 + q.2) : ℝ × ℝ)) (f₁ := N.plaque c) hpl
      (hpl p hp)).trans h1)
  have hfst : (curveVelocity f (level e)).1 =
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => (f s).1) (Icc 0 1) (level e) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := by
    have h1 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓡∂ 2) (g := Prod.fst) (f := f) (s := Icc (0 : ℝ) 1) (level e) mdifferentiableAt_fst
      ((hf _ hlev).mdifferentiableWithinAt (by simp))
      ((uniqueDiffOn_Icc zero_lt_one _ hlev).uniqueMDiffWithinAt)
    rw [mfderiv_fst] at h1
    exact (congrArg (fun L => L (1 : ℝ)) h1).symm
  have h1 : (-outward e) • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (4 * x, 1 + level top) v :
      EuclideanSpace ℝ (Fin 2)) =
      a • squareDeriv (N.plaque c) p (1, 0) +
        (β * outward top) • squareDeriv (N.plaque c) p (0, 1) := by
    rw [hv, ← hfst]
    exact congrArg Prod.fst hvel
  rw [hsq, hsq] at h1
  set L := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (4 * x, 1 + level top)
  have h2 : L ((-outward e) • v) =
      L (a • ((4 * 1, 0) : ℝ × ℝ) + (β * outward top) • ((4 * 0, 1) : ℝ × ℝ)) :=
    ((L.map_smul _ v).trans h1).trans ((L.map_add _ _).trans
      (congrArg₂ (· + ·) (L.map_smul a _) (L.map_smul _ _))).symm
  have h3 := congrArg Prod.snd (hinj h2)
  simp at h3
  cases e <;> cases top <;> simp_all [outward]

/-- The ribbons at the bottom and the top base of a bulk field. -/
theorem bulkField_legs {c : Fin N.graph.coupons} {b : X.Bulk} (hk : N.kind c = .bulkField b)
    (hsh : N.HasShape c) :
    ∃ u m v t, N.graph.legs c false = [(u, true), (m, true), (v, true)] ∧
      N.graph.legs c true = [(t, false)] := by
  obtain ⟨bot, top, ⟨h1, h2⟩, hb, ht, -⟩ := hsh
  rw [hk] at hb ht
  simp only [CouponKind.bottom, CouponKind.top, List.map_eq_cons_iff, List.map_eq_nil_iff] at hb ht
  obtain ⟨u, _, rfl, -, m, _, rfl, -, v, _, rfl, -, rfl⟩ := hb
  obtain ⟨t, _, rfl, -, rfl⟩ := ht
  exact ⟨u, m, v, t, by simp [h1], by simp [h2]⟩

/-- A ribbon end on a base is on no other place. -/
theorem eq_of_bulk_leg {c c' : Fin N.graph.coupons} {i j : ℕ} {r : Fin N.graph.ribbons}
    (h : (N.graph.legs c false)[i]? = some (r, true))
    (h' : (N.graph.legs c' false)[j]? = some (r, true)) : c = c' ∧ i = j := by
  obtain ⟨rfl, -⟩ := N.graph.eq_of_mem_legs (List.mem_of_getElem? h) (List.mem_of_getElem? h')
  have hi := (List.getElem?_eq_some_iff.1 h).1
  exact ⟨rfl, (List.getElem?_inj hi (N.graph.legs_nodup c false)).1 (h.trans h'.symm)⟩

/-- The shadow off the points of the field square and off the final parts of two ribbons. -/
def restShadow (N : Network X) (c : Fin N.graph.coupons) (m t : Fin N.graph.ribbons) (a b : ℝ) :
    Set X.carrier :=
  (⋃ c', ⋃ (_ : c' ≠ c), N.plaque c' '' unitSquare) ∪
    ⋃ r, ⋃ (_ : N.IsPlanar r),
      (fun s => (N.strand r s).1) '' {s ∈ Icc (0 : ℝ) 1 | (r = m → s ≤ a) ∧ (r = t → b ≤ s)}

/-- The rest of the shadow is closed. -/
theorem isClosed_restShadow {c : Fin N.graph.coupons} {m t : Fin N.graph.ribbons} {a b : ℝ} :
    IsClosed (N.restShadow c m t a b) := by
  refine (isClosed_iUnion_of_finite fun c' => isClosed_iUnion_of_finite fun _ =>
    (N.isCompact_image_plaque c').isClosed).union (isClosed_iUnion_of_finite fun r =>
      isClosed_iUnion_of_finite fun _ => (IsCompact.image_of_continuousOn ?_
        ((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn).mono
          fun s hs => hs.1)).isClosed)
  refine isCompact_Icc.of_isClosed_subset ?_ fun s hs => hs.1
  refine isClosed_Icc.inter ((?_ : IsClosed {s : ℝ | r = m → s ≤ a}).inter
    (?_ : IsClosed {s : ℝ | r = t → b ≤ s}))
  · by_cases hr : r = m
    · simp only [hr, forall_true_left]
      exact isClosed_le continuous_id continuous_const
    · simp [hr]
  · by_cases hr : r = t
    · simp only [hr, forall_true_left]
      exact isClosed_le continuous_const continuous_id
    · simp [hr]

/-- **The shadow next to a field**, in a chart in which the field is affine and the vertical
ribbons end at their slots. -/
theorem exists_fieldShadow {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
    (ha : N.IsAssembled) (hd : IsCollar depth proj) (hs : N.IsShiftedBoundary depth proj)
    (hslice : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0)
    {b : X.Bulk} {c : Fin N.graph.coupons} (hk : N.kind c = .bulkField b)
    {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hsub : fieldRect ⊆ O)
    (hinj : InjOn Φ O) (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O)
    (hpos : ∀ q ∈ O, IsPositivePair X.orientation (Φ q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (0, 1)))
    (hpl : ∀ q ∈ unitSquare, N.plaque c q = Φ (4 * q.1, 1 + q.2))
    (hend : ∀ above r, N.IsVertical b above r → (N.strand r 1).1 = Φ (columnSlot above, 1)) :
    ∃ (G₁ G₂ : ℝ → ℝ) (U : Set (ℝ × ℝ)), ContDiff ℝ ∞ G₁ ∧ ContDiff ℝ ∞ G₂ ∧
      G₁ 1 ∈ Ioo (1 : ℝ) 3 ∧ G₂ 2 ∈ Ioo (0 : ℝ) 4 ∧ IsOpen U ∧ fieldRect ⊆ U ∧ U ⊆ O ∧
      ∀ q ∈ U, 1 < depth (Φ q) ∧ (∀ c', c' ≠ c → Φ q ∉ N.plaque c' '' unitSquare) ∧
        (Φ q ∈ N.shadow ↔ q ∈ fieldStar G₁ G₂) := by
  obtain ⟨u, m, v, t, hbot, htop⟩ := bulkField_legs hk (ha.1 c)
  -- the places of the legs
  obtain ⟨xs, hxs, hxI, hF⟩ := N.legs_attached c false
  obtain ⟨ys, -, hyI, hF'⟩ := N.legs_attached c true
  rw [hbot] at hF
  rw [htop] at hF'
  obtain ⟨xu, l₁, hau, hF₁, rfl⟩ := List.forall₂_cons_left_iff.1 hF
  obtain ⟨xm, l₂, ham, hF₂, rfl⟩ := List.forall₂_cons_left_iff.1 hF₁
  obtain ⟨xv, l₃, hav, hF₃, rfl⟩ := List.forall₂_cons_left_iff.1 hF₂
  obtain rfl := List.forall₂_nil_left_iff.1 hF₃
  obtain ⟨xt, l₄, hat, hF₄, rfl⟩ := List.forall₂_cons_left_iff.1 hF'
  obtain rfl := List.forall₂_nil_left_iff.1 hF₄
  have hxu := hxI xu (by simp)
  have hxm := hxI xm (by simp)
  have hxv := hxI xv (by simp)
  have hxt := hyI xt (by simp)
  rw [List.sortedLT_iff_pairwise] at hxs
  simp at hxs
  have hmemRect : ∀ {x : ℝ} (top : Bool), x ∈ Icc (0 : ℝ) 1 →
      ((4 * x, 1 + level top) : ℝ × ℝ) ∈ fieldRect := fun {x} top hx => by
    cases top <;> refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩ <;> norm_num [level]
  have hslot : ∀ above r x, N.IsVertical b above r → x ∈ Icc (0 : ℝ) 1 →
      IsAttachedAt (N.strand r) (N.framing r) (N.plaque c) true false x →
        4 * x = columnSlot above := fun above r x hv hx hat => by
    have h1 : (N.strand r 1).1 = Φ (4 * x, 1 + level false) := by
      rw [← hpl (x, level false) ⟨hx, by simp [level]⟩]
      exact congrArg Prod.fst hat.1
    have h2 := hinj (hsub (hmemRect false hx))
      (hsub (by cases above <;> constructor <;> constructor <;> norm_num [columnSlot]))
      (h1.symm.trans (hend above r hv))
    exact congrArg Prod.fst h2
  have hu : xu = 1 / 4 := by
    have := hslot true u xu ⟨c, hk, by simp [hbot]⟩ (Ioo_subset_Icc_self hxu) hau
    simp [columnSlot] at this
    linarith
  have hv : xv = 3 / 4 := by
    have := hslot false v xv ⟨c, hk, by simp [hbot]⟩ (Ioo_subset_Icc_self hxv) hav
    simp [columnSlot] at this
    linarith
  -- the middle and the top ribbon are planar
  have hmp : N.IsPlanar m := by
    rintro p above ⟨c', -, hl⟩
    have h := (eq_of_bulk_leg hl (show (N.graph.legs c false)[1]? = some (m, true) by
      simp [hbot])).2
    cases above <;> simp at h
  have htp : N.IsPlanar t := by
    intro p above hv
    have hfree : ¬ N.graph.IsFree (t, false) := fun hf =>
      hf.2 c true (by rw [htop]; simp)
    exact hfree ((ha.2.2.2.2.2 t false).2 ⟨rfl, Or.inl ⟨p, above, hv⟩⟩)
  obtain ⟨ce, hce, htedge⟩ : ∃ ce, N.kind ce = .edge ∧ (t, true) ∈ N.graph.legs ce false := by
    have h := ha.2.2.2.2.1 c 0 t (show (N.graph.legs c true)[0]? = some (t, false) by simp [htop])
    simp only [HasTarget, hk] at h
    exact h
  have hmt : m ≠ t := by
    rintro rfl
    obtain ⟨rfl, -⟩ := N.graph.eq_of_mem_legs htedge (show (m, true) ∈ N.graph.legs c false by
      simp [hbot])
    rw [hk] at hce
    simp at hce
  -- the final parts in the chart
  have hmO := hsub (hmemRect false (Ioo_subset_Icc_self hxm))
  have htO := hsub (hmemRect true (Ioo_subset_Icc_self hxt))
  have hcurve : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => (N.strand r s).1) (Icc 0 1) :=
    fun r => contMDiff_fst.comp_contMDiffOn (N.strand_contMDiffOn r)
  have hm1 : (N.strand m 1).1 = Φ (4 * xm, 1 + level false) := by
    rw [← hpl (xm, level false) ⟨Ioo_subset_Icc_self hxm, by simp [level]⟩]
    exact congrArg Prod.fst ham.1
  have ht1 : (N.strand t 0).1 = Φ (4 * xt, 1 + level true) := by
    rw [← hpl (xt, level true) ⟨Ioo_subset_Icc_self hxt, by simp [level]⟩]
    exact congrArg Prod.fst hat.1
  obtain ⟨ε₁, hε₁, hch₁⟩ := exists_chartCurve hO hinj hsm hpos (hcurve m)
    (right_mem_Icc.2 zero_le_one) hmO hm1
  obtain ⟨ε₂, hε₂, hch₂⟩ := exists_chartCurve hO hinj hsm hpos (hcurve t)
    (left_mem_Icc.2 zero_le_one) htO ht1
  set a₁ := max 0 (1 - ε₁)
  have ha₁ : a₁ < 1 := max_lt one_pos (by linarith)
  obtain ⟨ζ₁, hζ₁, hζ₁1, hζ₁Φ, hζ₁d⟩ := hch₁ a₁ 1 ha₁ (right_mem_Icc.2 ha₁.le)
    (Icc_subset_Icc_left (le_max_left _ _))
    (Icc_subset_Icc (le_max_right _ _) (by linarith))
  set b₂ := min 1 ε₂
  have hb₂ : 0 < b₂ := lt_min one_pos hε₂
  obtain ⟨ζ₂, hζ₂, hζ₂0, hζ₂Φ, hζ₂d⟩ := hch₂ 0 b₂ hb₂ (left_mem_Icc.2 hb₂.le)
    (Icc_subset_Icc_right (min_le_left _ _))
    (Icc_subset_Icc (by linarith) ((min_le_right 1 ε₂).trans_eq (zero_add ε₂).symm))
  have hlev : level false = 0 ∧ level true = 1 := ⟨rfl, rfl⟩
  have hclimb₁ : 0 < (derivWithin ζ₁ (Icc a₁ 1) 1).2 := by
    have h := climb_of_isAttachedAt hO hsm hpl (N.strand_contMDiffOn m)
      (Ioo_subset_Icc_self hxm) hmO ham (bijective_of_isPositivePair (hpos _ hmO)).injective
      (v := derivWithin ζ₁ (Icc a₁ 1) 1) hζ₁d
    simpa [outward] using h
  have hclimb₂ : 0 < (derivWithin ζ₂ (Icc 0 b₂) 0).2 := by
    have h := climb_of_isAttachedAt hO hsm hpl (N.strand_contMDiffOn t)
      (Ioo_subset_Icc_self hxt) htO hat (bijective_of_isPositivePair (hpos _ htO)).injective
      (v := derivWithin ζ₂ (Icc 0 b₂) 0) hζ₂d
    simpa [outward] using h
  obtain ⟨G₁, hG₁, hG₁1, a, ha', hev₁⟩ := exists_graph_of_last ha₁ hζ₁ hclimb₁
  obtain ⟨G₂, hG₂, hG₂2, b', hb', hev₂⟩ := exists_graph_of_first hb₂ hζ₂ hclimb₂
  rw [hζ₁1, hlev.1, add_zero] at hev₁ hG₁1
  rw [hζ₂0, hlev.2, one_add_one_eq_two] at hev₂ hG₂2
  obtain ⟨V₁, hV₁sub, hV₁, hV₁mem⟩ := eventually_nhds_iff.1 hev₁
  obtain ⟨V₂, hV₂sub, hV₂, hV₂mem⟩ := eventually_nhds_iff.1 hev₂
  have haI : Icc a 1 ⊆ Icc a₁ 1 := Icc_subset_Icc_left ha'.1
  have hbI : Icc 0 b' ⊆ Icc 0 b₂ := Icc_subset_Icc_right hb'.2
  have ha0 : Icc a 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ((le_max_left _ _).trans ha'.1)
  have hb0 : Icc 0 b' ⊆ Icc 0 1 := Icc_subset_Icc_right (hb'.2.trans (min_le_left _ _))
  set C₁ : Set (ℝ × ℝ) := ζ₁ '' Icc a 1 ∪ {q | q.2 ≤ 1 ∧ q.1 = G₁ q.2}
  set C₂ : Set (ℝ × ℝ) := ζ₂ '' Icc 0 b' ∪ {q | 2 ≤ q.2 ∧ q.1 = G₂ q.2}
  have hC₁ : IsClosed C₁ :=
    (isCompact_Icc.image_of_continuousOn (hζ₁.continuousOn.mono haI)).isClosed.union
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_eq continuous_fst (hG₁.continuous.comp continuous_snd)))
  have hC₂ : IsClosed C₂ :=
    (isCompact_Icc.image_of_continuousOn (hζ₂.continuousOn.mono hbI)).isClosed.union
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq continuous_fst (hG₂.continuous.comp continuous_snd)))
  -- points of the field on the shadow
  have hfield : ∀ q ∈ fieldRect, ∃ p ∈ unitSquare,
      ((4 * p.1, 1 + p.2) : ℝ × ℝ) = q ∧ N.plaque c p = Φ q := fun q hq => by
    refine ⟨(q.1 / 4, q.2 - 1), ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      by linarith [hq.2.1], by linarith [hq.2.2]⟩, Prod.ext (by ring) (by ring), ?_⟩
    rw [hpl _ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      by linarith [hq.2.1], by linarith [hq.2.2]⟩]
    congr 1
    exact Prod.ext (by ring) (by ring)
  have hplanar : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ fieldRect,
      (N.strand r s).1 = Φ q → (r = m ∧ s = 1 ∧ q = (4 * xm, 1)) ∨
        (r = t ∧ s = 0 ∧ q = (4 * xt, 2)) := by
    intro r hr s hsI q hq he
    obtain ⟨p, hp, -, hpq⟩ := hfield q hq
    obtain ⟨e, top, hl, rfl, -⟩ := N.strand_plaque r c s hsI p hp
      (Prod.ext (he.trans hpq.symm) (hslice r hr s hsI))
    cases top
    · rw [hbot] at hl
      simp at hl
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨c, hk, by simp [hbot]⟩ (hr b true)
      · refine Or.inl ⟨rfl, rfl, hinj (hsub hq) hmO (he.symm.trans hm1) |>.trans ?_⟩
        simp [hlev.1]
      · exact absurd ⟨c, hk, by simp [hbot]⟩ (hr b false)
    · rw [htop] at hl
      simp at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine Or.inr ⟨rfl, rfl, hinj (hsub hq) htO (he.symm.trans ht1) |>.trans ?_⟩
      rw [hlev.2]
      norm_num
  -- the square is deep
  have hdeep : ∀ q ∈ fieldRect, 1 < depth (Φ q) := by
    intro q hq
    obtain ⟨p, hp, -, hpq⟩ := hfield q hq
    by_contra hle
    have hmem : Φ q ∈ collarPart depth N.shadow :=
      ⟨Or.inl (mem_iUnion.2 ⟨c, p, hp, hpq⟩), not_lt.1 hle⟩
    have hmod : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 = Φ q →
        (∃ (c' : Fin N.graph.coupons) (i : ℕ),
          ((∃ y, N.kind c' = .boundaryVertex y) ∨ ∃ b, N.kind c' = .boundaryField b) ∧
          (N.graph.legs c' false)[i]? = some (r, true)) → False := by
      rintro r hr s hsI he ⟨c', i, hc', hl⟩
      rcases hplanar r hr s hsI q hq he with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · have h := (eq_of_bulk_leg hl (show (N.graph.legs c false)[1]? = some (_, true) by
          simp [hbot])).1
        rw [h, hk] at hc'
        rcases hc' with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp at hy
      · rw [(N.graph.eq_of_mem_legs htedge (List.mem_of_getElem? hl)).1] at hce
        rcases hc' with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [hy] at hce
    rcases hs.2.2.2.2 _ hmem with (⟨r, hr, s, hsI, he⟩ | ⟨c', hc', p', hp', he⟩) |
      ⟨b', r, hr, s, hsI, he⟩
    · have hrp := hr.isPlanar
      obtain ⟨c', hc', hl⟩ := hr
      exact hmod r hrp s hsI he ⟨c', 0, hc', hl⟩
    · obtain ⟨rfl, -⟩ := N.plaque_injective c c' p hp p' hp' (hpq.trans he.symm)
      rw [hk] at hc'
      rcases hc' with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp at hy
    · have hrp := hr.isPlanar
      obtain ⟨c', hc', hl⟩ := hr
      exact hmod r hrp s hsI he ⟨c', 1, Or.inr ⟨b', hc'⟩, hl⟩
  -- the neighbourhood
  set K := N.restShadow c m t a b' with hK
  set U := (O ∩ Φ ⁻¹' ({x | 1 < depth x} ∩ Kᶜ)) ∩ ((V₁ ∪ C₁ᶜ) ∩ (V₂ ∪ C₂ᶜ))
  have hUopen : IsOpen U :=
    (hsm.continuousOn.isOpen_inter_preimage hO ((isOpen_lt continuous_const
      hd.1.contMDiff.continuous).inter isClosed_restShadow.isOpen_compl)).inter
      ((hV₁.union hC₁.isOpen_compl).inter (hV₂.union hC₂.isOpen_compl))
  have hrect : fieldRect ⊆ U := by
    intro q hq
    refine ⟨⟨hsub hq, hdeep q hq, ?_⟩, ?_, ?_⟩
    · rintro (h | h)
      · obtain ⟨c', hc', p', hp', he⟩ := mem_iUnion₂.1 h
        obtain ⟨p, hp, -, hpq⟩ := hfield q hq
        exact hc' (N.plaque_injective c' c p' hp' p hp (he.trans hpq.symm)).1
      · obtain ⟨r, hr, s, ⟨hsI, hsm', hst⟩, he⟩ := mem_iUnion₂.1 h
        rcases hplanar r hr s hsI q hq he with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · linarith [hsm' rfl, ha'.2]
        · linarith [hst rfl, hb'.1]
    · by_cases h : q ∈ C₁
      · refine Or.inl ?_
        have e : q = (4 * xm, 1) := by
          rcases h with ⟨s, hs', rfl⟩ | ⟨h1, h2⟩
          · exact ((hplanar m hmp s (ha0 hs') _ hq (hζ₁Φ s (haI hs')).2.symm).resolve_right
              fun h => hmt h.1).2.2
          · exact Prod.ext (by rw [h2, le_antisymm h1 hq.2.1, hG₁1]) (le_antisymm h1 hq.2.1)
        rwa [e]
      · exact Or.inr h
    · by_cases h : q ∈ C₂
      · refine Or.inl ?_
        have e : q = (4 * xt, 2) := by
          rcases h with ⟨s, hs', rfl⟩ | ⟨h1, h2⟩
          · exact ((hplanar t htp s (hb0 hs') _ hq (hζ₂Φ s (hbI hs')).2.symm).resolve_left
              fun h => hmt h.1.symm).2.2
          · exact Prod.ext (by rw [h2, le_antisymm hq.2.2 h1, hG₂2]) (le_antisymm hq.2.2 h1)
        rwa [e]
      · exact Or.inr h
  refine ⟨G₁, G₂, U, hG₁, hG₂, ?_, ?_, hUopen, hrect, fun q hq => hq.1.1, ?_⟩
  · rw [hG₁1]
    constructor <;> linarith [hxs]
  · rw [hG₂2]
    constructor <;> linarith [hxt.1, hxt.2]
  rintro q ⟨⟨hqO, hqd, hqK⟩, hq₁, hq₂⟩
  refine ⟨hqd, fun c' hc' h => hqK (Or.inl (mem_iUnion₂.2 ⟨c', hc', h⟩)), ?_⟩
  have hC : ∀ {V C' : Set (ℝ × ℝ)} {S T : Set (ℝ × ℝ)}, q ∈ V ∪ C'ᶜ → C' = S ∪ T →
      (q ∈ V → (q ∈ S ↔ q ∈ T)) → (q ∈ S ↔ q ∈ T) := fun {V C' S T} h e hV => by
    rcases h with h | h
    · exact hV h
    · exact iff_of_false (fun h' => h (e ▸ Or.inl h')) fun h' => h (e ▸ Or.inr h')
  have h₁ : q ∈ ζ₁ '' Icc a 1 ↔ q.2 ≤ 1 ∧ q.1 = G₁ q.2 :=
    hC (T := {q | q.2 ≤ 1 ∧ q.1 = G₁ q.2}) hq₁ rfl fun h => hV₁sub q h
  have h₂ : q ∈ ζ₂ '' Icc 0 b' ↔ 2 ≤ q.2 ∧ q.1 = G₂ q.2 :=
    hC (T := {q | 2 ≤ q.2 ∧ q.1 = G₂ q.2}) hq₂ rfl fun h => hV₂sub q h
  constructor
  · rintro (h | h)
    · obtain ⟨c', p, hp, he⟩ := mem_iUnion.1 h
      by_cases hc' : c' = c
      · subst hc'
        rw [hpl p hp] at he
        have e := hinj (hsub ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
          by linarith [hp.2.1], by linarith [hp.2.2]⟩) hqO he
        rw [← e]
        exact Or.inl (Or.inl ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
          by linarith [hp.2.1], by linarith [hp.2.2]⟩)
      · exact (hqK (Or.inl (mem_iUnion₂.2 ⟨c', hc', p, hp, he⟩))).elim
    · obtain ⟨r, hr, s, hsI, he⟩ := mem_iUnion₂.1 h
      by_cases h1 : r = m ∧ a < s
      · obtain ⟨rfl, h1⟩ := h1
        refine Or.inl (Or.inr (h₁.1 ⟨s, ⟨h1.le, hsI.2⟩, ?_⟩))
        obtain ⟨h2, h3⟩ := hζ₁Φ s (haI ⟨h1.le, hsI.2⟩)
        exact hinj h2 hqO (h3.trans he)
      by_cases h2 : r = t ∧ s < b'
      · obtain ⟨rfl, h2⟩ := h2
        refine Or.inr (h₂.1 ⟨s, ⟨hsI.1, h2.le⟩, ?_⟩)
        obtain ⟨h3, h4⟩ := hζ₂Φ s (hbI ⟨hsI.1, h2.le⟩)
        exact hinj h3 hqO (h4.trans he)
      exact (hqK (Or.inr (mem_iUnion₂.2 ⟨r, hr, s, ⟨hsI, fun e => not_lt.1 fun h => h1 ⟨e, h⟩,
        fun e => not_lt.1 fun h => h2 ⟨e, h⟩⟩, he⟩))).elim
  · rintro ((h | h) | h)
    · obtain ⟨p, hp, -, hpq⟩ := hfield q h
      exact Or.inl (mem_iUnion.2 ⟨c, p, hp, hpq⟩)
    · obtain ⟨s, hs', rfl⟩ := h₁.2 h
      exact Or.inr (mem_iUnion₂.2 ⟨m, hmp, s, ha0 hs', (hζ₁Φ s (haI hs')).2.symm⟩)
    · obtain ⟨s, hs', rfl⟩ := h₂.2 h
      exact Or.inr (mem_iUnion₂.2 ⟨t, htp, s, hb0 hs', (hζ₂Φ s (hbI hs')).2.symm⟩)

end Network

end DefectTQFT.FRS

end
