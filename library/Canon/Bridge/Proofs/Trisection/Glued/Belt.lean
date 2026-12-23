/-
The curves of one colour as the belt circles of the standard handlebody.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.FloerAnalysis.SURG.StandardMeridians
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceLift
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.HandlebodyForm
import Canon.Lemmas.Manifold.ImplantTransport
import Canon.Lemmas.Trisection.Proofs.Glued.Basic
import Canon.Trisection.Proofs.Move.Colour
import Canon.Trisection.Proofs.Standard.Extension

/-!
# Belt circles

A smooth handlebody in which the curves of one colour of a diagram bound discs is the standard one
with these curves as its belt circles.

## Main results

* `HandleCalculus.exists_belt`.
-/

open Filter Function Metric Set Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Canon FloerAnalysis FloerAnalysis.Surgery Manifold3 Surface.StandardModel

/-- The function that is negative inside the standard handlebody. -/
def handlebodyFunction (g : ℕ) : RegularFunction where
  toFun := defect g
  contDiff := Trisect.contDiff_defect_top g
  fderiv_ne_zero q hq := fderiv_defect_ne_zero (by rwa [carrier_eq_zeroSet])

/-- The closure of its low side is the handlebody. -/
theorem closure_lowSide_handlebodyFunction (g : ℕ) :
    closure (handlebodyFunction g).lowSide = smoothHandlebody g := by
  rw [closure_eq_self_union_frontier, RegularFunction.frontier_lowSide, smoothHandlebody_eq]
  ext q
  constructor
  · rintro (h | ⟨p, rfl⟩)
    exacts [le_of_lt (a := defect g q) h, (RegularFunction.toFun_incl p).le]
  · intro h
    rcases lt_or_eq_of_le (show defect g q ≤ 0 from h) with h | h
    exacts [.inl h, .inr ⟨⟨q, h⟩, rfl⟩]

/-- The frontier of the standard handlebody has a collar, and the belt circles are a maximal cut
system of it. -/
theorem exists_beltCollar (g : ℕ) :
    ∃ (S : ClosedOrientedManifold 2) (_ : ConnectedSpace S.carrier)
      (C : S.carrier × ℝ → EuclideanSpace ℝ (Fin 3)) (U : Set (EuclideanSpace ℝ (Fin 3)))
      (y : CutVertex g S.carrier), IsSideCollar C U ∧ closure U = smoothHandlebody g ∧
        ∀ i, (fun p => C (p, 0)) '' (y.curve i).range = range (standardMeridian i) := by
  set f := handlebodyFunction g
  have hz : {x | f.toFun x = 0} = carrier g := (carrier_eq_zeroSet g).symm
  have hb : Bornology.IsBounded {x | f.toFun x = 0} := hz ▸ (isCompact_carrier g).isBounded
  obtain ⟨C⟩ := f.nonempty_levelCollar hb
  obtain ⟨o, -⟩ := C.exists_orientation
  have := RegularFunction.compactSpace_zeroSet hb
  have hconn : ConnectedSpace f.ZeroSet := by
    have h := (isPathConnected_carrier g).isConnected
    rw [← hz] at h
    exact isConnected_iff_connectedSpace.1 h
  have hS := C.isSideCollar
  have hcl : closure f.lowSide = smoothHandlebody g := closure_lowSide_handlebodyFunction g
  have hH : IsSmoothHandlebody g (smoothHandlebody g) :=
    ⟨id, fun x => (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x,
      injOn_id _, image_id _⟩
  obtain ⟨v⟩ := Standard.nonempty_cutVertex hH hS hcl
  have hl : ∀ p, C.toFun (p, 0) = RegularFunction.incl p := C.apply_zero
  have hsub : ∀ i : Fin g, range (standardMeridian i) ⊆ range (Diag.level C.toFun) := by
    rintro i _ ⟨u, rfl⟩
    have h := (meridianPoint_mem i (Circle.norm_coe u).le).2.2 (Circle.norm_coe u)
    rw [← hz] at h
    exact ⟨⟨_, h⟩, hl _⟩
  choose a ha hau using fun i => exists_lift_of_range_subset_level C.isLocalDiffeomorph
    C.injective (isSmoothEmbedding_standardMeridian i) (hsub i)
  have hr : ∀ i, RegularFunction.incl '' range (a i) = range (standardMeridian i) := fun i => by
    rw [← range_comp]
    exact congrArg range (funext fun u => (hl _).symm.trans (hau i u))
  have hcut : IsCutSystem fun i => SimpleClosedCurve.ofCircle (a i) (ha i) := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · show Disjoint (SimpleClosedCurve.ofCircle _ _).range (SimpleClosedCurve.ofCircle _ _).range
      rw [SimpleClosedCurve.range_ofCircle, SimpleClosedCurve.range_ofCircle,
        ← disjoint_image_iff RegularFunction.isEmbedding_incl.injective, hr, hr]
      exact disjoint_range_standardMeridian hij
    · simp only [SimpleClosedCurve.range_ofCircle]
      have h := isConnected_carrier_diff_meridians g
      have he : RegularFunction.incl '' (⋃ i, range (a i))ᶜ =
          carrier g \ ⋃ i, range (standardMeridian (g := g) i) := by
        rw [image_compl_eq_range_sdiff_image RegularFunction.isEmbedding_incl.injective,
          image_iUnion]
        simp only [hr]
        rw [← hz]
        exact congrArg (· \ _) Subtype.range_coe
      rw [← he] at h
      exact ⟨h.nonempty.of_image,
        RegularFunction.isEmbedding_incl.isInducing.isPreconnected_image.1 h.isPreconnected⟩
  let S : ClosedOrientedManifold 2 := { carrier := f.ZeroSet, orientation := o }
  refine ⟨S, hconn, C.toFun, f.lowSide, CutVertex.ofCutSystem o v hcut, hS, hcl, fun i => ?_⟩
  show (fun p => C.toFun (p, 0)) '' (SimpleClosedCurve.ofCircle (a i) (ha i)).range = _
  rw [SimpleClosedCurve.range_ofCircle, ← hr]
  exact image_congr fun p _ => hl p

/-- An increasing diffeomorphism of the line which moves zero to `-r` and no point outside a bounded
interval. -/
theorem exists_lineSlide {r : ℝ} (hr : 0 < r) :
    ∃ θ : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono θ ∧ θ 0 = -r ∧
      ∀ t ∉ Ioo (-(2 * r)) (2 * r), θ t = t := by
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := -(2 * r)) (b := 0) (β₀ := 0) (β₁ := -r) (by linarith) one_pos one_pos (by linarith)
  obtain ⟨Ψ, hΨ, -, hΨ0, hΨ1, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := -r) (b := r) (β₀ := 0) (β₁ := r) (by linarith) one_pos one_pos (by linarith)
  refine ⟨Φ.trans Ψ, hΨ.comp hΦ, ?_, fun t ht => ?_⟩
  · show Ψ (Φ 0) = -r
    rw [hΦ1 0 le_rfl, hΨ0 _ (by linarith)]
    ring
  · show Ψ (Φ t) = t
    rcases le_or_gt t (-(2 * r)) with h | h
    · rw [hΦ0 t h, hΨ0 _ (by linarith)]
      ring
    · have h' : 2 * r ≤ t := not_lt.1 fun h' => ht ⟨h, h'⟩
      rw [hΦ1 t (by linarith), hΨ1 _ (by linarith)]
      ring

/-- A diffeomorphism slides a side along its collar off a strip. -/
theorem exists_trim {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] {F : Type}
    [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    [CompactSpace F] [Nonempty F] {C : F × ℝ → X} {U : Set X} (h : IsSideCollar C U) {r : ℝ}
    (hr : 0 < r) :
    ∃ (Λ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (θ : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ), StrictMono θ ∧ θ 0 = -r ∧
      (∀ p t, Λ (C (p, t)) = C (p, θ t)) ∧
      Λ '' closure U = closure U \ C '' (univ ×ˢ Ioc (-r) 0) := by
  obtain ⟨θ, hmono, h0, hfix⟩ := exists_lineSlide hr
  have hle : ∀ p t, C (p, t) ∈ closure U ↔ t ≤ 0 := fun p t => by
    rw [← not_lt, ← h.mem_compl_closure_iff p t, mem_compl_iff, not_not]
  obtain ⟨Λ, hC, hfar⟩ := Manifold.exists_diffeomorph_comp_eq h.injective h.isLocalDiffeomorph
    (isCompact_univ.prod (isCompact_Icc (a := -(2 * r)) (b := 2 * r)))
    ((Diffeomorph.refl (𝓡 2) F ∞).prodCongr θ)
    fun z hz => Prod.ext rfl (hfix z.2 fun ht => hz ⟨trivial, Ioo_subset_Icc_self ht⟩)
  have hΛ : ∀ p t, Λ (C (p, t)) = C (p, θ t) := fun p t => hC (p, t)
  refine ⟨Λ, θ, hmono, h0, hΛ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxC : x ∈ range C
    · obtain ⟨⟨p, t⟩, rfl⟩ := hxC
      have ht := hmono.monotone ((hle p t).1 hx)
      rw [h0] at ht
      rw [hΛ]
      refine ⟨(hle _ _).2 (by linarith), ?_⟩
      rintro ⟨⟨q, s⟩, ⟨-, hs⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.injective e)
      exact ht.not_gt hs.1
    · rw [hfar x hxC]
      exact ⟨hx, fun h' => hxC (image_subset_range _ _ h')⟩
  · rintro y ⟨hy, hys⟩
    by_cases hyC : y ∈ range C
    · obtain ⟨⟨p, s⟩, rfl⟩ := hyC
      obtain ⟨t, rfl⟩ := θ.surjective s
      refine ⟨C (p, t), (hle p t).2 (hmono.le_iff_le.1 ?_), hΛ p t⟩
      rw [h0]
      by_contra hs
      exact hys ⟨(p, θ t), ⟨trivial, not_le.1 hs, (hle _ _).1 hy⟩, rfl⟩
    · exact ⟨y, hy, hfar y hyC⟩

/-- **The belt circles**: a smooth handlebody in which the curves of one colour bound discs, with a
strip of its collar removed, is the standard handlebody with these curves as its belt circles. -/
theorem exists_belt (T : Trisection.Diagram) (c : Fin 3) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {C : T.surface.carrier × ℝ → M} {U : Set M} (hC : IsSideCollar C U)
    (h : IsSmoothHandlebody T.genus (closure U))
    (hd : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ closure U ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = C (T.curve c i u, 0)) :
    ∃ δ > 0, ∀ r, 0 < r → r < δ →
      ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (κ : T.surface.carrier × ℝ → EuclideanSpace ℝ (Fin 3)),
        IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ ψ (smoothHandlebody T.genus) ∧
        InjOn ψ (smoothHandlebody T.genus) ∧
        ψ '' smoothHandlebody T.genus = closure U \ C '' (univ ×ˢ Ioc (-r) 0) ∧
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ κ ∧ Injective κ ∧
        (∀ x s, κ (x, s) ∈ smoothHandlebody T.genus ↔ 0 ≤ s) ∧
        range (fun x => κ (x, 0)) = frontier (smoothHandlebody T.genus) ∧
        (∀ i, range (fun u => κ (T.curve c i u, 0)) =
          {q ∈ frontier (smoothHandlebody T.genus) |
            q 0 = -1 + (2 * (i : ℝ) + 1) / T.genus ∧ 0 < q 1}) ∧
        ∀ x s, 0 ≤ s → s < 1 → ψ (κ (x, s)) = C (x, -(r * (1 + s))) := by
  have := compactSpace_diagramSurface T
  have := DiagramModels.connectedSpace_surface T
  let S : ClosedOrientedManifold 2 :=
    { carrier := T.surface.carrier, orientation := T.surface.orientation.toOther }
  have : ConnectedSpace S.carrier := DiagramModels.connectedSpace_surface T
  obtain ⟨x, hx⟩ := exists_cutVertex_colour T c
  obtain ⟨S', _, C₀, U₀, y, hC₀, hU₀, hy⟩ := exists_beltCollar T.genus
  obtain ⟨φ, -, hφ⟩ := CutVertex.exists_diffeomorph_image_eq (S := S) (S' := S') x y
  have hH : IsSmoothHandlebody T.genus (closure U₀) := hU₀ ▸
    ⟨id, fun x => (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x,
      injOn_id _, image_id _⟩
  have hx' : ∀ i, (x.curve i).range = range (T.curve c i) := fun i => by
    rw [hx, Standard.colourCurve, SimpleClosedCurve.range_ofCircle]
  have hsph : ∀ i : Fin T.genus, meridianPoint i '' sphere 0 1 = range (standardMeridian i) :=
    fun i => Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩)
      (by rintro _ ⟨u, rfl⟩; exact ⟨u, u.2, rfl⟩)
  obtain ⟨Ψ, δ, hδ, hsrc, himg, hlev⟩ := Standard.exists_extension (S := S) (S' := S') hC h hC₀ hH φ
    x (fun i => by
      obtain ⟨F, hF, hFU, hFu⟩ := hd i
      have : Nonempty M := ⟨F ⟨0, mem_closedBall_self zero_le_one⟩⟩
      set D : ℂ → M := extend Subtype.val F fun _ => Classical.arbitrary _
      have hD : ∀ z : closedBall (0 : ℂ) 1, D z = F z := Subtype.val_injective.extend_apply F _
      refine ⟨D,
        continuousOn_iff_continuous_domRestrict.2 (hF.continuous.congr fun z => (hD z).symm),
        fun z hz => hD ⟨z, hz⟩ ▸ hFU (mem_range_self _), fun z hz w hw e => ?_, ?_⟩
      · rw [hD ⟨z, sphere_subset_closedBall hz⟩, hD ⟨w, sphere_subset_closedBall hw⟩] at e
        exact congrArg Subtype.val (hF.injective e)
      · rw [hx', ← range_comp]
        ext q
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, hz⟩, ((hD ⟨z, sphere_subset_closedBall hz⟩).trans (hFu _ ⟨z, hz⟩ rfl)).symm⟩
        · rintro ⟨u, rfl⟩
          exact ⟨u, u.2, (hD ⟨u, sphere_subset_closedBall u.2⟩).trans (hFu _ u rfl)⟩)
    fun i => ⟨meridianPoint i, (continuous_meridianPoint i).continuousOn, fun z hz =>
      hU₀ ▸ (meridianPoint_mem i (mem_closedBall_zero_iff.1 hz)).1,
      (meridianPoint_injOn i).mono sphere_subset_closedBall, by rw [hφ, hy, hsph]⟩
  refine ⟨δ / 2, half_pos hδ, fun r hr hrδ => ?_⟩
  have : Nonempty S'.carrier := inferInstance
  obtain ⟨Λ, θ, hmono, h0, hΛ, hΛU⟩ := exists_trim hC₀ hr
  rw [hU₀] at himg hΛU
  have hle : ∀ p t, C₀ (p, t) ∈ smoothHandlebody T.genus ↔ t ≤ 0 := fun p t => by
    rw [← hU₀, ← not_lt, ← hC₀.mem_compl_closure_iff p t, mem_compl_iff, not_not]
  have hθ : ∀ s, θ.symm (-(r * (1 + s))) ≤ 0 ↔ 0 ≤ s := fun s => by
    rw [← hmono.le_iff_le, Diffeomorph.apply_symm_apply, h0, neg_le_neg_iff, mul_add, mul_one,
      le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hr]
  have hfr : frontier (smoothHandlebody T.genus) = range fun p => C₀ (p, 0) :=
    Standard.frontier_eq_range hC₀ hU₀
  have hzero : θ.symm (-(r * (1 + 0))) = 0 := by
    rw [add_zero, mul_one, ← h0, Diffeomorph.symm_apply_apply]
  have htgt : smoothHandlebody T.genus ⊆ Ψ.target := by
    rw [← himg]
    rintro _ ⟨u, hu, rfl⟩
    exact Ψ.map_source' (hsrc hu)
  have hΛH : ∀ q ∈ smoothHandlebody T.genus, Λ q ∈ smoothHandlebody T.genus := fun q hq =>
    (hΛU.subset (mem_image_of_mem Λ hq)).1
  have hinv : ∀ u ∈ closure U, Ψ.symm (Ψ u) = u := fun u hu => Ψ.left_inv' (hsrc hu)
  have hband : ∀ u ∈ closure U,
      Ψ u ∈ C₀ '' (univ ×ˢ Ioc (-r) 0) ↔ u ∈ C '' (univ ×ˢ Ioc (-r) 0) := by
    intro u hu
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, e⟩
      obtain ⟨p, rfl⟩ := φ.surjective p
      obtain ⟨hs, he⟩ := hlev p t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact ⟨(p, t), ⟨trivial, ht⟩, Ψ.toPartialEquiv.injOn hs (hsrc hu) (he.trans e)⟩
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(φ p, t), ⟨trivial, ht⟩,
        (hlev p t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.symm⟩
  refine ⟨Ψ.symm ∘ Λ, fun z => C₀ (φ z.1, θ.symm (-(r * (1 + z.2)))), fun q => ?_,
    fun q hq q' hq' e => ?_, ?_, ?_, fun z w e => ?_, fun p s => ?_, ?_, fun i => ?_,
    fun p s hs hs1 => ?_⟩
  · exact (Λ.isLocalDiffeomorph q).comp _ _
      (Ψ.symm.isLocalDiffeomorphAt _ _ _ (hx := htgt (hΛH q q.2)))
  · exact Λ.injective (Ψ.symm.toPartialEquiv.injOn (htgt (hΛH q hq)) (htgt (hΛH q' hq')) e)
  · rw [image_comp, hΛU]
    ext u
    constructor
    · rintro ⟨_, ⟨hy, hyb⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := himg.superset hy
      rw [hinv u hu]
      exact ⟨hu, fun h => hyb ((hband u hu).2 h)⟩
    · rintro ⟨hu, hub⟩
      exact ⟨Ψ u, ⟨himg.subset (mem_image_of_mem _ hu), fun h => hub ((hband u hu).1 h)⟩, hinv u hu⟩
  · let A : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
      { toFun := fun s => -(r * (1 + s))
        invFun := fun t => -(r⁻¹ * t) - 1
        left_inv := fun s => by field_simp; ring
        right_inv := fun t => by field_simp; ring
        contMDiff_toFun := (contDiff_const.mul (contDiff_const.add contDiff_id)).neg.contMDiff
        contMDiff_invFun := ((contDiff_const.mul contDiff_id).neg.sub contDiff_const).contMDiff }
    exact hC₀.isLocalDiffeomorph.comp
      (φ.isLocalDiffeomorph.prodMap (A.trans θ.symm).isLocalDiffeomorph)
  · have e' := hC₀.injective e
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, neg_inj, mul_right_inj' hr.ne',
      add_right_inj] at e'
    exact Prod.ext e'.1 e'.2
  · rw [hle, hθ]
  · simp only [hzero, hfr]
    exact φ.surjective.range_comp fun p => C₀ (p, 0)
  · simp only [hzero]
    rw [show (fun u => C₀ (φ (T.curve c i u), 0)) = (fun p => C₀ (p, 0)) ∘ φ ∘ T.curve c i from rfl,
      range_comp, range_comp, ← hx', hφ, hy, range_standardMeridian, frontier_smoothHandlebody]
    rfl
  · show Ψ.symm (Λ (C₀ (φ p, θ.symm (-(r * (1 + s)))))) = _
    have hs' : |-(r * (1 + s))| < δ := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    rw [hΛ, Diffeomorph.apply_symm_apply, ← (hlev p _ hs').2]
    exact Ψ.left_inv' (hlev p _ hs').1

end HandleCalculus

end
