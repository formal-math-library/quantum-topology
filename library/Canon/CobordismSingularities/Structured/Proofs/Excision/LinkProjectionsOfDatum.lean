import Canon.CobordismSingularities.Proofs.Excision.BandFibres
import Canon.CobordismSingularities.Structured.Proofs.Excision.FaceProjections
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkProjections

/-!
# Local projections onto the links of singularity data

The links of a singularity datum over the nearby labels are, in finitely many coordinates, a
family of manifolds with corners, products with half-lines near their faces, so that they have
local projections.

## Main results

* `CobordismSingularities.Structured.Excision.linkVectorsAt_ofShape`: points with vectors.
* `CobordismSingularities.Structured.Excision.hasLinkProjections_ofShape`: local projections
  exist.
-/

open Bundle Set Filter Canon Canon.Bordism
open HigherBord (extendZero boxFamily ExtSimplex verticalSpace)
open CobordismSingularities.Collar (LinkPiece slots sliceTime orthantBundle)
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ}

section Points

variable {X : ConfigShape n k} {i : Fin k} {f : X.Frame i.succ} {j : Fin ((i : ℕ) + 1)} {R : ℕ}
  {M : Set (Fin R → ℝ)}

/-- The points with vectors of a stratum of a link are the points of a double in the orthant with
its tangent vectors. -/
theorem IsLinkDouble.mem_linkVectorsAt_iff (hM : IsLinkDouble X i f j M)
    (z : (ℕ → ℝ) × (ℕ → ℝ)) :
    z ∈ linkVectorsAt X i f j ↔ ∃ x ∈ M, (∀ p : Fin R, (p : ℕ) < (i : ℕ) - j → 0 ≤ x p) ∧
      ∃ u ∈ Submodule.span ℝ (tangentConeAt ℝ M x), z = (extendZero R x, extendZero R u) := by
  constructor
  · rintro ⟨r, hr, hu⟩
    obtain ⟨x, hx, hpos, he⟩ := (hM.exists_link_iff _).1 ⟨r, hr⟩
    obtain ⟨⟨u, hu, hz⟩, -⟩ := (hM.mem_span_iff _ r hr x hx he _).1 hu
    exact ⟨x, hx, hpos, u, hu, Prod.ext he.symm hz⟩
  · rintro ⟨x, hx, hpos, u, hu, rfl⟩
    obtain ⟨r, hr⟩ := (hM.exists_link_iff _).2 ⟨x, hx, hpos, rfl⟩
    exact ⟨r, hr, (hM.mem_span_iff _ r hr x hx rfl _).2 ⟨⟨u, hu, rfl⟩, fun _ _ ↦ rfl⟩⟩

end Points

variable {X : StructuredShape n k} {i : Fin k}
  {α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber}

/-- **Points with vectors.**  The points with vectors of a stratum of the link read through a
frame are those of the stratum over the label of the frame. -/
theorem linkVectorsAt_ofShape (hin : (i : ℕ) < n) (h : X.IsLinkFibre i α)
    (j : Fin ((i : ℕ) + 1)) :
    linkVectorsAt (ofShape X) i α j = {q | (α.proj, q) ∈ X.linkVectors i j} := by
  obtain ⟨r, P, hP⟩ := exists_linkPiece_frameCylinder hin h j
  ext q
  rw [(isLinkDouble_pieceSet hin h hP).mem_linkVectorsAt_iff, mem_ofPred_eq,
    Extend.mem_linkVectors_iff_slice h (ExtSimplex.vertex 0)]
  have htan := (isSubmanifold_pieceSet P.toPBord).2
  constructor
  · rintro ⟨x, hx, hpos, u, hu, rfl⟩
    let v : orthantBundle P.toPBord.M ((i : ℕ) - j) :=
      ⟨((x, ![], ExtSimplex.vertex 0), (u, ![])), ⟨hx, (htan x hx u).1 hu⟩, hpos⟩
    refine ⟨((((extendZero r x, (sliceTime n i, ExtSimplex.vertex 0)),
      (extendZero r u, slots i (0 : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1) + 1))))),
        P.total v 0) : (X.truncate i i.isLt.le).Graph j 0), ?_, Prod.ext rfl (Prod.ext rfl ?_)⟩
    · rw [hP]
      exact ⟨⟨v, 0, rfl, rfl, rfl, rfl⟩, fun a ha ↦ if_neg ha.ne, Collar.sliceTime_mem_box i _⟩
    · funext d
      simp [slots]
  · rintro ⟨z, hz, hzq⟩
    rw [hP] at hz
    obtain ⟨⟨v, t, hx, hu, -, -⟩, -⟩ := hz
    have hv : v.1.1 = (v.1.1.1, ![], ExtSimplex.vertex 0) :=
      Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (ExtSimplex.eq_vertex_zero _))
    refine ⟨v.1.1.1, (mem_pieceSet_iff _).2 v.2.1.1, v.2.2, v.1.2.1,
      (htan _ ((mem_pieceSet_iff _).2 v.2.1.1) _).2 ?_, ?_⟩
    · rw [← hv, show (v.1.2.1, ![]) = v.1.2 from Prod.ext rfl (Subsingleton.elim _ _)]
      exact v.2.1.2
    · rw [hzq] at hx hu
      exact Prod.ext hx hu

/-- Where a radial coordinate of a stratum of a link is less than the width of the collars it and
its component of the vector are arbitrary. -/
theorem update_mem_linkVectors {ε : ℝ} (hin : (i : ℕ) < n) (hX : ∀ i' β, X.IsLinkFibre i' β)
    (hcol : ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)),
      (X.truncate i i.isLt.le).IsCollared i' j (fun _ => ε) (X.frameCylinder i α i'.succ)
        (X.frameCylinder i α (j.castLE (Nat.succ_le_succ i'.isLt.le))) (X.frameWalls i α i' j))
    {j : Fin ((i : ℕ) + 1)} {e u : ℕ → ℝ} (h : (α.proj, (e, u)) ∈ X.linkVectors i j) {p : ℕ}
    (hp : p < (i : ℕ) - j) (hpe : e p < ε) {a : ℝ} (ha : 0 ≤ a) (haε : a < ε) (b : ℝ) :
    (α.proj, (Function.update e p a, Function.update u p b)) ∈ X.linkVectors i j := by
  obtain ⟨z, hz, hzq⟩ := (Extend.mem_linkVectors_iff_slice (hX i α) (ExtSimplex.vertex 0) _).1 h
  obtain ⟨i', hi'⟩ : ∃ i' : Fin (i : ℕ), radialCoord i i' = p :=
    ⟨⟨(i : ℕ) - (p + 1), by omega⟩, show (i : ℕ) - ((i : ℕ) - (p + 1) + 1) = p by omega⟩
  obtain ⟨j', hj'⟩ : ∃ j' : Fin ((i' : ℕ) + 1), j'.castLE (Nat.succ_le_succ i'.isLt.le) = j :=
    ⟨⟨j, by unfold radialCoord at hi'; omega⟩, rfl⟩
  subst hi' hj'
  obtain ⟨ι, hW, -, -, hproj, -⟩ := (hX i α).2.2.1 i' j' 0
  have hlt : z.1.1.1 (radialCoord i i') < ε := by
    rw [show z.1.1.1 = e from congrArg (fun y ↦ y.1.1) hzq]
    exact hpe
  obtain ⟨zS, hS, zE, hE, pv, hpv, a₀, b₀, -, hbv, h₁, h₂, -⟩ := (hcol i' j' z hlt).1 hz
  obtain ⟨hpv₁, hpv₂⟩ : pv.1 (radialCoord i i') = 0 ∧ pv.2 (radialCoord i i') = 0 := by
    obtain ⟨s, hs, he⟩ := (Set.ext_iff.1 hW _).1 hpv
    obtain rfl : ι s = pv := congrArg Prod.snd he
    exact (hproj s hs).2.2
  have hi'n : ((i'.castLE i.isLt.le : Fin k) : ℕ) < n := i'.isLt.trans hin
  obtain ⟨v, hv⟩ := (Extend.isRegularLink_of_isLinkFibre hi'n (hX (i'.castLE i.isLt.le)) j').full
    zE hE b zS.2 (congrArg (fun y ↦ y.2.proj) hbv).symm
  refine (Extend.mem_linkVectors_iff_slice (hX i α) (ExtSimplex.vertex 0) _).2
    ⟨(((Pi.single (radialCoord i i') a + pv.1, zS.1.1.2),
      (Pi.single (radialCoord i i') b + pv.2, zS.1.2.2)), v), ?_, ?_⟩
  · refine (hcol i' j' _ ?_).2 ⟨zS, hS, _, hv, pv, hpv, a, b, ha, rfl, rfl, rfl, rfl⟩
    show (Pi.single (radialCoord i i') a + pv.1 : ℕ → ℝ) (radialCoord i i') < ε
    simpa [hpv₁] using haε
  · have hc : ∀ (w w' : ℕ → ℝ) (s t : ℝ), w = Pi.single (radialCoord i i') s + w' →
        w' (radialCoord i i') = 0 →
        Pi.single (radialCoord i i') t + w' = Function.update w (radialCoord i i') t := by
      intro w w' s t hw hw'
      funext q
      by_cases hq : q = radialCoord i i'
      · subst hq
        simp [hw']
      · simp [hq, hw]
    rw [hzq] at h₁ h₂
    exact Prod.ext (Prod.ext (hc e pv.1 a₀ a (congrArg Prod.fst h₁ :) hpv₁)
        (congrArg Prod.snd h₁ :).symm)
      (Prod.ext (hc u pv.2 b₀ b (congrArg Prod.fst h₂ :) hpv₂) (congrArg Prod.snd h₂ :).symm)

/-- The coordinates below `r`. -/
def takeCoords (r : ℕ) : (ℕ → ℝ) →L[ℝ] Fin r → ℝ :=
  ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) (p : ℕ)

/-- Extension by zero as a continuous linear map. -/
def extendCoords (r : ℕ) : (Fin r → ℝ) →L[ℝ] ℕ → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := extendZero r
      map_add' := fun v w ↦ funext fun p ↦ by simp only [extendZero, Pi.add_apply]; split <;> simp
      map_smul' := fun a v ↦ funext fun p ↦ by
        simp only [extendZero, Pi.smul_apply, RingHom.id_apply]; split <;> simp }

/-- The first coordinates of an extension by zero. -/
theorem takeCoords_extendZero {r : ℕ} (v : Fin r → ℝ) : takeCoords r (extendZero r v) = v := by
  funext p
  simp [takeCoords, extendZero]

/-- Change of one coordinate commutes with extension by zero. -/
theorem extendZero_update {r : ℕ} (v : Fin r → ℝ) (p : Fin r) (a : ℝ) :
    extendZero r (Function.update v p a) = Function.update (extendZero r v) (p : ℕ) a := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp [extendZero]
  · simp only [extendZero, Function.update_of_ne hq]
    split
    · exact Function.update_of_ne (fun e ↦ hq (congrArg Fin.val e :)) _ _
    · rfl

/-- At every point of a submanifold a parametrisation whose derivative has the tangent vectors
in its range. -/
theorem exists_strictParam_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {M : Set E} (hM : HigherBord.IsSubmanifold d M) {x : E}
    (hx : x ∈ M) : ∃ (φ : (Fin d → ℝ) → E) (φ' : (Fin d → ℝ) →L[ℝ] E), φ 0 = x ∧
      HasStrictFDerivAt φ φ' 0 ∧ (∀ᶠ w in 𝓝 0, φ w ∈ M) ∧
      ∀ u ∈ Submodule.span ℝ (tangentConeAt ℝ M x), u ∈ range φ' := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨φ, φ', hφ, hinj, hd, hmem⟩ := CobordismSingularities.Excision.exists_strictParam hM hx
  obtain ⟨c, F, -, hF⟩ := hM x hx
  refine ⟨φ, φ', hφ, hd, hmem, fun u hu ↦ ?_⟩
  have hle : φ'.range ≤ HigherBord.tangentSpace M x := by
    rintro _ ⟨w, rfl⟩
    refine HigherBord.mem_tangentSpace_of_hasDerivAt (γ := fun s : ℝ ↦ φ (s • w)) ?_
      (by simpa using hφ) ?_
    · exact HasFDerivAt.comp_hasDerivAt (l := φ) 0 (by simpa using hd.hasFDerivAt)
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w)
    · exact (Continuous.tendsto' (f := fun s : ℝ ↦ s • w) (continuous_id.smul continuous_const)
        0 0 (zero_smul ℝ w)).eventually hmem
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [HigherBord.finrank_tangentSpace hM hx, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun])
  rw [← HigherBord.coe_tangentSpace_eq_tangentConeAt hF hx, Submodule.span_eq, ← heq] at hu
  exact hu

/-- Near a point where it is onto, the derivative of a smooth map is onto. -/
theorem eventually_surjective_fderiv {m c : ℕ} {F : (Fin m → ℝ) → Fin c → ℝ}
    (hF : ContDiff ℝ ∞ F) {a : Fin m → ℝ} (ha : Function.Surjective (fderiv ℝ F a)) :
    ∀ᶠ y in 𝓝 a, Function.Surjective (fderiv ℝ F y) := by
  obtain ⟨s, hs⟩ := (fderiv ℝ F a).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 ha)
  let S : (Fin c → ℝ) →L[ℝ] Fin m → ℝ := s.toContinuousLinearMap
  have hc : Continuous fun y ↦ (fderiv ℝ F y).comp S :=
    (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds
    ⟨ContinuousLinearEquiv.refl ℝ _, ContinuousLinearMap.ext fun v ↦
      (LinearMap.congr_fun hs v).symm⟩)] with y hy
  obtain ⟨e, he⟩ := hy
  exact fun v ↦ ⟨S (e.symm v), (DFunLike.congr_fun he _).symm.trans (e.apply_symm_apply v)⟩

/-- Forgetting a set of coordinates below `i` forgets the radial coordinates there. -/
theorem extendZero_clearCoords {i r : ℕ} {I : Finset (Fin r)} (hI : ∀ p ∈ I, (p : ℕ) < i)
    (e : Fin r → ℝ) :
    extendZero r (clearCoords I e) =
      clearRadial (Finset.univ.filter fun i' : Fin i ↦ ∃ p ∈ I, (p : ℕ) = radialCoord i i')
        (extendZero r e) := by
  funext q
  simp only [clearRadial, Finset.mem_filter, Finset.mem_univ, true_and, extendZero,
    clearCoords_apply]
  by_cases hq : q < r
  · rw [dif_pos hq, dif_pos hq]
    by_cases hqI : (⟨q, hq⟩ : Fin r) ∈ I
    · rw [if_pos hqI, if_pos]
      exact ⟨⟨i - (q + 1), by have := hI _ hqI; simp only at this; omega⟩, ⟨_, hqI, by
        have := hI _ hqI; simp only [radialCoord] at this ⊢; omega⟩, by
        have := hI _ hqI; simp only [radialCoord] at this ⊢; omega⟩
    · rw [if_neg hqI, if_neg]
      rintro ⟨i', ⟨p, hp, hpi⟩, rfl⟩
      exact hqI ((show p = ⟨_, hq⟩ from Fin.ext hpi) ▸ hp)
  · simp [hq]

/-- **The links are families of manifolds with corners.**  Near every label, in finitely many
coordinates, the strata of the links of a datum are a family of manifolds with corners with
collars. -/
theorem exists_isFaceFamily (X : StructuredSingularityDatum n k) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (x₀ : (X.bundle i.succ).Base) :
    ∃ (U : Set (X.bundle i.succ).Base) (r : ℕ) (ε : ℝ),
      (∀ x ∈ U, ∀ q, (x, q) ∈ X.toStructuredShape.linkVectors i j →
        ∃ e u : Fin r → ℝ, q = (extendZero r e, extendZero r u)) ∧
      IsFaceFamily (Finset.univ.filter fun p : Fin r ↦ (p : ℕ) < (i : ℕ) - j) U x₀ ε
        fun x ↦ {z | (x, (extendZero r z.1, extendZero r z.2)) ∈
          X.toStructuredShape.linkVectors i j} := by
  set Y := X.toStructuredShape
  have hin : (i : ℕ) < n := i.isLt.trans_le X.length_le
  have hlink : ∀ i β, Y.IsLinkFibre i β := X.isLink
  obtain ⟨U, r, ε, hU, hxU, hε, htriv, hcol⟩ := (X.isLinkBundle i).2.2.2 x₀
  obtain ⟨h, g, -, hg, hinv, ψ, hψ, hψh⟩ := htriv j
  have hreg := Extend.isRegularLink_of_isLinkFibre hin (hlink i) j
  -- the double over a label
  have hdouble : ∀ x, ∃ (R : ℕ) (M : Set (Fin R → ℝ)),
      HigherBord.IsSubmanifold ((i : ℕ) - j) M ∧ ∀ q, (x, q) ∈ Y.linkVectors i j ↔
        ∃ y ∈ M, (∀ p : Fin R, (p : ℕ) < (i : ℕ) - j → 0 ≤ y p) ∧
          ∃ u ∈ Submodule.span ℝ (tangentConeAt ℝ M y), q = (extendZero R y, extendZero R u) := by
    intro x
    obtain ⟨α, rfl⟩ := Extend.exists_frame (X.bundle i.succ) x
    obtain ⟨R, M, hM⟩ := (isLinkData_ofShape X).exists_double i α j
    exact ⟨R, M, hM.isSubmanifold, fun q ↦
      (Set.ext_iff.1 (linkVectorsAt_ofShape hin (hlink i α) j) q).symm.trans
        (hM.mem_linkVectorsAt_iff q)⟩
  have hsupp : ∀ x ∈ U, ∀ q, (x, q) ∈ Y.linkVectors i j →
      ∃ e u : Fin r → ℝ, q = (extendZero r e, extendZero r u) := fun x hx q hq ↦ by
    obtain ⟨hgq, hhg⟩ := (hinv x hx).2 q hq
    obtain ⟨e, u, -, he⟩ := hψh x hx _ hgq
    exact ⟨_, _, hhg.symm.trans he⟩
  have hupd : ∀ x ∈ U, ∀ e u, (x, (e, u)) ∈ Y.linkVectors i j → ∀ p < (i : ℕ) - j, e p < ε →
      ∀ a b : ℝ, 0 ≤ a → a < ε →
        (x, (Function.update e p a, Function.update u p b)) ∈ Y.linkVectors i j := by
    intro x hx e u he p hp hpe a b ha haε
    obtain ⟨α, rfl⟩ := Extend.exists_frame (X.bundle i.succ) x
    exact update_mem_linkVectors hin hlink (hcol α hx).1 he hp hpe ha haε b
  have hr : ∀ x ∈ U, ∀ q, (x, q) ∈ Y.linkVectors i j → (i : ℕ) - j ≤ r := by
    rintro x hx ⟨e, u⟩ hq
    by_contra hlt
    obtain ⟨e', u', he⟩ := hsupp x hx _ hq
    have hpe : e r = 0 := by rw [(Prod.mk.inj he).1]; simp [extendZero]
    obtain ⟨e'', u'', he''⟩ := hsupp x hx _
      (hupd x hx e u hq r (not_le.1 hlt) (hpe.trans_lt hε) (ε / 2) 0 (half_pos hε).le
        (half_lt_self hε))
    have h0 := congrFun (congrArg Prod.fst he'') r
    simp [extendZero, hε.ne'] at h0
  have h0 : extendZero r (0 : Fin r → ℝ) = 0 := funext fun q ↦ by simp [extendZero]
  have hnonneg : ∀ x, ∀ q, (x, q) ∈ Y.linkVectors i j → ∀ p < (i : ℕ) - j, 0 ≤ q.1 p := by
    intro x q hq p hp
    obtain ⟨R, M, -, hM⟩ := hdouble x
    obtain ⟨y, -, hy, u, -, rfl⟩ := (hM q).1 hq
    simp only [extendZero]
    split
    · exact hy _ hp
    · exact le_rfl
  -- the family over `U` is the image of the member at `x₀`
  have hto : ∀ x ∈ U, ∀ q, (x₀, q) ∈ Y.linkVectors i j → (x, (extendZero r (ψ x (takeCoords r q.1)),
      extendZero r (fderiv ℝ (ψ x) (takeCoords r q.1) (takeCoords r q.2)))) ∈ Y.linkVectors i j ∧
      g (x, (extendZero r (ψ x (takeCoords r q.1)),
        extendZero r (fderiv ℝ (ψ x) (takeCoords r q.1) (takeCoords r q.2)))) = q := by
    intro x hx q hq
    obtain ⟨e, u, rfl, he⟩ := hψh x hx q hq
    simp only [takeCoords_extendZero]
    exact he ▸ (hinv x hx).1 _ hq
  have hfrom : ∀ x ∈ U, ∀ q, (x, q) ∈ Y.linkVectors i j → (x₀, g (x, q)) ∈ Y.linkVectors i j ∧
      q = (extendZero r (ψ x (takeCoords r (g (x, q)).1)),
        extendZero r (fderiv ℝ (ψ x) (takeCoords r (g (x, q)).1) (takeCoords r (g (x, q)).2))) := by
    intro x hx q hq
    obtain ⟨hgq, hhg⟩ := (hinv x hx).2 q hq
    obtain ⟨e, u, hqe, he⟩ := hψh x hx _ hgq
    exact ⟨hgq, by rw [hqe]; simp only [takeCoords_extendZero]; exact hhg.symm.trans he⟩
  refine ⟨U, r, ε, hsupp, hU, hxU, hε, ?_, fun x hx ↦ ?_, fun x hx z hz ↦ ?_,
    fun x hx e u u' hu hu' a a' ↦ ?_, fun x hx z hz p hp ↦ ?_,
    fun x hx z hz p hp hpe a b ha haε ↦ ?_, fun x hx z hz ↦ ?_, fun e₀ he₀ ↦ ?_,
    fun O hO hsub ↦ ?_⟩
  · suffices heq : {e : Fin r → ℝ | (x₀, (extendZero r e, extendZero r 0)) ∈ Y.linkVectors i j} =
        takeCoords r '' (Prod.fst '' {q | (x₀, q) ∈ Y.linkVectors i j}) by
      show IsCompact {e : Fin r → ℝ | (x₀, (extendZero r e, extendZero r 0)) ∈ Y.linkVectors i j}
      rw [heq]
      exact (hreg.isCompact_points x₀).image (takeCoords r).continuous
    ext e
    refine ⟨fun he ↦ ⟨_, ⟨_, he, rfl⟩, takeCoords_extendZero e⟩, ?_⟩
    rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨e', u', rfl⟩ := hsupp x₀ hxU q hq
    show (x₀, (extendZero r (takeCoords r (extendZero r e')), extendZero r 0)) ∈ Y.linkVectors i j
    rw [takeCoords_extendZero, h0]
    exact hreg.zero_mem hq
  · exact (hreg.isClosed_vectors x).preimage
      ((extendCoords r).continuous.prodMk (continuous_const (y := extendZero r 0)))
  · show (x, (extendZero r z.1, extendZero r 0)) ∈ Y.linkVectors i j
    rw [h0]
    exact hreg.zero_mem hz
  · show (x, (extendCoords r e, extendCoords r (a • u + a' • u'))) ∈ Y.linkVectors i j
    rw [map_add, map_smul, map_smul]
    exact hreg.smul_add x _ _ _ hu hu' a a'
  · have := hnonneg x _ hz p (Finset.mem_filter.1 hp).2
    simpa [extendZero] using this
  · show (x, (extendZero r (Function.update z.1 p a), extendZero r (Function.update z.2 p b))) ∈
      Y.linkVectors i j
    rw [extendZero_update, extendZero_update]
    exact hupd x hx _ _ hz p (Finset.mem_filter.1 hp).2 (by simpa [extendZero] using hpe) a b ha haε
  · obtain ⟨R, M, hMsub, hM⟩ := hdouble x
    obtain ⟨y, hy, -, _, -, he⟩ := (hM _).1 hz
    obtain ⟨φ, φ', hφ, hd, hφM, htan⟩ := exists_strictParam_tangent hMsub hy
    set τ : (Fin R → ℝ) →L[ℝ] Fin r → ℝ := (takeCoords r).comp (extendCoords R)
    have hτy : τ y = z.1 := by
      show takeCoords r (extendZero R y) = z.1
      rw [← (Prod.mk.inj he).1, takeCoords_extendZero]
    refine ⟨(i : ℕ) - j, fun w ↦ τ (φ w), τ.comp φ', by simp [hφ, hτy],
      τ.hasStrictFDerivAt.comp 0 hd, fun u hu ↦ ?_, ?_⟩
    · obtain ⟨y', -, -, v, hv, he'⟩ := (hM _).1 hu
      obtain rfl : y' = y := HigherBord.extendZero_injective R
        ((Prod.mk.inj he').1.symm.trans (Prod.mk.inj he).1)
      obtain ⟨w, hw⟩ := htan v hv
      refine ⟨w, ?_⟩
      show takeCoords r (extendZero R (φ' w)) = u
      rw [hw, ← (Prod.mk.inj he').2, takeCoords_extendZero]
    · filter_upwards [hφM] with w hw hpos
      have hmem : (x, (extendZero R (φ w), (0 : ℕ → ℝ))) ∈ Y.linkVectors i j := by
        refine (hM _).2 ⟨φ w, hw, fun p hp ↦ ?_, 0, Submodule.zero_mem _,
          Prod.ext rfl (funext fun q ↦ by simp [extendZero])⟩
        have hpr : (p : ℕ) < r := hp.trans_le (hr x hx _ hz)
        have := hpos ⟨p, hpr⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
        simpa [τ, takeCoords, extendCoords, extendZero] using this
      obtain ⟨e', u', he'⟩ := hsupp x hx _ hmem
      show (x, (extendZero r (takeCoords r (extendZero R (φ w))), extendZero r 0)) ∈
        Y.linkVectors i j
      rw [h0, (Prod.mk.inj he').1, takeCoords_extendZero, ← (Prod.mk.inj he').1]
      exact hmem
  · obtain ⟨R, M, hMsub, hM⟩ := hdouble x₀
    have he₀' : (x₀, (extendZero r e₀, (0 : ℕ → ℝ))) ∈ Y.linkVectors i j := h0 ▸ he₀
    obtain ⟨hgq, -⟩ := hfrom x₀ hxU _ he₀'
    obtain ⟨a₀, ha₀, -, _, -, hga₀⟩ := (hM _).1 hgq
    obtain ⟨c, F, -, hF⟩ := hMsub a₀ ha₀
    obtain ⟨hFs, hFsurj, O, hO, haO, hMO⟩ := hF
    have hker : ∀ y ∈ M, y ∈ O → Function.Surjective (fderiv ℝ F y) → ∀ w,
        w ∈ Submodule.span ℝ (tangentConeAt ℝ M y) ↔ fderiv ℝ F y w = 0 := by
      intro y hy hyO hys w
      have hFy : HigherBord.IsLocalEquation M y F := ⟨hFs, hys, O, hO, hyO, hMO⟩
      rw [← HigherBord.coe_tangentSpace_eq_tangentConeAt hFy hy, Submodule.span_eq,
        HigherBord.tangentSpace_eq_ker hFy hy]
      rfl
    set τ : (Fin R → ℝ) →L[ℝ] Fin r → ℝ := (takeCoords r).comp (extendCoords R)
    set Φ : (Fin R → ℝ) × (Y.bundle i.succ).Base → (Fin r → ℝ) := fun q ↦ ψ q.2 (τ q.1)
    have hΨ : IsSmoothAlongFibres (fun q : (Fin r → ℝ) × (Y.bundle i.succ).Base ↦ ψ q.2 q.1)
        (univ ×ˢ U) :=
      ⟨fun q hq ↦ (hψ.1 _ hq.2).contDiffAt, fun m ↦ (hψ.2 m).comp continuous_swap.continuousOn
        fun q hq ↦ ⟨hq.2, trivial⟩⟩
    have hΦ : IsSmoothAlongFibres Φ (univ ×ˢ U) :=
      (hΨ.comp_right (isOpen_univ.prod hU) τ).mono fun q hq ↦ hq
    have hDΦ : ∀ x ∈ U, ∀ y w, fibreDeriv Φ (y, x) w = fderiv ℝ (ψ x) (τ y) (τ w) :=
      fun x hx y w ↦ DFunLike.congr_fun
        (((hψ.1 x hx).differentiable (by simp) _).hasFDerivAt.comp y τ.hasFDerivAt).fderiv w
    have hτ : ∀ y, takeCoords r (extendZero R y) = τ y := fun y ↦ rfl
    -- points and vectors over `x₀` and their images
    have himage : ∀ x ∈ U, ∀ y ∈ M, (∀ p : Fin R, (p : ℕ) < (i : ℕ) - j → 0 ≤ y p) →
        ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ M y),
          (x, (extendZero r (Φ (y, x)), extendZero r (fibreDeriv Φ (y, x) w))) ∈
              Y.linkVectors i j ∧
            g (x, (extendZero r (Φ (y, x)), extendZero r (fibreDeriv Φ (y, x) w))) =
              (extendZero R y, extendZero R w) := by
      intro x hx y hy hpos w hw
      have := hto x hx _ ((hM _).2 ⟨y, hy, hpos, w, hw, rfl⟩)
      simp only [hτ, ← hDΦ x hx] at this
      exact this
    set g₀ : (Y.bundle i.succ).Base × (Fin r → ℝ) → (Fin R → ℝ) :=
      fun q ↦ takeCoords R (g (q.1, (extendZero r q.2, extendZero r 0))).1
    have hpoint : ∀ x ∈ U, ∀ e, (x, (extendZero r e, extendZero r 0)) ∈ Y.linkVectors i j →
        g₀ (x, e) ∈ M ∧ (∀ p : Fin R, (p : ℕ) < (i : ℕ) - j → 0 ≤ g₀ (x, e) p) ∧
          Φ (g₀ (x, e), x) = e := by
      intro x hx e he
      obtain ⟨hgx, hx'⟩ := hfrom x hx _ he
      obtain ⟨y, hy, hpos, v, -, hgy⟩ := (hM _).1 hgx
      have hg₀ : g₀ (x, e) = y := by
        show takeCoords R (g _).1 = y
        rw [hgy, takeCoords_extendZero]
      rw [hgy] at hx'
      refine ⟨hg₀ ▸ hy, hg₀ ▸ hpos, ?_⟩
      rw [hg₀]
      exact (HigherBord.extendZero_injective r (congrArg Prod.fst hx' :)).symm
    have hga : g₀ (x₀, e₀) = a₀ := by
      show takeCoords R (g (x₀, (extendZero r e₀, extendZero r 0))).1 = a₀
      rw [h0, hga₀, takeCoords_extendZero]
    have hU₀ : Prod.fst ⁻¹' U ∈ 𝓝 (x₀, e₀) := (hU.preimage continuous_fst).mem_nhds hxU
    have hc : ContinuousOn g₀ ({q | (q.1, (extendZero r q.2, extendZero r 0)) ∈
        Y.linkVectors i j} ∩ Prod.fst ⁻¹' U) :=
      ((takeCoords R).continuous.comp continuous_fst).comp_continuousOn (hg.comp
        ((continuous_fst.prodMk (((extendCoords r).continuous.comp continuous_snd).prodMk
          (continuous_const (y := extendZero r 0)))).continuousOn) fun q hq ↦ hq)
    have hg₀c : ContinuousWithinAt g₀
        {q | (q.1, (extendZero r q.2, extendZero r 0)) ∈ Y.linkVectors i j} (x₀, e₀) :=
      (continuousWithinAt_inter hU₀).1 (hc _ ⟨he₀, hxU⟩)
    refine ⟨R, c, Φ, F, g₀, hΦ, hFs, hga.symm ▸ hFsurj, fun w hw hw' ↦ ?_, ?_, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨hp1, hp2, hp3⟩ := hpoint x₀ hxU e₀ he₀
      have hwspan := (hker _ hp1 (hga ▸ haO) (hga ▸ hFsurj) w).2 hw
      have h1 := (himage x₀ hxU _ hp1 hp2 w hwspan).2
      have h2 := (himage x₀ hxU _ hp1 hp2 0 (Submodule.zero_mem _)).2
      rw [map_zero] at h2
      rw [hw'] at h1
      exact HigherBord.extendZero_injective R (congrArg Prod.snd (h1.symm.trans h2) :)
    · exact hg₀c
    · obtain ⟨hp1, hp2, -⟩ := hpoint x₀ hxU e₀ he₀
      have := (himage x hx _ hp1 hp2 0 (Submodule.zero_mem _)).1
      rwa [map_zero] at this
    · have hcont : Tendsto g₀ (𝓝[{q | (q.1, (extendZero r q.2, extendZero r 0)) ∈
          Y.linkVectors i j}] (x₀, e₀)) (𝓝 a₀) := hga ▸ hg₀c
      filter_upwards [hcont.eventually ((hO.eventually_mem haO).and
          (eventually_surjective_fderiv hFs hFsurj)),
        mem_nhdsWithin_of_mem_nhds hU₀, self_mem_nhdsWithin]
        with q ⟨hqO, hqs⟩ hqU hq
      obtain ⟨hy, hpos, hΦy⟩ := hpoint q.1 hqU q.2 hq
      refine ⟨((Set.ext_iff.1 hMO _).1 ⟨hy, hqO⟩).1, hΦy, fun u ↦ ⟨fun hu ↦ ?_, ?_⟩⟩
      · obtain ⟨hgx, hx'⟩ := hfrom q.1 hqU _ hu
        obtain ⟨y, hy', hpos', w, hw, hgy⟩ := (hM _).1 hgx
        rw [hgy] at hx'
        simp only [hτ, ← hDΦ q.1 hqU] at hx'
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj hx'
        have hyy : y = g₀ q := by
          have h3 := (himage q.1 hqU y hy' hpos' 0 (Submodule.zero_mem _)).2
          have h4 := (himage q.1 hqU _ hy hpos 0 (Submodule.zero_mem _)).2
          rw [map_zero] at h3 h4
          rw [← h₁] at h3
          rw [hΦy] at h4
          exact HigherBord.extendZero_injective R (congrArg Prod.fst (h3.symm.trans h4) :)
        subst hyy
        exact ⟨w, (hker _ hy hqO hqs w).1 hw, (HigherBord.extendZero_injective r h₂).symm⟩
      · rintro ⟨w, hw, rfl⟩
        have := (himage q.1 hqU _ hy hpos w ((hker _ hy hqO hqs w).2 hw)).1
        rwa [hΦy] at this
  · have hS₀ : IsCompact (takeCoords r '' (Prod.fst '' {q | (x₀, q) ∈ Y.linkVectors i j})) :=
      (hreg.isCompact_points x₀).image (takeCoords r).continuous
    have hψc : ContinuousOn (fun q : (Y.bundle i.succ).Base × (Fin r → ℝ) ↦ ψ q.1 q.2)
        (U ×ˢ univ) :=
      (continuous_eval_const (0 : Fin 0 → Fin r → ℝ)).comp_continuousOn (hψ.2 0) |>.congr
        fun q _ ↦ by simp
    have hin₀ : ∀ e ∈ takeCoords r '' (Prod.fst '' {q | (x₀, q) ∈ Y.linkVectors i j}),
        ψ x₀ e ∈ O := fun e he ↦ hsub <| by
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := he
      have := (hto x₀ hxU q hq).1
      show (x₀, (extendZero r (ψ x₀ (takeCoords r q.1)), extendZero r 0)) ∈ Y.linkVectors i j
      rw [h0]
      exact hreg.zero_mem this
    filter_upwards [hU.eventually_mem hxU, hS₀.eventually_forall_of_forall_eventually
      (P := fun x e ↦ ψ x e ∈ O) fun e he ↦ (hψc.continuousAt ((hU.prod isOpen_univ).mem_nhds
        ⟨hxU, mem_univ e⟩)).preimage_mem_nhds (hO.mem_nhds (hin₀ e he))] with x hx hall e he
    obtain ⟨hgx, hx'⟩ := hfrom x hx _ he
    rw [HigherBord.extendZero_injective r (congrArg Prod.fst hx' :)]
    exact hall _ ⟨_, ⟨_, hgx, rfl⟩, rfl⟩

/-- **Local projections onto the links of data exist.** -/
theorem hasLinkProjections_ofShape (X : StructuredSingularityDatum n k) :
    HasLinkProjections (ofShape X.toStructuredShape) := by
  intro i j f₀ c hc
  have hin : (i : ℕ) < n := i.isLt.trans_le X.length_le
  obtain ⟨U, r, ε, hsupp, hF⟩ := exists_isFaceFamily X i j f₀.proj
  obtain ⟨U', T, hT, W, θ, I, p, hU', hxU', hdata, hprop⟩ := hF.exists_projections hc
  have hat : ∀ f, linkVectorsAt (ofShape X.toStructuredShape) i f j =
      {q | (f.proj, q) ∈ X.toStructuredShape.linkVectors i j} := fun f ↦
    linkVectorsAt_ofShape hin (X.isLink i f) j
  have hI : ∀ t, ∀ q ∈ I t, (q : ℕ) < (i : ℕ) := fun t q hq ↦ by
    have := (Finset.mem_filter.1 ((hdata t).1 hq)).2
    omega
  refine ⟨(fun f ↦ f.proj) ⁻¹' (U' ∩ U), r, T, hT, W, θ,
    fun t ↦ Finset.univ.filter fun i' : Fin i ↦ ∃ q ∈ I t, (q : ℕ) = radialCoord i i',
    fun t f ↦ p t f.proj,
    (hU'.inter hF.isOpen).preimage OrthonormalFrameB.continuous_proj, ⟨hxU', hF.mem⟩,
    fun g f hf ↦ ⟨hf, fun t ↦ rfl⟩, fun t ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨hIP, hW, hθ, hsupθ, hs⟩ := hdata t
    refine ⟨hW, hθ, hsupθ, (hs.pullback OrthonormalFrameB.continuous_proj).mono
      fun q hq ↦ ⟨hq.1, hq.2.1⟩, fun i' hi' ↦ ?_⟩
    obtain ⟨q, hq, hqi⟩ := (Finset.mem_filter.1 hi').2
    have := (Finset.mem_filter.1 (hIP hq)).2
    simp only [radialCoord] at hqi
    omega
  obtain ⟨hp, hz⟩ := hprop f.proj hf.1
  refine ⟨fun t y hy ↦ ?_, fun z hz' ↦ ?_⟩
  · rw [hat]
    rw [mem_ofPred_eq, show (0 : ℕ → ℝ) = extendZero r 0 from
      funext fun q ↦ by simp [extendZero]]
    exact hp t y hy
  rw [hat] at hz'
  obtain ⟨y, v, rfl⟩ := hsupp _ hf.2 _ hz'
  obtain ⟨hθ1, hzt⟩ := hz (y, v) hz'
  refine ⟨y, v, rfl, hθ1, fun t ht ↦ ?_⟩
  obtain ⟨hlt, heq, hmem⟩ := hzt t ht
  simp only [← extendZero_clearCoords (hI t)]
  refine ⟨fun i' hi' ↦ ?_, ?_, ?_⟩
  · obtain ⟨q, hq, hqi⟩ := (Finset.mem_filter.1 hi').2
    rw [← hqi, show extendZero r y (q : ℕ) = y q by simp [extendZero]]
    exact ⟨hF.nonneg _ hf.2 (y, v) hz' q ((hdata t).1 hq), hlt q hq⟩
  · exact congrArg (fun w : (Fin r → ℝ) × (Fin r → ℝ) ↦ (extendZero r w.1, extendZero r w.2)) heq
  · rw [hat]
    exact hmem

end CobordismSingularities.Structured.Excision
