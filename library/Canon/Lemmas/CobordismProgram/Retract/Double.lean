import Canon.Lemmas.CobordismProgram.DomainWall.Sides
import Canon.Lemmas.CobordismProgram.Fold.Graph
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# The double of a framed bordism with free boundary

The double of a framed bordism with free boundary is the pullback along `y ↦ y²` of the first
coordinate of `ℝ^∞`: two copies that meet along the boundary, with the frame lifted along this
fold.  It is a framed bordism with a domain wall, and it depends only on the bordism with free
boundary, so doubling is a map of `Γ`-objects.

## Main definitions

* `CobordismProgram.Retract.double n d`: doubling, from the framed bordisms with free boundary to
  those with a domain wall.
-/

open CategoryTheory Opposite Bundle HigherBord

namespace CobordismProgram.Retract

open Fold
open scoped ContDiff

noncomputable section

variable {n d l r m : ℕ} {k : Fin d → ℕ}

/-- The double of a graph: its fold by `y ↦ y²`. -/
def doubleGraph (G : Set (FrGraph n d l)) : Set (FrGraph n d l) :=
  foldGraph (fun _ y => y * y) (fun _ y => y + y) G

/-- The double only sees the part of a graph over the half-space. -/
theorem doubleGraph_inter_halfSpace (G : Set (FrGraph n d l)) :
    doubleGraph (G ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l) = doubleGraph G := by
  ext z
  refine ⟨fun ⟨e, he, hz⟩ => ⟨e, fun i => (he i).1, hz⟩, fun ⟨e, he, hz⟩ =>
    ⟨e, fun i => ⟨he i, ?_⟩, hz⟩⟩
  show (0 : ℝ) ≤ Function.update z.1.1.1 0 (z.1.1.1 0 * z.1.1.1 0) 0
  rw [Function.update_self]
  exact mul_self_nonneg _

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)

/-- The first coordinates of the frame at a point of the hyperplane, when the frame is inward
there: zero for the first vectors and positive for the last one. -/
theorem vecCoord_frame_of_wall (hin : GraphInf.IsInwardFramed σ.graphInf) (p : σ.M)
    (h0 : p.1.1 0 = 0) :
    (∀ j ≠ Fin.last n, vecCoord r d (frame σ p j) = 0) ∧
      0 < vecCoord r d (frame σ p (Fin.last n)) := by
  have hz : ∀ i, frameTriple p.1.toInf (extendZeroProd (r + 1) d (frame σ p i)) i ∈ σ.graphInf :=
    fun i => (mem_graphInf_iff σ _).2 ⟨p, rfl, by simp [frameTriple]⟩
  have key : ∀ i, SignType.sign ((EuclideanSpace.single i (1 : ℝ)) (Fin.last n)) =
      SignType.sign (vecCoord r d (frame σ p i)) := fun i => by
    have h := hin _ (hz i) (by simpa [frameTriple, Total.toInf, extendZero] using h0)
    simpa [frameTriple, GraphInf.lastCoord, extendZeroProd, extendZero, vecCoord] using h
  refine ⟨fun j hj => ?_, ?_⟩
  · have h := key j
    rw [PiLp.single_apply, if_neg (Ne.symm hj), sign_zero] at h
    exact sign_eq_zero_iff.1 h.symm
  · have h := key (Fin.last n)
    rw [PiLp.single_apply, if_pos rfl, sign_one] at h
    exact sign_eq_one_iff.1 h.symm

/-- The double of a framed family that crosses the hyperplane transversally, inward framed, is a
framed family with a wall. -/
theorem exists_strSimplex_double (htr : GraphInf.IsTransverse σ.I σ.graphInf)
    (hin : GraphInf.IsInwardFramed σ.graphInf) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l,
      τ.I = σ.I ∧ τ.graphInf = doubleGraph σ.graphInf ∧
        GraphInf.IsTransverse σ.I τ.graphInf ∧ GraphInf.IsInwardFramed τ.graphInf := by
  let X : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ := fun q => q.1 * q.1
  have hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ Set.univ) := (contDiff_fst.mul contDiff_fst).contDiffOn
  have hpt : ∀ x : Total (r + 1) d l,
      foldPoint X x = (Function.update x.1 0 (x.1 0 * x.1 0), x.2) := foldPoint_eq X
  have hdX : ∀ (x : Total (r + 1) d l) v,
      fderiv ℝ X (baseProj r d l x.toAmbient) v = x.1 0 * v.1 + x.1 0 * v.1 := fun x v =>
    congrArg (fun L => L v)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := baseProj r d l x.toAmbient)).mul hasFDerivAt_fst).fderiv
  have hc : ∀ x : Total (r + 1) d l, multiplier X x = x.1 0 + x.1 0 := fun x => by
    rw [multiplier, hdX]
    ring
  have hs : ∀ (x : Total (r + 1) d l) w, slope X x w = 0 := fun x w => by
    show fderiv ℝ X (baseProj r d l x.toAmbient) (0, w, 0) = 0
    rw [hdX]
    ring
  have hbd : Bornology.IsBounded (Prod.fst '' (foldPoint X ⁻¹' σ.M)) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨R + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h := hR _ ⟨_, hx, rfl⟩
    rw [hpt] at h
    have hR0 : 0 ≤ R := (norm_nonneg _).trans h
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have hi := (norm_le_pi_norm _ i).trans h
    simp only [Real.norm_eq_abs] at hi ⊢
    rcases eq_or_ne i 0 with rfl | hne
    · rw [Function.update_self, abs_mul_self] at hi
      nlinarith [sq_nonneg (|x.1 0| - 1), abs_mul_abs_self (x.1 0), abs_nonneg (x.1 0)]
    · rw [Function.update_of_ne hne] at hi
      linarith
  have hwall : ∀ x : Total (r + 1) d l, x.1 0 + x.1 0 = 0 →
      x.1 0 = 0 ∧ (Function.update x.1 0 (x.1 0 * x.1 0), x.2) = x := fun x hx => by
    have h0 : x.1 0 = 0 := by linarith
    refine ⟨h0, Prod.ext ?_ rfl⟩
    show Function.update x.1 0 (x.1 0 * x.1 0) = x.1
    rw [show x.1 0 * x.1 0 = x.1 0 by rw [h0, zero_mul], Function.update_eq_self]
  let p : ↥(foldPoint X ⁻¹' σ.M) → σ.M := fun x =>
    ⟨(Function.update x.1.1 0 (x.1.1 0 * x.1.1 0), x.1.2), hpt x.1 ▸ x.2⟩
  have hp : Continuous p := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun x : ↥(foldPoint X ⁻¹' σ.M) => x.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have h2 : Continuous fun x : ↥(foldPoint X ⁻¹' σ.M) => x.1.1 0 * x.1.1 0 :=
      ((continuous_apply 0).comp h1).mul ((continuous_apply 0).comp h1)
    exact (h1.update 0 h2).prodMk (continuous_snd.comp continuous_subtype_val)
  have hfr : ∀ x, multiplier X x.1 = 0 →
      (∀ j ≠ Fin.last n, vecCoord r d (frame σ (p x) j) = 0) ∧
        0 < vecCoord r d (frame σ (p x) (Fin.last n)) := fun x hx => by
    obtain ⟨h0, -⟩ := hwall x.1 ((hc x.1).symm.trans hx)
    exact vecCoord_frame_of_wall σ hin (p x) (by simp [p, h0])
  obtain ⟨τ, hI, -, hG⟩ := exists_strSimplex_preimage σ isOpen_univ hX (fun _ _ => trivial) hbd
    (fun x => frame σ (p x)) ((continuous_frame σ).comp hp)
    (fun x i => by
      rw [shear_apply, hs, zero_smul, add_zero]
      exact (hpt x.1).symm ▸ frame_mem σ (p x) i)
    (fun x => linearIndependent_frame σ (p x))
    (fun x => (em (multiplier X x.1 = 0)).elim
      (fun h => Or.inr ⟨(hfr x h).1, (hfr x h).2.ne'⟩) Or.inl)
    (fun i j x hx h1 h2 => (em (multiplier X x = 0)).elim (fun h => Or.inr (by
      obtain ⟨h0, hxx⟩ := hwall x ((hc x).symm.trans h)
      have hxM : x ∈ σ.M := by
        have h3 : foldPoint X x ∈ σ.M := hx
        rwa [hpt, hxx] at h3
      obtain ⟨_, ⟨q, rfl⟩, hqx, hne, hzero⟩ := htr.2 i j
        ((x.toInf, 0), TotalSpace.mk' _ PUnit.unit 0)
        ((mem_graphInf_iff σ _).2 ⟨⟨x, hxM⟩, rfl, by simp⟩)
        (by simpa [Total.toInf, extendZero] using h0) h1 h2
      have hq : q.1.1 = x := Prod.ext (extendZero_injective _ (congrArg Prod.fst hqx))
        (congrArg (fun y : TotalInf d l => y.2) hqx :)
      refine ⟨q.1.2, ?_, hzero, ?_⟩
      · rw [hpt, hxx, ← hq]
        exact q.2.2
      · rw [hs]
        simpa [extendZero] using hne)) Or.inl)
  have hdbl : τ.graphInf = doubleGraph σ.graphInf := by
    rw [hG, doubleGraph]
    ext z
    rw [mem_foldGraph_graphInf_iff]
    refine ⟨fun ⟨x, h1, h2⟩ => ⟨x.1, hpt x.1 ▸ x.2, h1, ?_⟩,
      fun ⟨x, hx, h1, h2⟩ => ⟨⟨x, show foldPoint X x ∈ σ.M from (hpt x).symm ▸ hx⟩, h1, ?_⟩⟩
    · rw [hc] at h2
      exact h2
    · rw [hc]
      exact h2
  have hmem : ∀ z ∈ τ.graphInf, z.1.1.1 0 = 0 → ∃ x : ↥(foldPoint X ⁻¹' σ.M),
      z.1.1 = x.1.toInf ∧ z.1.2 = extendZeroProd (r + 1) d (∑ i, frameCoord z i •
        liftVec (vecCoord r d) (vecUnit r d) 0 (frame σ (p x)) i) ∧ multiplier X x.1 = 0 := by
    intro z hz h0
    rw [hG] at hz
    obtain ⟨x, h1, h2⟩ := hz
    have hx0 : multiplier X x.1 = 0 := by
      rw [hc]
      have : x.1.1 0 = 0 := by
        rw [h1] at h0
        simpa [Total.toInf, extendZero] using h0
      linarith
    rw [hx0] at h2
    exact ⟨x, h1, h2, hx0⟩
  have hlast : ∀ x : ↥(foldPoint X ⁻¹' σ.M), multiplier X x.1 = 0 →
      ∃ a : ℝ, 0 < a ∧
        liftVec (vecCoord r d) (vecUnit r d) 0 (frame σ (p x)) (Fin.last n) =
          a • vecUnit r d := fun x hx => by
    refine ⟨_, ?_, by rw [liftVec, if_pos le_rfl, pushVec_zero_last (hfr x hx).1
      (hfr x hx).2.ne']⟩
    exact div_pos (by linarith [sqSum_nonneg (vecCoord r d) (frame σ (p x))]) (hfr x hx).2
  have hwit : ∀ z ∈ τ.graphInf, z.1.1.1 0 = 0 → ∃ z' ∈ τ.graphInf, z'.1.1 = z.1.1 ∧
      z'.1.2.1 0 ≠ 0 ∧ z'.1.2.2 = 0 := by
    intro z hz h0
    obtain ⟨x, h1, -, hx0⟩ := hmem z hz h0
    obtain ⟨a, ha, hL⟩ := hlast x hx0
    refine ⟨frameTriple z.1.1 (extendZeroProd (r + 1) d (a • vecUnit r d)) (Fin.last n), ?_, rfl,
      by simpa [frameTriple, extendZeroProd, extendZero, vecUnit] using ha.ne',
      by simp [frameTriple, extendZeroProd, vecUnit]⟩
    rw [hG]
    exact ⟨x, h1, by simp [frameTriple, hx0, hL]⟩
  refine ⟨τ, hI, hdbl, ⟨fun z hz h0 => ?_, fun i j z hz h0 _ _ => ?_⟩, fun z hz h0 => ?_⟩
  · obtain ⟨z', hz', hp', hne, -⟩ := hwit z hz h0
    exact ⟨z', hz', hp', hne⟩
  · obtain ⟨z', hz', hp', hne, hzero⟩ := hwit z hz h0
    exact ⟨z', hz', hp', hne, fun i' _ => congrFun hzero i'⟩
  · obtain ⟨x, -, h2, hx0⟩ := hmem z hz h0
    obtain ⟨a, ha, hL⟩ := hlast x hx0
    have hl : ∀ j : Fin n, vecCoord r d (liftVec (vecCoord r d) (vecUnit r d) 0 (frame σ (p x))
        j.castSucc) = 0 := fun j => by
      have h := (hfr x hx0).1 _ (Fin.castSucc_lt_last j).ne
      rw [liftVec_of_apply_eq_zero (Fin.castSucc_lt_last j).ne h, h]
    have hE : ∀ u, (extendZeroProd (r + 1) d u).1 0 = vecCoord r d u := fun u => by
      simp [extendZeroProd, extendZero, vecCoord]
    have h3 : z.1.2.1 0 = frameCoord z (Fin.last n) * a := by
      rw [h2, hE]
      have := congrArg (vecCoord r d) (Fin.sum_univ_castSucc fun i => frameCoord z i •
        liftVec (vecCoord r d) (vecUnit r d) 0 (frame σ (p x)) i)
      simp only [map_add, map_sum, map_smul, hl, hL, vecCoord_vecUnit, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, zero_add, mul_one] at this
      simpa using this
    rw [h3, sign_mul, sign_pos ha, mul_one]
    rfl

omit σ in
/-- The doubles of the graphs of a tuple with free boundary form a tuple with a wall. -/
theorem doubleTuple_property (p : StableFrBdryTuple n d m k l) :
    ∃ _ : (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) r (n + 1) d k l,
          σ.I = p.1.1.1 ∧ σ.graphInf = doubleGraph (p.1.1.2 β)) ∧
        Pairwise (Function.onFun Disjoint fun β =>
          GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (doubleGraph (p.1.1.2 β))),
      ∀ β, GraphInf.IsTransverse p.1.1.1 (doubleGraph (p.1.1.2 β)) ∧
        GraphInf.IsInwardFramed (doubleGraph (p.1.1.2 β)) := by
  obtain ⟨q, hI, htr, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  have hD : ∀ β, doubleGraph (p.1.1.2 β) = doubleGraph (q.1.2 β) := fun β => by
    rw [hG β, doubleGraph_inter_halfSpace]
  have hex : ∀ β, ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l,
      τ.I = p.1.1.1 ∧ τ.graphInf = doubleGraph (p.1.1.2 β) ∧
        GraphInf.IsTransverse p.1.1.1 τ.graphInf ∧ GraphInf.IsInwardFramed τ.graphInf := fun β =>
    by
    obtain ⟨σ₀, hσI, hσG⟩ := hσ β
    obtain ⟨σ', hI', hG'⟩ := StrSimplex.exists_graphInf_eq (Nat.le_succ r) σ₀
    have hI₀ : σ'.I = p.1.1.1 := hI'.trans (hσI.trans hI)
    have htr' : GraphInf.IsTransverse σ'.I σ'.graphInf := by
      rw [hI₀, hG', hσG]
      exact htr β
    have hin : GraphInf.IsInwardFramed σ'.graphInf := by
      rw [hG', hσG]
      intro z hz h0
      exact p.2 β z (by rw [hG β]; exact ⟨hz, h0.ge⟩) h0
    obtain ⟨τ, h1, h2, h3, h4⟩ := exists_strSimplex_double σ' htr' hin
    exact ⟨τ, h1.trans hI₀, by rw [h2, hD, hG', hσG], hI₀ ▸ h3, h4⟩
  refine ⟨⟨⟨r + 1, fun β => ?_⟩, fun β β' hne => disjoint_support_foldGraph ?_⟩, fun β => ?_⟩
  · obtain ⟨τ, h1, h2, -, -⟩ := hex β
    exact ⟨τ, h1, h2⟩
  · exact (hdisj hne).mono (Set.image_mono (by rw [hG β]; exact Set.inter_subset_left))
      (Set.image_mono (by rw [hG β']; exact Set.inter_subset_left))
  · obtain ⟨τ, -, h2, h3, h4⟩ := hex β
    exact ⟨h2 ▸ h3, h2 ▸ h4⟩

omit σ in
/-- The double of a tuple of framed bordisms with free boundary. -/
def doubleTuple (p : StableFrBdryTuple n d m k l) : StableWallTuple n d m k l :=
  ⟨⟨(p.1.1.1, fun β => doubleGraph (p.1.1.2 β)), (doubleTuple_property p).fst⟩,
    (doubleTuple_property p).snd⟩

omit σ in
/-- The supports of the parts of a tuple with free boundary are disjoint. -/
theorem pairwise_disjoint_support (p : StableFrBdryTuple n d m k l) :
    Pairwise (Function.onFun Disjoint fun β => GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (p.1.1.2 β)) := fun β β' hne => by
  obtain ⟨q, -, -, hG⟩ := p.1.2
  exact (q.2.2 hne).mono (Set.image_mono (by rw [hG β]; exact Set.inter_subset_left))
    (Set.image_mono (by rw [hG β']; exact Set.inter_subset_left))

end

noncomputable section

/-- Doubling, a map of `Γ`-objects from the framed bordisms with free boundary to the framed
bordisms with a domain wall. -/
def double (n d : ℕ) : PBordFrBdryGamma n d ⟶ PBordFrWallGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom doubleTuple
          naturality := fun L L' f => by
            ext p : 3
            exact Subtype.ext (Subtype.ext (Prod.ext rfl rfl)) }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        funext β
        exact foldGraph_inter_box (φ := fun _ y => y * y) (c := fun _ y => y + y)
          (boxFamily fun i => (p.1.1.1 i).reindex (g.unop i).toOrderHom) (p.1.1.2 β) }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    funext j
    exact foldGraph_iUnion (φ := fun _ y => y * y) (c := fun _ y => y + y)
      (G := fun β => p.1.1.2 β) (pairwise_disjoint_support p) {β | f.hom.toFun β.succ = j.succ}

end

end CobordismProgram.Retract
