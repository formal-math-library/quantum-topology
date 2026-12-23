import Canon.CobordismSingularities.Collar.Proofs.Product
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# The slice of a cylinder in the later time directions

A family without parameter whose times before the direction `c` are `1/2` and which is invariant
under moving the later times inside its box is the cylinder on its slice at one time: a compact
manifold without boundary.  A frame on the part of the cylinder over a closed part of the ambient
space, invariant in the same way, makes the slice a factor of products with framed bordisms
(`LinkPiece`), and the graph of the frame is the graph of the cylinder on the factor.

## Main definitions

* `CobordismSingularities.Collar.unslots`: the inverse of `slots` on times that vanish before `c`.
* `CobordismSingularities.Collar.IsCylinder`: the condition on the family.
* `CobordismSingularities.Collar.IsCylinder.slice`: the slice.

## Main results

* `CobordismSingularities.Collar.IsCylinder.mem_verticalSpace_iff`: the tangent spaces of a
  cylinder are those of the slice and the later times.
* `CobordismSingularities.Collar.IsCylinder.exists_linkPiece`: the framed slice.
-/

open Bundle HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Collar

variable {r e m c d : ℕ} {k : Fin d → ℕ}

/-- The times filled by a frame vanish before the direction `c`. -/
theorem slots_apply_lt (u : EuclideanSpace ℝ (Fin (m + 1))) {i : Fin d} (hi : (i : ℕ) < c) :
    slots c u i = 0 := by
  rw [slots, if_neg (by omega), dif_neg (by omega)]

/-- Filling times with a frame is additive. -/
theorem slots_add (u u' : EuclideanSpace ℝ (Fin (m + 1))) :
    (slots c (u + u') : Fin d → ℝ) = slots c u + slots c u' := by
  funext i
  simp only [slots, Pi.add_apply]
  split_ifs <;> simp

/-- Filling times with a frame is homogeneous. -/
theorem slots_smul (a : ℝ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    (slots c (a • u) : Fin d → ℝ) = a • slots c u := by
  funext i
  simp only [slots, Pi.smul_apply]
  split_ifs <;> simp

/-- Filling times with a frame is continuous. -/
theorem continuous_slots :
    Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) => (slots c u : Fin d → ℝ) := by
  refine continuous_pi fun i => ?_
  simp only [slots]
  split_ifs
  · exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 fun _ : Fin (m + 1) => ℝ)
  · exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 fun _ : Fin (m + 1) => ℝ)
  · exact continuous_const

/-- The frame vector that fills given times from the direction `c` on: the inverse of `slots`. -/
def unslots (hd : c + (m + 1) = d) (w : Fin d → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun q : Fin m => w ⟨c + 1 + q, by omega⟩)
    (w ⟨c, by omega⟩))

/-- Reading off a frame vector from the times that it fills gives the vector back. -/
theorem unslots_slots (hd : c + (m + 1) = d) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    unslots hd (slots c u) = u := by
  apply WithLp.ofLp_injective
  funext j
  refine Fin.lastCases ?_ (fun q => ?_) j
  · simp [unslots, slots]
  · have hq := q.2
    simp only [unslots, Fin.snoc_castSucc, slots]
    rw [if_neg (by omega), dif_pos ⟨by omega, by omega⟩]
    exact congrArg u (congrArg Fin.castSucc (Fin.ext (show c + 1 + (q : ℕ) - (c + 1) = q by omega)))

/-- Times that vanish before the direction `c` are filled by their frame vector. -/
theorem slots_unslots (hd : c + (m + 1) = d) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, (i : ℕ) < c → w i = 0) : slots c (unslots hd w) = w := by
  funext i
  simp only [slots, unslots]
  split_ifs with h h'
  · simp only [Fin.snoc_last]
    exact congrArg w (Fin.ext h.symm)
  · simp only [Fin.snoc_castSucc]
    exact congrArg w (Fin.ext (show c + 1 + ((i : ℕ) - (c + 1)) = i by omega))
  · refine (hw i ?_).symm
    have := i.2
    omega

/-- A family without parameter is a cylinder from the direction `c` on, with the reference time
`τ`: every time before `c` is `1/2`, the family is invariant under moving the later times inside
the box, `τ` is `1/2` before `c` and lies in the box, and in direction `c` in one of the
intervals. -/
structure IsCylinder {n : ℕ} (D : PBordSimplex r n d k 0) (c : ℕ) (τ : Fin d → ℝ) : Prop where
  early : ∀ x ∈ D.M, ∀ i : Fin d, (i : ℕ) < c → x.2.1 i = 1 / 2
  translate : ∀ x ∈ D.M, ∀ t : Fin d → ℝ, (∀ i : Fin d, (i : ℕ) < c → t i = 1 / 2) →
    (t, x.2.2) ∈ boxFamily D.I → (x.1, t, x.2.2) ∈ D.M
  time_early : ∀ i : Fin d, (i : ℕ) < c → τ i = 1 / 2
  time_mem : ∀ s, (τ, s) ∈ boxFamily D.I
  lt : c < d
  time_cut : ∀ s, ∃ j, (D.I ⟨c, lt⟩).a j s ≤ τ ⟨c, lt⟩ ∧ τ ⟨c, lt⟩ ≤ (D.I ⟨c, lt⟩).b j s

/-- The early times read off the last `c` coordinates. -/
def earlyTimes (r c d : ℕ) : (Fin (r + c) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun v i := if h : (i : ℕ) < c then v (Fin.natAdd r ⟨i, h⟩) else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The linear part of the map from the ambient space of a slice to that of the cylinder. -/
def sliceLinear (r c d : ℕ) : Ambient (r + c) 0 0 →L[ℝ] Ambient r d 0 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun p => (fun a => p.1 (Fin.castAdd c a), earlyTimes r c d p.1, p.2.2)
       map_add' := fun p q => Prod.ext rfl (Prod.ext (map_add _ p.1 q.1) rfl)
       map_smul' := fun a p => Prod.ext rfl (Prod.ext (map_smul _ a p.1) rfl) } :
      Ambient (r + c) 0 0 →ₗ[ℝ] Ambient r d 0)

/-- The map from the ambient space of a slice to that of the cylinder: the last `c` coordinates,
plus `1/2`, are the times before `c`, the later times are those of `τ`. -/
def sliceMap (c : ℕ) (τ : Fin d → ℝ) (p : Ambient (r + c) 0 0) : Ambient r d 0 :=
  sliceLinear r c d p + (0, τ, 0)

/-- The map to the ambient space of the cylinder is smooth. -/
theorem contDiff_sliceMap (c : ℕ) (τ : Fin d → ℝ) :
    ContDiff ℝ ∞ (sliceMap (r := r) c τ) :=
  (sliceLinear r c d).contDiff.add contDiff_const

/-- The derivative of the map to the ambient space of the cylinder. -/
theorem fderiv_sliceMap (c : ℕ) (τ : Fin d → ℝ) (p : Ambient (r + c) 0 0) :
    fderiv ℝ (sliceMap (r := r) c τ) p = sliceLinear r c d :=
  ((sliceLinear r c d).hasFDerivAt.add_const _).fderiv

/-- The point of a cylinder over a point of its slice. -/
def unslicePoint (τ : Fin d → ℝ) (y : Total (r + c) 0 0) : Total r d 0 :=
  (fun a => y.1 (Fin.castAdd c a), τ, y.2.2)

/-- The point of the slice under a point of a cylinder. -/
def slicePoint (c : ℕ) (x : Total r d 0) : Total (r + c) 0 0 :=
  (Fin.append x.1 0, 0, x.2.2)

/-- Vectors of `ℝ^(r+c)` whose last `c` coordinates vanish are extensions by zero. -/
theorem append_castAdd (v : Fin (r + c) → ℝ) (hv : ∀ i, v (Fin.natAdd r i) = 0) :
    Fin.append (fun a => v (Fin.castAdd c a)) 0 = v := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [hv]

/-- Extension by zero to `ℝ^∞` forgets last coordinates that are zero. -/
theorem extendZero_castAdd {v : Fin (r + c) → ℝ} (hv : ∀ i, v (Fin.natAdd r i) = 0) :
    extendZero r (fun a => v (Fin.castAdd c a)) = extendZero (r + c) v := by
  funext i
  unfold extendZero
  by_cases h : i < r
  · rw [dif_pos h, dif_pos (Nat.lt_add_right c h)]
    rfl
  · rw [dif_neg h]
    split_ifs with h'
    · exact (hv ⟨i - r, by omega⟩).symm.trans
        (congrArg v (Fin.ext (show r + (i - r) = i by omega)))
    · rfl

/-- The early times of an extension by zero vanish. -/
theorem earlyTimes_append_zero (v : Fin r → ℝ) :
    earlyTimes r c d (Fin.append v 0) = 0 := by
  funext i
  show (if h : (i : ℕ) < c then Fin.append v 0 (Fin.natAdd r ⟨i, h⟩) else (0 : ℝ)) = 0
  split_ifs
  · exact Fin.append_right _ _ _
  · rfl

variable {D : PBordSimplex r (e + (m + 1)) d k 0} {τ : Fin d → ℝ}

namespace IsCylinder

/-- The set of the slice of a cylinder. -/
def sliceSet (_hD : IsCylinder D c τ) : Set (Total (r + c) 0 0) :=
  {y | (∀ i, y.1 (Fin.natAdd r i) = 0) ∧ unslicePoint τ y ∈ D.M}

variable (hD : IsCylinder D c τ)
include hD

/-- The point at the reference time under a point of a cylinder is a point of it. -/
theorem time_point_mem {x : Total r d 0} (hx : x ∈ D.M) : (x.1, τ, x.2.2) ∈ D.M :=
  hD.translate x hx τ hD.time_early (hD.time_mem _)

/-- Extending by zero takes the points of a cylinder to those of its slice. -/
theorem slicePoint_mem {x : Total r d 0} (hx : x ∈ D.M) : slicePoint c x ∈ hD.sliceSet := by
  refine ⟨fun i => by simp [slicePoint], ?_⟩
  have : unslicePoint τ (slicePoint c x) = (x.1, τ, x.2.2) := by
    simp [unslicePoint, slicePoint]
  rw [this]
  exact hD.time_point_mem hx

/-- The slice is compact. -/
theorem isCompact_sliceSet : IsCompact hD.sliceSet := by
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  have hs : ∀ s' : ExtSimplex 0, s' = s := fun s' => by
    refine Subtype.ext (funext fun i => ?_)
    have h1 : ∑ i, s'.1 i = 1 := s'.2
    have h2 : ∑ i, s.1 i = 1 := s.2
    rw [Fin.sum_univ_one] at h1 h2
    rw [Fin.fin_one_eq_zero i, h1, h2]
  have hK := D.proper {(τ, s)} (by simpa using hD.time_mem s) isCompact_singleton
  have hc : Continuous (slicePoint (r := r) (d := d) c) := by
    refine Continuous.prodMk ?_
      (continuous_const.prodMk (continuous_snd.comp continuous_snd))
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply a).comp continuous_fst
    · simp only [Fin.append_right]
      exact continuous_const
  convert hK.image hc
  ext y
  constructor
  · rintro ⟨hy, hyM⟩
    refine ⟨unslicePoint τ y, ⟨hyM, by simp [unslicePoint, hs y.2.2]⟩, ?_⟩
    exact Prod.ext (append_castAdd y.1 hy) (Prod.ext (Subsingleton.elim _ _) rfl)
  · rintro ⟨x, ⟨hxM, -⟩, rfl⟩
    exact hD.slicePoint_mem hxM

/-- In the ambient spaces the slice is the preimage of the cylinder. -/
theorem image_sliceSet :
    Total.toAmbient '' hD.sliceSet = sliceMap c τ ⁻¹' (Total.toAmbient '' D.M) := by
  ext p
  constructor
  · rintro ⟨y, ⟨hy, hyM⟩, rfl⟩
    refine ⟨_, hyM, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [sliceMap, sliceLinear, Total.toAmbient, unslicePoint]
    · funext i
      show τ i = earlyTimes r c d y.1 i + τ i
      have h0 : earlyTimes r c d y.1 i = 0 := by
        show (if h : (i : ℕ) < c then y.1 (Fin.natAdd r ⟨i, h⟩) else (0 : ℝ)) = 0
        split_ifs with hi
        · exact hy ⟨i, hi⟩
        · rfl
      rw [h0, zero_add]
    · simp [sliceMap, sliceLinear, Total.toAmbient, unslicePoint]
  · rintro ⟨x, hx, hxp⟩
    have h1 : x.1 = fun a => p.1 (Fin.castAdd c a) := by
      simpa [sliceMap, sliceLinear, Total.toAmbient] using congrArg Prod.fst hxp
    have h2 : x.2.1 = earlyTimes r c d p.1 + τ := by
      simpa [sliceMap, sliceLinear, Total.toAmbient] using congrArg (fun q => q.2.1) hxp
    have h3 : x.2.2.1 = p.2.2 := by
      simpa [sliceMap, sliceLinear, Total.toAmbient] using congrArg (fun q => q.2.2) hxp
    refine ⟨(p.1, p.2.1, x.2.2), ⟨fun i => ?_, ?_⟩, by
      simp [Total.toAmbient, h3]⟩
    · have h := congrFun h2 ⟨i, lt_trans i.2 hD.lt⟩
      rw [hD.early x hx _ i.2, Pi.add_apply, hD.time_early _ i.2] at h
      have h' : (0 : ℝ) = earlyTimes r c d p.1 ⟨i, lt_trans i.2 hD.lt⟩ := by linarith
      rw [show earlyTimes r c d p.1 ⟨i, lt_trans i.2 hD.lt⟩ =
        if h : (i : ℕ) < c then p.1 (Fin.natAdd r ⟨i, h⟩) else 0 from rfl, dif_pos i.2] at h'
      exact h'.symm
    · have : unslicePoint τ ((p.1, p.2.1, x.2.2) : Total (r + c) 0 0) = (x.1, τ, x.2.2) := by
        simp [unslicePoint, h1]
      rw [this]
      exact hD.time_point_mem hx

/-- The vertical vectors of a cylinder have no time component before `c`. -/
theorem verticalSpace_early {x : Total r d 0} (hx : x ∈ D.M)
    {v : (Fin r → ℝ) × (Fin d → ℝ)} (hv : v ∈ verticalSpace D.M x) {i : Fin d}
    (hi : (i : ℕ) < c) : v.2 i = 0 := by
  obtain ⟨hxM, c', F, hc', hF, -, -⟩ := D.submersion x hx
  have h : fderiv ℝ F x.toAmbient (v.1, v.2, (0 : Fin 1 → ℝ)) = 0 := by
    have := tangentSpace_le_ker hF hv
    simpa using this
  let φ : Ambient r d 0 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin 1 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin 1 → ℝ))))
  exact hF.clm_apply_eq_zero_of_subset_level hxM φ (1 / 2)
    (by rintro _ ⟨y, hy, rfl⟩; exact hD.early y hy i hi) h

/-- The time vectors from `c` on are vertical. -/
theorem time_vector_mem {x : Total r d 0} (hx : x ∈ D.M) {w : Fin d → ℝ}
    (hw : ∀ i : Fin d, (i : ℕ) < c → w i = 0) :
    ((0 : Fin r → ℝ), w) ∈ verticalSpace D.M x := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box r D.I
  let γ : ℝ → Ambient r d 0 := fun t =>
    x.toAmbient + t • ((0 : Fin r → ℝ), w, (0 : Fin 1 → ℝ))
  have hγ : HasDerivAt γ ((0 : Fin r → ℝ), w, (0 : Fin 1 → ℝ)) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((0 : Fin r → ℝ), w, (0 : Fin 1 → ℝ))).const_add x.toAmbient
  refine mem_tangentSpace_of_hasDerivAt hγ (by simp [γ]) ?_
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ W :=
    hγ.continuousAt.preimage_mem_nhds (hW.mem_nhds (by
      simp only [γ, zero_smul, add_zero]
      exact (hWI x).2 (D.subset_box x hx)))
  filter_upwards [hev] with t ht
  have heq : γ t = Total.toAmbient ((x.1, x.2.1 + t • w, x.2.2) : Total r d 0) := by
    simp [γ, Total.toAmbient]
  rw [heq] at ht
  refine ⟨(x.1, x.2.1 + t • w, x.2.2),
    hD.translate x hx _ (fun i hi => ?_) ((hWI (x.1, x.2.1 + t • w, x.2.2)).1 ht), heq.symm⟩
  simp [hD.early x hx i hi, hw i hi]

/-- A cylinder has the same vertical space at all the times over one point. -/
theorem verticalSpace_time {x : Total r d 0} (hx : x ∈ D.M) :
    verticalSpace D.M (x.1, τ, x.2.2) = verticalSpace D.M x := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box r D.I
  set δ : Ambient r d 0 := (0, τ - x.2.1, 0) with hδdef
  set T : Ambient r d 0 → Ambient r d 0 := fun p => p + δ with hTdef
  have hT : ContDiff ℝ ∞ T := contDiff_id.add contDiff_const
  have hTc : Continuous T := hT.continuous
  have hdT : fderiv ℝ T x.toAmbient = ContinuousLinearMap.id ℝ _ :=
    ((hasFDerivAt_id _).add_const δ).fderiv
  have hx₀ := hD.time_point_mem hx
  have hTx : T x.toAmbient = Total.toAmbient ((x.1, τ, x.2.2) : Total r d 0) := by
    simp [hTdef, hδdef, Total.toAmbient]
  obtain ⟨-, c', F, hc', hF, -, -⟩ := D.submersion _ hx₀
  rw [← hTx] at hF
  have hmem : T x.toAmbient ∈ Total.toAmbient '' D.M := hTx ▸ ⟨_, hx₀, rfl⟩
  have hcomap := tangentSpace_preimage_of_transverse hT hmem hF (by
    rw [hdT]
    simp)
  set V := W ∩ T ⁻¹' W
  have hV : IsOpen V := hW.inter (hW.preimage hTc)
  have hxV : x.toAmbient ∈ V :=
    ⟨(hWI x).2 (D.subset_box x hx), show T x.toAmbient ∈ W by
      rw [hTx]; exact (hWI _).2 (hD.time_mem _)⟩
  have hδ : ∀ i : Fin d, (i : ℕ) < c → (τ - x.2.1) i = 0 := fun i hi => by
    simp [hD.early x hx i hi, hD.time_early i hi]
  have hMV : T ⁻¹' (Total.toAmbient '' D.M) ∩ V = Total.toAmbient '' D.M ∩ V := by
    ext p
    refine and_congr_left fun hp => ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyp⟩
      have h1 : y.1 = p.1 := by simpa [hTdef, hδdef, Total.toAmbient] using congrArg Prod.fst hyp
      have h2 : y.2.1 = p.2.1 + (τ - x.2.1) := by
        simpa [hTdef, hδdef, Total.toAmbient] using congrArg (fun q => q.2.1) hyp
      have h3 : y.2.2.1 = p.2.2 := by
        simpa [hTdef, hδdef, Total.toAmbient] using congrArg (fun q => q.2.2) hyp
      have hp' : p = Total.toAmbient ((y.1, p.2.1, y.2.2) : Total r d 0) := by
        simp [Total.toAmbient, h1, h3]
      refine ⟨_, hD.translate y hy p.2.1 (fun i hi => ?_) ((hWI _).1 (hp' ▸ hp.1)), hp'.symm⟩
      have h := congrFun h2 i
      rw [hD.early y hy i hi, Pi.add_apply, hδ i hi, add_zero] at h
      exact h.symm
    · rintro ⟨y, hy, rfl⟩
      have hp' : T y.toAmbient =
          Total.toAmbient ((y.1, y.2.1 + (τ - x.2.1), y.2.2) : Total r d 0) := by
        simp [hTdef, hδdef, Total.toAmbient]
      refine ⟨(y.1, y.2.1 + (τ - x.2.1), y.2.2),
        hD.translate y hy _ (fun i hi => ?_)
          ((hWI (y.1, y.2.1 + (τ - x.2.1), y.2.2)).1 ?_), hp'.symm⟩
      · rw [Pi.add_apply, hD.early y hy i hi, hδ i hi, add_zero]
      · exact hp' ▸ (hp.2 : T y.toAmbient ∈ W)
  have heq : tangentSpace (Total.toAmbient '' D.M) x.toAmbient =
      tangentSpace (Total.toAmbient '' D.M) (T x.toAmbient) := by
    rw [← tangentSpace_inter_of_isOpen hV hxV, ← hMV, tangentSpace_inter_of_isOpen hV hxV,
      hcomap, hdT]
    exact Submodule.comap_id _
  unfold verticalSpace
  rw [heq, hTx]

/-- At a point of the slice a local equation of the cylinder, composed with the map of ambient
spaces, is a local equation of the slice, of the size of a manifold of dimension `e`. -/
theorem exists_sliceEquation (hdm : c + (m + 1) = d) {y : Total (r + c) 0 0}
    (hy : y ∈ hD.sliceSet) :
    ∃ (c' : ℕ) (F : Ambient r d 0 → Fin c' → ℝ),
      c' + (e + 0) = Module.finrank ℝ (Ambient (r + c) 0 0) ∧
      IsLocalEquation (Total.toAmbient '' D.M) (unslicePoint τ y).toAmbient F ∧
      sliceMap c τ y.toAmbient = (unslicePoint τ y).toAmbient ∧
      IsLocalEquation (Total.toAmbient '' hD.sliceSet) y.toAmbient (F ∘ sliceMap c τ) ∧
      (∀ p, fderiv ℝ F (unslicePoint τ y).toAmbient p = 0 → p.2.2 ∈ simplexDirection 0) ∧
      ∀ p, fderiv ℝ (F ∘ sliceMap c τ) y.toAmbient p =
        fderiv ℝ F (unslicePoint τ y).toAmbient (sliceLinear r c d p) := by
  obtain ⟨hy0, hyM⟩ := hy
  obtain ⟨j, hj1, hj2⟩ := hD.time_cut y.2.2
  obtain ⟨-, c', F, hc', hF, hmaps, hT⟩ := D.cut_submersive ⟨c, hD.lt⟩ j _ hyM hj1 hj2
  have hbase : sliceMap c τ y.toAmbient = (unslicePoint τ y).toAmbient := by
    have h0 : earlyTimes r c d y.1 = 0 := by
      rw [← append_castAdd y.1 hy0]
      exact earlyTimes_append_zero _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact add_zero _
    · show earlyTimes r c d y.1 + τ = τ
      rw [h0, zero_add]
    · exact add_zero _
  have hd : ∀ p, fderiv ℝ (F ∘ sliceMap c τ) y.toAmbient p =
      fderiv ℝ F (unslicePoint τ y).toAmbient (sliceLinear r c d p) := fun p => by
    rw [fderiv_comp y.toAmbient (hF.1.differentiable (by simp) _)
      ((contDiff_sliceMap c τ).differentiable (by simp) _), fderiv_sliceMap, hbase]
    rfl
  refine ⟨c', F, ?_, hF, hbase, ?_, fun p hp => (hmaps p hp).2, hd⟩
  · simp only [Module.finrank_prod, Module.finrank_fin_fun] at hc' ⊢
    have := hD.lt
    omega
  · rw [hD.image_sliceSet]
    rw [← hbase] at hF
    refine hF.comp_contDiff (contDiff_sliceMap c τ) fun z => ?_
    rw [hbase] at hF
    obtain ⟨p, hp⟩ := hF.2.1 z
    obtain ⟨q, hq, hqp⟩ := hT (fun i => p.2.1 i.1, 0) ⟨trivial, Submodule.zero_mem _⟩
    have hq1 : (fun i : {i : Fin d // (⟨c, hD.lt⟩ : Fin d) ≤ i} => q.2.1 i.1) =
        fun i => p.2.1 i.1 := congrArg Prod.fst hqp
    refine ⟨(Fin.append (p.1 - q.1) (fun i : Fin c => (p.2.1 - q.2.1) ⟨i, lt_trans i.2 hD.lt⟩),
      0, p.2.2 - q.2.2), ?_⟩
    rw [hbase, fderiv_sliceMap]
    have hsl : sliceLinear r c d
        (Fin.append (p.1 - q.1) (fun i : Fin c => (p.2.1 - q.2.1) ⟨i, lt_trans i.2 hD.lt⟩),
          0, p.2.2 - q.2.2) = p - q := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · funext a
        simp [sliceLinear]
      · funext i
        show (if h : (i : ℕ) < c then Fin.append (p.1 - q.1)
          (fun i : Fin c => (p.2.1 - q.2.1) ⟨i, lt_trans i.2 hD.lt⟩) (Fin.natAdd r ⟨i, h⟩)
          else 0) = p.2.1 i - q.2.1 i
        split_ifs with hi
        · exact Fin.append_right _ _ _
        · have := congrFun hq1 ⟨i, show c ≤ (i : ℕ) by omega⟩
          simp [this]
    rw [hsl, map_sub, hq, sub_zero]
    exact hp

/-- The slice of a cylinder: a compact manifold without boundary, of the dimension of the cylinder
less the number of the later directions. -/
def slice (hdm : c + (m + 1) = d) : PBordSimplex (r + c) e 0 ![] 0 where
  I := fun i => i.elim0
  M := hD.sliceSet
  subset_box _ _ := fun i => i.elim0
  isBounded := (hD.isCompact_sliceSet.image continuous_fst).isBounded
  isClosed x hx _ := hD.isCompact_sliceSet.isClosed.closure_subset hx
  proper K _ hK := hD.isCompact_sliceSet.inter_right (hK.isClosed.preimage continuous_snd)
  submersion y hy := by
    obtain ⟨c', F, hc, hF, -, hG, hmaps, hd⟩ := hD.exists_sliceEquation hdm hy
    refine ⟨⟨y, hy, rfl⟩, c', _, hc, hG, fun p hp => ?_, fun w hw => ?_⟩
    · rw [hd] at hp
      exact hmaps _ hp
    · refine ⟨0, map_zero _, ?_⟩
      have hw0 : w 0 = 0 := by simpa [simplexDirection] using hw
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact hw0.symm
  cut_submersive i := i.elim0

/-- The tangent spaces of a slice are the preimages of those of the cylinder. -/
theorem mem_verticalSpace_slice_iff (hdm : c + (m + 1) = d) {y : Total (r + c) 0 0}
    (hy : y ∈ hD.sliceSet)
    (v : (Fin (r + c) → ℝ) × (Fin 0 → ℝ)) :
    v ∈ verticalSpace (hD.slice hdm).M y ↔
      ((fun a => v.1 (Fin.castAdd c a)), earlyTimes r c d v.1) ∈
        verticalSpace D.M (unslicePoint τ y) := by
  obtain ⟨c', F, hc, hF, -, hG, hmaps, hd⟩ := hD.exists_sliceEquation hdm hy
  have h1 := tangentSpace_eq_ker hG ⟨y, hy, rfl⟩
  have h2 := tangentSpace_eq_ker hF ⟨_, hy.2, rfl⟩
  simp only [verticalSpace, Submodule.mem_comap, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq,
    LinearMap.inl_apply]
  rw [show (hD.slice hdm).M = hD.sliceSet from rfl, h1, h2]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hd]
  rfl

/-- The tangent vectors of a slice are extensions by zero. -/
theorem verticalSpace_slice_natAdd (hdm : c + (m + 1) = d) {y : Total (r + c) 0 0}
    (hy : y ∈ hD.sliceSet)
    {v : (Fin (r + c) → ℝ) × (Fin 0 → ℝ)} (hv : v ∈ verticalSpace (hD.slice hdm).M y) (i : Fin c) :
    v.1 (Fin.natAdd r i) = 0 := by
  have h := hD.verticalSpace_early hy.2 ((hD.mem_verticalSpace_slice_iff hdm hy v).1 hv)
    (i := ⟨i, lt_trans i.2 hD.lt⟩) i.2
  change (if h : (i : ℕ) < c then v.1 (Fin.natAdd r ⟨i, h⟩) else (0 : ℝ)) = 0 at h
  rw [dif_pos i.2] at h
  exact h

/-- A vector is vertical on a cylinder exactly when it has no time component before `c` and its
component in `ℝ^r` is tangent to the slice. -/
theorem mem_verticalSpace_iff (hdm : c + (m + 1) = d) {x : Total r d 0} (hx : x ∈ D.M)
    (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace D.M x ↔ (∀ i : Fin d, (i : ℕ) < c → v.2 i = 0) ∧
      ((Fin.append v.1 0, 0) : (Fin (r + c) → ℝ) × (Fin 0 → ℝ)) ∈
        verticalSpace (hD.slice hdm).M (slicePoint c x) := by
  have hy := hD.slicePoint_mem hx
  have hun : unslicePoint τ (slicePoint c x) = (x.1, τ, x.2.2) := by
    simp [unslicePoint, slicePoint]
  rw [hD.mem_verticalSpace_slice_iff hdm hy, hun, hD.verticalSpace_time hx, earlyTimes_append_zero]
  simp only [Fin.append_left]
  constructor
  · intro hv
    have he := fun i hi => hD.verticalSpace_early hx hv (i := i) hi
    refine ⟨he, ?_⟩
    have := Submodule.sub_mem _ hv (hD.time_vector_mem hx he)
    simpa [Prod.sub_def] using this
  · rintro ⟨he, hv⟩
    have := Submodule.add_mem _ hv (hD.time_vector_mem hx he)
    simpa using this

end IsCylinder

/-- A family symmetric in some coordinates is invariant under every change of their signs. -/
theorem IsSymmetric.flip_mem {l h : ℕ} {M : Set (Total r d l)} (hM : IsSymmetric M h)
    (S : Finset (Fin r)) (hS : ∀ p ∈ S, (p : ℕ) < h) {x : Total r d l} (hx : x ∈ M) :
    ((fun p => if p ∈ S then -(x.1 p) else x.1 p), x.2) ∈ M := by
  induction S using Finset.induction_on with
  | empty => simpa using hx
  | insert a S ha ih =>
    have h1 := hM _ (ih fun p hp => hS p (Finset.mem_insert_of_mem hp)) a
      (hS a (Finset.mem_insert_self a S))
    convert h1 using 2
    funext p
    by_cases hp : p = a
    · subst hp
      simp [ha]
    · simp [hp]

/-- The double of a cylindrical graph is a cylinder, as it is the union of the reflections of the
graph's points. -/
theorem isCylinder_of_isFramedPart {n h : ℕ} {X F : Type} {E : X → Type}
    [NormedAddCommGroup F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] {D : PBordSimplex r n d k 0} (hsym : IsSymmetric D.M h)
    {G : Set (GraphInf F E d 0)} (hG : IsFramedPart D h G)
    (hearly : ∀ z ∈ G, ∀ i : Fin d, (i : ℕ) < c → z.1.1.2.1 i = 1 / 2)
    (hinv : ∀ z ∈ G, ∀ t : Fin d → ℝ, (∀ i : Fin d, (i : ℕ) < c → t i = 1 / 2) →
      (t, z.1.1.2.2) ∈ boxFamily D.I → (((z.1.1.1, t, z.1.1.2.2), z.1.2), z.2) ∈ G)
    {τ : Fin d → ℝ} (hτ : ∀ i : Fin d, (i : ℕ) < c → τ i = 1 / 2)
    (hτI : ∀ s, (τ, s) ∈ boxFamily D.I) (hlt : c < d)
    (hcut : ∀ s, ∃ j, (D.I ⟨c, hlt⟩).a j s ≤ τ ⟨c, hlt⟩ ∧ τ ⟨c, hlt⟩ ≤ (D.I ⟨c, hlt⟩).b j s) :
    IsCylinder D c τ := by
  classical
  obtain ⟨Φ, -, -, rfl⟩ := hG
  let S : Total r d 0 → Finset (Fin r) := fun x =>
    Finset.univ.filter fun p : Fin r => (p : ℕ) < h ∧ x.1 p < 0
  have hmemS : ∀ x p, p ∈ S x ↔ (p : ℕ) < h ∧ x.1 p < 0 := fun x p => by simp [S]
  have key : ∀ x ∈ D.M, ∃ q : orthantBundle D.M h,
      q.1.1 = ((fun p => if p ∈ S x then -(x.1 p) else x.1 p), x.2) := fun x hx =>
    ⟨⟨(((fun p => if p ∈ S x then -(x.1 p) else x.1 p), x.2), 0),
      ⟨hsym.flip_mem (S x) (fun p hp => ((hmemS x p).1 hp).1) hx, Submodule.zero_mem _⟩,
      fun p hp => by
        show (0 : ℝ) ≤ if p ∈ S x then -(x.1 p) else x.1 p
        split_ifs with hpS
        · exact neg_nonneg.2 ((hmemS x p).1 hpS).2.le
        · exact not_lt.1 fun hn => hpS ((hmemS x p).2 ⟨hp, hn⟩)⟩, rfl⟩
  refine ⟨fun x hx i hi => ?_, fun x hx t ht hbox => ?_, hτ, hτI, hlt, hcut⟩
  · obtain ⟨q, hq⟩ := key x hx
    have := hearly _ ⟨q, rfl⟩ i hi
    simpa [Total.toInf, hq] using this
  · obtain ⟨q, hq⟩ := key x hx
    obtain ⟨q', hq'⟩ := hinv _ ⟨q, rfl⟩ t ht (by simpa [Total.toInf, hq] using hbox)
    have h1 : q'.1.1.toInf =
        Total.toInf ((q.1.1.1, t, q.1.1.2.2) : Total r d 0) := congrArg (fun z => z.1.1) hq'
    have h2 : ((q.1.1.1, t, q.1.1.2.2) : Total r d 0) ∈ D.M := Total.toInf_injective h1 ▸ q'.2.1.1
    have h3 := hsym.flip_mem (S x) (fun p hp => ((hmemS x p).1 hp).1) h2
    convert h3 using 1
    refine Prod.ext ?_ ?_
    · funext p
      by_cases hp : p ∈ S x <;> simp [hq, hp]
    · simp [hq]

namespace IsCylinder

variable (hD : IsCylinder D c τ)
include hD

/-- The tangent space of a slice and a frame vector make up the vertical space of the cylinder. -/
def sliceEquiv (hdm : c + (m + 1) = d) {y : Total (r + c) 0 0} (hy : y ∈ hD.sliceSet) :
    (verticalSpace (hD.slice hdm).M y × EuclideanSpace ℝ (Fin (m + 1))) ≃ₗ[ℝ]
      verticalSpace D.M (unslicePoint τ y) where
  toFun w := ⟨((fun a => w.1.1.1 (Fin.castAdd c a)), slots c w.2), by
    have h0 : earlyTimes r c d w.1.1.1 = 0 := by
      rw [← append_castAdd w.1.1.1 (hD.verticalSpace_slice_natAdd hdm hy w.1.2)]
      exact earlyTimes_append_zero _
    have h1 := (hD.mem_verticalSpace_slice_iff hdm hy w.1.1).1 w.1.2
    rw [h0] at h1
    have h2 := hD.time_vector_mem hy.2 (w := slots c w.2) fun i hi => slots_apply_lt _ hi
    simpa using Submodule.add_mem _ h1 h2⟩
  invFun v := (⟨(Fin.append v.1.1 0, 0), by
    have he := fun i hi => hD.verticalSpace_early hy.2 v.2 (i := i) hi
    have h2 := Submodule.sub_mem _ v.2 (hD.time_vector_mem hy.2 he)
    rw [hD.mem_verticalSpace_slice_iff hdm hy, earlyTimes_append_zero]
    simpa [Prod.sub_def] using h2⟩, unslots hdm v.1.2)
  map_add' v w := Subtype.ext (Prod.ext rfl (slots_add _ _))
  map_smul' a w := Subtype.ext (Prod.ext rfl (slots_smul _ _))
  left_inv w := by
    refine Prod.ext (Subtype.ext (Prod.ext ?_ (Subsingleton.elim _ _))) (unslots_slots hdm _)
    exact append_castAdd _ (hD.verticalSpace_slice_natAdd hdm hy w.1.2)
  right_inv v := by
    refine Subtype.ext (Prod.ext ?_ (slots_unslots hdm _ fun i hi =>
      hD.verticalSpace_early hy.2 v.2 hi))
    funext a
    exact Fin.append_left _ _ a

/-- The slice of a symmetric cylinder is symmetric. -/
theorem isSymmetric_slice (hdm : c + (m + 1) = d) {h : ℕ} (hsym : IsSymmetric D.M h) :
    IsSymmetric (hD.slice hdm).M h := by
  rintro y ⟨hy0, hyM⟩ p hp
  induction p using Fin.addCases with
  | right b =>
    have hupd : Function.update y.1 (Fin.natAdd r b) (-(y.1 (Fin.natAdd r b))) = y.1 := by
      rw [hy0 b, neg_zero, ← hy0 b, Function.update_eq_self]
    rw [hupd]
    exact ⟨hy0, hyM⟩
  | left a =>
    have hne : ∀ b : Fin c, Fin.natAdd r b ≠ Fin.castAdd c a := fun b hb => by
      have := congrArg Fin.val hb
      simp at this
      omega
    refine ⟨fun b => ?_, ?_⟩
    · show Function.update y.1 _ _ (Fin.natAdd r b) = 0
      rw [Function.update_of_ne (hne b), hy0 b]
    · have := hsym _ hyM a (by simpa using hp)
      refine (?_ : _ ∈ D.M)
      convert this using 1
      refine Prod.ext ?_ rfl
      funext a'
      show Function.update y.1 (Fin.castAdd c a) (-(y.1 (Fin.castAdd c a))) (Fin.castAdd c a') =
        Function.update (unslicePoint τ y).1 a (-((unslicePoint τ y).1 a)) a'
      by_cases ha : a' = a
      · subst ha
        simp [unslicePoint]
      · rw [Function.update_of_ne (fun he => ha (Fin.castAdd_inj.1 he)),
          Function.update_of_ne ha]
        rfl

variable {X F : Type} {E : X → Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- The framed slice of a cylinder: a closed double with a framed orthant whose cylinder is the
graph of the framing. -/
theorem exists_linkPiece (hdm : c + (m + 1) = d) {h : ℕ} (hsym : IsSymmetric D.M h)
    {G : Set (GraphInf F E d 0)} (hG : IsFramedPart D h G)
    (hinv : ∀ z ∈ G, ∀ t : Fin d → ℝ, (∀ i : Fin d, (i : ℕ) < c → t i = 1 / 2) →
      (t, z.1.1.2.2) ∈ boxFamily D.I → (((z.1.1.1, t, z.1.1.2.2), z.1.2), z.2) ∈ G) :
    ∃ P : LinkPiece F E (r + c) h e m, G = P.graph c ∩
      {z | (∀ i : Fin d, (i : ℕ) < c → z.1.1.2.1 i = 1 / 2) ∧ z.1.1.2 ∈ boxFamily D.I} := by
  obtain ⟨Φ, hΦc, hΦ, rfl⟩ := hG
  let lift : orthantBundle (hD.slice hdm).M h → EuclideanSpace ℝ (Fin (m + 1)) →
      orthantBundle D.M h := fun q u =>
    ⟨(unslicePoint τ q.1.1, ((fun a => q.1.2.1 (Fin.castAdd c a)), slots c u)),
      ⟨q.2.1.1.2, (hD.sliceEquiv hdm q.2.1.1 (⟨q.1.2, q.2.1.2⟩, u)).2⟩,
      fun p hp => q.2.2 (Fin.castAdd c p) (by simpa using hp)⟩
  have hlift : Continuous fun q : orthantBundle (hD.slice hdm).M h ×
      EuclideanSpace ℝ (Fin (m + 1)) => lift q.1 q.2 := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
    · refine Continuous.prodMk (continuous_pi fun a => ?_) (continuous_const.prodMk ?_)
      · exact (continuous_apply _).comp (continuous_fst.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_fst)))
      · exact continuous_snd.comp (continuous_snd.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_fst)))
    · exact continuous_pi fun a => (continuous_apply _).comp (continuous_fst.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
    · exact continuous_slots.comp continuous_snd
  have hequiv : ∀ y ∈ (hD.slice hdm).M, (∀ p : Fin (r + c), (p : ℕ) < h → 0 ≤ y.1 p) →
      ∃ (a : X) (f : (verticalSpace (hD.slice hdm).M y × EuclideanSpace ℝ (Fin (m + 1))) ≃ₗ[ℝ]
        E a), ∀ q : orthantBundle (hD.slice hdm).M h, ∀ hq : q.1.1 = y, ∀ u,
        Φ (lift q u) = ⟨a, f (⟨q.1.2, hq ▸ q.2.1.2⟩, u)⟩ := by
    intro y hy hpos
    obtain ⟨a, f, hf⟩ := hΦ _ hy.2 fun p hp => hpos (Fin.castAdd c p) (by simpa using hp)
    refine ⟨a, (hD.sliceEquiv hdm hy).trans f, ?_⟩
    rintro ⟨⟨y', v⟩, hq'⟩ hy' u
    obtain rfl : y' = y := hy'
    exact hf (lift ⟨(y', v), hq'⟩ u) rfl
  refine ⟨⟨hD.slice hdm, hD.isCompact_sliceSet, hD.isSymmetric_slice hdm hsym,
    fun q u => Φ (lift q u), hΦc.comp hlift, hequiv⟩, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    have hx : q.1.1 ∈ D.M := q.2.1.1
    have he := fun i hi => hD.early q.1.1 hx i hi
    refine ⟨?_, he, D.subset_box _ hx⟩
    have hv := (hD.mem_verticalSpace_iff hdm hx q.1.2).1 q.2.1.2
    obtain ⟨q', hq'⟩ := hinv _ ⟨q, rfl⟩ τ hD.time_early (hD.time_mem _)
    let p : orthantBundle (hD.slice hdm).M h :=
      ⟨(slicePoint c q.1.1, (Fin.append q.1.2.1 0, 0)), ⟨hD.slicePoint_mem hx, hv.2⟩, fun i hi => by
        induction i using Fin.addCases with
        | left a => simpa [slicePoint] using q.2.2 a (by simpa using hi)
        | right b => simp [slicePoint]⟩
    have hv2 : slots c (unslots hdm q.1.2.2) = q.1.2.2 := slots_unslots hdm _ hv.1
    have hlq : lift p (unslots hdm q.1.2.2) = q' := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · refine Total.toInf_injective ?_
        have h1 := congrArg (fun z => z.1.1) hq'
        simp only at h1
        rw [h1]
        simp [lift, p, unslicePoint, slicePoint, Total.toInf]
      · have h1 : (extendZero r q'.1.2.1, q'.1.2.2) = (extendZero r q.1.2.1, q.1.2.2) :=
          congrArg (fun z => z.1.2) hq'
        refine Prod.ext ?_ ?_
        · refine extendZero_injective r ?_
          rw [(Prod.mk.inj h1).1]
          simp [lift, p]
        · rw [(Prod.mk.inj h1).2]
          exact hv2
    have h0 : ∀ (a : Fin r → ℝ), extendZero r a = extendZero (r + c) (Fin.append a 0) :=
      fun a => (congrArg (extendZero r) (funext fun i => (Fin.append_left a 0 i).symm)).trans
        (extendZero_castAdd fun i => Fin.append_right a 0 i)
    exact ⟨p, unslots hdm q.1.2.2, h0 _, h0 _, hv2.symm,
      ((congrArg Φ hlq).trans (congrArg Prod.snd hq')).symm⟩
  · rintro ⟨⟨q, u, h1, h2, h3, h4⟩, ht, hbox⟩
    have hs : z.1.1.2.2 = q.1.1.2.2 := by
      refine Subtype.ext (funext fun i => ?_)
      have e1 : ∑ j, z.1.1.2.2.1 j = 1 := z.1.1.2.2.2
      have e2 : ∑ j, q.1.1.2.2.1 j = 1 := q.1.1.2.2.2
      rw [Fin.sum_univ_one] at e1 e2
      rw [Fin.fin_one_eq_zero i, e1, e2]
    have hG0 := hinv _ ⟨lift q u, rfl⟩ z.1.1.2.1 ht (by
      show (z.1.1.2.1, q.1.1.2.2) ∈ boxFamily D.I
      rw [← hs]
      exact hbox)
    obtain ⟨hy0, -⟩ := q.2.1.1
    have e1 := extendZero_castAdd hy0
    have e2 := extendZero_castAdd (hD.verticalSpace_slice_natAdd hdm q.2.1.1 q.2.1.2)
    convert hG0 using 1
    refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext rfl hs)) (Prod.ext ?_ ?_)) h4
    · exact h1.trans e1.symm
    · exact h2.trans e2.symm
    · exact h3

end IsCylinder

end CobordismSingularities.Collar
