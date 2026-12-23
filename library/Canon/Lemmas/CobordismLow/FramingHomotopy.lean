import Canon.Lemmas.CobordismLow.AmbientDiffeo
import Canon.Lemmas.CobordismLow.AngleHomotopy
import Canon.Lemmas.CobordismLow.Reframe

/-!
# Framings of a surface up to isotopy relative to the outside of a box

Two framings of one surface which are equal over the outside of `K` differ by arrays of nonzero
determinant. They are isotopic relative to the outside of `K` if the determinant is positive and
the direction of the first row has a real lift vanishing over the outside of `K`.

## Main results

* `CobordismLow.FramedSurface.framingsIsotopic_of_isAngle`: an angle gives an isotopy.
* `CobordismLow.FramedSurface.framingsIsotopic_of_lift`: a lift gives an isotopy.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {S T : FramedSurface} {K : Set (ℝ × ℝ)}

/-- The determinant of the change of frame is continuous on the surface. -/
theorem continuousOn_det2_changeMatrix (hc : T.carrier = S.carrier) :
    ContinuousOn (fun p ↦ det2 (changeMatrix T S p)) T.carrier :=
  (show Continuous det2 by unfold det2; fun_prop).comp_continuousOn
    (contDiffOn_changeMatrix hc).continuousOn

/-- The change of frame has positive determinant on a connected part of the surface if it has so
at one of its points. -/
theorem det2_changeMatrix_pos (hc : T.carrier = S.carrier) {s : Set SurfaceSpace}
    (hs : IsPreconnected s) (hsT : s ⊆ T.carrier) {p q : SurfaceSpace} (hp : p ∈ s) (hq : q ∈ s)
    (h : 0 < det2 (changeMatrix T S q)) : 0 < det2 (changeMatrix T S p) := by
  by_contra hneg
  obtain ⟨r, hr, hr0⟩ := hs.intermediate_value hp hq ((continuousOn_det2_changeMatrix hc).mono hsT)
    ⟨not_lt.1 hneg, h.le⟩
  exact det2_changeMatrix_ne_zero hc (hsT hr) hr0

/-- A real angle of the change of frame, vanishing over the outside of `K`, gives an isotopy of
framings relative to the outside of `K`. -/
theorem framingsIsotopic_of_isAngle (hc : T.carrier = S.carrier) {ψ : SurfaceSpace → ℝ}
    (hψ : ContinuousOn ψ T.carrier) (hdet : ∀ p ∈ T.carrier, 0 < det2 (changeMatrix T S p))
    (hangle : ∀ p ∈ T.carrier, IsAngle (changeMatrix T S p) (ψ p))
    (hK : ∀ p ∈ T.carrier, heightTime p ∉ K → S.frame p = T.frame p ∧ ψ p = 0) :
    T.FramingsIsotopic K S.frame T.frame := by
  have hM := contDiffOn_changeMatrix hc
  have hψ' : ContDiffOn ℝ ∞ ψ T.carrier := contDiffOn_of_isAngle hM hψ hangle
  have hpos : ∀ p ∈ T.carrier, 0 < rowNorm (changeMatrix T S p) := fun p hp ↦
    rowNorm_pos_of_det_ne_zero (hdet p hp).ne'
  refine FramingsIsotopic.symm
    ⟨fun τ p ↦ recombine (angleHomotopy (changeMatrix T S p) (ψ p) τ) (T.frame p),
      ⟨?_, fun τ ↦ ?_, fun τ p hp ↦ ?_, fun τ p hp hpK ↦ ?_⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hMc : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ changeMatrix T S x.2)
        (univ ×ˢ T.carrier) :=
      hM.continuousOn.comp continuousOn_snd fun _ hx ↦ hx.2
    have hψc : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ ψ x.2) (univ ×ˢ T.carrier) :=
      hψ.comp continuousOn_snd fun _ hx ↦ hx.2
    have h1 : ContinuousOn
        (fun x : ℝ × SurfaceSpace ↦ angleHomotopy (changeMatrix T S x.2) (ψ x.2) x.1)
        (univ ×ˢ T.carrier) :=
      ContinuousOn.comp
        (f := fun x : ℝ × SurfaceSpace ↦ ((changeMatrix T S x.2, ψ x.2), x.1))
        (g := fun x : ((Fin 2 → Fin 2 → ℝ) × ℝ) × ℝ ↦ angleHomotopy x.1.1 x.1.2 x.2)
        continuousOn_angleHomotopy ((hMc.prodMk hψc).prodMk continuousOn_fst)
        fun x hx ↦ hpos _ hx.2
    have h2 : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ T.frame x.2) (univ ×ˢ T.carrier) :=
      T.contDiffOn_frame.continuousOn.comp continuousOn_snd fun _ hx ↦ hx.2
    refine continuousOn_pi.2 fun i ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    exact (continuousOn_pi.1 (continuousOn_pi.1 h1 i) j).smul (continuousOn_pi.1 h2 j)
  · have h1 : ContDiffOn ℝ ∞ (fun p ↦ angleHomotopy (changeMatrix T S p) (ψ p) τ) T.carrier :=
      ContDiffOn.comp (f := fun p ↦ (changeMatrix T S p, ψ p))
        (g := fun x : (Fin 2 → Fin 2 → ℝ) × ℝ ↦ angleHomotopy x.1 x.2 τ)
        (contDiffOn_angleHomotopy τ) (hM.prodMk hψ') fun p hp ↦ hpos p hp
    exact contDiffOn_recombine h1 T.contDiffOn_frame
  · exact (T.isTangentFrame p hp).recombine (angleHomotopy_det_pos (hdet p hp) _ _).ne'
  · obtain ⟨h1, h2⟩ := hK p hp hpK
    simp only [changeMatrix_eq_one2 h1.symm, h2, one2, angleHomotopy_self]
    exact recombine_one2 _
  · simp only [angleHomotopy_zero]
    exact recombine_one2 _
  · simp only [angleHomotopy_one (hangle p hp)]
    exact recombine_changeMatrix hc p

/-- The direction of the first row of the change of frame. -/
def changeDirection (hc : T.carrier = S.carrier) : C(T.carrier, Circle) :=
  ⟨fun p ↦ rowDirection (changeMatrix T S p),
    continuousOn_rowDirection.comp_continuous
      ((contDiffOn_changeMatrix hc).continuousOn.comp_continuous continuous_subtype_val
        fun p ↦ p.2)
      fun p ↦ rowNorm_pos_of_det_ne_zero (det2_changeMatrix_ne_zero hc p.2)⟩

/-- The direction of the identity is `1`. -/
theorem rowDirection_one2 : rowDirection one2 = 1 := by
  have : (⟨one2 0 0, one2 0 1⟩ : ℂ) = 1 := by
    apply Complex.ext <;> simp [one2]
  simp [rowDirection, this]

/-- A real lift of the direction that vanishes over the outside of `K` gives an isotopy of
framings relative to the outside of `K`. -/
theorem framingsIsotopic_of_lift (hc : T.carrier = S.carrier)
    (hdet : ∀ p ∈ T.carrier, 0 < det2 (changeMatrix T S p))
    (hK : ∀ p ∈ T.carrier, heightTime p ∉ K → S.frame p = T.frame p) (φ : C(T.carrier, ℝ))
    (hφ : ∀ p, Circle.exp (φ p) = changeDirection hc p)
    (hφK : ∀ p : T.carrier, heightTime p ∉ K → φ p = 0) :
    T.FramingsIsotopic K S.frame T.frame := by
  classical
  let ψ : SurfaceSpace → ℝ := fun p ↦ if hp : p ∈ T.carrier then φ ⟨p, hp⟩ else 0
  refine framingsIsotopic_of_isAngle hc (ψ := ψ) ?_ hdet (fun p hp ↦ ?_) fun p hp hpK ↦
    ⟨hK p hp hpK, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert φ.continuous using 1
    exact funext fun p ↦ dif_pos p.2
  · rw [isAngle_iff_exp_eq (rowNorm_pos_of_det_ne_zero (hdet p hp).ne'),
      show ψ p = φ ⟨p, hp⟩ from dif_pos hp]
    exact hφ ⟨p, hp⟩
  · rw [show ψ p = φ ⟨p, hp⟩ from dif_pos hp]
    exact hφK ⟨p, hp⟩ hpK

end FramedSurface

end CobordismLow
