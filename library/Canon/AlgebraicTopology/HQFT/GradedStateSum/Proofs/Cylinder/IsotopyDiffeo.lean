/-
The track of an isotopy of surface diffeomorphisms, made smooth relative to the two ends.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Cylinder.RegularRel
import Canon.Lemmas.HQFT.OrientationPreserving
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.InstantonFloer.CylinderSign
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Manifold.ModelChangeEuclidean

/-!
# Isotopic diffeomorphisms of a surface bound a diffeomorphism of the cylinder

Let `F` be a continuous family of bijections of a closed surface `M`, parametrised by `[0, 1]`,
from the identity to a diffeomorphism `φ`.  Its track `(t, m) ↦ (t, F (m, t))` is homotopic
relative to the boundary of `[0, 1] × M` to a diffeomorphism, which is the identity at the bottom
and `φ` at the top and preserves every product orientation.

The family is slowed down to rest near the two ends and extended to `ℝ × M`; there it is made
regular in finitely many balls inside `(0, 1) × M`.

* `HQFT.exists_diffeomorph_homotopicRel_isotopyTrack`.
-/

open Set Function Metric Topology Canon.Smoothing
open scoped Manifold ContDiff
open Manifold Manifold.ProdOverHalfSpace InstantonFloer

universe u

noncomputable section

namespace HQFT

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- The map of the cylinder over `M` that applies the stage at the level `t` of a family of maps
on the slice at the level `t`. -/
def isotopyTrack (F : C(M × Icc (0 : ℝ) 1, M)) :
    C(OrientedCylinder.Space 2 M, OrientedCylinder.Space 2 M) where
  toFun p := ofProd ((toProd p).1, F ((toProd p).2, (toProd p).1))
  continuous_toFun := by
    have h : Continuous (toProd : OrientedCylinder.Space 2 M → Icc (0 : ℝ) 1 × M) :=
      (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × M) _).symm.continuous
    exact (ModelChange.homeomorph _ _ _).continuous.comp
      (h.fst.prodMk (F.continuous.comp (h.snd.prodMk h.fst)))

theorem isotopyTrack_apply (F : C(M × Icc (0 : ℝ) 1, M)) (p : OrientedCylinder.Space 2 M) :
    isotopyTrack F p = ofProd ((toProd p).1, F ((toProd p).2, (toProd p).1)) :=
  rfl

namespace IsotopyTrack

/-- The linear identification of `ℝ × ℝ²` with `ℝ³`. -/
def lineEquiv : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The identification of the model of `ℝ × M` with `ℝ³`. -/
def lineModel : OpenPartialHomeomorph (ModelProd ℝ (EuclideanSpace ℝ (Fin 2)))
    (EuclideanSpace ℝ (Fin 3)) :=
  (show ModelProd ℝ (EuclideanSpace ℝ (Fin 2)) ≃ₜ EuclideanSpace ℝ (Fin 3) from
    lineEquiv.toHomeomorph).toOpenPartialHomeomorph

theorem chartAt_mem_source_lineModel (x : ℝ × M) :
    chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin 2))) x x ∈ lineModel.source :=
  mem_univ _

/-- The line times the surface, charted over `ℝ³`. -/
abbrev Line (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] :
    Type u :=
  ModelChange lineModel (ℝ × M) chartAt_mem_source_lineModel

theorem contMDiffOn_lineModel :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ lineModel lineModel.source :=
  contMDiffOn_of_model_eq lineModel.continuousOn lineEquiv.contDiff.contDiffOn (subset_univ _)
    fun _ _ => rfl

theorem contMDiffOn_lineModel_symm :
    ContMDiffOn (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ lineModel.symm lineModel.target :=
  contMDiffOn_of_model_eq lineModel.continuousOn_symm lineEquiv.symm.contDiff.contDiffOn
    (subset_univ _) fun _ _ => rfl

variable [IsManifold (𝓡 2) ∞ M]

instance : IsManifold (𝓡 3) ∞ (Line M) :=
  ModelChange.isManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) contMDiffOn_lineModel
    contMDiffOn_lineModel_symm (ℝ × M) _

/-- The identity of `ℝ × M`, as a diffeomorphism onto `Line M`. -/
def lineDiffeo : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓡 3⟯ Line M :=
  ModelChange.diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) contMDiffOn_lineModel
    contMDiffOn_lineModel_symm (ℝ × M) _

/-- The inclusion of the cylinder in the line times the surface. -/
def toLine (p : OrientedCylinder.Space 2 M) : Line M :=
  lineDiffeo (((toProd p).1 : ℝ), (toProd p).2)

/-- The retraction of the line times the surface onto the cylinder. -/
def ofLine (w : Line M) : OrientedCylinder.Space 2 M :=
  ofProd (projIcc 0 1 zero_le_one (lineDiffeo.symm w).1, (lineDiffeo.symm w).2)

theorem contMDiff_toLine : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (toLine : _ → Line M) :=
  lineDiffeo.contMDiff.comp
    (((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd).comp
      (ProdOverHalfSpace.diffeomorph 2 (Icc (0 : ℝ) 1 × M) ∞).symm.contMDiff)

theorem continuous_ofLine : Continuous (ofLine : Line M → _) :=
  (ModelChange.homeomorph _ _ _).continuous.comp
    ((continuous_projIcc.comp (continuous_fst.comp lineDiffeo.symm.continuous)).prodMk
      (continuous_snd.comp lineDiffeo.symm.continuous))

/-- A smooth map into the line times the surface with levels in `[0, 1]` is smooth into the
cylinder. -/
theorem contMDiff_ofLine_comp {g : OrientedCylinder.Space 2 M → Line M}
    (hg : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ g)
    (h : ∀ p, (lineDiffeo.symm (g p)).1 ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ fun p => ofLine (g p) :=
  (ProdOverHalfSpace.diffeomorph 2 (Icc (0 : ℝ) 1 × M) ∞).contMDiff.comp
    ((contMDiffOn_projIcc.comp_contMDiff
      (contMDiff_fst.comp (lineDiffeo.symm.contMDiff.comp hg)) h).prodMk
        (contMDiff_snd.comp (lineDiffeo.symm.contMDiff.comp hg)))

theorem ofLine_toLine (p : OrientedCylinder.Space 2 M) : ofLine (toLine p) = p := by
  simp only [ofLine, toLine, Diffeomorph.symm_apply_apply, projIcc_val]
  rfl

theorem toLine_ofLine {w : Line M} (h : (lineDiffeo.symm w).1 ∈ Icc (0 : ℝ) 1) :
    toLine (ofLine w) = w := by
  simp only [ofLine, toLine]
  change lineDiffeo (((projIcc 0 1 zero_le_one (lineDiffeo.symm w).1 : Icc (0 : ℝ) 1) : ℝ),
    (lineDiffeo.symm w).2) = w
  rw [projIcc_of_mem _ h, Prod.mk.eta, Diffeomorph.apply_symm_apply]

/-- A diffeomorphism of the line times the surface mapping the cylinder onto itself, restricted
to the cylinder. -/
def restrict (Ψ : Line M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Line M)
    (h : ∀ w, (lineDiffeo.symm (Ψ w)).1 ∈ Icc (0 : ℝ) 1 ↔
      (lineDiffeo.symm w).1 ∈ Icc (0 : ℝ) 1) :
    OrientedCylinder.Space 2 M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ OrientedCylinder.Space 2 M where
  toFun p := ofLine (Ψ (toLine p))
  invFun p := ofLine (Ψ.symm (toLine p))
  left_inv p := by
    change ofLine (Ψ.symm (toLine (ofLine (Ψ (toLine p))))) = p
    rw [toLine_ofLine ((h _).2 (by simp [toLine])), Diffeomorph.symm_apply_apply, ofLine_toLine]
  right_inv p := by
    change ofLine (Ψ (toLine (ofLine (Ψ.symm (toLine p))))) = p
    rw [toLine_ofLine ((h _).1 (by simp [toLine])), Diffeomorph.apply_symm_apply, ofLine_toLine]
  contMDiff_toFun := contMDiff_ofLine_comp (Ψ.contMDiff.comp contMDiff_toLine)
    fun p => (h _).2 (by simp [toLine])
  contMDiff_invFun := contMDiff_ofLine_comp (Ψ.symm.contMDiff.comp contMDiff_toLine)
    fun p => (h _).1 (by simp [toLine])

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] in
/-- A continuous family of bijections of a compact space, extended to the line by slowing it
down, is a homeomorphism of the line times the space which rests near both ends. -/
theorem exists_slowed [T2Space M] [CompactSpace M] (F : C(M × Icc (0 : ℝ) 1, M))
    (hF : ∀ t, Bijective fun m => F (m, t)) :
    ∃ G : (ℝ × M) ≃ₜ (ℝ × M),
      ∀ t m, G (t, m) = (t, F (m, projIcc 0 1 zero_le_one (2 * t - 1 / 2))) := by
  let P : Icc (0 : ℝ) 1 × M → Icc (0 : ℝ) 1 × M := fun p => (p.1, F (p.2, p.1))
  have hP : Bijective P := ⟨fun a b h => Prod.ext (congrArg Prod.fst h :) <| (hF a.1).1 <| by
      have h2 : F (a.2, a.1) = F (b.2, b.1) := congrArg Prod.snd h
      rwa [show b.1 = a.1 from (congrArg Prod.fst h :).symm] at h2,
    fun ⟨s, m⟩ => let ⟨m', hm'⟩ := (hF s).2 m; ⟨(s, m'), Prod.ext rfl hm'⟩⟩
  let e : (Icc (0 : ℝ) 1 × M) ≃ₜ (Icc (0 : ℝ) 1 × M) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P hP)
      (continuous_fst.prodMk (F.continuous.comp continuous_swap))
  let σ : ℝ → Icc (0 : ℝ) 1 := fun t => projIcc 0 1 zero_le_one (2 * t - 1 / 2)
  have hσ : Continuous σ := continuous_projIcc.comp (by fun_prop)
  have he1 : ∀ q, (e.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← e.apply_symm_apply q]
    rfl
  have he2 : ∀ q, F ((e.symm q).2, q.1) = q.2 := fun q => by
    conv_rhs => rw [← e.apply_symm_apply q]
    rw [← he1 q]
    rfl
  refine ⟨{ toFun := fun q => (q.1, F (q.2, σ q.1))
            invFun := fun q => (q.1, (e.symm (σ q.1, q.2)).2)
            left_inv := fun q => Prod.ext rfl ((hF (σ q.1)).1 (he2 _))
            right_inv := fun q => Prod.ext rfl (he2 _)
            continuous_toFun := continuous_fst.prodMk
              (F.continuous.comp (continuous_snd.prodMk (hσ.comp continuous_fst)))
            continuous_invFun := continuous_fst.prodMk
              ((e.symm.continuous.comp ((hσ.comp continuous_fst).prodMk continuous_snd)).snd) },
    fun _ _ => rfl⟩

/-- A point of the boundary of the cylinder lies at one of the two ends. -/
theorem eq_bot_or_eq_top_of_mem_boundary {p : OrientedCylinder.Space 2 M}
    (hp : p ∈ (𝓡∂ (2 + 1)).boundary (OrientedCylinder.Space 2 M)) :
    (toProd p).1 = ⊥ ∨ (toProd p).1 = ⊤ := by
  rw [ProdOverHalfSpace.boundary_eq, ModelWithCorners.boundary_of_boundaryless_right (J := 𝓡 2),
    boundary_Icc] at hp
  obtain ⟨⟨t, m⟩, ⟨ht, -⟩, rfl⟩ := hp
  exact ht

/-- The track of a family is homotopic relative to the ends to that of the slowed family. -/
theorem homotopicRel_slowed [T2Space M] (F : C(M × Icc (0 : ℝ) 1, M))
    (f : C(OrientedCylinder.Space 2 M, OrientedCylinder.Space 2 M))
    (hf : ∀ p, f p = ofProd ((toProd p).1,
      F ((toProd p).2, projIcc 0 1 zero_le_one (2 * ((toProd p).1 : ℝ) - 1 / 2)))) :
    f.HomotopicRel (isotopyTrack F) ((𝓡∂ (2 + 1)).boundary (OrientedCylinder.Space 2 M)) := by
  have hp : Continuous (toProd : OrientedCylinder.Space 2 M → Icc (0 : ℝ) 1 × M) :=
    (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × M) _).symm.continuous
  let τ : ℝ → ℝ → Icc (0 : ℝ) 1 := fun s t =>
    projIcc 0 1 zero_le_one ((1 - s) * projIcc 0 1 zero_le_one (2 * t - 1 / 2) + s * t)
  have hτ : Continuous (uncurry τ) := by
    simp only [τ]
    fun_prop
  refine ⟨{ toFun := fun z => ofProd ((toProd z.2).1,
      F ((toProd z.2).2, τ z.1 ((toProd z.2).1 : ℝ)))
            continuous_toFun := (ModelChange.homeomorph _ _ _).continuous.comp
              ((hp.fst.comp continuous_snd).prodMk (F.continuous.comp
                ((hp.snd.comp continuous_snd).prodMk (hτ.comp
                  ((continuous_subtype_val.comp continuous_fst).prodMk
                    (continuous_subtype_val.comp (hp.fst.comp continuous_snd)))))))
            map_zero_left := fun p => by simp [τ, hf]
            map_one_left := fun p => by simp [τ, isotopyTrack_apply]
            prop' := fun s p hp => ?_ }⟩
  change ofProd ((toProd p).1, F ((toProd p).2, τ s ((toProd p).1 : ℝ))) = f p
  rw [hf]
  have hends : projIcc 0 1 zero_le_one (2 * ((toProd p).1 : ℝ) - 1 / 2) = (toProd p).1 := by
    rcases eq_bot_or_eq_top_of_mem_boundary hp with h | h <;> rw [h]
    · exact projIcc_of_le_left _ (by norm_num)
    · exact projIcc_of_right_le _ (by norm_num)
  have key : τ s ((toProd p).1 : ℝ) =
      projIcc 0 1 zero_le_one (2 * ((toProd p).1 : ℝ) - 1 / 2) := by
    simp only [τ, hends]
    rw [← add_mul, sub_add_cancel, one_mul, projIcc_val]
  rw [key]

end IsotopyTrack

open IsotopyTrack

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]

/-- The track of a family of bijections of a closed surface from the identity to a diffeomorphism
`φ` is homotopic relative to the boundary to a diffeomorphism of the cylinder which is the
identity at the bottom, `φ` at the top, and preserves every product orientation. -/
theorem exists_diffeomorph_homotopicRel_isotopyTrack (F : C(M × Icc (0 : ℝ) 1, M))
    (hF : ∀ t, Bijective fun m => F (m, t)) (hF₀ : ∀ m, F (m, ⊥) = m)
    (φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M) (hF₁ : ∀ m, F (m, ⊤) = φ m) :
    ∃ Φ : OrientedCylinder.Space 2 M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ OrientedCylinder.Space 2 M,
      (∀ m, Φ (ofProd (⊥, m)) = ofProd (⊥, m)) ∧
      (∀ m, Φ (ofProd (⊤, m)) = ofProd (⊤, φ m)) ∧
      (∀ o : ManifoldOrientation (𝓡 2) M,
        (OrientedCylinder.orientation o).IsPreserving (OrientedCylinder.orientation o) Φ) ∧
      (Φ.toHomeomorph : C(OrientedCylinder.Space 2 M, OrientedCylinder.Space 2 M)).HomotopicRel
        (isotopyTrack F) ((𝓡∂ (2 + 1)).boundary (OrientedCylinder.Space 2 M)) := by
  obtain ⟨G₀, hG₀⟩ := exists_slowed F hF
  let e := lineDiffeo (M := M)
  let G : Line M ≃ₜ Line M := (e.toHomeomorph.symm.trans G₀).trans e.toHomeomorph
  let lev : Line M → ℝ := fun w => (e.symm w).1
  have hlev : Continuous lev := continuous_fst.comp e.symm.continuous
  have hGlev : ∀ w, lev (G w) = lev w := fun w => by
    change (e.symm (e (G₀ (e.symm w)))).1 = _
    rw [e.symm_apply_apply, hG₀]
  have hlow : ∀ w, lev w ≤ 1 / 4 → G w = w := fun w hw => by
    change e (G₀ (e.symm w)) = w
    rw [hG₀, projIcc_of_le_left _ (by linarith [show (e.symm w).1 ≤ 1 / 4 from hw])]
    simp [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = ⊥ from rfl, hF₀]
  have hhigh : ∀ w, 3 / 4 ≤ lev w → G w = e ((e.symm w).1, φ (e.symm w).2) := fun w hw => by
    change e (G₀ (e.symm w)) = _
    rw [hG₀, projIcc_of_right_le _ (by linarith [show 3 / 4 ≤ (e.symm w).1 from hw])]
    simp [show (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = ⊤ from rfl, hF₁]
  let P : Set (Line M) := {w | lev w ≤ 1 / 8} ∪ {w | 7 / 8 ≤ lev w}
  let R : Set (Line M) := e '' (Icc (1 / 8 : ℝ) (7 / 8) ×ˢ univ)
  let U : Set (Line M) := lev ⁻¹' Ioo 0 1
  have hP : IsClosed P :=
    (isClosed_le hlev continuous_const).union (isClosed_le continuous_const hlev)
  have hPr : P ⊆ regularSet G := by
    rintro w (hw | hw)
    · exact ((Diffeomorph.refl (𝓡 3) (Line M) ∞).isLocalDiffeomorph w).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt hlev continuous_const).mem_nhds
          (show lev w < 1 / 4 by linarith [show lev w ≤ 1 / 8 from hw]))
          fun v hv => hlow v (le_of_lt hv))
    · let Θ : Line M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Line M :=
        (e.symm.trans ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr φ)).trans e
      exact (Θ.isLocalDiffeomorph w).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const hlev).mem_nhds
          (show 3 / 4 < lev w by linarith [show 7 / 8 ≤ lev w from hw]))
          fun v hv => hhigh v (le_of_lt hv))
  have hR : IsCompact R := (isCompact_Icc.prod isCompact_univ).image e.continuous
  have hRU : R ⊆ U := by
    rintro _ ⟨⟨t, m⟩, ⟨ht, -⟩, rfl⟩
    simp only [U, lev, mem_preimage, e.symm_apply_apply]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcov : ∀ w, w ∈ P ∪ R := fun w => by
    by_cases hw : w ∈ P
    · exact .inl hw
    · simp only [P, mem_union, mem_ofPred_eq, not_or, not_le] at hw
      exact .inr ⟨e.symm w, ⟨⟨hw.1.le, hw.2.le⟩, mem_univ _⟩, e.apply_symm_apply w⟩
  obtain ⟨Ψ, hΨP, ⟨K⟩⟩ := Manifold3.exists_diffeomorph_homotopicRel G hP hPr hR
    (isOpen_Ioo.preimage hlev) hRU hcov
  have hout : ∀ w, lev w ∉ Icc (0 : ℝ) 1 → Ψ w = G w := fun w hw =>
    hΨP ((not_and_or.1 hw).imp (fun h => show lev w ≤ 1 / 8 by linarith [not_le.1 h])
      fun h => show 7 / 8 ≤ lev w by linarith [not_le.1 h])
  have hkeep : ∀ w, lev (Ψ w) ∈ Icc (0 : ℝ) 1 ↔ lev w ∈ Icc (0 : ℝ) 1 := fun w => by
    by_cases hw : lev w ∈ Icc (0 : ℝ) 1
    · refine iff_of_true (by_contra fun h => ?_) hw
      have h' : lev (G.symm (Ψ w)) ∉ Icc (0 : ℝ) 1 := by
        rwa [← hGlev, G.apply_symm_apply]
      rw [Ψ.injective ((hout _ h').trans (G.apply_symm_apply _))] at h'
      exact h' hw
    · rw [hout w hw, hGlev]
  let Φ := restrict Ψ hkeep
  have hΦ : ∀ p, Φ p = ofLine (Ψ (toLine p)) := fun _ => rfl
  have hlevto : ∀ p : OrientedCylinder.Space 2 M, lev (toLine p) = ((toProd p).1 : ℝ) := fun p =>
    congrArg Prod.fst (e.symm_apply_apply _)
  have hΦlow : ∀ p : OrientedCylinder.Space 2 M, ((toProd p).1 : ℝ) ≤ 1 / 8 → Φ p = p :=
    fun p hp => by
      rw [hΦ, hΨP (.inl (show lev (toLine p) ≤ 1 / 8 by rwa [hlevto])),
        hlow _ (by rw [hlevto]; linarith), ofLine_toLine]
  refine ⟨Φ, fun m => hΦlow _ (by simp), fun m => ?_, fun o q => ?_, ?_⟩
  · rw [hΦ, hΨP (.inr (show 7 / 8 ≤ lev (toLine _) by rw [hlevto]; norm_num)),
      hhigh _ (by rw [hlevto]; norm_num)]
    simp [ofLine, toLine, e]
    rfl
  · let S := range fun t : Icc (0 : ℝ) 1 => (ofProd (t, (toProd q).2) : OrientedCylinder.Space 2 M)
    have hS : IsPreconnected S := isPreconnected_range
      ((ModelChange.homeomorph _ _ _).continuous.comp (continuous_id.prodMk continuous_const))
    refine (ManifoldOrientation.preservesAt_toOrientation_iff _ _ q).1
      (Manifold.Orientation.PreservesAt.of_isPreconnected (x₀ := ofProd (⊥, (toProd q).2)) hS
        (fun x _ => (Φ.contMDiff x).of_le (by exact_mod_cast le_top))
        (fun x _ => (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective)
        ⟨⊥, rfl⟩ ((ManifoldOrientation.preservesAt_toOrientation_iff _ _ _).2 ?_)
        ⟨(toProd q).1, rfl⟩)
    have hev : (Φ : _ → OrientedCylinder.Space 2 M) =ᶠ[𝓝 (ofProd (⊥, (toProd q).2))] id :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp
        (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × M) _).symm.continuous))
          continuous_const).mem_nhds (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 / 8 by simp))
        fun p hp => hΦlow p (le_of_lt hp)
    have h1 := hΦlow (ofProd (⊥, (toProd q).2)) (by simp)
    have h2 : (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ (ofProd (⊥, (toProd q).2))) = ContinuousLinearMap.id ℝ _ := by
      change mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ (ofProd (⊥, (toProd q).2)) = _
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    rw [h1, h2, Units.val_mul, Int.cast_mul,
      ManifoldOrientation.coe_sign_mul_self, one_mul]
    simp
  · let f : C(OrientedCylinder.Space 2 M, OrientedCylinder.Space 2 M) :=
      ⟨fun p => ofLine (G (toLine p)),
        continuous_ofLine.comp (G.continuous.comp contMDiff_toLine.continuous)⟩
    have hfF := homotopicRel_slowed F f fun p => by
      change ofProd (_, _) = _
      simp [G, e, toLine, hG₀]
    refine ContinuousMap.HomotopicRel.trans (g := f) ⟨?_⟩ hfF
    exact
      { toFun := fun z => ofLine (K (z.1, toLine z.2))
        continuous_toFun := continuous_ofLine.comp (K.continuous.comp
          (continuous_fst.prodMk (contMDiff_toLine.continuous.comp continuous_snd)))
        map_zero_left := fun p => congrArg ofLine (K.map_zero_left (toLine p))
        map_one_left := fun p => congrArg ofLine (K.map_one_left (toLine p))
        prop' := fun s p hp => congrArg ofLine (K.prop' s _ (by
          rcases eq_bot_or_eq_top_of_mem_boundary hp with h | h <;>
            simp [hlevto, h])) }

end HQFT
