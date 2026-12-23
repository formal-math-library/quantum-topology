/-
The joined system is regular.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Fibres
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.EndGerms
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinGlue

/-!
# Regularity of a joined system

The joined system of a cut system and bands is regular when the tetrahedra upstairs are smooth
with their signs, the bands are placed by local diffeomorphisms of the insides that keep the
orientation and run along the incoming collar at their bottoms, and the two sides of a face that
came apart continue one another smoothly.  In a bordism placed in a manifold all of this may be
read there.

## Main results

* `FieldTheoryResults.Orbifold.regularAt_of_placed`: smoothness with a sign, read in a placed manifold.
* `DefectTQFT.TetraSystem.isLocalDiffeomorphAt_comp_sew_of_formula`: two sides of one formula.
* `FieldTheoryResults.Orbifold.isRegular_joinSystem`: the joined system is regular.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open DefectTQFT RibbonGraphB

noncomputable section

namespace DefectTQFT.TetraSystem

/-- Two sides of a face that follow one formula through a map are sewn to it; the formula is
needed for the second side off the face only. -/
theorem isLocalDiffeomorphAt_comp_sew_of_formula {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] {A : Set M} (T : TetraSystem M A)
    (a b : Fin T.card × Fin 4) (j : M → N) {G : ℝ × ℝ × ℝ → N}
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ G 0)
    (ha : ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] (0 : ℝ × ℝ × ℝ),
      j (T.chart a.1 (inward a.2 z.1 z.2.1 z.2.2)) = G (z.1, z.2.1, -z.2.2))
    (hb : ∀ᶠ z in 𝓝[{z | 0 < z.2.2}] (0 : ℝ × ℝ × ℝ),
      j (T.chart b.1 (inward b.2 z.1 z.2.1 z.2.2)) = G z) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (j ∘ T.sew a b) 0 := by
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hG ?_
  have hneg : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, -z.2.2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hneg.eventually (eventually_nhdsWithin_iff.1 ha),
    eventually_nhdsWithin_iff.1 hb] with z hza hzb
  simp only [sew, comp_apply]
  split_ifs with h
  · rw [hza (show (0 : ℝ) ≤ -z.2.2 from neg_nonneg.2 h)]
    simp
  · exact (hzb (not_le.1 h)).symm

end DefectTQFT.TetraSystem

namespace FieldTheoryResults.Orbifold

/-- **In a placed bordism smoothness and signs are read in the manifold.** -/
theorem regularAt_of_placed {A₀ A₁ B₀ B₁ : BordismB.ClosedOrientedManifold 2}
    {W : BordismB A₀ A₁} {V : BordismB B₀ B₁} {j : W.carrier → V.carrier} (hj : Injective j)
    (hreg : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j x ∧
        W.orientation.PreservesAt V.orientation j x)
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → W.carrier}
    {p : ℝ × ℝ × ℝ} (hp : F p ∉ (𝓡∂ (2 + 1)).boundary W.carrier)
    (hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (j ∘ F) p)
    (hs : o.PreservesAt V.orientation (j ∘ F) p) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ F p ∧
      o.PreservesAt W.orientation F p := by
  obtain ⟨hjd, hjo⟩ := hreg _ hp
  have hF := Manifold.isLocalDiffeomorphAt_of_comp_left hj hjd hd
  exact ⟨hF, Manifold.Orientation.PreservesAt.of_comp_left hjo hs
    (hjd.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))⟩

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {B : Set M}
  {ι : Type} [Fintype ι] {S : ι → BordismB.ClosedOrientedManifold 2} {c : C(X, M)}
  {T : TetraSystem M B} {ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)}
  {P : ∀ i, SurfacePattern (S i)}
  {C : ∀ i, TetraSystem (BordismB.cylinder (S i)).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier)}
  {face : ∀ i, Fin (P i).card → Fin (C i).card × Fin 4}
  {A₀ A₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB A₀ A₁}
  {f : C(X, W.carrier)} {β : ∀ i, C((BordismB.cylinder (S i)).carrier, W.carrier)}
  {att : {a // cutMate T ℓ a = none} ≃ Σ i, Fin (P i).card}
  (hJ : IsAttached c T ℓ P C face f β att)

/-- A tetrahedron upstairs in the joined system. -/
theorem chart_joinSystem_inl (t : Fin T.card) (p : ℝ × ℝ × ℝ) :
    (joinSystem hJ).chart (joinIndex T C (.inl t)) p =
      f (ℓ t (SurgeryHQFT.OpenBook.Cell.simplexPoint p)) := by
  refine (SurgeryHQFT.OpenBook.Cell.chart_eq_cell _ _ _).trans ?_
  show joinCell T ℓ C f β _ _ = _
  simp [joinCell]

/-- A tetrahedron of a band in the joined system. -/
theorem chart_joinSystem_inr (i : ι) (t : Fin (C i).card) (p : ℝ × ℝ × ℝ) :
    (joinSystem hJ).chart (joinIndex T C (.inr ⟨i, t⟩)) p = β i ((C i).chart t p) := by
  refine (SurgeryHQFT.OpenBook.Cell.chart_eq_cell _ _ _).trans (Eq.trans ?_
    (congrArg (β i) (SurgeryHQFT.OpenBook.Cell.chart_eq_cell _ _ _)).symm)
  show joinCell T ℓ C f β _ _ = _
  simp [joinCell]

/-- **The joined system is regular.** -/
theorem isRegular_joinSystem
    (hbd : (⋃ i, β i '' {z | cylinderHeight (S i) z = 0}) =
      (𝓡∂ (2 + 1)).boundary W.carrier)
    (hlift : ∀ t, ∀ p ∈ DualModel.square '' unitSquare ∪
        ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (fun x => f (ℓ t (SurgeryHQFT.OpenBook.Cell.simplexPoint x))) p ∧
        (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            W.orientation (fun x => f (ℓ t (SurgeryHQFT.OpenBook.Cell.simplexPoint x))) p)
    (hglued : ∀ a b, cutMate T ℓ a = some b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        ((joinSystem hJ).sew (joinIndex T C (.inl a.1), a.2) (joinIndex T C (.inl b.1), b.2)) 0)
    (hseam : ∀ x : {a // cutMate T ℓ a = none},
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        ((joinSystem hJ).sew (joinIndex T C (.inl x.1.1), x.1.2)
          (joinIndex T C (.inr ⟨(att x).1, (face (att x).1 (att x).2).1⟩),
            (face (att x).1 (att x).2).2)) 0)
    (hC : ∀ i, (C i).IsRegular)
    (hband : ∀ i, ∀ z ∉ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (β i) z ∧
        (BordismB.cylinder (S i)).orientation.PreservesAt W.orientation (β i) z)
    (hbottom : ∀ i, ∃ e : (S i).carrier → A₀.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e ∧
      ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ z,
        β i ((BordismB.cylinder (S i)).inCollar (Manifold.halfLineMk s, z)) =
          W.inCollar (Manifold.halfLineMk s, e z)) :
    ((joinSystem hJ).map (Homeomorph.refl W.carrier) (by simpa using hbd)).IsRegular := by
  classical
  set R := (joinSystem hJ).map (Homeomorph.refl W.carrier)
    (B' := (𝓡∂ (2 + 1)).boundary W.carrier) (by simpa using hbd)
  have hchart : R.chart = (joinSystem hJ).chart :=
    funext fun t => funext ((joinSystem hJ).chart_map _ _ t)
  have hsew : R.sew = (joinSystem hJ).sew := funext fun a => funext fun b => funext
    ((joinSystem hJ).sew_map _ _ a b)
  constructor
  · intro t p hp
    rw [hchart]
    obtain ⟨t, rfl⟩ := (joinIndex T C).surjective t
    rw [show R.positive (joinIndex T C t) = joinPositive T C (joinIndex T C t) from rfl,
      joinPositive, Equiv.symm_apply_apply]
    rcases t with t | ⟨i, t⟩
    · rw [show (joinSystem hJ).chart (joinIndex T C (.inl t)) = _ from
        funext (chart_joinSystem_inl hJ t)]
      exact hlift t p hp
    · rw [show (joinSystem hJ).chart (joinIndex T C (.inr ⟨i, t⟩)) = β i ∘ (C i).chart t from
        funext (chart_joinSystem_inr hJ i t)]
      obtain ⟨hreg, hor⟩ := (hC i).chart_regular t p hp
      obtain ⟨hb, hbo⟩ := hband i _ (TetraSystem.chart_notMem_boundary (C i) t hp)
      exact ⟨IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier hreg hb,
        hbo.comp hor (hb.mdifferentiableAt (by simp)) (hreg.mdifferentiableAt (by simp))⟩
  · intro a b hab
    rw [hsew]
    obtain ⟨t, l⟩ := a
    obtain ⟨a', rfl⟩ := (joinIndex T C).surjective t
    have hab' : joinMate face att (joinIndex T C a', l) = some b := hab
    rw [joinMate, Equiv.symm_apply_apply] at hab'
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hab'
    rcases joinMateSum_cases hJ hb' with ⟨a₁, b₁, hc, e, rfl⟩ | ⟨x, e, rfl⟩ | ⟨x, rfl, e⟩ |
        ⟨i, a₁, b₁, hc, e, rfl⟩ <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    · exact hglued a₁ b₁ hc
    · exact hseam x
    · -- the reflected chart of the same seam
      have hm := R.mate_symm _ _ hab
      have hflip : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, -z.2.2)) 0 :=
        ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
          (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ))).toDiffeomorph.isLocalDiffeomorph
            (0 : ℝ × ℝ × ℝ)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier hflip
          (by convert hseam x using 2; simp)) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num)]
        with z hz
      rw [← hsew]
      exact (TetraSystem.sew_symm (T := R) hab hz)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp
        (𝓡∂ (2 + 1)) W.carrier ((hC i).sew_regular a₁ b₁ hc)
        (hband i _ (TetraSystem.sew_zero_notMem (C i) hc)).1)
        (Filter.Eventually.of_forall fun w => ?_)
      simp only [TetraSystem.sew, comp_apply]
      split <;> exact (chart_joinSystem_inr hJ i _ _).symm
  · intro a ha
    obtain ⟨t, l⟩ := a
    obtain ⟨a', rfl⟩ := (joinIndex T C).surjective t
    have ha' : joinMate face att (joinIndex T C a', l) = none := ha
    rw [joinMate, Equiv.symm_apply_apply] at ha'
    replace ha' := Option.map_eq_none_iff.1 ha'
    obtain ⟨i, t, rfl, hm, hn⟩ := (joinMateSum_eq_none_iff hJ (a', l)).1 ha'
    obtain ⟨δ, hδ, hg⟩ := (hC i).collar_regular (t, l) hm
    have hlow : ∀ q, cylinderHeight (S i) ((C i).cell t (stdSimplex.map l.succAbove q)) = 0 :=
      fun q => ((hJ.isTop i).eq_face_or (t, l) hm).elim
        (fun ⟨x, hx⟩ => absurd hx (hn x)) fun h => h q
    obtain ⟨g, hg, hge⟩ := hg.resolve_right fun ⟨g, _, hge⟩ => by
      have h0 := hlow TetraSystem.triangleCentre
      rw [← TetraSystem.chart_inward_zero (C i) (t, l), hge 0 0 0 (by simpa) (by simpa) le_rfl hδ,
        show (BordismB.cylinder (S i)).outCollar (Manifold.halfLineMk 0, g (0, 0)) =
          (BordismB.cylinder (S i)).outEnd (g (0, 0)) from rfl, ← cylinderLevel_one,
        cylinderHeight, SurfacePattern.cylinderDiffeomorph_level] at h0
      exact one_ne_zero h0
    obtain ⟨e, he, hev⟩ := hbottom i
    obtain ⟨ε, hε, hev⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    refine ⟨min δ ε, lt_min hδ hε, Or.inl ⟨e ∘ g,
      IsLocalDiffeomorphAt.comp (𝓡 2) A₀.carrier hg (he (g 0)), fun u v s hu hv h0 hs => ?_⟩⟩
    rw [hchart, chart_joinSystem_inr hJ i t, hge u v s (hu.trans_le (min_le_left _ _))
      (hv.trans_le (min_le_left _ _)) h0 (hs.trans_le (min_le_left _ _))]
    exact hev ⟨h0, hs.trans_le (min_le_right _ _)⟩ _

end FieldTheoryResults.Orbifold

end
