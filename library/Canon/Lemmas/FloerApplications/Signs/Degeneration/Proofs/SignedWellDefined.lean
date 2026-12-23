/-
Lemmas only: the signed count of full pairs is the same at all realisations of two systems.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedBiholomorphism
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedDeformation
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.WellDefined

/-!
# The signed count of two systems is well defined

An orientation preserving diffeomorphism is the end of a deformation of the complex structure, so
diagrams with one basepoint whose circles correspond under such a map have one signed count of
full pairs at corresponding generators, for any data, regular paths and systems of orientations.
Two realisations of one pair of cut systems differ by such a map, so they have one signed count.

## Main results

* `FarFloer.Signs.Degeneration.signedFull_eq_of_diffeomorph`: diffeomorphisms.
* `FarFloer.Signs.Degeneration.signedFull_eq_of_realisations`: all realisations agree.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Canon HeegaardFloer HeegaardFloer.ModuliTransport
open FloerAnalysis FloerAnalysis.MinusParity

noncomputable section

namespace FarFloer.Signs.Degeneration

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Orientation preserving diffeomorphisms keep the signed count.** -/
theorem signedFull_eq_of_diffeomorph {D D' : PointedDiagram} (hk : D.k = 1) (hk' : D'.k = 1)
    (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hh : IsOrientationPreservingOn h univ)
    (hl : range (fun i => range (h ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (h ∘ D.upper i)) = range (range ∘ D'.upper))
    (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) (A' : AnalyticData D')
    {J' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)}
    (hJ' : A'.IsPath J') (hr' : D'.IsMinusRegular 3 J') (hd : D'.d = D.d)
    (x : D.Generator) (x' : D'.Generator)
    (hx : ∀ p : Fin D.d → D.Surface, SymmetricProductSpace.mk p = x.1 →
      SymmetricProductSpace.mk (h ∘ p ∘ Fin.cast hd) = x'.1)
    (s : TamedSystem D.lower D.upper) (s' : TamedSystem D'.lower D'.upper) :
    signedFull D'.lower D'.upper s' J' x' = signedFull D.lower D.upper s J x := by
  classical
  have hm : (0 : ℕ) < D.k := by omega
  have hU : curveUnion (range ∘ D'.lower) = h '' curveUnion (range ∘ D.lower) ∧
      curveUnion (range ∘ D'.upper) = h '' curveUnion (range ∘ D.upper) :=
    ⟨Transport.circleSet_eq_image hl, Transport.circleSet_eq_image hu⟩
  have hq : h (D.w ⟨0, hm⟩) ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper) := by
    rw [offCurves, hU.1, hU.2, ← image_union, mem_compl_iff,
      (show Injective (⇑h) from h.injective).mem_set_image]
    exact D.w_notMem _
  set E := D'.atPoint hk' hq
  have he : D.IsPointedDiffeomorphism E h := by
    refine ⟨hh, hl, hu, ?_⟩
    have h0 : ∀ m : Fin D.k, m = ⟨0, hm⟩ := fun m => Fin.ext (by omega)
    ext z
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨⟨0, by show 0 < D'.k; omega⟩, by rw [h0 m]⟩
    · rintro ⟨_, rfl⟩
      exact mem_image_of_mem h (mem_range_self _)
  obtain ⟨B⟩ := Diag.nonempty_analyticData E
  obtain ⟨L, hL, -⟩ := B.toNearlySymmetricData.exists_of_holdsForGenericPath
    (E.holdsForGenericPath_isMinusRegular hk' B) (E.holdsForGenericPath_isMinusRegular hk' B)
  rw [signedFull_eq_of_atPoint hk' A' B s' hJ' hr' hL.1 hL.2 x']
  set F := Beltrami.Deformation.ofDiffeomorph h hh with hF
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, -⟩ := F.exists_biholomorph_diagramAt_zero
    (show F.weight 0 = 0 from Real.smoothTransition.zero)
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, -⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one
    (D₁ := E) h he
    (show (Beltrami.Deformation.ofDiffeomorph h he.1).weight 1 = 1 from Real.smoothTransition.one)
  have hgood : ∀ t, ∃ M, (F.dataAt A t).IsPath M ∧ (F.diagramAt t).IsMinusRegular 3 M := fun t =>
    let g := (F.diagramAt t).holdsForGenericPath_isMinusRegular hk (F.dataAt A t)
    let ⟨M, hM, _⟩ := (F.dataAt A t).toNearlySymmetricData.exists_of_holdsForGenericPath g g
    ⟨M, hM⟩
  obtain ⟨M₀, hM₀, hM₀r⟩ := hgood 0
  obtain ⟨M₁, hM₁, hM₁r⟩ := hgood 1
  have hbase : ∀ (t : ℝ) (p : Fin D.d → (F.diagramAt t).Surface),
      SymmetricProductSpace.mk p = (F.generatorAt t x).1 →
      SymmetricProductSpace.mk (fun k => F.toBase t (p k)) = x.1 := fun t p hp => by
    refine (SymmetricProductSpace.map_mk (F.toBase t) p).symm.trans ?_
    rw [hp]
    show SymmetricProductSpace.map (F.toBase t)
      (SymmetricProductSpace.map (F.toBase t).symm x.1) = _
    rw [SymmetricProductSpace.map_map]
    exact SymmetricProductSpace.map_id' x.1
  obtain ⟨s₀, h₀⟩ := exists_signedFull_eq_of_biholomorph (D := F.diagramAt 0) (D' := D) hk hk σ₀
    hl₀ hu₀ _ hM₀ hM₀r A hJ hr rfl (F.generatorAt 0 x) x (fun p hp => by
      rw [show (⇑σ₀ ∘ p ∘ Fin.cast rfl : Fin D.d → D.Surface) = fun k => F.toBase 0 (p k) from
        funext fun k => hσ₀ (p k)]
      exact hbase 0 p hp) s
  obtain ⟨s₁, h₁⟩ := exists_signedFull_eq_of_biholomorph (D := F.diagramAt 1) (D' := E) hk hk' σ₁
    hl₁ hu₁ _ hM₁ hM₁r B hL.1 hL.2 hd (F.generatorAt 1 x) x' (fun p hp => by
      rw [show (⇑σ₁ ∘ p ∘ Fin.cast hd : Fin D'.d → D'.Surface) =
        h ∘ (fun k => F.toBase 1 (p k)) ∘ Fin.cast hd from funext fun k => hσ₁ _]
      exact hx _ (hbase 1 p hp)) s'
  exact h₁.trans ((signedFull_eq_at F A hk _ _ hM₁ hM₁r hM₀ hM₀r s₁ s₀ x).trans h₀.symm)

/-- A realisation by a diagram has the signed count of another one carried to it. -/
theorem signedFull_eq_of_isDiagramPath {D : PointedDiagram} (hk : D.k = 1) (A : AnalyticData D)
    {J : D.target.Path D.d} (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) {n : ℕ} {C : Target}
    {a b : Fin n → Circle → C.Surface} {J' : C.Path n} (hgood : IsDiagramPath C a b J')
    (hn : n = D.d) (g : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface)
    (hg : IsOrientationPreservingOn g univ)
    (hl : range (fun i => range (g ∘ D.lower i)) = range (range ∘ a))
    (hu : range (fun i => range (g ∘ D.upper i)) = range (range ∘ b))
    (x : D.Generator) (x' : FloerAnalysis.Degeneration.Gen a b)
    (hx : ∀ p : Fin D.d → D.Surface, SymmetricProductSpace.mk p = x.1 →
      SymmetricProductSpace.mk (g ∘ p ∘ Fin.cast hn) = x'.1)
    (s : TamedSystem D.lower D.upper) (s' : TamedSystem a b) :
    signedFull a b s' J' x' = signedFull D.lower D.upper s J x := by
  cases hgood with
  | intro D' hk' A' J' hJ' hr' =>
    exact signedFull_eq_of_diffeomorph hk hk' g hg hl hu A hJ hr A' hJ' hr' hn x x' hx s s'

/-- **The signed count of two systems is well defined**: all realisations by regular paths of
diagrams with one basepoint and all systems of orientations agree. -/
theorem signedFull_eq_of_realisations {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {n : ℕ}
    (o : Canon.ManifoldOrientation (𝓡 2) F) (α β : Fin n → SimpleClosedCurve (𝓡 2) F)
    (Z : Fin n → F) (R R' : Realisation (fun C a b J => IsDiagramPath C a b J) o α β Z)
    (s : TamedSystem R.a R.b) (s' : TamedSystem R'.a R'.b) :
    signedFull R.a R.b s R.J R.x = signedFull R'.a R'.b s' R'.J R'.x := by
  obtain ⟨C, e, he, a, b, ha, hb, -, J, hgood, x, hx⟩ := R
  obtain ⟨C', e', he', a', b', ha', hb', -, J', hgood', x', hx'⟩ := R'
  cases hgood with
  | intro D hk A J hJ hr =>
    set g : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.Surface := e.symm.trans e'
    have hrange : ∀ {c : Fin D.d → Circle → D.Surface} {c' : Fin D.d → Circle → C'.Surface}
        {γ : Fin D.d → SimpleClosedCurve (𝓡 2) F},
        IsImageFamily (C := D.target) e γ c → IsImageFamily e' γ c' →
        range (fun i => range (g ∘ c i)) = range (range ∘ c') := by
      intro c c' γ h h'
      refine congrArg range (funext fun i => ?_)
      rw [Function.comp_apply, h'.range_eq, range_comp, h.range_eq, ← image_comp]
      exact image_congr fun r _ => congrArg e' (e.symm_apply_apply r)
    refine (signedFull_eq_of_isDiagramPath hk A hJ hr hgood' rfl g
      (he.isOrientationPreservingOn_trans he') (hrange ha ha') (hrange hb hb') x x'
      (fun p hp => ?_) s s').symm
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p (⇑e ∘ Z)).1 (hp.trans hx)
    rw [hx']
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π, funext fun k => ?_⟩
    have hk' := congrFun hπ k
    simp only [Function.comp_apply, Fin.cast_eq_self] at hk' ⊢
    rw [← hk']
    exact (congrArg e' (e.symm_apply_apply (Z k))).symm

end FarFloer.Signs.Degeneration

end
