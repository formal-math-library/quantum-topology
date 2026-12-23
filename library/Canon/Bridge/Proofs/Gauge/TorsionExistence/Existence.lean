/-
Existence of the Reidemeister torsion of an acyclic flat connection on a three-manifold.
-/
import Canon.Bridge.Proofs.Gauge.TorsionExistence.Combinatorics
import Canon.Bridge.Proofs.Gauge.TorsionExistence.FineTriangulation
import Canon.Lemmas.Gauge.TorsionExistence.NestedCovers
import Canon.Lemmas.Gauge.ReidemeisterTorsion.StarHarmonic
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Acyclic
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Positivity
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Torsion
import Canon.Lemmas.Gauge.Irreducible
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# The torsion of an irreducible rigid flat connection exists

Let `A` be an irreducible flat `SU(2)`-connection on a closed oriented three-manifold with
`H¹(M, d_A) = 0`.  On a triangulation with small vertex stars the forms and the cochains of the
local system of parallel sections have the same cohomology in the low degrees, so the cochains
are exact in the degrees zero and one, hence, by the orientation and the Euler characteristic, in
every degree.  So the Laplacians are invertible, the whole cohomology of `A` vanishes, and `A`
has a Reidemeister torsion, a positive number.

## Main results

* `Gauge.exists_isFrameSystem_det_laplacian_ne_zero`: a triangulation with invertible Laplacians,
  and the vanishing of the cohomology.
* `Gauge.exists_isReidemeisterTorsion`: the torsion exists and is positive.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open Set Matrix IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

/-- The coboundary at a set of vertices depends only on the cochain on its facets. -/
theorem frameCoboundary_congr {N r : ℕ}
    {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
    {c c' : Finset (Fin N) → Fin r → ℝ} {t : Finset (Fin N)}
    (h : ∀ v ∈ t, c (t.erase v) = c' (t.erase v)) :
    frameCoboundary g c t = frameCoboundary g c' t :=
  funext fun i => Finset.sum_congr rfl fun v hv => by rw [h v hv]

/-- A face of the triangulation has its nonempty parts as faces, here its facets. -/
theorem erase_mem_faces {M : Type*} [TopologicalSpace M] {T : TriangulationB M}
    {t : Finset (Fin T.numVertices)} (ht : t ∈ faces T) {q : ℕ}
    (htc : t.card = q + 2) {v : Fin T.numVertices} (hv : v ∈ t) :
    t.erase v ∈ faces T ∧ (t.erase v).card = q + 1 := by
  have hc : (t.erase v).card = q + 1 := by
    rw [Finset.card_erase_of_mem hv, htc]; rfl
  exact ⟨mem_faces.2 (T.down_closed t (mem_faces.1 ht) _ (Finset.erase_subset v t)
    (Finset.card_pos.1 (by omega))), hc⟩

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  (hA : HasLocalFrames A B r) (hFS : IsFrameSystem A B T e g)

include hA hFS

/-- If no nonzero form of degree zero is annihilated by the covariant derivative, no nonzero
cochain of degree zero is a cocycle. -/
theorem eq_zero_of_cocycle_zero
    (h0 : ∀ f ∈ lieAlgebraForms I M G 0, A.covariantExtDeriv f = 0 → f = 0)
    {w : Face (faces T) 0 × Fin r → ℝ} (hw : coboundary (faces T) g 1 0 *ᵥ w = 0) : w = 0 := by
  set c := cochainExt (faces T) 0 w with hc
  have hfr : IsStarFamily G T 1 (frameForm (I := I) e c) := fun s hs x hx =>
    (IsFrameSystem.isLieForm_frameForm_covariant hA hFS c (mem_faces_of_card hs hx)).1 x hx
  obtain ⟨κ, hκ, hκeq⟩ := hfr.exists_cechSum_eq fun s hs x hx => by
    have hsf := mem_faces_of_card (n := 1) hs hx
    rw [hFS.cechSum_frameForm c hsf (by omega) hx]
    have h1 : frameCoboundary g c s = 0 := funext fun i => by
      rw [hc, ← coboundary_mulVec_cochainExt (faces T) g 1 0 w s ⟨hsf, hs⟩ i, hw]
      rfl
    ext v
    simp [frameForm, h1]
  have hglob : IsLieForm G univ (κ ∅) := fun x _ =>
    hκ ∅ Finset.card_empty x (by rw [openStarB_empty]; exact mem_univ x)
  have hsum : ∀ v, ∀ y ∈ openStarB T {v}, κ ∅ y = frameForm (I := I) e c {v} y := by
    intro v y hy
    rw [← hκeq {v} (Finset.card_singleton v) y hy]
    simp [cechSum, Finset.filter_singleton]
  have hzero : κ ∅ = 0 := h0 _ hglob.mem (funext fun x => by
    obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
    rw [covariantExtDeriv_congr_of_eqOn (isOpen_openStar T _) (hsum v) hv]
    exact (IsFrameSystem.isLieForm_frameForm_covariant hA hFS c
      (mem_faces_of_card (n := 0) (Finset.card_singleton v) hv)).2 x hv)
  funext ⟨⟨s, hs, hsc⟩, i⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hsc
  obtain ⟨x, hx⟩ := openStar_nonempty T hs
  have h1 := hsum v x hx
  rw [hzero] at h1
  have h2 := congrArg (fun F : TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 => F 0) h1
  have h3 := congrFun (hFS.eq_zero_of_sum_eq_zero hs hx (a := c {v}) h2.symm) i
  rwa [hc, cochainExt_of_mem w ⟨hs, hsc⟩] at h3

/-- If the closed forms of degree one are exact, the cocycles of degree one are coboundaries. -/
theorem exists_coboundary_eq_of_cocycle_one
    (hexact : ∀ η ∈ lieAlgebraForms I M G 1, A.covariantExtDeriv η = 0 →
      ∃ f ∈ lieAlgebraForms I M G 0, A.covariantExtDeriv f = η)
    {w : Face (faces T) 1 × Fin r → ℝ} (hw : coboundary (faces T) g 2 1 *ᵥ w = 0) :
    ∃ b, coboundary (faces T) g 1 0 *ᵥ b = w := by
  obtain ⟨b, hb⟩ := exists_eq_frameCoboundary_of_cocycle_one hA hFS hexact
    (c := cochainExt (faces T) 1 w) fun t ht htc => funext fun i => by
      rw [← coboundary_mulVec_cochainExt (faces T) g 2 1 w t ⟨ht, htc⟩ i, hw]
      rfl
  refine ⟨fun a => b a.1.1 a.2, funext fun ⟨⟨t, ht, htc⟩, i⟩ => ?_⟩
  rw [coboundary_mulVec_cochainExt, ← cochainExt_of_mem w ⟨ht, htc⟩, hb t ht htc]
  refine congrFun (frameCoboundary_congr fun v hv => funext fun j => ?_) i
  exact cochainExt_of_mem (fun a : Face (faces T) 0 × Fin r => b a.1.1 a.2)
    (erase_mem_faces ht htc hv) j

/-- With nested primitives and exact cochains, the closed forms are exact. -/
theorem exists_covariantExtDeriv_eq_of_exact {W : ℕ → Finset (Fin T.numVertices) → Set M} {K p : ℕ}
    (hW : HasNestedPrimitives A T W K) (hp : p + 1 ≤ K)
    (hexact : ∀ w, coboundary (faces T) g (p + 2) (p + 1) *ᵥ w = 0 →
      ∃ b, coboundary (faces T) g (p + 1) p *ᵥ b = w)
    {η : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    (hη : η ∈ lieAlgebraForms I M G (p + 1)) (hd : A.covariantExtDeriv η = 0) :
    ∃ ξ ∈ lieAlgebraForms I M G p, A.covariantExtDeriv ξ = η := by
  have h0 : ∀ s : Finset (Fin T.numVertices), s.card = 0 + 2 → ∀ x : M,
      cechSum (fun _ => η) s x = 0 := fun s hs x => cechSum_const_apply η hs x
  obtain ⟨c, hc⟩ := exists_isDeRhamCocycle_of_nested hFS hW (q := 0) 0 (by omega)
    (η := fun _ => η) (fun s _ _ => isLieForm_of_mem hη _)
    (fun s _ _ x _ => congrFun hd x) fun s _ hs x _ => h0 s hs x
  set w : Face (faces T) (p + 1) × Fin r → ℝ := fun a => c a.1.1 a.2 with hw
  have hext : ∀ t ∈ faces T, t.card = p + 2 → cochainExt (faces T) (p + 1) w t = c t :=
    fun t ht htc => funext fun i => cochainExt_of_mem w ⟨ht, htc⟩ i
  obtain ⟨b, hb⟩ := hexact w (funext fun ⟨⟨t, ht, htc⟩, i⟩ => by
    rw [coboundary_mulVec_cochainExt, frameCoboundary_congr fun v hv =>
        hext _ (erase_mem_faces ht htc hv).1 (erase_mem_faces ht htc hv).2,
      frameCoboundary_eq_zero_of_cocycle hFS (fun s hs x _ => h0 s hs x) hc t ht htc]
    rfl)
  refine exists_covariantExtDeriv_eq_of_frameCoboundary hA hFS hc
    (b := cochainExt (faces T) p b) fun t ht htc => funext fun i => ?_
  rw [← coboundary_mulVec_cochainExt (faces T) g (p + 1) p b t ⟨ht, htc⟩ i, hb]

end Comparison

section Cohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {A : Connection I M G}

/-- The cohomology vanishes in a degree exactly when the closed forms of that degree are
coboundaries. -/
theorem subsingleton_twistedCohomology_iff (k : ℕ) :
    Subsingleton (A.twistedCohomology k) ↔ ∀ η ∈ lieAlgebraForms I M G k,
      A.covariantExtDeriv η = 0 → η ∈ A.coboundaries k := by
  unfold Connection.twistedCohomology
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  exact ⟨fun h η hη hd => h ⟨⟨η, hη⟩, hd⟩, fun h η => h η.1.1 η.1.2 η.2⟩

end Cohomology

/-- On a closed oriented three-manifold with a distance, an irreducible flat `SU(2)`-connection
with vanishing first cohomology has a triangulation with a system of frames whose Laplacians
are invertible, and its cohomology vanishes in every degree. -/
theorem exists_isFrameSystem_det_laplacian_ne_zero {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡 3) M)
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hflat : A.IsFlat)
    (h0 : Subsingleton (A.twistedCohomology 0)) (h1 : Subsingleton (A.twistedCohomology 1)) :
    (∀ q, Subsingleton (A.twistedCohomology q)) ∧
      ∃ (T : TriangulationB M)
        (e : Finset (Fin T.numVertices) → Fin 3 → M → Matrix (Fin 2) (Fin 2) ℂ)
        (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) →
          Matrix (Fin 3) (Fin 3) ℝ),
        IsFrameSystem A (traceForm 2) T e g ∧ ∀ q, (laplacian (faces T) g q).det ≠ 0 := by
  have hA : HasLocalFrames A (traceForm 2) 3 := fun x => exists_isParallelFrameOn A hflat x
  obtain ⟨δ, hδ, hfine⟩ := hA.exists_pos_hasNestedPrimitives 3
  obtain ⟨T, hT⟩ := exists_triangulationB_openStar_subset_ball (M := M) hδ
  obtain ⟨⟨W, hW⟩, hU⟩ := hfine T hT
  obtain ⟨e, g, hFS⟩ := exists_isFrameSystem hU
  have hker0 : ∀ f ∈ lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0,
      A.covariantExtDeriv f = 0 → f = 0 := fun f hf hd =>
    (Submodule.mem_bot ℝ).1 ((subsingleton_twistedCohomology_iff 0).1 h0 f hf hd)
  have hexact1 : ∀ η ∈ lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 1,
      A.covariantExtDeriv η = 0 → ∃ f ∈ lieAlgebraForms (𝓡 3) M
        (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0, A.covariantExtDeriv f = η := fun η hη hd => by
    obtain ⟨f, hf⟩ := (subsingleton_twistedCohomology_iff 1).1 h1 η hη hd
    exact ⟨f.1, f.2, hf⟩
  obtain ⟨hdet, hex⟩ := hFS.isExact_of_low_degrees hor
    (fun _ hw => eq_zero_of_cocycle_zero hA hFS hker0 hw)
    fun _ hw => exists_coboundary_eq_of_cocycle_one hA hFS hexact1 hw
  refine ⟨fun q => ?_, T, e, g, hFS, hdet⟩
  rcases q with _ | p
  · exact h0
  refine (subsingleton_twistedCohomology_iff (p + 1)).2 fun η hη hd => ?_
  rcases lt_or_ge p 3 with hp | hp
  · obtain ⟨ξ, hξ, hξd⟩ :=
      exists_covariantExtDeriv_eq_of_exact hA hFS hW (by omega) (hex p) hη hd
    exact ⟨⟨ξ, hξ⟩, hξd⟩
  · have hη0 : η = 0 := Manifold.eq_zero_of_finrank_lt
      (by rw [finrank_euclideanSpace_fin]; omega) η
    rw [hη0]
    exact Submodule.zero_mem _

/-- **The torsion exists.**  An irreducible flat `SU(2)`-connection on a closed oriented
three-manifold with `H¹(M, d_A) = 0` has a Reidemeister torsion for the form `-Re tr (X Y)`, and
it is a positive number. -/
theorem exists_isReidemeisterTorsion {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hor : Manifold.IsOrientableB (𝓡 3) M)
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hflat : A.IsFlat)
    (hirr : A.IsIrreducible) (h1 : Subsingleton (A.twistedCohomology 1)) :
    ∃ (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) (t : ℝ),
      0 < t ∧ IsReidemeisterTorsion A (traceForm 2) h t := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨hsub, T, e, g, hFS, hdet⟩ := exists_isFrameSystem_det_laplacian_ne_zero hor hflat
    ((Connection.isIrreducible_su2_iff_subsingleton A).1 hirr) h1
  exact ⟨((nonempty_basis_fin_zero_iff A).2 hsub).some, _, value_pos _ _ hdet,
    isReidemeisterTorsion_value_zero (specialUnitaryGroup_le_unitaryGroup 2)
      (isCompact_specialUnitaryGroup 2)
      (isInvariantInnerProduct_traceForm (specialUnitaryGroup_le_unitaryGroup 2)) hflat hFS hdet⟩

end

end Gauge
