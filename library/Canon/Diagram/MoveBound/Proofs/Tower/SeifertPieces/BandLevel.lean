/-
The two band classes of one level of a map of the frontier to the circle.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandCocycle
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFrame
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CoreImage
import Canon.Lemmas.LowDimensionalTopology.Tower.MiddleLevel

/-!
# Band classes of a level

Let a map of the frontier to the circle be affine on the faces of a triangulation with small
variation, one at no vertex, and one on two circles in the class of the fibre.  Its turns at the
vertices have these circles, moved inside the faces, as middle level.  If the map extends over the
piece up to a map that lifts, so do the turns, boundedly; the same turns, carried by a matched
triangulation, extend over the other piece, with the images of the two circles as middle level.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertMatched.exists_levelClasses`: the two band classes.
-/

open Set Diagram
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A relabelled weight is read label by label. -/
theorem sum_relabel_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (σ : ι → κ)
    (u : ι → ℝ) (f : κ → ℝ) :
    ∑ v, (∑ i, u i • (Pi.single (σ i) 1 : κ → ℝ)) v * f v = ∑ i, u i * f (σ i) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (σ i) (fun v _ hv => by simp [hv])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- The labels of a relabelled weight. -/
theorem relabel_ne_zero_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ] {σ : ι → κ} {u : ι → ℝ}
    (hσ : InjOn σ {i | u i ≠ 0}) (j : κ) :
    (∑ i, u i • (Pi.single (σ i) 1 : κ → ℝ)) j ≠ 0 ↔ ∃ i, u i ≠ 0 ∧ σ i = j := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨i, left_ne_zero_of_mul hi, by_contra fun e => hi (by simp [Ne.symm e])⟩
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)]
    · simpa using hi
    · by_cases hk0 : u k = 0
      · simp [hk0]
      · simp [show σ i ≠ σ k from fun e => hk (hσ hi hk0 e).symm]

variable {t t' B : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
  {h : ∀ x : X, FundamentalGroup X x} {h' : ∀ x : X', FundamentalGroup X' x}
  {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

namespace IsSeifertMatched

variable {d d' : ℕ × List (List ℕ)} {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {P' : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {σ : Fin (d.1 + 1) → Fin (d'.1 + 1)}

/-- **The band classes of a level.** -/
theorem exists_levelClasses (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h')
    (hm : IsSeifertMatched X h X' h' g) (hne : ¬ IsConnected (frontier X))
    (hP : IsBandTriangulation B X d P) (hP' : IsBandTriangulation B X' d' P')
    (hσ : IsFrontierRelabelling X g P P' σ) {Φ : EuclideanSpace ℝ (Fin 3) → Circle}
    (hΦ : ContinuousOn Φ (frontier X))
    (hlift : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∃ c : Fin (d.1 + 1) → ℝ,
      (∀ i j, u i ≠ 0 → u j ≠ 0 → |c i - c j| < 1 / 3) ∧
        ∀ v ∈ stdSimplex ℝ (Fin (d.1 + 1)), (∀ i, u i = 0 → v i = 0) →
          Φ (P v) = Circle.exp (2 * Real.pi * ∑ i, v i * c i))
    (hvert : ∀ i, Pi.single i 1 ∈ tetrahedraSpace d → P (Pi.single i 1) ∈ frontier X →
      Φ (P (Pi.single i 1)) ≠ 1)
    (F : C(X, Circle)) {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ContinuousOn η (frontier X))
    (hF : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
      F x = Φ x * Circle.exp (2 * Real.pi * η x))
    {ρ₀ : Fin 2 → Circle → EuclideanSpace ℝ (Fin 3)} (hρc : ∀ i, Continuous (ρ₀ i))
    (hρi : ∀ i, Function.Injective (ρ₀ i))
    (hlevel : {x | x ∈ frontier X ∧ Φ x = 1} = range (ρ₀ 0) ∪ range (ρ₀ 1))
    (hcomp : connectedComponentIn (frontier X) (ρ₀ 0 1) ≠
      connectedComponentIn (frontier X) (ρ₀ 1 1))
    (hcore : ∀ i, ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = ρ₀ i 1 → ∃ l : Path x x,
      (∀ s : unitInterval,
        (l s : EuclideanSpace ℝ (Fin 3)) = ρ₀ i (Circle.exp (2 * Real.pi * (s : ℝ)))) ∧
      fromPath (qmk l) = h x) :
    let B' := iteratedExp 11 (B + 10)
    ∃ z z' ρ, IsBandClass B' X h d P z ρ ∧ IsBandClass B' X' h' d' P' z' (fun i => g ∘ ρ i) ∧
      ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
        ∀ a b, u a ≠ 0 → u b ≠ 0 → z' (σ a) (σ b) = z a b := by
  classical
  intro B'
  have hXF : frontier X ⊆ X := hX.polyhedron.isClosed.frontier_subset
  have hXF' : frontier X' ⊆ X' := hX'.polyhedron.isClosed.frontier_subset
  have hcpt : IsCompact (frontier X) := hX.polyhedron.isCompact.of_isClosed_subset
    isClosed_frontier hXF
  -- the inverse of the triangulation
  obtain ⟨L, e, -, -, hspace, heP, -⟩ := hP.exists_frame
  let Q : EuclideanSpace ℝ (Fin 3) → Fin (d.1 + 1) → ℝ := fun x =>
    if hx : x ∈ X then (e.symm ⟨x, hx⟩).1 else 0
  have hQ : ∀ x ∈ X, Q x ∈ tetrahedraSpace d ∧ P (Q x) = x := fun x hx => by
    simp only [Q, dif_pos hx]
    refine ⟨hspace.subset (e.symm ⟨x, hx⟩).2, ?_⟩
    rw [← heP, e.apply_symm_apply]
  have hQc : ContinuousOn Q X := continuousOn_iff_continuous_domRestrict.2 (by
    rw [show X.domRestrict Q = fun x => (e.symm x).1 from funext fun x => dif_pos x.2]
    fun_prop)
  have hQP : ∀ u ∈ tetrahedraSpace d, Q (P u) = u := fun u hu =>
    let ⟨h1, h2⟩ := hQ _ (hP.image_eq.subset (mem_image_of_mem P hu))
    hP.injOn h1 hu h2
  -- the weights over the frontier
  set S : Set (Fin (d.1 + 1) → ℝ) := {u | u ∈ tetrahedraSpace d ∧ P u ∈ frontier X} with hS
  have hSs : S ⊆ stdSimplex ℝ (Fin (d.1 + 1)) := fun u hu =>
    (mem_tetrahedraSpace.1 hu.1).choose_spec.2.1
  have hSc : IsClosed S := (isCompact_iff_compactSpace.2
    NormalSurfaces.compactSpace_tetrahedraSpace).isClosed.inter
    (isClosed_frontier.preimage P.continuous_of_finiteDimensional)
  have hface : ∀ u ∈ S, ∀ v ∈ stdSimplex ℝ (Fin (d.1 + 1)), (∀ i, u i = 0 → v i = 0) → v ∈ S :=
    fun u hu v hv hz => ⟨IsBandTriangulation.mem_of_support hu.1 hv hz,
      hP.frontier_face u hu.1 v (IsBandTriangulation.mem_of_support hu.1 hv hz) hz hu.2⟩
  obtain ⟨z₀, θ, hz₀, -, hcoc, hformula, M, hM⟩ := exists_middleLevel hSs hSc hface
    (φ := Φ ∘ P) (hΦ.comp P.continuous_of_finiteDimensional.continuousOn fun u hu => hu.2)
    (fun u hu => hlift u hu.1 hu.2) fun i hi => hvert i hi.1 hi.2
  -- the class of the first piece
  set η₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => η x + ∑ v, Q x v * θ v with hη₁
  have hη₁c : ContinuousOn η₁ (frontier X) := hη.add (continuousOn_finsetSum _ fun v _ =>
    ((continuous_apply v).comp_continuousOn (hQc.mono hXF)).mul continuousOn_const)
  have hF₁ : ∀ u ∈ tetrahedraSpace d, ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = P u →
      P u ∈ frontier X → ∀ o, u o ≠ 0 →
        F x = Circle.exp (2 * Real.pi * (∑ v, u v * (z₀ o v : ℝ) + η₁ x)) :=
    fun u hu x hx hfr o ho => by
      have hform : Φ (P u) = Circle.exp (2 * Real.pi * ∑ v, u v * ((z₀ o v : ℝ) + θ v)) :=
        hformula u ⟨hu, hfr⟩ o ho
      rw [hF x (hx ▸ hfr), hx, hform, ← Circle.exp_add]
      congr 1
      simp only [hη₁, hQP u hu, mul_add, Finset.sum_add_distrib]
      ring
  obtain ⟨z, hzb, hzc, hzz⟩ := hP.exists_bandCocycle hX.polyhedron.isCompact hX.isConnected
    hX.isManifold F hη₁c (fun u _ _ i j _ _ => hz₀ i j)
    (fun u hu hfr i j k hi hj hk => hcoc u ⟨hu, hfr⟩ i j k hi hj hk) hF₁
  have hzsum : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∀ o, u o ≠ 0 →
      ∑ v, u v * (z o v : ℝ) = ∑ v, u v * (z₀ o v : ℝ) := fun u hu hfr o ho =>
    Finset.sum_congr rfl fun v _ => by
      by_cases hv : u v = 0
      · simp [hv]
      · rw [hzz u hu hfr o v ho hv]
  -- the circles
  have hρF : ∀ i w, ρ₀ i w ∈ frontier X ∧ Φ (ρ₀ i w) = 1 := fun i w => by
    refine hlevel.superset ?_
    fin_cases i
    exacts [.inl (mem_range_self w), .inr (mem_range_self w)]
  have hρS : ∀ i w, Q (ρ₀ i w) ∈ S ∧ (Φ ∘ P) (Q (ρ₀ i w)) = 1 := fun i w => by
    obtain ⟨h1, h2⟩ := hQ _ (hXF (hρF i w).1)
    exact ⟨⟨h1, h2.symm ▸ (hρF i w).1⟩, (congrArg Φ h2).trans (hρF i w).2⟩
  let μ : Fin 2 → Circle → Fin (d.1 + 1) → ℝ := fun i w => (M ⟨Q (ρ₀ i w), hρS i w⟩ : _)
  let ρ : Fin 2 → Circle → EuclideanSpace ℝ (Fin 3) := fun i w => P (μ i w)
  have hμS : ∀ i w, μ i w ∈ S := fun i w => (M ⟨Q (ρ₀ i w), hρS i w⟩).2.1
  have hQρc : ∀ i, Continuous fun w => Q (ρ₀ i w) := fun i =>
    hQc.comp_continuous (hρc i) fun w => hXF (hρF i w).1
  have hμc : ∀ i, Continuous (μ i) := fun i =>
    continuous_subtype_val.comp (M.continuous.comp ((hQρc i).subtype_mk _))
  have hρc' : ∀ i, Continuous (ρ i) := fun i => P.continuous_of_finiteDimensional.comp (hμc i)
  have hρi' : ∀ i, Function.Injective (ρ i) := fun i w w' hw => hρi i (by
    have h1 := M.injective (Subtype.ext (hP.injOn (hμS i w).1 (hμS i w').1 hw))
    exact (hQ _ (hXF (hρF i w).1)).2.symm.trans
      ((congrArg P (congrArg Subtype.val h1)).trans (hQ _ (hXF (hρF i w').1)).2))
  have hrim : {x | ∃ u ∈ tetrahedraSpace d, P u = x ∧ x ∈ frontier X ∧
      ∃ o, u o ≠ 0 ∧ |∑ v, u v * (z o v : ℝ)| = 1 / 2} = range (ρ 0) ∪ range (ρ 1) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl, hfr, o, ho, hhalf⟩
      rw [hzsum u hu hfr o ho] at hhalf
      obtain ⟨⟨v, hv, hv1⟩, hMv⟩ := M.surjective ⟨u, ⟨hu, hfr⟩, o, ho, hhalf⟩
      have : P v ∈ range (ρ₀ 0) ∪ range (ρ₀ 1) := hlevel.subset ⟨hv.2, hv1⟩
      have key : ∀ i w, ρ₀ i w = P v → ρ i w = P u := fun i w hw => by
        have e1 : (⟨Q (ρ₀ i w), hρS i w⟩ : {x | x ∈ S ∧ (Φ ∘ P) x = 1}) = ⟨v, hv, hv1⟩ :=
          Subtype.ext (by simp only [hw, hQP v hv.1])
        change P (M ⟨Q (ρ₀ i w), hρS i w⟩ : _) = P u
        rw [e1, hMv]
      rcases this with ⟨w, hw⟩ | ⟨w, hw⟩
      exacts [.inl ⟨w, key 0 w hw⟩, .inr ⟨w, key 1 w hw⟩]
    · refine union_subset ?_ ?_ <;>
      · rintro _ ⟨w, rfl⟩
        obtain ⟨hu, o, ho, hhalf⟩ := (M ⟨_, hρS _ w⟩).2
        exact ⟨_, hu.1, rfl, hu.2, o, ho, by rwa [hzsum _ hu.1 hu.2 o ho]⟩
  -- the straight homotopy inside the faces
  have hmove : ∀ i, ∃ H : C(Circle × unitInterval, X),
      (∀ w, (H (w, 0) : EuclideanSpace ℝ (Fin 3)) = ρ₀ i w) ∧
      (∀ w, (H (w, 1) : EuclideanSpace ℝ (Fin 3)) = ρ i w) ∧
      ∀ p, (H p : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := fun i => by
    have hmem : ∀ p : Circle × unitInterval,
        (1 - (p.2 : ℝ)) • Q (ρ₀ i p.1) + (p.2 : ℝ) • μ i p.1 ∈ S := fun p =>
      hface _ (hρS i p.1).1 _
        (convex_stdSimplex ℝ _ (hSs (hρS i p.1).1) (hSs (hμS i p.1)) (sub_nonneg.2 p.2.2.2)
          p.2.2.1 (sub_add_cancel _ _)) fun j hj => by
          simp [hj, show μ i p.1 j = 0 from (hM _ j).2 hj]
    refine ⟨⟨fun p => ⟨P ((1 - (p.2 : ℝ)) • Q (ρ₀ i p.1) + (p.2 : ℝ) • μ i p.1),
      hXF (hmem p).2⟩, Continuous.subtype_mk (P.continuous_of_finiteDimensional.comp ?_) _⟩,
      fun w => ?_, fun w => ?_, fun p => (hmem p).2⟩
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        ((hQρc i).comp continuous_fst)).add ((continuous_subtype_val.comp continuous_snd).smul
          ((hμc i).comp continuous_fst))
    · simpa using (hQ _ (hXF (hρF i w).1)).2
    · simp [ρ]
  have hcore' : ∀ i, ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = ρ i 1 → ∃ l : Path x x,
      (∀ s : unitInterval,
        (l s : EuclideanSpace ℝ (Fin 3)) = ρ i (Circle.exp (2 * Real.pi * (s : ℝ)))) ∧
      fromPath (qmk l) = h x := fun i x hx => by
    obtain ⟨H, h0, h1, -⟩ := hmove i
    obtain ⟨l₀, hl₀, hc₀⟩ := hcore i (H (1, 0)) (h0 1)
    obtain rfl : x = H (1, 1) := Subtype.ext (hx.trans (h1 1).symm)
    have : PathConnectedSpace unitInterval :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected ⟨0, by simp⟩)
    obtain ⟨l, hl, hc⟩ := exists_turn hX.isFibreClass.natural H l₀
      (fun s => Subtype.ext ((hl₀ s).trans (h0 _).symm)) hc₀ 1 1
    exact ⟨l, fun s => by rw [hl, one_mul]; exact h1 _, hc⟩
  have hρfr : ∀ i w, ρ i w ∈ frontier X := fun i w => (hμS i w).2
  have hsame : ∀ i, connectedComponentIn (frontier X) (ρ i 1) =
      connectedComponentIn (frontier X) (ρ₀ i 1) := fun i => by
    obtain ⟨H, h0, h1, hH⟩ := hmove i
    refine (connectedComponentIn_eq ((isPreconnected_range
      ((continuous_subtype_val.comp H.continuous).comp (Continuous.prodMk_right (1 : Circle)))
      ).subset_connectedComponentIn ⟨0, h0 1⟩ ?_ ⟨1, h1 1⟩)).symm
    rintro _ ⟨s, rfl⟩
    exact hH _
  -- the labels of the frontier go one to one
  have hsingle : ∀ {u}, u ∈ S → ∀ i, u i ≠ 0 → Pi.single i (1 : ℝ) ∈ S := fun {u} hu i hi =>
    hface u hu _ (single_mem_stdSimplex ℝ i) fun j hj => by
      simp [show j ≠ i from fun e => hi (e ▸ hj)]
  have hσP : ∀ i, Pi.single i (1 : ℝ) ∈ S →
      P' (Pi.single (σ i) 1) = g (P (Pi.single i 1)) := fun i hi => by
    have h1 := (hσ _ hi.1 hi.2).2.2
    rwa [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul] at h1
  let τ : Fin (d'.1 + 1) → Fin (d.1 + 1) := fun j =>
    if hj : ∃ i, Pi.single i (1 : ℝ) ∈ S ∧ σ i = j then hj.choose else 0
  have hτ : ∀ {i}, Pi.single i (1 : ℝ) ∈ S → τ (σ i) = i := fun {i} hi => by
    have hex : ∃ k, Pi.single k (1 : ℝ) ∈ S ∧ σ k = σ i := ⟨i, hi, rfl⟩
    obtain ⟨h1, h2⟩ := hex.choose_spec
    simp only [τ, dif_pos hex]
    have e1 := hm.bijOn.injOn h1.2 hi.2 (by rw [← hσP _ h1, ← hσP _ hi, h2])
    exact not_not.1 fun hne => by simpa [hne] using congrFun (hP.injOn h1.1 hi.1 e1) hex.choose
  -- every weight over the other frontier is relabelled
  have hrelabel : ∀ u' ∈ tetrahedraSpace d', P' u' ∈ frontier X' →
      ∃ u ∈ S, u' = ∑ i, u i • Pi.single (σ i) 1 ∧ g (P u) = P' u' := fun u' hu' hfr => by
    obtain ⟨y, hy, hyu⟩ := hm.bijOn.surjOn hfr
    obtain ⟨h1, h2⟩ := hQ y (hXF hy)
    obtain ⟨-, hmem, hPu⟩ := hσ _ h1 (h2.symm ▸ hy)
    rw [h2, hyu] at hPu
    exact ⟨Q y, ⟨h1, h2.symm ▸ hy⟩, (hP'.injOn hmem hu' hPu).symm, by rw [h2, hyu]⟩
  have hsupp : ∀ {u}, u ∈ S → ∀ j, (∑ i, u i • Pi.single (σ i) (1 : ℝ) : Fin (d'.1 + 1) → ℝ) j ≠
      0 → u (τ j) ≠ 0 := fun {u} hu j hj => by
    obtain ⟨i, hi, rfl⟩ := (relabel_ne_zero_iff (hσ u hu.1 hu.2).1 j).1 hj
    rwa [hτ (hsingle hu i hi)]
  have hsum : ∀ {u}, u ∈ S → ∀ a, ∑ v, (∑ i, u i • Pi.single (σ i) (1 : ℝ) : Fin (d'.1 + 1) → ℝ) v *
      (z₀ a (τ v) : ℝ) = ∑ i, u i * (z₀ a i : ℝ) := fun {u} hu a => by
    rw [sum_relabel_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : u i = 0
    · simp [hi]
    · rw [hτ (hsingle hu i hi)]
  -- the inverse of the matching map on the frontiers
  have := isCompact_iff_compactSpace.1 hcpt
  let γ : frontier X → frontier X' := fun x => ⟨g x, hm.bijOn.mapsTo x.2⟩
  have hγ : Function.Bijective γ :=
    ⟨fun x y hxy => Subtype.ext (hm.bijOn.injOn x.2 y.2 (congrArg Subtype.val hxy)),
      fun y => let ⟨x, hx, hxy⟩ := hm.bijOn.surjOn y.2; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let Γ : frontier X ≃ₜ frontier X' := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective γ hγ)
    ((continuousOn_iff_continuous_domRestrict.1 hm.continuousOn).subtype_mk _)
  let gi : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    if hy : y ∈ frontier X' then (Γ.symm ⟨y, hy⟩).1 else y
  have hgi : ∀ x ∈ frontier X, gi (g x) = x := fun x hx => by
    simp only [gi, dif_pos (hm.bijOn.mapsTo hx)]
    exact congrArg Subtype.val (Γ.symm_apply_apply ⟨x, hx⟩)
  have hgic : ContinuousOn gi (frontier X') := continuousOn_iff_continuous_domRestrict.2 (by
    rw [show (frontier X').domRestrict gi = fun y => (Γ.symm y).1 from funext fun y => dif_pos y.2]
    fun_prop)
  have hgim : MapsTo gi (frontier X') (frontier X) := fun y hy => by
    simp only [gi, dif_pos hy]
    exact (Γ.symm ⟨y, hy⟩).2
  -- the class of the other piece
  obtain ⟨F', hF'⟩ := hm.circle_pushforward F
  obtain ⟨z', hz'b, hz'c, hz'z⟩ := hP'.exists_bandCocycle hX'.polyhedron.isCompact hX'.isConnected
    hX'.isManifold F' (η := η₁ ∘ gi) (hη₁c.comp hgic hgim)
    (b := fun a b => z₀ (τ a) (τ b)) (fun u _ _ i j _ _ => hz₀ _ _)
    (fun u' hu' hfr i j k hi hj hk => by
      obtain ⟨u, hu, rfl, -⟩ := hrelabel u' hu' hfr
      exact hcoc u hu _ _ _ (hsupp hu i hi) (hsupp hu j hj) (hsupp hu k hk))
    fun u' hu' x' hx' hfr o ho => by
      obtain ⟨u, hu, rfl, hgu⟩ := hrelabel u' hu' hfr
      rw [← hF' ⟨P u, hXF hu.2⟩ x' hu.2 (hx'.trans hgu.symm),
        hF₁ u hu.1 ⟨P u, hXF hu.2⟩ rfl hu.2 (τ o) (hsupp hu o ho), hsum hu]
      simp only [Function.comp_apply, hx', ← hgu, hgi _ hu.2]
  have hz'σ : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
      ∀ a b, u a ≠ 0 → u b ≠ 0 → z' (σ a) (σ b) = z a b := fun u hu hfr a b ha hb => by
    obtain ⟨hinj, hmem, hPu⟩ := hσ u hu hfr
    rw [hz'z _ hmem (hPu ▸ hm.bijOn.mapsTo hfr) (σ a) (σ b)
      ((relabel_ne_zero_iff hinj _).2 ⟨a, ha, rfl⟩) ((relabel_ne_zero_iff hinj _).2 ⟨b, hb, rfl⟩),
      hτ (hsingle ⟨hu, hfr⟩ a ha), hτ (hsingle ⟨hu, hfr⟩ b hb), hzz u hu hfr a b ha hb]
  have habs : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∀ a b, u a ≠ 0 → u b ≠ 0 → |z a b| ≤ 1 :=
    fun u hu hfr a b ha hb => by rw [hzz u hu hfr a b ha hb]; exact hz₀ a b
  refine ⟨z, z', ρ, ⟨hzb, hzc, habs, hρc', hρi', hrim, ?_, hcore'⟩,
    ⟨hz'b, hz'c, ?_, fun i => hm.continuousOn.comp_continuous (hρc' i) (hρfr i),
      fun i w w' hw => hρi' i (hm.bijOn.injOn (hρfr i w) (hρfr i w') hw), ?_, ?_, ?_⟩, hz'σ⟩
  · rw [hsame, hsame]
    exact hcomp
  · intro u' hu' hfr a b ha hb
    rw [hz'z u' hu' hfr a b ha hb]
    exact hz₀ _ _
  · rw [range_comp, range_comp, ← image_union, ← hrim]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u', hu', rfl, hfr, o, ho, hhalf⟩
      obtain ⟨u, hu, rfl, hgu⟩ := hrelabel u' hu' hfr
      refine ⟨P u, ⟨u, hu.1, rfl, hu.2, τ o, hsupp hu o ho, ?_⟩, hgu⟩
      rw [hzsum u hu.1 hu.2 _ (hsupp hu o ho), ← hsum hu, ← hhalf]
      refine congrArg abs (Finset.sum_congr rfl fun v _ => ?_)
      by_cases hv : (∑ i, u i • Pi.single (σ i) (1 : ℝ) : Fin (d'.1 + 1) → ℝ) v = 0
      · simp [hv]
      · rw [hz'z _ hu' hfr o v ho hv]
    · rintro _ ⟨_, ⟨u, hu, rfl, hfr, o, ho, hhalf⟩, rfl⟩
      obtain ⟨hinj, hmem, hPu⟩ := hσ u hu hfr
      refine ⟨_, hmem, hPu, hm.bijOn.mapsTo hfr, σ o,
        (relabel_ne_zero_iff hinj _).2 ⟨o, ho, rfl⟩, ?_⟩
      rw [sum_relabel_mul, ← hhalf]
      refine congrArg abs (Finset.sum_congr rfl fun i _ => ?_)
      by_cases hi : u i = 0
      · simp [hi]
      · rw [hz'σ u hu hfr o i ho hi]
  · intro he
    refine hcomp ?_
    rw [← hsame, ← hsame]
    have hg₀ : ∀ i, g (ρ i 1) ∈ frontier X' := fun i => hm.bijOn.mapsTo (hρfr i 1)
    have hback := (isPreconnected_connectedComponentIn.image gi
      (hgic.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (hg₀ 0), hgi _ (hρfr 0 1)⟩
      (image_subset_iff.2 fun y hy => hgim (connectedComponentIn_subset _ _ hy))
      ⟨g (ρ 1 1), he ▸ mem_connectedComponentIn (hg₀ 1), hgi _ (hρfr 1 1)⟩
    exact connectedComponentIn_eq hback
  · intro i x' hx'
    exact hm.exists_core_image hX hX' hne (ρ i) (hρfr i) ⟨ρ i 1, hXF (hρfr i 1)⟩ rfl
      (hcore' i _ rfl) x' hx'

end IsSeifertMatched

end LowDimensionalTopology.Tower
