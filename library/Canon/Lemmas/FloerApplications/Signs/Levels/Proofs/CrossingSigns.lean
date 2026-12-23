/-
Lemmas only: the sign of a polygon with a new crossing appended, at the complex structures.
-/
import Canon.Lemmas.FloerApplications.Signs.Levels.AppendedSigns
import Canon.Lemmas.FloerApplications.Signs.Levels.PairFramings
import Canon.Lemmas.FloerApplications.Signs.Levels.StraightFinger
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitSign
import Canon.Lemmas.FloerAnalysis.BP.FingerDifferential
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ModelOrbit
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# Signs with a crossing of a finger appended

In a finger model the two new circles cross as the axes of holomorphic coordinates.  A disc of a
polygon of the smaller diagram stays away from a small neighbourhood of such a crossing, so near
it gluing in the crossing is a flat crossing, at the complex structures the glued disc is regular,
and systems of orientations from framings that are products at the crossing give it the sign of
the disc.

## Main results

* `FarFloer.Signs.hasAppendedSigns_of_straight`: the two discs have one sign.
-/

open Set Metric Filter Function HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Stab FloerAnalysis.Orientation FloerAnalysis.Continuation Manifold3
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

section Piece

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {U W : Set S}

/-- On the piece a glued point is in a torus of a family with one more set exactly when its
components are in the torus and in the set. -/
theorem gluePoint_mem_torus_cons_iff (hUW : Disjoint U W) {A : Set S} {a : Fin d → Set S}
    (ha : ∀ i, a i ⊆ U) {x : SymmetricProductSpace S d} {q : S} (hx : ∀ r ∈ points x, r ∈ U)
    (hq : q ∈ W) :
    gluePoint (OpenPartialHomeomorph.refl S) (x, q) ∈ torus (Fin.cons A a) ↔
      x ∈ torus a ∧ q ∈ A := by
  rw [show torus (Fin.cons A a) = gluePoint (OpenPartialHomeomorph.refl S) '' (torus a ×ˢ A) from
    (congrArg (fun b : Fin d → Set S => torus (Fin.cons A b))
      (funext fun i => (image_id' (a i)).symm)).trans
          (torus_cons (e := OpenPartialHomeomorph.refl S) a A)]
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  rintro ⟨⟨x', q'⟩, ⟨hx', hq'⟩, he⟩
  have hpts := congrArg points he
  simp only [points_gluePoint, OpenPartialHomeomorph.refl_apply, id_eq, Multiset.map_id'] at hpts
  have hqq : q = q' := by
    rcases Multiset.mem_cons.1
      (hpts.symm ▸ Multiset.mem_cons_self _ _ : q ∈ q' ::ₘ points x') with h | h
    · exact h
    · obtain ⟨g, hg, rfl⟩ := hx'
      obtain ⟨k, hk⟩ := mem_points_mk.1 h
      exact absurd hq (disjoint_left.1 hUW (hk ▸ ha k (hg k)))
  subst hqq
  obtain rfl : x' = x := SymmetricProductSpace.ext ((Multiset.cons_inj_right _).1 hpts)
  exact ⟨hx', hq'⟩

variable [T2Space S] [CompactSpace S]

/-- A point off a compact set and off all values of a disc has a neighbourhood apart from an open
set that holds both. -/
theorem exists_open_off_disc {C : Set S} (hC : IsCompact C) {c : S} (hcC : c ∉ C)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (hcu : ∀ z, c ∉ points (u z))
    {O : Set S} (hO : IsOpen O) (hcO : c ∈ O) :
    ∃ (U W : Set S) (_ : IsOpen U), IsOpen W ∧ Disjoint U W ∧ c ∈ W ∧ W ⊆ O ∧ C ⊆ U ∧
      ∀ z, ∀ r ∈ points (u z), r ∈ U := by
  set K : Set (Fin d → S) := {g | SymmetricProductSpace.mk g ∈ range u}
  have hK : IsCompact K := ((isCompact_range u.continuous).isClosed.preimage
    isQuotientMap_mk.continuous).isCompact
  have hZ : IsCompact (C ∪ ⋃ k, (fun g : Fin d → S => g k) '' K) :=
    hC.union (isCompact_iUnion fun k => hK.image (continuous_apply k))
  have hcZ : c ∉ C ∪ ⋃ k, (fun g : Fin d → S => g k) '' K := by
    rintro (h | h)
    · exact hcC h
    · obtain ⟨k, g, ⟨z, hz⟩, hgk⟩ := mem_iUnion.1 h
      exact hcu z (hz ▸ mem_points_mk.2 ⟨k, hgk⟩)
  obtain ⟨U, W, hU, hW, hZU, hcW, hd⟩ := SeparatedNhds.of_isCompact_isCompact hZ
    isCompact_singleton (disjoint_singleton_right.2 hcZ)
  refine ⟨U, W ∩ O, hU, hW.inter hO, hd.mono_right inter_subset_left, ⟨hcW rfl, hcO⟩,
    inter_subset_right, subset_union_left.trans hZU, fun z r hr => ?_⟩
  obtain ⟨g, hg⟩ := mk_surjective (u z)
  rw [← hg] at hr
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hr
  exact hZU (Or.inr (mem_iUnion.2 ⟨k, g, ⟨z, hg.symm⟩, rfl⟩))

end Piece

variable {D : PointedDiagram}

variable (D) in
/-- The complex structure of the larger symmetric product is split with factor that of the
smaller. -/
theorem isSplit_complexStructurePath {e : OpenPartialHomeomorph D.Surface D.Surface}
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (W : Set D.Surface) :
    IsSplit e W (fun s _ x =>
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) s x)
      (complexStructurePath (d := D.d + 1) (SymmetricProductSpace D.Surface (D.d + 1))) :=
  fun _ _ _ hq v τ => (mfderiv_gluePoint_smul_I he hes hq v τ).symm

variable {P : PairData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : FramedTori (d := D.d) (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
  {F' : FramedTori (d := D.d + 1) (torus (range ∘ P.addPair.lower))
    (torus (range ∘ P.addPair.upper))}
  {c : D.Surface} {W₀ : Set D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {ξ η : D.Surface → ℂ}
  {sgn : (Fin (D.d + 1) → ℝ) → (Fin (D.d + 1) → ℝ) →
    (ℝ × ℝ → (Fin (D.d + 1) → ℂ) →L[ℝ] (Fin (D.d + 1) → ℂ)) → StripBorder (D.d + 1) → ℤ}

/-- A circle's straightened field stays one on the arc inside an open set. -/
theorem flatCoord_restrict {A : Set D.Surface} {ξ : D.Surface → ℂ} {W : Set D.Surface}
    (hW : IsOpen W)
    (hA : ∀ p ∈ A, ∃ ψ : OpenPartialHomeomorph D.Surface ℂ, p ∈ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source ∩ A, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
      ∀ q ∈ ψ.source, q ∈ A ↔ (ψ q).im = 0) :
    ∀ p ∈ A ∩ W, ∃ ψ : OpenPartialHomeomorph D.Surface ℂ, p ∈ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source ∩ (A ∩ W), ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
      ∀ q ∈ ψ.source, q ∈ A ∩ W ↔ (ψ q).im = 0 := by
  rintro r ⟨hr, hrW⟩
  obtain ⟨ψ, h₀, h₁, h₂, h₃, h₄⟩ := hA r hr
  exact ⟨ψ.restrOpen W hW, ⟨h₀, hrW⟩, h₁.mono fun q hq => hq.1, h₂.mono fun q hq => hq.1,
    fun q hq => h₃ q ⟨hq.1.1, hq.2.1⟩,
    fun q hq => ⟨fun h => (h₄ q hq.1).1 h.1, fun h => ⟨(h₄ q hq.1).2 h, hq.2⟩⟩⟩

/-- **A disc that avoids a straight crossing and the disc with it appended have one sign** at the
complex structures, for systems from framings that are products at the crossing. -/
theorem hasDiskSign_appended (hp : 2 < p) (hp' : p ≠ ⊤) (A : AnalyticData D)
    (A' : AnalyticData P.addPair) (hsys : IsSignSystem sgn)
    (hins : IsNormalised sgn) (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally)
    (hφ : IsCrossingCoord φ W₀ (range P.a) (range P.b) c) (hcross : η c = Complex.I * ξ c)
    (hA : ∀ p ∈ range P.a, ∃ ψ : OpenPartialHomeomorph D.Surface ℂ, p ∈ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source ∩ range P.a, ∀ v : ℂ,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
      ∀ q ∈ ψ.source, q ∈ range P.a ↔ (ψ q).im = 0)
    (hB : ∀ p ∈ range P.b, ∃ ψ : OpenPartialHomeomorph D.Surface ℂ, p ∈ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source ∩ range P.b, ∀ v : ℂ,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (η q * v : ℂ) = v) ∧
      ∀ q ∈ ψ.source, q ∈ range P.b ↔ (ψ q).im = 0)
    (hφd : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm 0 v = (ξ c * v : ℂ))
    (hFα : ∀ z ∈ torus (range ∘ D.lower), ∀ v,
      F'.frameα (gluePoint (OpenPartialHomeomorph.refl D.Surface) (z, c)) v =
        glueDeriv (OpenPartialHomeomorph.refl D.Surface) (z, c)
          (blockMap (lastSplitting D.d) ((F.frameα z).restrictScalars ℝ) (scalarBlock (ξ c)) v))
    (hFβ : ∀ z ∈ torus (range ∘ D.upper), ∀ v,
      F'.frameβ (gluePoint (OpenPartialHomeomorph.refl D.Surface) (z, c)) v =
        glueDeriv (OpenPartialHomeomorph.refl D.Surface) (z, c)
          (blockMap (lastSplitting D.d) ((F.frameβ z).restrictScalars ℝ) (scalarBlock (η c)) v))
    (hangle : ∀ z ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      F'.angle (gluePoint (OpenPartialHomeomorph.refl D.Surface) (z, c)) =
        withCrossing (F.angle z))
    (hc : c ∈ range P.a ∩ range P.b) {t t' : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (t : SymmetricProductSpace D.Surface D.d) t'}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
            (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (t : SymmetricProductSpace D.Surface D.d) t' ψ)
    (hreg : TR.IsRegularDisc p
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (t : SymmetricProductSpace D.Surface D.d) t' u)
    (hcu : ∀ z, c ∉ points (u z))
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (huO : u ∈ O) {ε : ℤ}
    (h : (orientationOfSigns (P := {J | A.IsPath J}) (isSignSystem_restrictSigns D.d_pos hsys)
      (isNormalised_restrictSigns D.d_pos hins) hF fun _ hK => isTamedPath_of_isPath hK).HasDiskSign
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) ψ O ε) :
    (appendDisc u c) ∈ moduliSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (complexStructurePath (d := D.d + 1) (SymmetricProductSpace D.Surface (D.d + 1)))
        (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
        (P.generatorEquiv (t, ⟨c, hc⟩) : SymmetricProductSpace D.Surface (D.d + 1))
        (P.generatorEquiv (t', ⟨c, hc⟩)) (P.liftClass ⟨c, hc⟩ ψ) ∧
      ∀ O' ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (complexStructurePath (d := D.d + 1) (SymmetricProductSpace D.Surface (D.d + 1)))
        (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
        (P.generatorEquiv (t, ⟨c, hc⟩) : SymmetricProductSpace D.Surface (D.d + 1))
        (P.generatorEquiv (t', ⟨c, hc⟩)) (P.liftClass ⟨c, hc⟩ ψ), appendDisc u c ∈ O' →
      (orientationOfSigns (P := {J | A'.IsPath J}) hsys hins hF'
        fun _ hK => isTamedPath_of_isPath hK).HasDiskSign (x := P.generatorEquiv (t, ⟨c, hc⟩))
          (y := P.generatorEquiv (t', ⟨c, hc⟩))
          (complexStructurePath (d := D.d + 1) (SymmetricProductSpace D.Surface (D.d + 1)))
          (P.liftClass ⟨c, hc⟩ ψ) O' ε := by
  obtain ⟨C, hCdef⟩ : ∃ C : Set D.Surface, C =
      (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) := ⟨_, rfl⟩
  have hcC : c ∉ C := by
    rw [hCdef]
    rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exacts [(P.notMem_old hc i).1 hi, (P.notMem_old hc i).2 hi]
  have hCc : IsCompact C := by
    rw [hCdef]
    exact ((isCompact_iUnion fun i => isCompact_range (D.isCurveFamily_lower.continuous i)).union
      (isCompact_iUnion fun i => isCompact_range (D.isCurveFamily_upper.continuous i)))
  obtain ⟨U, W, hU, hW, hUW, hcW, hWφ, hCU, hs⟩ :=
    exists_open_off_disc hCc hcC u hcu φ.open_source hφ.mem_source
  set e := (OpenPartialHomeomorph.refl D.Surface).restrOpen U hU
  have he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source := contMDiffOn_id
  have hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target := contMDiffOn_id
  have hd : Disjoint e.target W := hUW.mono_left fun q hq => hq.2
  have hle : ∀ i, range (D.lower i) ⊆ U := fun i => fun q hq =>
    hCU (hCdef ▸ Or.inl (mem_iUnion_of_mem i hq))
  have hue : ∀ i, range (D.upper i) ⊆ U := fun i => fun q hq =>
    hCU (hCdef ▸ Or.inr (mem_iUnion_of_mem i hq))
  have hinter : (range P.a ∩ W) ∩ (range P.b ∩ W) = {c} := by
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨hc.1, hcW⟩, hc.2, hcW⟩)
    rintro q ⟨⟨hqa, hqW⟩, hqb, -⟩
    have hq := hWφ hqW
    have h0 : φ q = 0 :=
      Complex.ext ((hφ.mem_right_iff q hq).1 hqb) ((hφ.mem_left_iff q hq).1 hqa)
    exact mem_singleton_iff.2 (φ.injOn hq hφ.mem_source (h0.trans hφ.apply_self.symm))
  have hflat : IsFlatCrossing e W (range P.a ∩ W) (range P.b ∩ W) c (range ∘ D.lower)
      (range ∘ D.upper) (torus (Fin.cons (range P.a ∩ W) fun i => e '' (range ∘ D.lower) i))
      (torus (Fin.cons (range P.b ∩ W) fun i => e '' (range ∘ D.upper) i)) ξ η :=
    { contMDiffOn := he, contMDiffOn_symm := hes, isOpen := hW, disjoint := hd
      lower_new := inter_subset_right, upper_new := inter_subset_right, inter_eq := hinter
      lower_source := fun i q hq => ⟨mem_univ q, hle i hq⟩
      upper_source := fun i q hq => ⟨mem_univ q, hue i hq⟩
      torus_lower := rfl, torus_upper := rfl, cross := hcross
      flat_lower := flatCoord_restrict hW hA, flat_upper := flatCoord_restrict hW hB }
  set φ' := φ.restrOpen W hW
  have hφ' : IsCrossingCoord φ' W (range P.a ∩ W) (range P.b ∩ W) c :=
    { mem_source := ⟨hφ.mem_source, hcW⟩
      apply_self := hφ.apply_self
      source_subset := fun q hq => hq.2
      contMDiffOn := hφ.contMDiffOn.mono fun q hq => hq.1
      contMDiffOn_symm := hφ.contMDiffOn_symm.mono fun q hq => hq.1
      mem_left_iff := fun q hq =>
        ⟨fun h => (hφ.mem_left_iff q hq.1).1 h.1, fun h => ⟨(hφ.mem_left_iff q hq.1).2 h, hq.2⟩⟩
      mem_right_iff := fun q hq =>
        ⟨fun h => (hφ.mem_right_iff q hq.1).1 h.1,
          fun h => ⟨(hφ.mem_right_iff q hq.1).2 h, hq.2⟩⟩ }
  -- the piece, where the tori of the larger diagram are glued
  set σ := splitChart (d := D.d) e hW hd
  set Θ := (OpenPartialHomeomorph.refl (SymmetricProductSpace D.Surface (D.d + 1))).restrOpen
    σ.target σ.open_target
  have hΘ : ∀ (γ : Fin D.d → Circle → D.Surface) (a : Circle → D.Surface),
      (∀ i, range (γ i) ⊆ U) → ∀ z ∈ Θ.source,
      Θ z ∈ torus (range ∘ (Fin.cons a γ : Fin (D.d + 1) → Circle → D.Surface)) ↔
        z ∈ torus (Fin.cons (range a ∩ W) fun i => e '' (range ∘ γ) i) := by
    intro γ a hγ z hz
    have hz' : z ∈ σ.target := hz.2
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ piece D.d e W, gluePoint e q = z :=
      ⟨_, splitChart_source e hW hd ▸ σ.map_target hz', σ.right_inv hz'⟩
    rw [show (range ∘ (Fin.cons a γ : Fin (D.d + 1) → Circle → D.Surface)) =
      Fin.cons (range a) (range ∘ γ) from Fin.comp_cons range a γ,
      show (fun i => e '' (range ∘ γ) i) = range ∘ γ from funext fun i => image_id' _]
    show gluePoint (OpenPartialHomeomorph.refl D.Surface) (q.1, q.2) ∈ _ ↔
      gluePoint (OpenPartialHomeomorph.refl D.Surface) (q.1, q.2) ∈ _
    rw [gluePoint_mem_torus_cons_iff (a := range ∘ γ) hUW hγ (fun r hr => (hq.1 r hr).2) hq.2,
      gluePoint_mem_torus_cons_iff (a := range ∘ γ) hUW hγ (fun r hr => (hq.1 r hr).2) hq.2]
    exact ⟨fun h => ⟨h.1, h.2, hq.2⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have hmemΘ : ∀ x : SymmetricProductSpace D.Surface D.d, (∀ r ∈ points x, r ∈ U) →
      gluePoint e (x, c) ∈ Θ.source := fun x hx => by
    refine ⟨mem_univ _, ?_⟩
    rw [← coe_splitChart e hW hd]
    exact σ.map_source (by rw [splitChart_source]; exact ⟨fun r hr => ⟨mem_univ r, hx r hr⟩, hcW⟩)
  have happ : ∀ x : SymmetricProductSpace D.Surface D.d,
      gluePoint e (x, c) = appendPoint (x, c) := fun x =>
    congrArg (fun y => appendPoint (y, c)) (map_id' x)
  have hs' : ∀ z, ∀ r ∈ points (u z), r ∈ e.source := fun z r hr => ⟨mem_univ r, hs z r hr⟩
  have hglue : glueDisk e c u = appendDisc u c :=
    ContinuousMap.ext fun z => (glueDisk_apply hs' z).trans (happ _)
  have htori : ∀ x : D.Generator, ∀ r ∈ points (x : SymmetricProductSpace D.Surface D.d), r ∈ U :=
    fun x r hr => by
      obtain ⟨g, hg, hgx⟩ := x.2.1
      obtain ⟨k, rfl⟩ := mem_points_mk.1 (hgx ▸ hr)
      exact hle k (hg k)
  have hJ : A.IsPath (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) :=
      A.isPath_complexStructurePath
  have hJ' : A'.IsPath
      (complexStructurePath (d := D.d + 1) (SymmetricProductSpace D.Surface (D.d + 1))) :=
    A'.isPath_complexStructurePath
  have hsplit := isSplit_complexStructurePath D he hes W
  obtain ⟨hacs, hwd, hcl, hhol⟩ := id hu
  have hw : appendDisc u c ∈ moduliSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (complexStructurePath (d := D.d + 1) (SymmetricProductSpace D.Surface (D.d + 1)))
      (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
      (P.generatorEquiv (t, ⟨c, hc⟩) : SymmetricProductSpace D.Surface (D.d + 1))
      (P.generatorEquiv (t', ⟨c, hc⟩)) (P.liftClass ⟨c, hc⟩ ψ) := by
    refine ⟨hJ'.1, isWhitneyDisk_appendDisc (fun _ => P.appendPoint_mem_lower hc.1)
      (fun _ => P.appendPoint_mem_upper hc.2) hwd, ?_, ?_⟩
    · subst hcl
      rfl
    · rw [← hglue]
      exact isHolomorphicDisk_glueDisk he hes hsplit hcW (fun _ _ _ _ => rfl) hs' hhol
  refine ⟨hw, fun O' hO' hwO' => ?_⟩
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A t t'
      ⟨(complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)), hJ⟩ u
    ((TR.mem_moduliSpace_iff_isDisc (A := A)
        (J := ⟨(complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)), hJ⟩)).1
            hu).1
  have hT' := isTamedPath_of_isPath hJ'
  obtain ⟨⟨K, J₀, h1, h2, h3⟩, hscaled⟩ := carriesCrossed_scaledPath (φ := φ')
      (J := (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))) he hes hd
    hT' hsplit fun _ _ _ _ _ => rfl
  have hθ : ∀ τ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  refine hasDiskSign_crossed (Θ := Θ) (θ := Real.smoothTransition)
    (P := fun τ => Scaling.scaledPath (fun _ _ => Real.smoothTransition τ)
      (complexStructurePath (d := D.d + 1) (SymmetricProductSpace D.Surface (D.d + 1))))
    D.d_pos hp hp' hsys hflat hφ' hφd contMDiffOn_id contMDiffOn_id (hΘ D.lower P.a hle)
    (hΘ D.upper P.b hue) hF hF' (fun z hz _ v => ?_) (fun z hz _ v => ?_)
    (fun z hz _ => hangle z hz) (isStraightJoining_const A.toNearlySymmetricData hJ 0)
    (isStraightJoining_const A'.toNearlySymmetricData hJ' 0) hJ' (fun _ _ => rfl) (fun _ _ => rfl)
    (fun τ _ => hT'.scaled (hθ τ))
    (Orientation.continuous_scaledPath hT' Real.smoothTransition.contDiff hθ).continuousOn
    (by simp only [Real.smoothTransition.one]; rfl)
    (Eventually.of_forall fun z s v => ?_) Real.smoothTransition.contDiff hθ
    Real.smoothTransition.zero Real.smoothTransition.one
    ⟨K, J₀, h1, h2, fun s hs z _ w => h3 s hs z (mem_univ z) w⟩ (fun τ _ => ?_)
    hu hsm hends hreg (fun z => ⟨hs' z, hmemΘ _ (hs z)⟩) (hmemΘ _ (htori t)) (hmemΘ _ (htori t'))
    (happ _).symm (happ _).symm hw (fun z => (happ _).symm) h huO hO' hwO'
  · rw [show pushDeriv Θ _ = ContinuousLinearMap.id ℝ _ from mfderiv_id]
    exact hFα z hz v
  · rw [show pushDeriv Θ _ = ContinuousLinearMap.id ℝ _ from mfderiv_id]
    exact hFβ z hz v
  · show Scaling.scaleToI (Real.smoothTransition 0) _ v = _
    rw [Real.smoothTransition.zero, Scaling.scaleToI_zero]
    rfl
  · obtain ⟨K', J₁, k1, k2, k3⟩ := hscaled _ (hθ τ)
    exact ⟨K', J₁, k1, k2, fun s hs z _ w => k3 s hs z (mem_univ z) w⟩

/-- **Signs with a straight crossing appended**: in a finger model each disc of a polygon and the
disc with a common point of the new circles appended have one sign at the complex structures. -/
theorem hasAppendedSigns_of_straight {H V L : Set D.Surface} {j : Fin D.k} {x₀ y₀ : D.Surface}
    (hm : P.IsFingerModel H V L j x₀ y₀) (hcross : HasStraightCrossings (range P.a) (range P.b))
    (u : ↥(range P.a ∩ range P.b)) : HasAppendedSigns P u := by
  intro A A'
  obtain ⟨c, hc⟩ := u
  obtain ⟨φ, hφ⟩ := hcross c hc
  obtain ⟨c', hne, hinter⟩ : ∃ c', c ≠ c' ∧ range P.a ∩ range P.b = {c, c'} := by
    have h := hm.range_inter ▸ hc
    rcases h with rfl | rfl
    · exact ⟨y₀, hm.ne, hm.range_inter⟩
    · exact ⟨x₀, hm.ne.symm, hm.range_inter.trans (pair_comm _ _)⟩
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion (D.d + 1)
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  obtain ⟨ξ, η, F', hF', hcr, hA, hB, hφd, hFα, hFβ, hangle⟩ := exists_pairFramedTori
    (a := range ∘ D.lower) (b := range ∘ D.upper)
    (Tα := torus (range ∘ P.addPair.lower)) (Tβ := torus (range ∘ P.addPair.upper)) hF
    (fun i => isCompact_range (D.isCurveFamily_lower.continuous i))
    (fun i => isCompact_range (D.isCurveFamily_upper.continuous i))
    (P.addPair.contMDiff_lower 0) (P.addPair.contMDiff_upper 0)
    (P.addPair.isCurveFamily_lower.continuous 0) (P.addPair.isCurveFamily_upper.continuous 0)
    (P.addPair.isCurveFamily_lower.injective 0) (P.addPair.isCurveFamily_upper.injective 0)
    (fun s => P.addPair.isCurveFamily_lower.velocity_ne_zero 0 s)
    (fun s => P.addPair.isCurveFamily_upper.velocity_ne_zero 0 s)
    P.transverse P.a_disjoint P.b_disjoint P.a_disjoint_upper hinter hne hφ
    (congrArg torus (Fin.comp_cons range P.a D.lower))
    (congrArg torus (Fin.comp_cons range P.b D.upper))
  refine ⟨orientationOfSigns (isSignSystem_restrictSigns D.d_pos hsys)
      (isNormalised_restrictSigns D.d_pos hins) hF fun _ hK => isTamedPath_of_isPath hK,
    orientationOfSigns hsys hins hF' fun _ hK => isTamedPath_of_isPath hK, ?_⟩
  intro t t' g hg ψ O ε hψ hO hε ψ' O' hψ' hO'
  -- the value of the domain at the crossing is zero, so its discs avoid it
  obtain ⟨hclass, hgw, hpoly⟩ := id hg
  obtain ⟨φg, hφg, -⟩ := hclass
  obtain ⟨-, hgj⟩ := hm.toIsFinger.apply_eq hc (eventually_domain_eq D hφg)
  have hgc : g c = 0 := by rw [← hgj, hgw j]
  have hcoff : c ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    intro h
    simp only [curveUnion, mem_union, mem_iUnion, Function.comp_apply] at h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    exacts [(P.notMem_old hc i).1 hi, (P.notMem_old hc i).2 hi]
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨u₀, hu₀, rfl⟩ := id hO
  have hcu : ∀ z, c ∉ points (u₀ z) := by
    obtain ⟨-, hwd, hcl, hhol⟩ := hu₀
    exact notMem_points_of_multiplicity_zero (fun i => (P.notMem_old hc i).1)
      (fun i => (P.notMem_old hc i).2)
      ⟨univ, isOpen_univ, fun _ _ => mem_univ _, fun _ _ _ _ _ => rfl⟩ hwd hhol
      (hcl.symm ▸ (hψ c hcoff 0).2 hgc.symm)
  obtain ⟨-, hreg⟩ := NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A (p := 3) hp
    (by norm_num) (TR.hasDiscIndex_of_smooth hp (by norm_num) (TR.hasSmoothDiscs A)) hpoly
  obtain ⟨hw, hsign⟩ := hasDiskSign_appended hp (by norm_num) A A' hsys hins hF hF' hφ hcr hA hB
    hφd hFα hFβ hangle hc hu₀ (hreg ψ hψ u₀ hu₀) hcu (O := {v | IsTranslate u₀ v})
    (IsTranslate.refl u₀) hε
  -- the appended disc is the only orbit of the polygon
  obtain ⟨hone, -⟩ := NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A' (p := 3) hp
    (by norm_num) (TR.hasDiscIndex_of_smooth hp (by norm_num) (TR.hasSmoothDiscs A'))
    (hm.isPolygonClass_append ⟨c, hc⟩ hg).2.2
  obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.1 hone
  obtain rfl : O' = {v | IsTranslate (appendDisc u₀ c) v} :=
    (mem_singleton_iff.1 (hQ.le (mem_iUnion₂.2 ⟨ψ', hψ', hO'⟩))).trans
      (mem_singleton_iff.1 (hQ.le (mem_iUnion₂.2
        ⟨P.liftClass ⟨c, hc⟩ ψ, P.isDomain_liftClass hψ, appendDisc u₀ c, hw, rfl⟩))).symm
  obtain rfl := FloerAnalysis.eq_of_mem_unparametrizedModuli hO'
    ⟨appendDisc u₀ c, hw, rfl⟩
  exact hsign _ hO' (IsTranslate.refl _)

end FarFloer.Signs

end
