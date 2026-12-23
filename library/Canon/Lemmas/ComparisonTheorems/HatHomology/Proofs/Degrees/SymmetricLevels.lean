/-
Lemmas only: the greatest degrees for the two basepoints of a diagram of the knot of a link.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.ExchangedPart
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.GridSymmetry
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.LevelRanks
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.ReferenceShift
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.KnotPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ReadGroups
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.RegionPartners
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TorusPieces
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.BigradedDiagram
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.LinkReference
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.SignedSquare
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.TopDegree
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.SupportedExtension
import Canon.FurtherNotions.KnotFloer.LinkHatHomology

/-!
# The degrees for the two basepoints

A diagram of the knot of a link has a hat complex for each of its two basepoints.  Both have the
same associated graded complex, and both are equivalent to the hat complex of one reference diagram.
So the ranks modulo two are symmetric up to a shift, and this is the shift of the degrees of the two
homologies.  The hat groups of a grid diagram are symmetric.  So, when the groups over the integers
are those of a grid diagram up to a shift of the Alexander grading, the greatest degree for the
second basepoint is twice this shift.

## Main results

* `ComparisonTheorems.HatHomology.holdsForGenericPath_rank_neg`: the symmetry of the ranks of a graded part.
* `ComparisonTheorems.HatHomology.holdsForGenericPath_isGreatest_second`: the greatest degree for the
  second basepoint.
-/

open Set Finsupp Module HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer FurtherNotions.SignedKnotFloer
open FarFloer.Signs (toBasedData toBasedDiagram)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **The shift of the second degree.**  A complex has over the integers the homology of symmetric
groups up to a shift, and ranks modulo two that are symmetric up to a shift and not all zero.  Then
one shift gives the other. -/
theorem fst_eq_of_levelRank_neg {α : Type*} [Finite α] {M A : α → ℤ}
    {d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)} {δ : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)}
    (hd : IsComplex d (fun b : ℤ × ℤ => supported ℤ ℤ {x | (M x, A x) = b}) (1, 0))
    (hδ : ∀ x y, levelPart A A δ (single x 1) y = (d (single x 1) y : ZMod 2)) {s : ℤ × ℤ}
    (hr : ∀ b : ℤ × ℤ, levelRank δ M A (b.1 - 2 * b.2, -b.2) = levelRank δ M A (b + s))
    {b₀ : ℤ × ℤ} (hb₀ : levelRank δ M A b₀ ≠ 0) {B : ℤ × ℤ → Type*} [∀ b, AddCommGroup (B b)]
    (hB : ∀ b, Nonempty (B (b.1 - 2 * b.2, -b.2) ≃+ B b)) {c : ℤ × ℤ}
    (h : ∀ b, Nonempty (supportedHomology d {x | (M x, A x) = b} {x | (M x, A x) = b + (1, 0)} ≃+
      B (b + c))) : s.1 = -(2 * c.2) := by
  let σ : ℤ × ℤ → ℤ × ℤ := fun b => (b.1 - 2 * b.2 - 2 * c.2, -b.2 - 2 * c.2)
  have hσ : ∀ b, σ (b + (1, 0)) = σ b + (1, 0) := fun b => by
    simp only [σ, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  have hσr : ∀ b, levelRank δ M A b = levelRank δ M A (σ b) := fun b => by
    have hdσ : IsComplex d (fun b : ℤ × ℤ => supported ℤ ℤ {x | (M x, A x) = σ b}) (1, 0) :=
      ⟨fun m m' hm => hd.map_mem _ _ (by rw [hm, hσ]), fun m => hd.sq _⟩
    obtain ⟨e⟩ := nonempty_supportedHomology_linearEquiv (fun b => toFinite _) (fun b => toFinite _)
      hd hdσ hδ hδ (fun b => by
        obtain ⟨e₁⟩ := h b
        obtain ⟨e₂⟩ := h (σ b)
        obtain ⟨e₃⟩ := hB (b + c)
        have hb : σ b + c = ((b + c).1 - 2 * (b + c).2, -(b + c).2) := by
          simp only [σ, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
          omega
        rw [hσ]
        exact ⟨(e₁.trans (e₃.symm.trans (hb ▸ e₂).symm)).toIntLinearEquiv⟩) b
    rw [hσ] at e
    exact e.finrank_eq
  -- the ranks are periodic, and only finitely many are not zero
  have key : ∀ b, levelRank δ M A (b + ((2 * c.2, 2 * c.2) + s)) = levelRank δ M A b := fun b => by
    rw [hσr b, ← add_assoc, ← hr]
    refine congrArg (levelRank δ M A) ?_
    simp only [σ, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  obtain ⟨b, hb, hmax⟩ := exists_max_image _ Prod.fst finite_support_levelRank ⟨b₀, hb₀⟩
  have h₁ := hmax _ ((key b).trans_ne hb)
  have h₂ := hmax (b - ((2 * c.2, 2 * c.2) + s)) ((key _).symm.trans_ne (by
    rw [sub_add_cancel]
    exact hb))
  simp only [Prod.fst_add, Prod.fst_sub] at h₁ h₂
  omega

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {m : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}

/-- **A reference diagram with gradings** of the knot of a link. -/
theorem exists_isReference_isBigraded (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ (P : PointedDiagram) (p : P.Surface) (M A : P.Generator → ℤ), IsReference o K P p ∧
      P.k = 1 ∧ p ∈ offCurves (range ∘ P.lower) (range ∘ P.upper) ∧ IsBigraded P {p} M A := by
  obtain ⟨P, -, -, hP, hA, -⟩ := exists_linkPointed_isTorusPiece L (Nat.le_add_left 1 m)
  obtain ⟨_, _, E, p, hk, hE, href, hp⟩ := exists_isReference_of_isKnotification hP hA hK
  have hz : Function.Injective P.z := by
    obtain ⟨H₁, H₂, ι, -, hL, -⟩ := hP
    exact hL.isPointed.2.basepoint_injective.of_comp
  obtain ⟨M, A, hMA⟩ := (hP.isValid hA).gradings
  obtain ⟨A₀, -, h₀, -⟩ := exists_isBigraded (hP.isValid hA) hz hMA
  obtain ⟨-, e, he⟩ := hE.exists_isBigraded (finite_range _)
    (disjoint_range_w_of_isDiagramOfLink hP)
  exact ⟨E, p, _, _, href, hk, hp, he _ _ h₀⟩

variable {D : AnalyticDiagram o} {z : D.Surface}

/-- **The second basepoint.**  For a generic path of an admissible diagram of the knot of a link the
disks that avoid the second basepoint give on every graded part the homology of a joined diagram at
generic paths, up to a shift of the gradings, if the ranks of the part are not all zero. -/
theorem holdsForGenericPath_exists_shift_second {P : PointedDiagram} {q : P.Surface}
    {M₀ A₀ : P.Generator → ℤ} (hP : IsReference o K P q) (hk : P.k = 1)
    (h₀ : IsBigraded P {q} M₀ A₀) (𝒟 : AnalyticData P)
    (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)
    (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissible) :
    D.HoldsForGenericPath fun J =>
      ∀ (N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) {z}) b₀, N.rank J b₀ ≠ 0 →
      (∀ x ∈ N.gens, ∀ y ∈ (hatAt D J z (single x 1)).support,
        N.maslov y - 2 * N.alexander y = N.maslov x - 2 * N.alexander x - 1) ∧
      (toBasedData 𝒟).HoldsForGenericPath fun J₀ => ∃ c : ℤ × ℤ,
        (∀ m, Nonempty (supportedHomology (P.hatDifferential J₀) {x | M₀ x = m} {x | M₀ x = m + 1}
          ≃ₗ[ZMod 2] supportedHomology (hatAt D J z)
            (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = m + c.1})
            (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = m + c.1 + 1}))) ∧
        ∀ b, N.rank J ((b + c).1 - 2 * (b + c).2, -(b + c).2) =
          levelRank (P.hatDifferential J₀) M₀ A₀ b := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  -- the exchanged diagram, with its basepoint moved to a marked point
  let E := exchanged hK hd
  obtain ⟨hF, -⟩ := isFiltered_and_arePartners hP hk rfl
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hK) (AnalyticBridge.isAdmissible_pointed D hd hD)
  obtain ⟨hE, e⟩ := isFiltered_and_arePartners hP hk rfl (isKnotDiagramOf_exchanged hK hd)
    (isAdmissible_exchanged hK hd hF)
  obtain ⟨w', hw, hw'⟩ := Grid.exists_marked_mem_region E (exchangedData hK hd)
  let E' := Grid.moveBasepoints E w' hw'
  have hE' : BP.IsFiltered ⟨E', {toConj D.Surface D.basepoint}⟩ :=
    ⟨(Grid.isAdmissible_moveBasepoints E w' hw').2 hE.1,
      (Grid.vanishesOnPeriodic_moveBasepoints E w' hw' _).2 hE.2⟩
  let 𝓔 : AnalyticData E' :=
    { marked := (conjugateDiagram D).marked
      nearDiagonal := (conjugateDiagram D).nearDiagonal
      metric := (conjugateDiagram D).metric
      isData := (exchangedData hK hd).isData
      meetsEveryRegion := (conjugateDiagram D).meetsEveryRegion
      disjoint_closure := (conjugateDiagram D).disjoint_closure
      w_mem := hw }
  have e' := e.1.trans (hasPartners_moveBasepoints hw' hE.1 fun _ hp =>
    BP.notMem_circleSet_of_vanishesOnPeriodic hE.2 hp)
  obtain ⟨or⟩ := FarFloer.Signs.nonempty_pointedOrientation 𝓔
  have h := FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and_isPath
    ((toBasedData 𝓔).holdsForGenericPath_isHatRegular (p := 3) hp hp')
  have h' : (conjugateDiagram D).HoldsForGenericPath fun J =>
      (toBasedDiagram E').IsHatRegular 3 J ∧ 𝓔.IsPath J := by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    rw [inter_univ]
    exact h
  have h'' : D.HoldsForGenericPath fun J =>
      (toBasedDiagram E').IsHatRegular 3
          (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) ∧
        𝓔.IsPath (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) :=
    holdsForGenericPath_of_conjugateDiagram D (fun J hJ =>
      (congrArg (fun J' : (conjugateDiagram D).StructurePath =>
        (toBasedDiagram E').IsHatRegular 3 J' ∧ 𝓔.IsPath J')
        (conjPath_symm_conjPath (isAntiBiholomorphic_conjugateHomeomorph D).symm J)).mpr hJ) h'
  have hac : D.HoldsForGenericPath fun J =>
      IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J :=
    ⟨univ, isOpen_univ, mem_univ _, univ, .univ, dense_univ, fun J _ => J.2.1.1⟩
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and h'' hac)
    fun J ⟨⟨hr, hJ⟩, hJc⟩ N b₀ hb₀ => ?_
  have hdiff : E'.hatDifferential (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) =
      E.hatDifferential (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) :=
    Grid.hatDifferential_moveBasepoints E w' hw' _
  obtain ⟨k₁, k₂⟩ := nonempty_supportedHomology_equiv_exchanged hK hd N hJc
  let N' := (exchangedPart hK hd N).moved hw'
  have k₂' : ∀ b, N'.rank (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) b =
      N.rank J (b.1 - 2 * b.2, -b.2) := fun b => by
    refine Eq.trans ?_ (k₂ b)
    change finrank (ZMod 2) (supportedHomology (levelPart _ _ (E'.hatDifferential _)) _ _) = _
    rw [hdiff]
    rfl
  have hz' : ∀ p ∈ ({toConj D.Surface D.basepoint} : Finset E'.Surface),
      p ∉ (⋃ i, range (E'.lower i)) ∪ ⋃ j, range (E'.upper j) := fun _ hp =>
    BP.notMem_circleSet_of_vanishesOnPeriodic hE'.2 hp
  have hne : N'.IsNonzero (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) :=
    Or.inr ⟨(b₀.1 - 2 * b₀.2, -b₀.2), by
      rw [k₂']
      simpa using hb₀⟩
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · have h := (N'.maslov_of_mem_support hE'.1 hp hp' or hJ hr hz' (x := conjugateGenerator D x)
      (y := conjugateGenerator D y) (by
        change (conjugateGenerator D).symm (conjugateGenerator D x) ∈ N.gens
        rwa [Equiv.symm_apply_apply]) (mem_support_iff.2 (by
        rw [hdiff]
        exact (hatDifferential_exchanged hK hd hJc x y).trans_ne (mem_support_iff.1 hy)))).2
    change N.maslov ((conjugateGenerator D).symm (conjugateGenerator D y)) -
      2 * N.alexander ((conjugateGenerator D).symm (conjugateGenerator D y)) =
        N.maslov ((conjugateGenerator D).symm (conjugateGenerator D x)) -
          2 * N.alexander ((conjugateGenerator D).symm (conjugateGenerator D x)) - 1 at h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  · refine FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.mono
      (exists_shift_of_hasPartners h₀ hP.isFiltered hE' e' 𝒟 or hp hp' hJ hr hne)
      fun J₀ ⟨c, h₁, h₂⟩ => ⟨c, fun m => ?_, fun b => (k₂' (b + c)).symm.trans (h₂ b)⟩
    have h := h₁ m
    rw [hdiff] at h
    exact ⟨h.some.trans (k₁ (m + c.1)).some⟩

/-- **Symmetric ranks.**  On every admissible diagram of the knot of a link, for a generic path, the
ranks modulo two of a graded part, if they are not all zero, are symmetric up to a shift, and this is
the shift of the degrees of the homologies for the two basepoints. -/
theorem holdsForGenericPath_rank_neg
    (hL : IsKnotification o K (Manifold.sphereOrientation 3) L)
    (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)
    (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissible) :
    D.HoldsForGenericPath fun J =>
      ∀ (N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) {z}) b₀, N.rank J b₀ ≠ 0 →
      (∀ x ∈ N.gens, ∀ y ∈ (hatAt D J z (single x 1)).support,
        N.maslov y - 2 * N.alexander y = N.maslov x - 2 * N.alexander x - 1) ∧
      ∃ s : ℤ × ℤ, (∀ b : ℤ × ℤ, N.rank J (b.1 - 2 * b.2, -b.2) = N.rank J (b + s)) ∧
        ∀ m, Nontrivial (supportedHomology (hatAt D J z)
            (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = m})
            (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = m + 1})) ↔
          Nontrivial (supportedHomology (hatAt D J D.basepoint)
            (N.gens ∩ {x | N.maslov x = m + s.1}) (N.gens ∩ {x | N.maslov x = m + s.1 + 1})) := by
  obtain ⟨P, q, M₀, A₀, hP, hk, -, h₀⟩ := exists_isReference_isBigraded hL
  obtain ⟨𝒟⟩ := Diag.nonempty_analyticData P
  obtain ⟨or⟩ := FarFloer.Signs.nonempty_pointedOrientation (AnalyticBridge.data D hd)
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨hF, e⟩ := isFiltered_and_arePartners hP hk rfl
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hK) (AnalyticBridge.isAdmissible_pointed D hd hD)
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_and_data hd
    (holdsForGenericPath_exists_shift_second hP hk h₀ 𝒟 hK hd hD)
    (FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and_isPath
      (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp'))) ?_
  rintro J ⟨h', hr, hJ⟩ N b₀ hb₀
  obtain ⟨hM', h'⟩ := h' N b₀ hb₀
  obtain ⟨J₀, ⟨c, h₁, h₂⟩, c', h₁', h₂'⟩ := (toBasedData 𝒟).exists_of_holdsForGenericPath
    (exists_shift_of_hasPartners h₀ hP.isFiltered hF e.1 𝒟 or hp hp' hJ hr (Or.inr ⟨b₀, hb₀⟩)) h'
  rw [hatDifferential_pointed] at h₁
  refine ⟨hM', c - c', fun b => ?_, fun m => ?_⟩
  · have h := (h₂' (b - c')).trans (h₂ (b - c')).symm
    rwa [sub_add_cancel, show b - c' + c = b + (c - c') by abel] at h
  · have h := ((h₁' (m - c'.1)).some.symm.trans (h₁ (m - c'.1)).some).toEquiv.nontrivial_congr
    rwa [sub_add_cancel, show m - c'.1 + c.1 = m + (c - c').1 by rw [Prod.fst_sub]; ring] at h

/-- **The greatest degree for the second basepoint.**  When the groups of a diagram of the knot of a
link over the integers are the hat groups of a grid diagram up to a shift of the Alexander grading,
the greatest degree of the homology for the second basepoint is twice the shift. -/
theorem holdsForGenericPath_isGreatest_second
    (hL : IsKnotification o K (Manifold.sphereOrientation 3) L)
    (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)
    (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissible) (or : D.Orientations) {n : ℕ}
    (G : _root_.Grid.Diagram n) (S : _root_.Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) :
    D.HoldsForGenericPath fun J => Module.Free ℤ (D.integralHomology or J .hat univ) →
      ∀ M A : D.Generator → ℤ,
      IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint z M A →
      IsLinkHatHomology.HasTopDegreeZero (hatAt D J D.basepoint) M → ∀ c : ℤ,
      (∀ b : ℤ × ℤ, Nonempty (IsHatHomology.piece (bothDifferential ℤ or J z) M A b.1 b.2 ≃+
        hatGroup G S u (b + (0, c)))) →
      IsGreatest (classDegrees (hatAt D J z) fun x => M x - 2 * A x) (2 * c) := by
  have hz := mem_offCurves_of_isKnotDiagram hK
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_and_data hd
    (AnalyticDiagram.holdsForGenericPath_and (holdsForGenericPath_rank_neg hL hK hd hD)
      (holdsForGenericPath_differential_comp_self hD (notMem_of_isKnotDiagram hK)))
    (FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and_isPath
      (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp'))) ?_
  rintro J ⟨⟨hs, hsq⟩, hr, hJ⟩ hf M A hMA htop c h
  have hset : ∀ b : ℤ × ℤ, {x | (M x, A x) = b} = {x | M x = b.1 ∧ A x = b.2} := fun b =>
    Set.ext fun _ => Prod.ext_iff
  have hset' : ∀ b : ℤ × ℤ, {x | (M x, A x) = b + (1, 0)} = {x | M x = b.1 + 1 ∧ A x = b.2} :=
    fun b => (hset _).trans (by rw [Prod.fst_add, Prod.snd_add, add_zero])
  obtain ⟨v, -, hv⟩ := htop.1
  obtain ⟨b₀, hb₀⟩ := exists_levelRank_ne_zero hd hD hp hp' or hJ hr hz hMA hf ⟨v, hv⟩
  -- the part of all generators
  let N := gradedPart hd hz hMA
  have hrank : ∀ b, N.rank J b = levelRank (hatAt D J D.basepoint) M A b := fun b => by
    rw [← hatDifferential_pointed hd]
    exact N.rank_eq_levelRank rfl b
  have hM := fun x y => N.maslov_of_mem_support (A := AnalyticBridge.data D hd)
    (AnalyticBridge.isAdmissible_pointed D hd hD) hp hp' or hJ hr
    (fun p hp => Finset.mem_singleton.1 hp ▸ hz) (x := x) (y := y) (mem_univ x)
  rw [hatDifferential_pointed] at hM
  obtain ⟨hM', s, hs, hm⟩ := hs N b₀ ((hrank b₀).trans_ne hb₀)
  simp only [hrank] at hs
  have hm : ∀ m, m ∈ classDegrees (hatAt D J z) (fun x => M x - 2 * A x) ↔
      m + s.1 ∈ classDegrees (hatAt D J D.basepoint) M := fun m => by
    rw [mem_classDegrees_iff (M := fun x => M x - 2 * A x) fun x => hM' x (mem_univ x),
      mem_classDegrees_iff (M := M) fun x y hy => (hM x y hy).2]
    have h := hm m
    rwa [show N.gens = univ from rfl, univ_inter, univ_inter, univ_inter, univ_inter] at h
  have key := fst_eq_of_levelRank_neg (M := M) (A := A) (d := bothDifferential ℤ or J z)
    (B := hatGroup G S u) (c := (0, c)) ⟨fun b b' hb v hv => ?_, fun b v _ =>
      LinearMap.congr_fun (hsq M A hMA or ℤ) v⟩
    (levelPart_hatAt_single_apply hd hD hp hp' or hJ hr hz hMA) hs hb₀
    (nonempty_hatGroup_addEquiv_neg G S u) fun b => ?_
  · have hm' : ∀ m, m ∈ classDegrees (hatAt D J z) (fun x => M x - 2 * A x) ↔
        m - 2 * c ∈ classDegrees (hatAt D J D.basepoint) M := fun m => by
      rw [hm, key, ← sub_eq_add_neg]
    exact ⟨(hm' _).2 (by rw [sub_self]; exact htop.1), fun m h =>
      sub_nonpos.1 (htop.2 ((hm' m).1 h))⟩
  · subst hb
    rw [hset] at hv ⊢
    exact bothDifferential_mem_supported hMA _ _ v (by simpa using hv)
  · rw [hset', hset]
    exact h b

end ComparisonTheorems.HatHomology

end
