/-
Lemmas only: the rank of the hat homology of the manifold of the knot of a link.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.LevelRanks
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.ReadRanks
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.ReferenceShift
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ReadDiagrams
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.FreeSystems
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.OneHandles
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Compact
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.Diagrams
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.Gradings
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.GenusZeroDiagram
import Canon.FurtherNotions.KnotFloer.LinkHatHomology

/-!
# The rank of the homology of a connected sum

A link with `m + 1` components in the three-sphere becomes a knot in the connected sum of `m` copies
of `S² × S¹`.  On every admissible diagram of that knot the hat homology has dimension `2 ^ m`.

## Main results

* `ComparisonTheorems.HatHomology.exists_free_bigraded`: a diagram with free homology.
* `ComparisonTheorems.HatHomology.finrank_hatDifferential`: the dimension on every diagram.
-/

open scoped Manifold ContDiff ENNReal
open Set Finsupp Module HeegaardFloer FloerAnalysis FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer
open FarFloer.Signs FurtherProofs.RibbonDiagrams FurtherProofs.InvolutiveCobordism
open FarFloer.Based (Systems NearlySymmetricData)

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **The total dimension** of two finite complexes modulo two is the same if they have the same
homology in every degree, up to a shift of the degrees. -/
theorem finrank_differentialHomology_eq {α β : Type*} [Finite α] [Finite β]
    {d : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)} {d' : (β →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)}
    {M : α → ℤ} {M' : β → ℤ} (hM : ∀ x, ∀ y ∈ (d (single x 1)).support, M y = M x - 1)
    (hM' : ∀ x, ∀ y ∈ (d' (single x 1)).support, M' y = M' x - 1) {c : ℤ}
    (h : ∀ m, Nonempty (supportedHomology d {x | M x = m} {x | M x = m + 1} ≃ₗ[ZMod 2]
      supportedHomology d' {x | M' x = m + c} {x | M' x = m + c + 1})) :
    finrank (ZMod 2) (differentialHomology d) = finrank (ZMod 2) (differentialHomology d') := by
  obtain ⟨e⟩ := nonempty_cyclesModBoundaries_equiv_univ d
  obtain ⟨e'⟩ := nonempty_cyclesModBoundaries_equiv_univ d'
  refine e.finrank_eq.trans (Eq.trans ?_ e'.finrank_eq.symm)
  rw [← (free_and_finsum_finrank fun x => (mem_supported _ _).2 (hM x)).2,
    ← (free_and_finsum_finrank fun x => (mem_supported _ _).2 (hM' x)).2]
  exact (finsum_congr fun m => (h m).some.finrank_eq).trans (finsum_comp_equiv (Equiv.addRight c)
    (f := fun m => finrank (ZMod 2) (supportedHomology d' {x | M' x = m} {x | M' x = m + 1})))

/-- The groups of a complex with at most one generator have total rank at most one. -/
theorem finsum_finrank_supportedHomology_le_one {α : Type*} [Subsingleton α]
    (d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)) (M : α → ℤ) :
    ∑ᶠ e, finrank ℤ (supportedHomology d {x | M x = e} {x | M x = e + 1}) ≤ 1 := by
  have h₀ : ∀ e ∉ range M, finrank ℤ (supportedHomology d {x | M x = e} {x | M x = e + 1}) = 0 :=
    fun e he => by
      have := subsingleton_supportedHomology_of_notMem (D := d) he {x | M x = e + 1}
      exact finrank_zero_of_subsingleton
  rcases isEmpty_or_nonempty α with h | ⟨⟨x⟩⟩
  · rw [finsum_eq_zero_of_forall_eq_zero fun e => h₀ e fun ⟨x, _⟩ => h.elim x]
    exact zero_le_one
  have := Fintype.ofFinite α
  rw [finsum_eq_single _ (M x) fun e he => h₀ e fun ⟨y, hy⟩ => he (Subsingleton.elim y x ▸ hy.symm)]
  exact (Submodule.finrank_quotient_le _).trans ((Submodule.finrank_le _).trans
    ((finrank_finsupp_self ℤ).le.trans (Fintype.card_le_one_iff_subsingleton.2 ‹_›)))

/-- **One total dimension.**  Let all generators of a filtered diagram be joined, and let it have
partners for another filtered diagram with gradings.  At a regular path of the latter the homology
modulo two, if it is not zero, has the dimension of the former's at generic paths. -/
theorem finrank_eq_of_hasPartners {P D : PointedDiagram} {q : P.Surface} {z : D.Surface}
    {M₀ A₀ : P.Generator → ℤ} (h₀ : IsBigraded P {q} M₀ A₀) (hP : BP.IsFiltered ⟨P, {q}⟩)
    (hD : BP.IsFiltered ⟨D, {z}⟩)
    (h : HasPartners ⟨toBasedDiagram P, {q}⟩ ⟨toBasedDiagram D, {z}⟩) (𝒟 : AnalyticData P)
    {A : AnalyticData D} (o : Systems (toBasedData A)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : (toBasedDiagram D).IsHatRegular p J)
    {N : GradedPart (toBasedDiagram D) {z}} (hN : N.gens = univ) {b₀ : ℤ × ℤ}
    (hb₀ : levelRank (D.hatDifferential J) N.maslov N.alexander b₀ ≠ 0) :
    (toBasedData 𝒟).HoldsForGenericPath fun J₀ =>
      finrank (ZMod 2) (differentialHomology (P.hatDifferential J₀)) =
        finrank (ZMod 2) (differentialHomology (D.hatDifferential J)) := by
  have : Finite P.Generator := P.finite_generator
  have : Finite D.Generator := D.finite_generator
  have hz : ∀ p ∈ ({z} : Finset D.Surface), p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j) :=
    fun _ hp => BP.notMem_circleSet_of_vanishesOnPeriodic hD.2 hp
  refine NearlySymmetricData.HoldsForGenericPath.mono (exists_shift_of_hasPartners h₀ hP hD h 𝒟 o hp
    hp' hJ hr (Or.inr ⟨b₀, (N.rank_eq_levelRank hN b₀).trans_ne hb₀⟩)) ?_
  rintro J₀ ⟨c, hc, -⟩
  refine finrank_differentialHomology_eq (M := M₀) (c := c.1) (fun x y hy => ?_) (fun x y hy =>
    (N.maslov_of_mem_support hD.1 hp hp' o hJ hr hz (hN.ge (mem_univ x)) hy).2) fun m => ?_
  · have := sub_eq_of_isBigraded h₀ (PointedDiagram.hasDegreeDifference_of_mem_support hy)
    omega
  · have h := hc m
    rwa [hN, univ_inter, univ_inter] at h

/-- A one-handle adds a circle to a diagram. -/
theorem d_eq_of_isNearHandle {D E : PointedDiagram} (h : IsNearHandle D E) : E.d = D.d + 1 := by
  obtain ⟨c, hc, hdis, m, -, hd, -⟩ := h
  exact hd.symm

/-- **Crossed systems of the knot of a link.**  The manifold of the knot of a link with `l`
components has a diagram with crossed systems when that of the link has one, with `l - 1` circles
more. -/
theorem exists_hasCrossedSystems_of_isKnotification {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {l : ℕ}
    {o : Manifold.Orientation (𝓡 3) X} {L : Knot.Link (𝓡 3) X l} {o' : Manifold.Orientation (𝓡 3) Y}
    {K' : Knot.Link (𝓡 3) Y 1} (h : IsKnotification o' K' o L) : ∀ [CompactSpace X]
      {D : PointedDiagram}, IsBasedDiagramOf ⟨X, o⟩ D → HasCrossedSystems D →
      ∃ (_ : CompactSpace Y) (E : PointedDiagram), IsBasedDiagramOf ⟨Y, o'⟩ E ∧
        HasCrossedSystems E ∧ E.d + 1 = D.d + l := by
  induction h with
  | knot => exact fun hD hc => ⟨‹_›, _, hD, hc, rfl⟩
  | join h _ ih =>
    intro _ D hD hc
    have := hD.1
    obtain ⟨_, hconn⟩ := h.compactSpace_connectedSpace
    obtain ⟨S, i, B, -, h₁, h₂, h₃, h₄, h₅, -⟩ := h
    obtain ⟨E, hE, hb⟩ := exists_isNearHandle_isBasedDiagramOf
      (N := ⟨_, _⟩) ⟨hconn, S, i, B, h₁, h₂, h₃, h₄, h₅⟩ hD
    obtain ⟨hY, F, hF, hcF, hd⟩ := ih hb (hc.of_isNearHandle hD.2.1 hE)
    exact ⟨hY, F, hF, hcF, by rw [hd, d_eq_of_isNearHandle hE]; ring⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {m : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)

include hK

/-- **A diagram with free homology** of the knot of a link with `m + 1` components: it has gradings
and a system of orientations for which the hat group is free of rank `2 ^ m`. -/
theorem exists_free_bigraded :
    ∃ (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1) (z : D.Surface) (M A : D.Generator → ℤ)
      (or : D.Orientations), Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K ∧
      D.IsAdmissible ∧ IsBigraded (AnalyticBridge.pointed D hd) {z} M A ∧
      D.HoldsForGenericPath fun J => Module.Free ℤ (D.integralHomology or J .hat univ) ∧
        finrank ℤ (D.integralHomology or J .hat univ) = 2 ^ m := by
  obtain ⟨D, hd, z, M, A, hD, hF, h⟩ := hK.exists_bigraded
  have hDA := isAdmissible_of_isFiltered hF
  obtain ⟨_, F, hF', hc, hFd⟩ := exists_hasCrossedSystems_of_isKnotification hK
    (D := CliffordDiagram.diagram) ⟨Manifold.connectedSpace_sphere 3, rfl, _, _, _,
      CliffordDiagram.isComplexHeegaardDiagram⟩ hasCrossedSystems_clifford
  change F.d + 1 = 1 + (m + 1) at hFd
  obtain ⟨or, hor⟩ := exists_free_orientations_of_hasCrossedSystems (N := ⟨Y, o⟩) hF' hc D
    (by omega) hDA h.joined
  rw [show F.d - 1 = m by omega] at hor
  exact ⟨D, hd, z, M, A, or, hD, hDA, h, hor⟩

/-- **The dimension of the hat homology** on every admissible diagram of the knot of a link with
`m + 1` components whose generators are all joined. -/
theorem finrank_hatDifferential {E : PointedDiagram} {y : E.Surface} (hk : E.k = 1)
    (hE : E.IsKnotDiagramOf o (fun _ => y) K) (hA : E.IsAdmissible) (ℰ : AnalyticData E)
    {M A : E.Generator → ℤ} (h : IsBigraded E {y} M A) :
    ℰ.HoldsForGenericPath fun J =>
      finrank (ZMod 2) (differentialHomology (E.hatDifferential J)) = 2 ^ m := by
  have : Finite E.Generator := E.finite_generator
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  -- one diagram with free homology of this rank
  obtain ⟨D, hd, z, M', A', or, hD, hDA, h', hor⟩ := exists_free_bigraded hK
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨J, ⟨hf, hJr⟩, hr, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hd hor
      (NearlySymmetricData.HoldsForGenericPath.and_isPath
        (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp')))
  have hz := mem_offCurves_of_isKnotDiagram hD
  have hMA := isRelativeGrading_of_isBigraded hz h'
  have hr' := finrank_differentialHomology hd hDA hp hp' or hJ hr hf
  rw [hJr] at hr'
  obtain ⟨b, hb⟩ := exists_levelRank_ne_zero hd hDA hp hp' or hJ hr hz hMA hf (by
    have : Nontrivial (differentialHomology (hatAt D J D.basepoint)) :=
      nontrivial_of_finrank_pos (hr' ▸ pow_pos two_pos m)
    by_contra! hv
    exact (Submodule.Quotient.nontrivial_iff.1 this) (top_unique fun v _ => hv v.1 v.2))
  have hE' := isFiltered_and_arePartners_of_isKnotification hK hk hE hA rfl
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hD) (AnalyticBridge.isAdmissible_pointed D hd hDA)
  refine NearlySymmetricData.HoldsForGenericPath.mono (finrank_eq_of_hasPartners h hE'.1
    (isFiltered_pointed hd hD hK (AnalyticBridge.isAdmissible_pointed D hd hDA)) hE'.2.1 ℰ
    (A := AnalyticBridge.data D hd) or hp hp' hJ hr (N := gradedPart hd hz hMA) rfl (b₀ := b) (by
      rw [hatDifferential_pointed]
      exact hb)) fun J₀ hJ₀ => ?_
  rw [hJ₀, hatDifferential_pointed, hr']

variable {D : AnalyticDiagram o} {z : D.Surface}
  (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)

include hD

/-- The knot of a link with more than one component has no diagram without circles. -/
theorem eq_zero_of_genus_eq_zero (hg : D.genus = 0) : m = 0 := by
  have hs := D.isDiagram.isPointed.isHeegaardSplitting
  have := hs.compactSpace
  have := hs.connectedSpace
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨E, y, hk, hE, hA, hsub⟩ := exists_isKnotDiagramOf_subsingleton hD hg
  obtain ⟨ℰ⟩ := Diag.nonempty_analyticData E
  -- one diagram with free homology of this rank
  obtain ⟨F, hd, q, M, A, or, hF, hFA, h, hor⟩ := exists_free_bigraded hK
  have hq := mem_offCurves_of_isKnotDiagram hF
  have hMA := isRelativeGrading_of_isBigraded hq h
  -- a diagram with one generator has the same groups
  obtain ⟨o, ho⟩ := (isFiltered_and_arePartners_of_isKnotification hK hk hE hA rfl
    (AnalyticBridge.isKnotDiagramOf_pointed F hd hF)
    (AnalyticBridge.isAdmissible_pointed F hd hFA)).2.1 (toBasedData ℰ)
      (toBasedData (AnalyticBridge.data F hd)) or
  obtain ⟨N, hN⟩ := ho (gradedPart hd hq hMA)
  obtain ⟨J, ⟨hf, hJr⟩, hsame, hr, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hd hor
      (NearlySymmetricData.HoldsForGenericPath.and hN
        (NearlySymmetricData.HoldsForGenericPath.and_isPath
          (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData F hd) hp hp'))))
  obtain ⟨J₀, hJ₀, -⟩ := (toBasedData ℰ).exists_of_holdsForGenericPath hsame hsame
  have hsum := (finrank_group_univ hd hFA hp hp' or hJ hr hq hMA hf).2.trans hJr
  rw [finsum_congr fun e => (hJ₀ univ ordConnected_univ e).some.finrank_eq] at hsum
  have : Subsingleton ↥(N.levels univ) :=
    ⟨fun a b => Subtype.ext (Subtype.ext (hsub.elim a.1.1 b.1.1))⟩
  by_contra hm
  exact absurd (hsum.symm.le.trans (finsum_finrank_supportedHomology_le_one _ _))
    (not_le.2 (Nat.one_lt_two_pow hm))

/-- **The groups without marks** on an admissible diagram of the knot of a link with `m + 1`
components, for the system of orientations with free homology: their ranks add up to `2 ^ m`, and
the greatest degree of a rank that is not zero is the greatest degree modulo two. -/
theorem holdsForGenericPath_finrank_group (hd : 0 < D.genus + 1 - 1) (hA : D.IsAdmissible)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (or : D.Orientations) :
    D.HoldsForGenericPath fun J => Module.Free ℤ (D.integralHomology or J .hat univ) →
      ∀ M A, (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint z M A) →
        IsLinkHatHomology.HasTopDegreeZero (hatAt D J D.basepoint) M →
      ∑ᶠ e, finrank ℤ ((gradedPart hd hz h).group
          (A := toBasedData (AnalyticBridge.data D hd)) or J univ e) = 2 ^ m ∧
        finrank ℤ ((gradedPart hd hz h).group
          (A := toBasedData (AnalyticBridge.data D hd)) or J univ 0) ≠ 0 ∧
        ∀ e, 0 < e → finrank ℤ ((gradedPart hd hz h).group
          (A := toBasedData (AnalyticBridge.data D hd)) or J univ e) = 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  -- one diagram with free homology of this rank
  obtain ⟨F, hdF, y, M₀, A₀, or₀, hF, hFA, h₀, hor⟩ := exists_free_bigraded hK
  have hA' := AnalyticBridge.isAdmissible_pointed D hd hA
  obtain ⟨hF', e⟩ := isFiltered_and_arePartners_of_isKnotification hK rfl
    (AnalyticBridge.isKnotDiagramOf_pointed F hdF hF)
    (AnalyticBridge.isAdmissible_pointed F hdF hFA) rfl
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hD) hA'
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_of_data D hd
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp'))) ?_
  rintro J ⟨hr, hJ⟩ hf M A h htop
  obtain ⟨b, hb⟩ := exists_levelRank_ne_zero hd hA hp hp' or hJ hr hz h hf
    (htop.1.imp fun _ hv => hv.2)
  obtain ⟨J₀, ⟨hf₀, hJr⟩, hJ₀, hr₀, hJ'⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hdF hor
      (NearlySymmetricData.HoldsForGenericPath.and (finrank_eq_of_hasPartners h₀ hF'
        (isFiltered_pointed hd hD hK hA') e.1 (AnalyticBridge.data F hdF)
          (A := AnalyticBridge.data D hd) or hp hp' hJ hr (N := gradedPart hd hz h) rfl (b₀ := b)
          (by
            rw [hatDifferential_pointed]
            exact hb))
        (NearlySymmetricData.HoldsForGenericPath.and_isPath
          (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData F hdF) hp hp'))))
  rw [hatDifferential_pointed, hatDifferential_pointed,
    finrank_differentialHomology hdF hFA hp hp' or₀ hJ' hr₀ hf₀, hJr,
    finrank_differentialHomology hd hA hp hp' or hJ hr hf] at hJ₀
  have key := finrank_group_univ_ne_zero_iff hd hA hp hp' or hJ hr hz h hf
  exact ⟨(finrank_group_univ hd hA hp hp' or hJ hr hz h hf).2.trans hJ₀.symm, (key 0).2 htop.1,
    fun e he => by_contra fun hne => he.not_ge (htop.2 ((key e).1 hne))⟩

end ComparisonTheorems.HatHomology

end
