/-
Lemmas only: the model stabilisation has partners for the diagram, and the diagram for the model.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.MatchedClasses
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ModelSystems
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths
import Canon.Lemmas.FloerAnalysis.Stab.Admissible

/-!
# Partners for the model stabilisation

Let the point of the connected sum lie in the region of a basepoint.  Every coherent system of the
diagram has one of the model, and every system of the model one of the diagram, such that for a
generic path and its split path the signed hat counts agree (Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, Theorem 10.1).  The gradings of the two
diagrams agree when there are as many marks as basepoints, so the two diagrams are partners of each
other.

## Main results

* `ComparisonTheorems.HatHomology.exists_systems_model`: systems and paths with equal counts.
* `ComparisonTheorems.HatHomology.matchesClasses_model`: the gradings along corresponding classes.
* `ComparisonTheorems.HatHomology.hasPartners_model`: the partners.
-/

open Set Metric Topology Function HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Stab FloerAnalysis.Orientation PointedDiagram FarFloer.Signs
open FarFloer.Based (IsHatClass)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace ComparisonTheorems.HatHomology

section Gradings

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- **Gradings along corresponding classes.**  Classes of the diagram and of the model whose domains
agree up to a constant have the same grading differences, for as many marks as basepoints. -/
theorem sub_eq_of_model {z : Finset D.Surface} {z₁ : Finset (ModelSurface c)}
    (hz₁ : (z₁ : Set (ModelSurface c)) = oldMap c '' z)
    (hzd : Disjoint (c.coord 0).source (z : Set D.Surface))
    (hzoff : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hcard : z.card = D.k)
    {x y : D.Generator} {φ : DiscClass D x y}
    {ψ : DiscClass (modelDiagram D c hc hdis) (modelGenerator hc hdis x) (modelGenerator hc hdis y)}
    {f : D.Surface → ℤ} {g : (modelDiagram D c hc hdis).Surface → ℤ} {μ ν n : ℤ}
    (hf : HasDomain φ f) (hg : HasDomain ψ g)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν)
    (hold : ∀ p ∈ (oldMap c).source, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
      g (oldMap c p) = f p + n)
    (hnew : ∀ t ∈ (newMap c).source, t ∉ range torusLower ∪ range torusUpper →
      g (newMap c t) = f (c.point 0) + n) :
    ν - 2 * ∑ i, g ((modelDiagram D c hc hdis).w i) = μ - 2 * ∑ i, f (D.w i) ∧
      ∑ q ∈ z₁, g q - ∑ i, g ((modelDiagram D c hc hdis).w i) =
        ∑ p ∈ z, f p - ∑ i, f (D.w i) := by
  classical
  obtain ⟨-, -, hw⟩ := notMem_coord_source D c hdis
  have hwo := fun i => oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hw i) (D.w_notMem i)
  have hzo := fun p hp => oldMap_mem_offCurves_model (hc := hc) (hdis := hdis)
    (fun h => Set.disjoint_left.1 hzd h (Finset.mem_coe.2 hp)) (hzoff p hp)
  have hz : z₁ = z.image (oldMap c) := Finset.coe_injective (by rw [Finset.coe_image, hz₁])
  have hinj : Set.InjOn (oldMap c) z := (oldMap c).injOn.mono fun p hp => (hzo p hp).1
  obtain ⟨ψ', g', hg', hold', hnew'⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
  obtain ⟨ν', hν', -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
    (modelDiagram D c hc hdis).crosses ψ'
  have h₁ : ν' = μ := maslovIndex_model_eq x y φ ψ' f g' μ ν' hold' hnew' hf hg' hμ hν'
  have h₂ : ν = ν' + 2 * n * D.k :=
    (modelDiagram D c hc hdis).isMaslovIndex_eq_add (μ := ν') (μ' := ν) hν' hν hg' hg
      (eqOn_model_of_translate hold' hnew' hold hnew)
  have h₃ : ∑ i, g ((modelDiagram D c hc hdis).w i) = ∑ i, f (D.w i) + D.k * n := by
    change ∑ i : Fin D.k, g (oldMap c (D.w i)) = _
    rw [Finset.sum_congr rfl fun i _ => hold _ (hwo i).1 (D.w_notMem i), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₄ : ∑ q ∈ z₁, g q = ∑ p ∈ z, f p + D.k * n := by
    rw [hz]
    refine (Finset.sum_image hinj).trans ?_
    rw [Finset.sum_congr rfl fun p hp => hold _ (hzo p hp).1 (hzoff p hp), Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, hcard]
  rw [h₃, h₄, h₂, h₁]
  constructor <;> ring

variable {z : Finset D.Surface} {z₁ : Finset (ModelSurface c)}
  (hz₁ : (z₁ : Set (ModelSurface c)) = oldMap c '' z)
  (hzd : Disjoint (c.coord 0).source (z : Set D.Surface))
  (hzoff : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hcard : z.card = D.k)

include hz₁ hzd hzoff hcard

/-- Every class of the diagram has one of the model with the same grading differences. -/
theorem matchesClasses_model :
    MatchesClasses ⟨toBasedDiagram D, z⟩ ⟨toBasedDiagram (modelDiagram D c hc hdis), z₁⟩
      (modelGenerator hc hdis) := fun x y φ μ f hμ hf => by
  obtain ⟨ψ, g, hg, hold, hnew⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
    (modelDiagram D c hc hdis).crosses ψ
  exact ⟨ψ, ν, g, hν, hg, sub_eq_of_model hz₁ hzd hzoff hcard (n := 0) hf hg hμ hν
    (fun p hp hpo => (hold p hp hpo).trans (add_zero _).symm)
    fun t ht ht' => (hnew t ht ht').trans (add_zero _).symm⟩

/-- Every class of the model has one of the diagram with the same grading differences. -/
theorem matchesClasses_of_model :
    MatchesClasses ⟨toBasedDiagram (modelDiagram D c hc hdis), z₁⟩ ⟨toBasedDiagram D, z⟩
      (modelGenerator hc hdis).symm := fun x' y' ψ ν g hν hg => by
  obtain ⟨x, rfl⟩ := (modelGenerator hc hdis).surjective x'
  obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y'
  obtain ⟨φ, f, n, hf, hold, hnew⟩ := exists_class_of_model (x := x) (y := y) hg
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain ⟨h, h'⟩ := sub_eq_of_model hz₁ hzd hzoff hcard hf hg hμ hν hold hnew
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨φ, μ, f, hμ, hf, h.symm, h'.symm⟩

end Gradings

/-- **Systems and paths with equal counts.**  For some data of an admissible diagram and of its
model, every system of one has one of the other such that every generic set of paths of the diagram
contains one that has, with a regular path of the model, the same signed hat counts. -/
theorem exists_systems_model {D : PointedDiagram} (hD : D.IsAdmissible)
    (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (hreg : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ (A : AnalyticData D) (A' : AnalyticData (modelDiagram D c hc hdis))
      (R : FarFloer.Based.Systems (toBasedData A) → FarFloer.Based.Systems (toBasedData A') → Prop),
      (∀ o, ∃ o', R o o') ∧ (∀ o', ∃ o, R o o') ∧
        ∀ Good, A.HoldsForGenericPath Good → ∃ J J', Good J ∧ A'.IsPath J' ∧
          (modelDiagram D c hc hdis).IsHatRegular p J' ∧ ∀ o o', R o o' → ∀ x y,
            o'.signedCount J' (modelGenerator hc hdis x) (modelGenerator hc hdis y)
                (IsHatClass (toBasedDiagram (modelDiagram D c hc hdis)) (modelGenerator hc hdis x)
                  (modelGenerator hc hdis y)) =
              o.signedCount J x y (IsHatClass (toBasedDiagram D) x y) := by
  -- data that hold the tuples with a point in the disc
  have hKs : closedBall (0 : ℂ) 1 ⊆ (c.coord 0).target := by
    rw [hc]; exact closedBall_subset_ball (by norm_num)
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  obtain ⟨A, -, -, -, hKA, -⟩ := exists_data_containing A₀
    ((isCompact_closedBall _ _).image_of_continuousOn ((c.coord 0).continuousOn_symm.mono hKs))
    (Set.disjoint_left.2 fun x ⟨v, hv, hvx⟩ hU => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hU
        exact Set.disjoint_left.1 hdis (hvx ▸ (c.coord 0).map_target (hKs hv)) (Or.inl
          (hj.imp (fun h => mem_iUnion.2 ⟨j, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)))
  have hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal := fun x ⟨a, ha, haK⟩ =>
    hKA x ⟨a, ha, image_mono ball_subset_closedBall (not_not.1 haK)⟩
  obtain ⟨A', χ, -, -, hχ, hχI, hχ0, hχ1, hsplit⟩ := exists_modelData D c hc hdis A hAV
  have hmem : newMap c (AngleTorus.mk 1 1) ∈ newMap c '' (range torusLower ∪ range torusUpper) :=
    ⟨torusLower 1, Or.inl (mem_range_self _), rfl⟩
  have hχn := hχ1.filter_mono (nhds_le_nhdsSet hmem)
  obtain ⟨o₀, o₀', hsign⟩ := exists_systems_hasDiskSign_model hc hdis hp hp' A' hχn hsplit
  refine ⟨A, A', fun o o' => RatiosAgree o₀ o o₀' o', fun o => exists_system_on_model o₀ o o₀',
    fun o' => exists_system_of_model o₀ o₀' o', fun Good hG => ?_⟩
  obtain ⟨J, hGJ, hJ, hJr⟩ := Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData hG
    (A.holdsForGenericPath_isPath_and (A.holdsForGenericPath_isHatRegular hp hp'))
  have hpair := isSplitPair_modelData (hc := hc) (hdis := hdis) hreg hAV hJ hχ hχI hχ0 hχ1
  refine ⟨J, _, hGJ, hsplit J hJ, isHatRegular_model (hc := hc) (hdis := hdis) hp hp' hJ hpair hχn
    hJr, fun o o' hR => signedCount_model hp hp' hD hpair hJ hJr fun x y φ ψ O hφ hO hs hO' => ?_⟩
  obtain ⟨ε, h, h'⟩ := hR x y φ ψ (isContinued_of_glueDisk hO hs hO')
  have hone := (isHatClass_iff_isCounted.1 hφ).1
  have hregular : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ,
      TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y u := fun u hu => hJr x y φ hφ.2 u hu (by
    obtain ⟨v, v', hv⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses x.2 hone one_ne_zero hu.2.choose hu.2.choose_spec.1
    by_contra! hx
    exact hv (by rw [hx v, hx v']))
  have hunit := diskSign_eq_one_or_of_isRegularDisc A hp hp' (fun _ hK => hK) o₀ hJ hone hregular hO
  have hsg : ∀ ε : ℤ, o₀.diskSign (x := x) (y := y) J φ O = ε → (ε = 1 ∨ ε = -1) →
      o₀.HasDiskSign (x := x) (y := y) J φ O ε := by
    rintro ε hd (rfl | rfl) <;> unfold CoherentOrientation.diskSign at hd <;>
      split_ifs at hd with h1 h2 <;> first | assumption | norm_num at hd
  exact (diskSign_eq_mul_of_hasSignRatio h' _ _).trans ((congrArg _ (Orientation.diskSign_eq o₀'
    (hsign J hJ x y φ ψ O _ hregular hs hO' (hsg _ rfl hunit)))).trans
      (diskSign_eq_mul_of_hasSignRatio h _ _).symm)

/-- **Partners for the model stabilisation** of an admissible diagram with as many marks as
basepoints, at a point in the region of a basepoint, in both directions. -/
theorem hasPartners_model {D : PointedDiagram} (hD : D.IsAdmissible)
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
    (hreg : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {z : Finset D.Surface} {z₁ : Finset (ModelSurface c)}
    (hz₁ : (z₁ : Set (ModelSurface c)) = oldMap c '' z)
    (hzd : Disjoint (c.coord 0).source (z : Set D.Surface))
    (hzoff : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hcard : z.card = D.k) :
    HasPartners ⟨toBasedDiagram D, z⟩ ⟨toBasedDiagram (modelDiagram D c hc hdis), z₁⟩ ∧
      HasPartners ⟨toBasedDiagram (modelDiagram D c hc hdis), z₁⟩ ⟨toBasedDiagram D, z⟩ := by
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  -- the model is admissible, with marks off its circles
  have hD' : (modelDiagram D c hc hdis).IsAdmissible :=
    ((isStabilisation_iff _ _ _ _).2 ⟨_, isStabilisation_modelDiagram D c hc hdis hzd⟩).isAdmissible
      hD
  have hz' : ∀ q ∈ z₁, q ∉ (⋃ i, range ((modelDiagram D c hc hdis).lower i)) ∪
      ⋃ j, range ((modelDiagram D c hc hdis).upper j) := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hz₁.le hq
    exact (oldMap_mem_offCurves_model (hc := hc) (hdis := hdis)
      (fun h => Set.disjoint_left.1 hzd h hp) (hzoff p hp)).2
  have hP := isPathIndependent (P := ⟨toBasedDiagram D, z⟩) hD hzoff
  have hQ := isPathIndependent (P := ⟨toBasedDiagram (modelDiagram D c hc hdis), z₁⟩) hD' hz'
  obtain ⟨A, A', R, hR, hR', h⟩ := exists_systems_model hD c hc hdis hreg hp hp'
  have hg := matchesClasses_model (hc := hc) (hdis := hdis) hz₁ hzd hzoff hcard
  have hg' := matchesClasses_of_model (hc := hc) (hdis := hdis) hz₁ hzd hzoff hcard
  have key : ∀ o o', R o o' → ∀ Good Good', (toBasedData A).HoldsForGenericPath Good →
      (toBasedData A').HoldsForGenericPath Good' → ∃ J J', Good J ∧ Good' J' ∧
        (∀ N', GradedPart.HaveSameGroups N' o' J' (N'.comap hg) o J) ∧
          ∀ N, GradedPart.HaveSameGroups N o J (N.comap hg') o' J' := by
    intro o o' hoo Good Good' hG hG'
    obtain ⟨J, J₁, hJ, hJ₁, hr₁, hcount⟩ := h Good hG
    obtain ⟨J', hJ', hJ'p, hJ'r⟩ := Grid.exists_and_of_holdsForGenericPath A'.toNearlySymmetricData
      hG' (A'.holdsForGenericPath_isPath_and (A'.holdsForGenericPath_isHatRegular hp hp'))
    refine ⟨J, J', hJ, hJ', fun N' U hU m => ?_, fun N U hU m => ?_⟩
    · have e := N'.haveSameGroups_comap hg (o := o) (o' := o') (J := J) (J' := J₁) 1
        (fun x y => by simpa using hcount o o' hoo x y) U hU m
      have f := N'.haveSameGroups_of_isHatRegular hz' hD' hp hp' o' hJ'p hJ₁ hJ'r hr₁ U hU m
      exact ⟨f.some.trans e.some⟩
    · have e := N.haveSameGroups_comap hg' (o := o') (o' := o) (J := J₁) (J' := J) 1
        (fun x' y' => by
          obtain ⟨x, rfl⟩ := (modelGenerator hc hdis).surjective x'
          obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y'
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          simpa using (hcount o o' hoo x y).symm) U hU m
      have f := (N.comap hg').haveSameGroups_of_isHatRegular hz' hD' hp hp' o' hJ₁ hJ'p hr₁ hJ'r U
        hU m
      exact ⟨e.some.trans f.some⟩
  refine ⟨hasPartners_of_pairs hP hQ (toBasedData A) (toBasedData A') fun o' => ?_,
    hasPartners_of_pairs hQ hP (toBasedData A') (toBasedData A) fun o => ?_⟩
  · obtain ⟨o, hoo⟩ := hR' o'
    refine ⟨o, fun N' => ⟨N'.comap hg, fun Good Good' hG hG' => ?_⟩⟩
    obtain ⟨J, J', hJ, hJ', h₁, -⟩ := key o o' hoo Good Good' hG hG'
    exact ⟨J, J', hJ, hJ', h₁ N'⟩
  · obtain ⟨o', hoo⟩ := hR o
    refine ⟨o', fun N => ⟨N.comap hg', fun Good' Good hG' hG => ?_⟩⟩
    obtain ⟨J, J', hJ, hJ', -, h₂⟩ := key o o' hoo Good Good' hG hG'
    exact ⟨J', J, hJ', hJ, h₂ N⟩

end ComparisonTheorems.HatHomology

end
