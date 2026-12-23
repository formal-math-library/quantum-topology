/-
Lemmas only: the groups of the diagrams of a knot in the three-sphere that have circles.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ShiftedGroups
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.FiniteModuli
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.TransverseModuli
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SpannedDiagram
import Canon.Lemmas.Grid.TileSurface.Nonvanishing
import Canon.Lemmas.GridConcordance.EulerCharacteristic.Sign
import Canon.Lemmas.FurtherNotions.KnotFloer.AnalyticKnotDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.FreeTop
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.TriangleBidegrees

/-!
# Diagrams of a knot in the three-sphere

Moves lead from every diagram of the three-sphere to the one of genus one with one generator.  So
its hat group over the integers is free for every system of orientations.  Hence the groups of a
diagram of a knot are those of the grid diagrams of the knot up to a shift of the Alexander grading,
and after this shift the generators have the gradings of the knot-filtered complex: the Euler
characteristic of the groups of a grid diagram is the Alexander polynomial.

## Main results

* `ComparisonTheorems.HatHomology.holdsForGenericPath_free`: the hat group.
* `ComparisonTheorems.HatHomology.holdsForGenericPath_isKnotFilteredComplex`: the groups of a diagram of a
  knot.
-/

open Set Finsupp Module HeegaardFloer FloerAnalysis FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer
open KnotFloer (hatHomology)
open FarFloer.Based (Systems hatSigned)
open FarFloer.Signs (toBasedData toBasedDiagram)
open FarFloer.Sutured (restrictMap restrictMap_single)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- The groups of a graded part of a diagram with at most one generator are free. -/
theorem GradedPart.free_group {D : FarFloer.Based.BasedDiagram} [Subsingleton D.Generator]
    {z : Finset D.Surface} (N : GradedPart D z)
    (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))
    {A : FarFloer.Based.AnalyticData D} (o : Systems A)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (U : Set ℤ) (m : ℤ) : Module.Free ℤ (N.group o J U m) := by
  have h : ∀ x, restrictMap (N.levels U) (N.levels U) (hatSigned o J) (single x 1) = 0 := fun x =>
    Finsupp.ext fun y => by
      rw [restrictMap_single, Finsupp.zero_apply]
      by_contra hne
      have h : N.maslov y.1.1 = N.maslov x.1.1 - 1 :=
        ((N.isFilteredMap_hatSigned hz o hJ _ _ hne).2 x.2.1).1
      rw [Subsingleton.elim y.1.1 x.1.1] at h
      omega
  obtain ⟨e⟩ := nonempty_cyclesModBoundaries_equiv (R := ℤ)
    (S := {x : ↥(N.levels U) | N.maslov x.1.1 = m}) (B := {x | N.maslov x.1.1 = m + 1})
    (fun x _ => h x) fun x _ => h x
  exact .of_equiv e.symm

/-- One-dimensional homology modulo two in degree zero is that of the three-sphere. -/
theorem isSphereHomology_of_finrank {G : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {M : G → ℤ} (h : finrank (ZMod 2) (differentialHomology d) = 1) (h₀ : 0 ∈ classDegrees d M) :
    IsKnotFilteredComplex.IsSphereHomology d M := by
  obtain ⟨c, hc, hdc, hb⟩ := h₀
  refine ⟨c, hc, hdc, hb, fun c' hc' => ?_⟩
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (homologyMk d ⟨c, hdc⟩)
    (mt homologyMk_eq_zero_iff.1 hb)).1 h (homologyMk d ⟨c', hc'⟩)
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl | rfl
  · rw [zero_smul] at ht
    exact .inl (homologyMk_eq_zero_iff.1 ht.symm)
  · rw [one_smul] at ht
    exact .inr (homologyMk_eq_iff.1 ht.symm)

variable {D : AnalyticDiagram (Manifold.sphereOrientation 3)} (hd : 0 < D.genus + 1 - 1)
  {z : D.Surface} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

include hd in
/-- **Gradings** exist on every diagram of a knot in the three-sphere. -/
theorem exists_isBigraded (hD : IsHatHomology.IsDiagramOf D z K) :
    D.IsAdmissible ∧ ∃ M A, IsBigraded (AnalyticBridge.pointed D hd) {z} M A := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  set P := AnalyticBridge.pointed D hd
  have hP : P.IsDiagramOf (Manifold.sphereOrientation 3) :=
    PointedDiagram.isDiagramOf_ofComplex _ _ _ _
  have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K P _
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hD)
  rw [show (finite_range fun _ : Fin P.k => z).toFinset = {z} by ext; simp] at hR
  obtain ⟨N, hN⟩ := FurtherNotions.SignedKnotFloer.exists_isBigrading hP.isSpanned hR.vanishes
  refine ⟨isAdmissible_of_isFiltered (hd := hd)
    ⟨hP.isAdmissible_of_forall_isNull rfl Diag.isNull_sphere_three, hR.vanishes⟩,
    fun x => (N x).1, fun x => (N x).2,
    PointedDiagram.nonempty_whitneyClass_of_isSpanned hP.isSpanned, fun x y φ μ f hμ hf => ?_⟩
  have hw := fun i => (hf _ (P.w_notMem i) _).2 rfl
  refine ⟨hN.degree x y _ ⟨φ, μ, _, hμ, hw, rfl⟩, ?_⟩
  have := hN.level x y φ (f D.basepoint) f hw fun p hp =>
    (hf p (Finset.mem_singleton.1 hp ▸ mem_offCurves_of_isKnotDiagram hD) _).2 rfl
  simpa using this

include hd in
/-- **Free homology of the three-sphere**: on every diagram and for every system of orientations the
hat group is free, and modulo two it has dimension one. -/
theorem holdsForGenericPath_free (hD : IsHatHomology.IsDiagramOf D z K) (hA : D.IsAdmissible)
    (or : D.Orientations) {M A : D.Generator → ℤ}
    (h₀ : IsBigraded (AnalyticBridge.pointed D hd) {z} M A) :
    D.HoldsForGenericPath fun J => Module.Free ℤ (D.integralHomology or J .hat univ) ∧
      Nontrivial (D.integralHomology or J .hat univ) ∧
        finrank (ZMod 2) (differentialHomology (hatAt D J D.basepoint)) = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  have : Subsingleton (toBasedDiagram CliffordDiagram.diagram).Generator :=
    CliffordDiagram.subsingleton_generator
  have hDA := AnalyticBridge.isAdmissible_pointed D hd hA
  have hoff : ∀ {P : PointedDiagram}, P.IsAdmissible → ∀ p ∈ baseMarks P,
      p ∉ (⋃ i, range (P.lower i)) ∪ ⋃ j, range (P.upper j) := fun hP _ hp =>
    BP.notMem_circleSet_of_vanishesOnPeriodic (isFiltered_baseMarks hP).2 hp
  obtain ⟨B⟩ := Diag.nonempty_analyticData CliffordDiagram.diagram
  obtain ⟨o, ho⟩ := (arePartners_of_isDiagramOf (o := Manifold.sphereOrientation 3) rfl rfl
    (PointedDiagram.isDiagramOf_ofComplex _ _ _ _)
    ⟨_, _, _, CliffordDiagram.isComplexHeegaardDiagram⟩ hDA CliffordDiagram.isAdmissible_diagram).2
      (toBasedData B) (toBasedData (AnalyticBridge.data D hd)) or
  let N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd))
      (baseMarks (AnalyticBridge.pointed D hd)) :=
    GradedPart.ofDegree (M := M) fun {x y φ μ f} hμ hf => (h₀.eq_sub x y φ μ f hμ hf).1
  obtain ⟨G, hG⟩ := ho N
  have hK : IsKnotification (Manifold.sphereOrientation 3) K (Manifold.sphereOrientation 3) K :=
    .knot
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_and_data hd
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticBridge.holdsForGenericPath_of_data D hd hG)
      (AnalyticBridge.holdsForGenericPath_of_data D hd (finrank_hatDifferential hK rfl
        (AnalyticBridge.isKnotDiagramOf_pointed D hd hD) hDA _ h₀)))
      (FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and_isPath
        (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp')))
    fun J ⟨⟨h, hone⟩, hr, hJ⟩ => ?_
  obtain ⟨J', h, hJ'⟩ := (toBasedData B).exists_of_holdsForGenericPath h
    (FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and_isPath
      (B.holdsForGenericPath_isHatRegular hp hp'))
  have hf := (free_and_finrank_integralHomology hd hA hp hp' or hJ hr (hoff hDA) N rfl fun m =>
    have := G.free_group (hoff CliffordDiagram.isAdmissible_diagram) o hJ'.2 univ m
    .of_equiv (h univ ordConnected_univ m).some.symm).1
  rw [hatDifferential_pointed hd, pow_zero] at hone
  refine ⟨hf, nontrivial_of_finrank_pos (R := ℤ) ?_, hone⟩
  rw [← finrank_differentialHomology hd hA hp hp' or hJ hr hf, hone]
  exact one_pos

variable {n : ℕ} {G : Grid.Diagram n}

/-- On a grid diagram of a knot the combinatorial hat homology is the grid homology in which the
variable of the chosen column is set to zero. -/
theorem nonempty_hatHomology_linearEquiv (hG : G.Presents K) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (c : G.Component) (d i : ℤ) :
    Nonempty (hatHomology G S u d i ≃ₗ[ℤ] G.gridHomology ℤ S.sign {u.1 c} d fun _ => (i : ℚ)) := by
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le
  obtain ⟨e⟩ := Grid.Diagram.nonempty_hatHomology_addEquiv_gridHomology_singleton
    (fun i j => Subsingleton.elim (G.comp i) (G.comp j)) S (u.1 c) d i
  have hu : u = ⟨fun _ => u.1 c, fun c' => Subsingleton.elim _ _⟩ :=
    Subtype.ext (funext fun c' => congrArg u.1 (Subsingleton.elim c' c))
  rw [hu]
  exact ⟨e.toIntLinearEquiv⟩

/-- The graded Euler characteristic of the groups of a grid diagram is the Alexander polynomial. -/
theorem gradedEulerChar_hatHomology (hG : G.Presents K) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) :
    Alexander.IsNormalizedAlexanderPolynomial ↥K.complement
      (gradedEulerChar ℤ fun d i : ℤ => hatHomology G S u d i) := by
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  have hc : 0 < Fintype.card G.Component := hG.card_eq ▸ one_pos
  obtain ⟨c⟩ := Fintype.card_pos_iff.1 hc
  have h := GridConcordance.gradedEulerChar_gridHomology_eq_normalizedAlexander hG (u.1 c) hΔ ℤ
    (S.isSignFunction ℤ)
  rw [← h] at hΔ
  rwa [gradedEulerChar_congr _ _ fun d i =>
    (nonempty_hatHomology_linearEquiv hG S u c d i).some.finrank_eq]

include hd in
/-- **The groups of a diagram of a knot** with circles, for a generic path and every system of
orientations: there are gradings of the knot-filtered complex, they are counted from the top, and
for them the groups are those of the grid diagrams of the knot. -/
theorem holdsForGenericPath_isKnotFilteredComplex (hG : G.Presents K) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (hD : IsHatHomology.IsDiagramOf D z K)
    (or : D.Orientations) :
    D.HoldsForGenericPath fun J => ∃ M A δ C F,
      IsKnotFilteredComplex (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J K M A δ C F ∧
        IsLinkHatHomology.IsGrading SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint z J M A ∧
        ∀ e i : ℤ, Nonempty (hatHomology G S u e i ≃ₗ[ℤ]
          IsHatHomology.piece (bothDifferential ℤ or J z) M A e i) := by
  obtain ⟨hA, M₀, A₀, hMA⟩ := exists_isBigraded hd hD
  have h₀ := isRelativeGrading_of_isBigraded (mem_offCurves_of_isKnotDiagram hD) hMA
  have hDK := AnalyticBridge.isKnotDiagramOf_pointed D hd hD
  have hdis : Disjoint (closure (AnalyticBridge.data D hd).nearDiagonal)
    (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := D.disjoint_closure
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticDiagram.holdsForGenericPath_and (holdsForGenericPath_free hd hD hA or hMA)
      (AnalyticDiagram.holdsForGenericPath_and
        (exists_isGreatest_of_free hd hA or fun _ _ _ hm => sub_eq_of_isBigraded hMA hm)
        (holdsForGenericPath_exists_shift hG S u .knot hd hA hD or)))
    (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_piece hA (notMem_of_isKnotDiagram hD))
      (AnalyticDiagram.holdsForGenericPath_and
        (AnalyticBridge.holdsForGenericPath_of_data D hd
          (Grid.holdsForGenericPath_hasFiniteModuli rfl hDK _ hdis))
        (AnalyticBridge.holdsForGenericPath_of_data D hd
          (Grid.holdsForGenericPath_hasTransverseModuli _ hdis))))) ?_
  rintro J ⟨⟨⟨hf, hnt, hone⟩, ht, hs⟩, hp, hfin, htr⟩
  obtain ⟨t, ht⟩ := ht hf hnt
  have ht := isGreatest_classDegrees_sub ht
  have h₁ : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z (fun x => M₀ x - t) A₀ :=
    ⟨fun x y φ μ k hμ hk => (sub_sub_sub_cancel_right _ _ _).trans (h₀.1 x y φ μ k hμ hk), h₀.2⟩
  obtain ⟨c, g, hc⟩ := hs hf _ A₀ h₁ ht
  have h₂ : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z (fun x => M₀ x - t) fun x => A₀ x + c :=
    ⟨h₁.1, fun x y φ k l hk hl => (add_sub_add_right_eq_sub _ _ _).trans (h₀.2 x y φ k l hk hl)⟩
  have e : ∀ e i : ℤ, Nonempty (hatHomology G S u e i ≃ₗ[ℤ] IsHatHomology.piece
      (bothDifferential ℤ or J z) (fun x => M₀ x - t) (fun x => A₀ x + c) e i) := fun e i => by
    have g := (g e (i - c)).some
    rw [sub_add_cancel] at g
    rw [← show (e : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = e by simp [hG.card_eq]]
    exact ⟨g.symm.trans (nonempty_piece_linearEquiv (bothDifferential ℤ or J z)
      (fun x => M₀ x - t) A₀ c e i).some.symm⟩
  have hA₂ : (fun x => M₀ x - t - 2 * (A₀ x + c)) = fun x => M₀ x - t - 2 * A₀ x - 2 * c :=
    funext fun x => by ring
  have hc := isGreatest_classDegrees_sub hc
  refine ⟨fun x => M₀ x - t, fun x => A₀ x + c, _, _, _, ⟨isDiagramOf_of_isKnotDiagram hD, rfl,
    hfin, htr, h₂, isSphereHomology_of_finrank hone ht.1, ?_, fun _ => rfl, fun _ => rfl⟩,
    ⟨h₂, ht, hA₂ ▸ hc⟩, e⟩
  have hE : gradedEulerChar ℤ (fun d i : ℤ => hatHomology G S u d i) =
      IsKnotFilteredComplex.eulerSum (fun x => M₀ x - t) fun x => A₀ x + c :=
    (gradedEulerChar_congr _ _ fun d i => (e d i).some.finrank_eq).trans (hp _ _ h₂ or ℤ).2.2
  exact hE ▸ gradedEulerChar_hatHomology hG S u

end ComparisonTheorems.HatHomology

end
