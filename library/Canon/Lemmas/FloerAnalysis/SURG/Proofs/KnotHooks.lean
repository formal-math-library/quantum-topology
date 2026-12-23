/-
The knot complexes of all diagrams of a knot have hooks of the same dimensions.
-/
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.Lemmas.FloerAnalysis.Grid.BigradedSymmetry
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ValidDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeGradings
import Canon.Lemmas.FloerAnalysis.SURG.HookInvariance
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryInputs
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingRank
import Canon.Lemmas.FloerAnalysis.SURG.SymmetricParity

/-!
# The hooks of a knot

Let the minus complex of a knot in the three-sphere be invariant.  For a generic path of a diagram
of the knot the bigraded hat homology is symmetric, and a diagram of the three-sphere has an odd
number of generators, so the normalised Alexander grading is integral: the minus complex is a knot
complex.  Two of these knot complexes, of any two diagrams, are filtered equivalent without shift,
so their hooks have the same dimensions, which are invariants of the knot; beyond the levels of
the generators these are one when the column and the row have rank one.

## Main results

* `FloerAnalysis.Surgery.odd_card_generator_sphere`: oddly many generators.
* `FloerAnalysis.Surgery.exists_int_eq_alexander`: the Alexander grading is integral.
* `FloerAnalysis.Surgery.exists_hookRanks`: the knot complexes and their hooks.
* `FloerAnalysis.Surgery.exists_forall_hookRank_eq_one`: the hooks far from zero.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff

open Metric (sphere)

noncomputable section

namespace FloerAnalysis.Surgery

variable {D : MinusLaws.SphereDiagram} {z : D.Surface} {J : D.StructurePath}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The pointed diagram of a diagram of a knot in the three-sphere has an odd number of
generators, given invariance along moves and moves connecting diagrams. -/
theorem odd_card_generator_sphere (I : BP.MoveInputs)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 →
      D.IsDiagramOf (Manifold.sphereOrientation 3) → D'.IsDiagramOf (Manifold.sphereOrientation 3) →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hg : 0 < D.genus) (hK : MinusLaws.IsDiagramOfKnot D z K) : Odd (Nat.card D.Generator) := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have h := AnalyticBridge.isKnotDiagramOf_pointed D hd hK
  have hdo : (AnalyticBridge.pointed D hd).IsDiagramOf (Manifold.sphereOrientation 3) := by
    obtain ⟨H₁, H₂, ι, hc, -⟩ := h
    exact ⟨H₁, H₂, ι, hc⟩
  have hA : (AnalyticBridge.pointed D hd).IsAdmissible :=
    (Diag.isRigid_of_isKnotDiagramOf_sphere K _ _ h).isAdmissible
  have hodd : Odd (Nat.card (AnalyticBridge.pointed D hd).Generator) :=
    (isHatRank_sphere I _ hjoin).odd_card_generator odd_one I rfl hdo hA (AnalyticBridge.data D hd)
  exact hodd

/-- **The Alexander grading of a knot is integral**, for a minus complex with an odd number of
generators. -/
theorem exists_int_eq_alexander (hg : 0 < D.genus) (hK : MinusLaws.IsDiagramOfKnot D z K)
    {M : D.Generator → ℤ} {A : D.Generator → Fin 1 → ℚ}
    (hMA : MinusLaws.IsKnotGrading D z J M A)
    (hfc : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) (MinusLaws.knotDifferential D J))
    (hodd : Odd (Nat.card D.Generator)) (x : D.Generator) : ∃ n : ℤ, A x 0 = n := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  let P := DoublyPointed.ofAnalytic D hd z
  have hv : P.IsValid := MinusLaws.isValid_of_isDoublyPointedDiagramOf
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hK)
  have hfin : Finite D.Generator := AnalyticBridge.finite_generator D
  have hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := hv.mem_offCurves
  obtain ⟨hM, hA, -, -, hsym⟩ := id hMA
  have C := isRelativelyGradedComplex_constantPart hfc
  let δ : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J
  let δ₀ := constantPart (MinusLaws.knotDifferential D J)
  have happly : ∀ x y : D.Generator, δ (Finsupp.single x 1) y =
      if A x 0 = A y 0 then δ₀ (Finsupp.single x 1) y else 0 := fun x y => by
    change _ = if A x 0 = A y 0 then constantPart _ _ _ else 0
    rw [Grid.constantPart_minusDifferential_eq hM]
    exact Grid.hatFloerDifferential_wz_apply hA hz x y
  have hmono : ∀ x y : D.Generator, δ₀ (Finsupp.single x 1) y ≠ 0 → A y 0 ≤ A x 0 := fun x y h =>
    level_le_of_mem_support_constantPart (fun s c hc => hfc.d_mem_level s c hc)
      (Finsupp.mem_support_iff.2 h) 0
  have hsq : δ ∘ₗ δ = 0 :=
    comp_self_eq_zero_of_levels (lev := fun x : D.Generator => A x 0) C.d_comp_d happly hmono
  refine exists_int_eq_of_odd_card (δ := δ) (M := M) (A := A) hsq (fun x y hne => ?_)
    (fun x y => ?_) (fun s => ?_) hodd x
  · rw [happly] at hne
    obtain ⟨hl, hne⟩ : A x 0 = A y 0 ∧ δ₀ (Finsupp.single x 1) y ≠ 0 := by
      split_ifs at hne with hl
      exacts [⟨hl, hne⟩, absurd rfl hne]
    refine ⟨?_, funext fun j => by rw [Subsingleton.elim j 0]; exact hl.symm⟩
    have := C.deg_of_mem_support x y (Finsupp.mem_support_iff.2 hne)
    omega
  · obtain ⟨φ⟩ := PointedDiagram.nonempty_whitneyClass_of_isSpanned hv.isSpanned x y
    obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves P.w_mem_offCurves
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
    obtain ⟨hza, hzb⟩ := notMem_of_mem_offCurves hv.mem_offCurves
    obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
    refine ⟨k - n, ?_⟩
    rw [hA x y φ 0 (fun _ => n) (fun _ => k) (fun _ _ => hn) fun _ _ => hk]
    simp [alexanderDifference, Finset.filter_true_of_mem]
  · have h := hsym fun _ => s
    rw [Grid.alexanderReflection_id] at h
    exact h.symm

/-- **The hooks of a knot.**  If one filtered complex is the minus complex of every diagram of
the knot, and diagrams of the knot have odd numbers of generators, then there are numbers `R s`
such that for every diagram a generic path gives a knot complex, and in any one the hook at `s`
has dimension `R s`. -/
theorem exists_hookRanks
    (hinv : ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M₀)
        (alexanderLevel id A₀) δ₀ ∧
      ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K' →
        D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
          (∀ (x y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
            (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
            IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
            (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
              (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
          (∀ x : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
            {p : Σ y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
                WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 |
              IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) p.2 1 ∧
                (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
                  (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 p.1.1
                  p.2).Nonempty}.Finite) ∧
          minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∘ₗ
            minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J = 0 ∧
          (∃ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A) ∧
          ∀ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A →
            Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J) ∧
            FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J)
              (maslovPiece M₀) (alexanderLevel id A₀) δ₀)
    (hodd : ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus → MinusLaws.IsDiagramOfKnot D z K → Odd (Nat.card D.Generator)) :
    ∃ R : ℤ → ℕ,
      ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus →
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K →
      D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        (∃ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∧
            IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
        ∀ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J →
          IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ)) →
          ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s := by
  obtain ⟨n, M₀, A₀, δ₀, -, hall⟩ := hinv
  have hrefl : K.IsotopicB K := Knot.Link.IsotopicB.refl K
  -- the properties of a generic path of any diagram
  have hex : ∀ (D : MinusLaws.SphereDiagram) (z : D.Surface), 0 < D.genus →
      MinusLaws.IsDiagramOfKnot D z K → ∀ J : D.StructurePath,
      MinusLaws.knotDifferential D J ∘ₗ MinusLaws.knotDifferential D J = 0 →
      (∃ M A, MinusLaws.IsKnotGrading D z J M A) →
      (∀ M A, MinusLaws.IsKnotGrading D z J M A →
        Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
          (alexanderLevel id A) (MinusLaws.knotDifferential D J)) →
      ∃ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J ∧
        MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ)) := by
    intro D z hg hK J hsq ⟨M, A, hMA⟩ hf
    choose a ha using exists_int_eq_alexander hg hK hMA (hf M A hMA) (hodd D z hg hK)
    have hA : A = fun x _ => (a x : ℚ) :=
      funext fun x => funext fun j => by rw [Subsingleton.elim j 0, ha]
    subst hA
    refine ⟨{ differential := MinusLaws.knotDifferential D J
              maslov := M
              alexander := a
              finite_generator := AnalyticBridge.finite_generator D
              differential_sq := hsq
              maslov_differential := fun x y m hm => ?_
              alexander_differential := fun x y m hm => ?_ }, rfl, hMA⟩
    · simpa using MinusLaws.mem_maslovPiece_iff.1
        ((hf _ _ hMA).d_mem_grade _ _ (single_mem_maslovPiece x)) y m hm
    · have h := MinusLaws.mem_alexanderLevel_iff.1
        ((hf _ _ hMA).d_mem_level _ _ (single_mem_alexanderLevel x)) y m hm 0
      simp [Finset.filter_true_of_mem] at h
      have h' : a y ≤ a x + (m 0 : ℤ) := by exact_mod_cast h
      omega
  -- one diagram fixes the dimensions
  obtain ⟨D₁, z₁, hg₁, hK₁⟩ := exists_analyticKnotDiagram K
  obtain ⟨J₁, h₁⟩ := AnalyticBridge.exists_of_holdsForGenericPath (hall K hrefl D₁ z₁ hK₁)
  obtain ⟨C₁, hC₁, hgr₁⟩ := hex D₁ z₁ hg₁ hK₁ J₁ h₁.2.2.1 h₁.2.2.2.1
    fun M A h => (h₁.2.2.2.2 M A h).1
  refine ⟨fun s => finrank (ZMod 2) (hatSurgeryHomology C₁ s), fun D z hg hK => ?_⟩
  obtain ⟨U, hU, hU0, G, hG, hd, hGP⟩ := hall K hrefl D z hK
  refine ⟨U, hU, hU0, G, hG, hd, fun J hJ => ⟨?_, fun C hC hgr s => ?_⟩⟩
  · obtain ⟨-, -, hsq, hMA, hf⟩ := hGP J hJ
    exact hex D z hg hK _ hsq hMA fun M A h => (hf M A h).1
  · obtain ⟨-, -, -, -, hf⟩ := hGP J hJ
    have e := (hf _ _ hgr).2.trans (h₁.2.2.2.2 _ _ hgr₁).2.symm
    rw [show minusDifferential (range ∘ D₁.lower) (range ∘ D₁.upper)
        (fun _ : Fin 1 => D₁.basepoint) J₁ = C₁.differential from hC₁.symm, ← hC,
      show (fun (x : D₁.Generator) (_ : Fin 1) => (C₁.alexander x : ℚ)) =
      fun x => (fun _ => (C₁.alexander x : ℚ)) - (0 : Fin 1 → ℚ) from
        funext fun x => (sub_zero _).symm] at e
    obtain ⟨E⟩ := nonempty_hatSurgeryHomology_equiv_of_equivalent C C₁ e s
    rw [Pi.zero_apply, Int.floor_zero, add_zero] at E
    exact E.finrank_eq

/-- **The hooks far from zero.**  If for some diagram of the knot and a generic path of the data
of its pointed diagram every knot complex has a column and a row of rank one, then the common
dimension of the hooks is one far from zero. -/
theorem exists_forall_hookRank_eq_one {R : ℤ → ℕ}
    (hhook :
      ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        0 < D.genus →
        Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K →
        D.HoldsForGenericPath fun
            (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
                TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
          (∃ C : KnotFloer.KnotComplex
              ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
            C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J ∧
              IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
                (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
          ∀ C : KnotFloer.KnotComplex
              ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
            C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J →
            IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
                (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ)) →
            ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s)
    (hg : 0 < D.genus) (hK : MinusLaws.IsDiagramOfKnot D z K)
    (hline : (AnalyticBridge.data D (show 0 < D.genus + 1 - 1 by omega)).HoldsForGenericPath
      fun J : D.StructurePath => ∀ C : KnotFloer.KnotComplex D.Generator,
        C.differential = MinusLaws.knotDifferential D J →
        MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ)) →
          regionRank (KnotFloer.infinityDifferential C.differential) C.alexander
              {p : ℤ × ℤ | p.1 = 0} = 1 ∧
            regionRank (KnotFloer.infinityDifferential C.differential) C.alexander
              {p : ℤ × ℤ | p.2 = 0} = 1) :
    ∃ M : ℕ, ∀ s : ℤ, M ≤ s.natAbs → R s = 1 := by
  obtain ⟨J, ⟨⟨C, hC, hgr⟩, hR⟩, hl⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data _ (hhook D z hg hK) hline)
  obtain ⟨hcol, hrow⟩ := hl C hC hgr
  have := C.finite_generator
  obtain ⟨B, hB⟩ := (Set.finite_range fun x => (C.alexander x).natAbs).bddAbove
  refine ⟨B, fun s hs => (hR C hC hgr s).symm.trans
    (finrank_hatSurgeryHomology_eq_one C hcol hrow ?_)⟩
  have hb : ∀ x, (C.alexander x).natAbs ≤ B := fun x => hB (Set.mem_range_self x)
  by_cases hs0 : 0 ≤ s
  · exact Or.inl fun x => by have := hb x; omega
  · exact Or.inr fun x => by have := hb x; omega

end FloerAnalysis.Surgery

end
