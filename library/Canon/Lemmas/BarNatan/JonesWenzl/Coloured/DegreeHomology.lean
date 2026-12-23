/-
Homology of the degree parts of the field theory under homotopy equivalences and extensions.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.DegreeComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Extension
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams
import Canon.Lemmas.Homology.SplitSequence

/-!
# Homology in one quantum degree

## Main results

* `BarNatan.ShiftedDotted.nonempty_homologyIso_of_homotopyEquiv`: the homology in a quantum degree
  only depends on the homotopy type.
* `BarNatan.ShiftedDotted.nonempty_homologyIso_of_splitting`: a quotient without homology in two
  degrees does not matter there.
* `BarNatan.ShiftedDotted.isZero_homology_of_lt`: circles whose shift plus number is below `j`
  contribute nothing in quantum degree `j`.
-/

open CategoryTheory Limits

namespace BarNatan

namespace ShiftedDotted

attribute [local instance] Abelian.hasFiniteBiproducts

variable {j : ℤ} {K L A B : CochainComplex (Mat_ (ShiftedDotted ℚ 0)) ℤ}

/-- Homotopy equivalent complexes have the same homology in every quantum degree. -/
theorem nonempty_homologyIso_of_homotopyEquiv (e : HomotopyEquiv K L) (i : ℤ) :
    Nonempty ((degreeComplex K j).homology i ≅ (degreeComplex L j).homology i) :=
  ⟨((Mat_.lift (tqftPart ℚ ⋙ GradedObject.eval j)).mapHomotopyEquiv e).toHomologyIso i⟩

/-- Where a complex is contractible it has no homology. -/
theorem isZero_homology_of_isContractibleOn {U : Set ℤ} (h : K.IsContractibleOn U) {i : ℤ}
    (hi : i ∈ U) : IsZero ((degreeComplex K j).homology i) :=
  (h.map (Mat_.lift (tqftPart ℚ ⋙ GradedObject.eval j))).isZero_homology hi

/-- A degreewise split extension whose quotient has no homology in two degrees. -/
theorem nonempty_homologyIso_of_splitting (s : TwistedSum.Splitting A B K) {i : ℤ}
    (h₀ : IsZero ((degreeComplex B j).homology (i - 1)))
    (h₁ : IsZero ((degreeComplex B j).homology i)) :
    Nonempty ((degreeComplex A j).homology i ≅ (degreeComplex K j).homology i) := by
  let G := Mat_.lift (tqftPart ℚ ⋙ GradedObject.eval j)
  let S : ShortComplex (CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
    (ShortComplex.mk s.incl s.proj (HomologicalComplex.hom_ext _ _ s.incl_proj)).map
      (G.mapHomologicalComplex (ComplexShape.up ℤ))
  have hS : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact S fun p =>
    ShortComplex.Splitting.shortExact
      { r := G.map (s.ret p)
        s := G.map (s.sec p)
        f_r := by
          change G.map (s.incl.f p) ≫ G.map (s.ret p) = _
          rw [← G.map_comp, s.incl_ret, G.map_id]
          rfl
        s_g := by
          change G.map (s.sec p) ≫ G.map (s.proj.f p) = _
          rw [← G.map_comp, s.sec_proj, G.map_id]
          rfl
        id := by
          change G.map (s.ret p) ≫ G.map (s.incl.f p) + G.map (s.proj.f p) ≫ G.map (s.sec p) = _
          rw [← G.map_comp, ← G.map_comp, ← G.map_add, s.total, G.map_id]
          rfl }
  exact CochainComplex.nonempty_homologyIso_of_shortExact hS h₀ h₁

/-- Summands whose shifts plus numbers of circles are below `j` give no homology in quantum
degree `j`. -/
theorem isZero_homology_of_lt {i : ℤ}
    (h : ∀ x, ((K.X i).X x).shift + (((K.X i).X x).smoothing.loopCount : ℤ) < j) :
    IsZero ((degreeComplex K j).homology i) := by
  have : Subsingleton ((degreeComplex K j).homology i) := by
    refine not_nontrivial_iff_subsingleton.1 fun hn => ?_
    obtain ⟨x, hx⟩ := exists_visible_of_nontrivial_homology hn
    exact absurd hx.2 (not_le.2 (h x))
  exact ModuleCat.isZero_of_subsingleton _

/-- There is no homology in a degree without summands. -/
theorem isZero_homology_of_isEmpty {i : ℤ} [IsEmpty (K.X i).ι] :
    IsZero ((degreeComplex K j).homology i) :=
  isZero_homology_of_lt fun x => isEmptyElim x

/-- Zero homology is trivial. -/
theorem not_nontrivial_of_isZero {M : ModuleCat.{0} ℚ} (h : IsZero M) : ¬ Nontrivial M :=
  not_nontrivial_iff_subsingleton.2 (ModuleCat.subsingleton_of_isZero h)

end ShiftedDotted

end BarNatan
