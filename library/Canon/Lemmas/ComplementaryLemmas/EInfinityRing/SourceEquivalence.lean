import Canon.AlgebraicGeometry.Spectral.FormalGroup.Orientation.Auxiliary
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.Corepresented
import Canon.Lemmas.ComplementaryLemmas.Topology.HomotopyFibre
import Canon.Lemmas.HomotopyFinite.Weight

/-!
# Equivalent `E∞` ring spaces corepresent equivalent functors

An equivalence `A → A'` of `E∞` ring spaces gives a homotopy equivalence `Q A → Q A'` of cofibrant
replacements, so composition with it is a homotopy equivalence `Map(Q A', B) → Map(Q A, B)`.

## Main results

* `ComplementaryLemmas.EInfinityRing.exists_inverse`: the homotopy inverse `Q A' → Q A`.
* `ComplementaryLemmas.EInfinityRing.isPiBijective_precomp`: composition with `Q A → Q A'` is a weak
  homotopy equivalence.
* `ComplementaryLemmas.EInfinityRing.isPiBijective_specPrecomp`: the same for algebras over `R`.
-/

universe u

open CategoryTheory DeltaGeneratedQuillen EInfinityRingSpace HomotopyFinite
open scoped Topology Topology.Homotopy

namespace ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}} {A A' : EInfinityRingSpace P}

/-- Composition with a map of `E∞` ring spaces in the source. -/
def precomp {X Y : EInfinityRingSpace P} (j : Hom X Y) (Z : EInfinityRingSpace P) :
    C(Hom Y Z, Hom X Z) :=
  ⟨fun f => f.comp j, continuous_precomp_hom j⟩

/-- Maps that are joined by a path are homotopic as operations on maps out of them. -/
theorem precomp_homotopic {X Y : EInfinityRingSpace P} {j k : Hom X Y} (h : Joined j k)
    (Z : EInfinityRingSpace P) : (precomp j Z).Homotopic (precomp k Z) := by
  obtain ⟨γ⟩ := h
  have hγ := ContinuousMap.continuous_comp_family (Z := Z.carrier)
    (continuous_induced_dom.comp γ.continuous)
  have h : Continuous fun q : unitInterval × Hom Y Z => (q.2.toContinuousMap, q.1) :=
    (continuous_induced_dom.comp continuous_snd).prodMk continuous_fst
  exact ⟨⟨⟨fun q => q.2.comp (γ q.1), continuous_induced_rng.2 (hγ.comp h)⟩,
    fun f => congrArg f.comp γ.source, fun f => congrArg f.comp γ.target⟩⟩

/-- An equivalence `A → A'` gives a homotopy equivalence of cofibrant replacements. -/
theorem exists_inverse {w : Hom A A'} (hw : IsPiBijective w.toContinuousMap) :
    ∃ s : Hom (cofibrantReplacement A').ring (cofibrantReplacement A).ring,
      Joined (s.comp (cofibrantReplacementMap w).hom) (.id _) ∧
        Joined ((cofibrantReplacementMap w).hom.comp s) (.id _) := by
  have hq : IsPiBijective (cofibrantReplacementMap w).hom.toContinuousMap := by
    refine isPiBijective_of_postcomp (cofibrantReplacement A').isPiBijective_proj ?_
    have h : (cofibrantReplacement A').proj.toContinuousMap.comp
        (cofibrantReplacementMap w).hom.toContinuousMap =
          w.toContinuousMap.comp (cofibrantReplacement A).proj.toContinuousMap :=
      ContinuousMap.ext (cofibrantReplacementMap w).proj_hom
    exact h ▸ isPiBijective_comp (cofibrantReplacement A).isPiBijective_proj hw
  obtain ⟨x, hx⟩ := (isPiBijective_postcomp (A := A') hq).1.2 (.mk (.id _))
  induction x with | mk s =>
  have hs : Joined ((cofibrantReplacementMap w).hom.comp s) (.id _) := Quotient.exact hx
  refine ⟨s, Quotient.exact ((isPiBijective_postcomp (A := A) hq).1.1 ?_), hs⟩
  exact Quotient.sound (hs.map (continuous_precomp_hom (cofibrantReplacementMap w).hom))

/-- Equivalent `E∞` ring spaces corepresent equivalent functors. -/
theorem isPiBijective_precomp {w : Hom A A'} (hw : IsPiBijective w.toContinuousMap)
    (B : EInfinityRingSpace P) : IsPiBijective (precomp (cofibrantReplacementMap w).hom B) := by
  obtain ⟨s, h₁, h₂⟩ := exists_inverse hw
  exact isPiBijective_of_homotopyEquiv ⟨precomp (cofibrantReplacementMap w).hom B, precomp s B,
    precomp_homotopic h₂ B, precomp_homotopic h₁ B⟩

variable {R : EInfinityRingSpace P} {C C' : Under R}

/-- For algebras over `R`, the map `R → C'` on cofibrant replacements, through `C`. -/
theorem comp_cofibrantReplacementMap_hom (w : C ⟶ C') :
    (cofibrantReplacementMap w.right).hom.comp (cofibrantReplacementMap C.hom).hom =
      (cofibrantReplacementMap C'.hom).hom :=
  (cofibrantReplacementMap_comp w.right C.hom).symm.trans
    (congrArg (fun f : R ⟶ C'.right => (cofibrantReplacementMap f).hom) (Under.w w))

/-- The map `Spec C' → Spec C` given by a map `C → C'` of algebras over `R`. -/
noncomputable def specPrecomp (w : C ⟶ C') (B : Under R) : C((spec C').obj B, (spec C).obj B) :=
  ⟨fun f => ⟨(f.1.1.comp (cofibrantReplacementMap w.right).hom, f.1.2),
    f.2.1.trans (congrArg f.1.1.comp (comp_cofibrantReplacementMap_hom w)).symm, f.2.2⟩,
    (((continuous_precomp_hom _).comp continuous_spec_hom).prodMk
      continuous_spec_path).subtype_mk _⟩

/-- Equivalent algebras over `R` have equivalent spectra. -/
theorem isPiBijective_specPrecomp {w : C ⟶ C'} (hw : IsPiBijective (Hom.toContinuousMap w.right))
    (B : Under R) : IsPiBijective (specPrecomp w B) := by
  have h := HomotopyFibre.isPiBijective_map (isPiBijective_precomp hw B.right)
    (precomp (cofibrantReplacementMap C.hom).hom B.right)
    (Hom.comp B.hom (cofibrantReplacement R).proj)
  let e : (spec C').obj B ≃ₜ HomotopyFibre.PathsTo
      ((precomp (cofibrantReplacementMap C.hom).hom B.right).comp
        (precomp (cofibrantReplacementMap w.right).hom B.right))
      (Hom.comp B.hom (cofibrantReplacement R).proj) :=
    Homeomorph.subtype (.refl _) fun f => and_congr_left' (iff_of_eq
      (congrArg (fun j => f.2 0 = f.1.comp j) (comp_cofibrantReplacementMap_hom w).symm))
  exact isPiBijective_comp (isPiBijective_homeomorph e) h

end ComplementaryLemmas.EInfinityRing
