import Canon.Lemmas.ComplementaryLemmas.DoldKanSpace.Components
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.GraphFibration
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.AlgebraicTopology.DoldKan.Equivalence

/-!
# The space of a complex of modules

By the correspondence of Dold and Kan the part of a cochain complex in degrees at most zero is the
complex of normalised chains of a simplicial module, whose simplicial set is the space of the
complex.  A quasi-isomorphism of complexes gives a weak equivalence of spaces.

## Main results

* `ComplementaryLemmas.isMooreEquivalence_of_normalChains`: a map of simplicial modules that is a
  quasi-isomorphism on normalised chains is bijective on homotopy.
* `ComplementaryLemmas.isWeakEquivalence_doldKan`: quasi-isomorphisms of cochain complexes give weak
  equivalences of spaces.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology DerivedGeometry HomologicalComplex

noncomputable section

namespace ComplementaryLemmas

section Truncation

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} {C : Type*} [Category* C]
  [Abelian C] {K L : HomologicalComplex C c'} (f : K ⟶ L) (e : c.Embedding c')

/-- The part of a quasi-isomorphism from one degree on is a quasi-isomorphism. -/
theorem quasiIso_truncGE'Map [e.IsTruncGE] [QuasiIso f] : QuasiIso (truncGE'Map f e) :=
  (quasiIso_extendMap_iff _ e).1 ((quasiIso_truncGEMap_iff f e).2 fun _ _ _ => inferInstance)

/-- The part of a quasi-isomorphism up to one degree is a quasi-isomorphism. -/
theorem quasiIso_truncLE'Map [e.IsTruncLE] [QuasiIso f] : QuasiIso (truncLE'Map f e) := by
  have : QuasiIso ((opFunctor C c').map f.op) := (quasiIso_opFunctor_map_iff f).2 inferInstance
  exact (quasiIso_unopFunctor_map_iff _).2 (quasiIso_truncGE'Map ((opFunctor C c').map f.op) e.op)

/-- The simplicial map of a quasi-isomorphism is one on normalised chains. -/
theorem quasiIso_normalizedMooreComplex_map {K L : ChainComplex C ℕ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((normalizedMooreComplex C).map (DoldKan.Γ₀.map f)) := by
  let e := Abelian.DoldKan.equivalence (A := C)
  have hf : QuasiIso (e.counit.app K ≫ (𝟭 (ChainComplex C ℕ)).map f) :=
    inferInstanceAs (QuasiIso (e.counit.app K ≫ f))
  rw [← e.counit.naturality f, quasiIso_iff_comp_right] at hf
  exact hf

end Truncation

section Moore

variable {R : Type u} [Ring R] {X Y : SimplicialObject (ModuleCat.{u} R)} {n : ℕ}

/-- The normalised chains of a simplicial module. -/
abbrev normalChains (X : SimplicialObject (ModuleCat.{u} R)) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  (normalizedMooreComplex (ModuleCat.{u} R)).obj X

/-- The map of normalised chains. -/
abbrev normalChainsMap (f : X ⟶ Y) : normalChains X ⟶ normalChains Y :=
  (normalizedMooreComplex (ModuleCat.{u} R)).map f

/-- The inclusion of the normalised chains. -/
def normalChainsIncl (X : SimplicialObject (ModuleCat.{u} R)) (n : ℕ) :
    (normalChains X).X n ⟶ X _⦋n⦌ :=
  (NormalizedMooreComplex.objX X n).arrow

/-- The inclusion of the normalised chains is injective. -/
theorem normalChainsIncl_injective (X : SimplicialObject (ModuleCat.{u} R)) (n : ℕ) :
    Function.Injective (normalChainsIncl X n) :=
  (ModuleCat.mono_iff_injective (NormalizedMooreComplex.objX X n).arrow).1 inferInstance

/-- All faces of a normalised chain but the zeroth vanish. -/
theorem δ_normalChainsIncl (y : (normalChains X).X (n + 1)) {j : Fin (n + 2)} (hj : j ≠ 0) :
    X.δ j (normalChainsIncl X (n + 1) y) = 0 := by
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
  exact ConcreteCategory.congr_hom
    (DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := X) n l (by omega)) y

/-- The differential of a normalised chain is its face `0`. -/
theorem normalChainsIncl_d (y : (normalChains X).X (n + 1)) :
    normalChainsIncl X n ((normalChains X).d (n + 1) n y) =
      X.δ 0 (normalChainsIncl X (n + 1) y) := by
  have h : NormalizedMooreComplex.objD X n ≫ (NormalizedMooreComplex.objX X n).arrow =
      (NormalizedMooreComplex.objX X (n + 1)).arrow ≫ X.δ 0 := by
    cases n <;> simp [NormalizedMooreComplex.objD]
  rw [normalizedMooreComplex_objD]
  exact ConcreteCategory.congr_hom h y

/-- A map of simplicial modules acts on normalised chains as on simplices. -/
theorem normalChainsIncl_map (f : X ⟶ Y) (y : (normalChains X).X n) :
    normalChainsIncl Y n ((normalChainsMap f).f n y) = f.app _ (normalChainsIncl X n y) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom ((inclusionOfMooreComplex (ModuleCat.{u} R)).naturality f) n) y

/-- Every vertex is a normalised chain. -/
theorem exists_normalChainsIncl_zero (x : X _⦋0⦌) : ∃ y, normalChainsIncl X 0 y = x :=
  ((ConcreteCategory.isIso_iff_bijective (⊤ : Subobject (X _⦋0⦌)).arrow).1 inferInstance).2 x

/-- A simplex of which at most the face `0` is not zero is a normalised chain. -/
theorem exists_normalChainsIncl_succ (x : X _⦋n + 1⦌) (hx : ∀ j, j ≠ 0 → X.δ j x = 0) :
    ∃ y, normalChainsIncl X (n + 1) y = x := by
  let φ : ModuleCat.of R R ⟶ X _⦋n + 1⦌ := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  have hφ : (NormalizedMooreComplex.objX X (n + 1)).Factors φ :=
    (Subobject.finset_inf_factors _).2 fun j _ => Limits.kernelSubobject_factors _ _
      (ModuleCat.hom_ext (LinearMap.ext_ring (by
        change X.δ j.succ ((1 : R) • x) = 0
        rw [one_smul, hx _ (Fin.succ_ne_zero j)])))
  exact ⟨Subobject.factorThru _ φ hφ (1 : R), (ConcreteCategory.congr_hom
    (Subobject.factorThru_arrow _ φ hφ) (1 : R)).trans (one_smul R x)⟩

/-- The simplicial abelian group of a simplicial module. -/
abbrev groupsOfModules (X : SimplicialObject (ModuleCat.{u} R)) :
    SimplicialObject AddCommGrpCat.{u} :=
  X ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

/-- The map of simplicial abelian groups of a map of simplicial modules. -/
abbrev groupsOfModulesMap (f : X ⟶ Y) : groupsOfModules X ⟶ groupsOfModules Y :=
  Functor.whiskerRight f (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

/-- The simplex of a normalised cycle. -/
def normalCycleSimplex (z : (normalChains X).cycles n) : X _⦋n⦌ :=
  normalChainsIncl X n ((normalChains X).iCycles n z)

/-- The simplex of a difference of cycles is the difference of the simplices. -/
theorem normalCycleSimplex_sub (z z' : (normalChains X).cycles n) :
    normalCycleSimplex (z - z') = normalCycleSimplex z - normalCycleSimplex z' := by
  rw [normalCycleSimplex, map_sub, map_sub]
  rfl

/-- The simplex of the image of a cycle is the image of the simplex. -/
theorem normalCycleSimplex_map (f : X ⟶ Y) (z : (normalChains X).cycles n) :
    normalCycleSimplex (cyclesMap (normalChainsMap f) n z) = f.app _ (normalCycleSimplex z) := by
  rw [normalCycleSimplex, iCycles_cyclesMap_apply, normalChainsIncl_map]
  rfl

/-- The simplices of the normalised cycles are those without faces. -/
theorem hasNoFaces_iff {x : X _⦋n⦌} :
    HasNoFaces (A := groupsOfModules X) x ↔ ∃ z, normalCycleSimplex z = x := by
  cases n with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    obtain ⟨y, hy⟩ := exists_normalChainsIncl_zero x
    obtain ⟨z, hz⟩ := exists_iCycles_apply (K := normalChains X) 0 y (by
      rw [HomologicalComplex.shape _ _ _ (by simp)]; rfl)
    exact ⟨z, by rw [normalCycleSimplex, hz, hy]⟩
  | succ n =>
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := exists_normalChainsIncl_succ x fun j _ => hx j
      obtain ⟨z, hz⟩ := exists_iCycles_apply (K := normalChains X) (n + 1) y (by
        rw [ChainComplex.next_nat_succ]
        refine normalChainsIncl_injective X n ?_
        rw [normalChainsIncl_d, hy, map_zero]
        exact hx 0)
      exact ⟨z, by rw [normalCycleSimplex, hz, hy]⟩
    · rintro ⟨z, rfl⟩ j
      by_cases hj : j = 0
      · subst hj
        refine (normalChainsIncl_d _).symm.trans ((congrArg _ ?_).trans (map_zero _))
        exact ConcreteCategory.congr_hom ((normalChains X).iCycles_d (n + 1) n) z
      · exact δ_normalChainsIncl _ hj

/-- The simplex of a normalised cycle is null exactly when the class of the cycle vanishes. -/
theorem isMooreNull_normalCycleSimplex_iff {z : (normalChains X).cycles n} :
    IsMooreNull (A := groupsOfModules X) (normalCycleSimplex z) ↔
      (normalChains X).homologyπ n z = 0 := by
  rw [homologyπ_apply_eq_zero_iff, ChainComplex.prev]
  refine ⟨fun ⟨w, hw₀, hw⟩ => ?_, fun ⟨w, hw⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := exists_normalChainsIncl_succ (X := X) w hw
    refine ⟨v, normalChainsIncl_injective X n ?_⟩
    rw [normalChainsIncl_d, hv]
    exact hw₀
  · refine ⟨normalChainsIncl X (n + 1) w, ?_, fun j hj => δ_normalChainsIncl w hj⟩
    rw [normalCycleSimplex, ← hw, normalChainsIncl_d]
    rfl

/-- **A map of simplicial modules that is a quasi-isomorphism on normalised chains is bijective on
homotopy.** -/
theorem isMooreEquivalence_of_normalChains (f : X ⟶ Y) [QuasiIso (normalChainsMap f)] :
    IsMooreEquivalence (groupsOfModulesMap f) := by
  have hf (n : ℕ) : Function.Bijective (homologyMap (normalChainsMap f) n) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  refine ⟨fun n a ha h => ?_, fun n b hb => ?_⟩
  · obtain ⟨z, rfl⟩ := hasNoFaces_iff.1 ha
    refine isMooreNull_normalCycleSimplex_iff.2 ((hf n).1 ?_)
    rw [homologyMap_π_apply, map_zero]
    refine isMooreNull_normalCycleSimplex_iff.1 ?_
    rw [normalCycleSimplex_map]
    exact h
  · obtain ⟨z, rfl⟩ := hasNoFaces_iff.1 hb
    obtain ⟨c, hc⟩ := (hf n).2 ((normalChains Y).homologyπ n z)
    obtain ⟨y, rfl⟩ := exists_homologyπ_apply n c
    refine ⟨normalCycleSimplex y, hasNoFaces_iff.2 ⟨y, rfl⟩, ?_⟩
    have h := isMooreNull_normalCycleSimplex_iff (z := z - cyclesMap (normalChainsMap f) n y)
    rw [normalCycleSimplex_sub, normalCycleSimplex_map, map_sub, ← homologyMap_π_apply, hc,
      sub_self] at h
    exact h.2 rfl

end Moore

variable {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{u} R) ℤ}

/-- **A quasi-isomorphism of complexes of modules gives a weak equivalence of spaces.** -/
theorem isWeakEquivalence_doldKan (f : K ⟶ L) [QuasiIso f] :
    HigherCat.IsWeakEquivalence (doldKanSpace.map f) :=
  have := quasiIso_truncLE'Map f ComplexShape.embeddingDownNat
  have := quasiIso_normalizedMooreComplex_map (truncLE'Map f ComplexShape.embeddingDownNat)
  (isMooreEquivalence_of_normalChains (DoldKan.Γ₀.map
    (truncLE'Map f ComplexShape.embeddingDownNat))).isWeakEquivalence_underlyingSetMap

end ComplementaryLemmas

end
