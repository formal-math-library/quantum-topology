import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Mathlib.Algebra.Homology.Embedding.AreComplementary
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Dévissage of bounded complexes by truncation

A functor of complexes that keeps short exact sequences short exact and quasi-isomorphisms
quasi-isomorphisms, for instance a totalised bar complex, is controlled on complexes with bounded
cohomology by its values at single objects: the cohomology objects of the complex.

## Main results

* `CochainComplex.induction_truncation`: the induction.
* `CochainComplex.prop_homology_of_bounded`: a property closed under extensions of the cohomology
  of the values.
* `CochainComplex.quasiIso_app_of_bounded`: natural quasi-isomorphisms.
-/

universe v v' u u'

open CategoryTheory Limits ZeroObject

namespace CochainComplex

variable {E : Type u} [Category.{v} E] [Abelian E]

/-- A property of complexes invariant under quasi-isomorphisms and closed under extensions holds
for a complex with bounded cohomology as soon as it holds for its cohomology objects placed in
their degrees and for zero. -/
theorem induction_truncation (motive : CochainComplex E ℤ → Prop) (hzero : motive 0)
    (hqis : ∀ {K L : CochainComplex E ℤ} (f : K ⟶ L), QuasiIso f → (motive K ↔ motive L))
    (hext : ∀ S : ShortComplex (CochainComplex E ℤ), S.ShortExact → motive S.X₁ → motive S.X₃ →
      motive S.X₂)
    {a b : ℤ} (K : CochainComplex E ℤ) [K.IsGE a] [K.IsLE b]
    (hK : ∀ (p : ℤ) (H : E), Nonempty (H ≅ K.homology p) →
      motive ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H)) : motive K := by
  suffices ∀ (k : ℕ) (b : ℤ) (K : CochainComplex E ℤ), K.IsGE a → K.IsLE b → b < a + k →
      (∀ (p : ℤ) (H : E), Nonempty (H ≅ K.homology p) →
        motive ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H)) → motive K from
    this (b - a + 1).toNat b K inferInstance inferInstance (by omega) hK
  clear! K b
  intro k
  induction k with
  | zero =>
    intro b K _ _ hb _
    refine (hqis (0 : K ⟶ 0) ⟨fun i => ⟨⟨0, ?_, ?_⟩⟩⟩).2 hzero
    · refine IsZero.eq_of_src ?_ _ _
      by_cases hi : b < i
      · exact K.isZero_of_isLE b i hi
      · exact K.isZero_of_isGE a i (by omega)
    · exact ((HomologicalComplex.homologyFunctor E _ i).map_isZero (isZero_zero _)).eq_of_src _ _
  | succ k ih =>
    intro b K hge hle hb hK
    have hS := K.shortComplexTruncLE_shortExact (b - 1)
    have htop (i : ℤ) (hi : i ≤ b - 1) : IsIso (HomologicalComplex.homologyMap
        (K.ιTruncLE (b - 1)) i) := by
      have := K.quasiIsoAt_ιTruncLE (b - 1) i hi
      infer_instance
    refine hext _ hS ?_ ?_
    · show motive (K.truncLE (b - 1))
      have : (K.truncLE (b - 1)).IsGE a := by
        rw [CochainComplex.isGE_iff]
        intro i hi
        by_cases hib : i ≤ b - 1
        · have := htop i hib
          rw [HomologicalComplex.exactAt_iff_isZero_homology]
          exact (K.isZero_of_isGE a i hi).of_iso
            (asIso (HomologicalComplex.homologyMap (K.ιTruncLE (b - 1)) i))
        · exact CochainComplex.exactAt_of_isLE _ (b - 1) i (not_le.1 hib)
      refine ih (b - 1) _ this inferInstance (by omega) fun p H ⟨e⟩ => ?_
      by_cases hp : p ≤ b - 1
      · have := htop p hp
        exact hK p H ⟨e ≪≫ asIso (HomologicalComplex.homologyMap (K.ιTruncLE (b - 1)) p)⟩
      · have hH : IsZero H := ((K.truncLE (b - 1)).isZero_of_isLE (b - 1) p (not_le.1 hp)).of_iso e
        have : QuasiIso
            (0 : (HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H ⟶ 0) :=
          ⟨fun i => ⟨⟨0, ((HomologicalComplex.homologyFunctor E _ i).map_isZero
              ((HomologicalComplex.single E _ p).map_isZero hH)).eq_of_src _ _,
            ((HomologicalComplex.homologyFunctor E _ i).map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩⟩
        exact (hqis _ this).2 hzero
    · rw [hqis (K.shortComplexTruncLEX₃ToTruncGE (b - 1) b) inferInstance]
      let M := K.truncGE b
      have : M.IsLE b := by
        rw [CochainComplex.isLE_iff]
        intro i hi
        have := K.quasiIsoAt_πTruncGE b i hi.le
        rw [HomologicalComplex.exactAt_iff_isZero_homology]
        exact (K.isZero_of_isLE b i hi).of_iso
          (asIso (HomologicalComplex.homologyMap (K.πTruncGE b) i)).symm
      rw [← hqis (M.ιTruncLE b) inferInstance]
      obtain ⟨H, ⟨i⟩⟩ := CochainComplex.exists_iso_single (M.truncLE b) b
      have hi : QuasiIso i.hom := inferInstance
      rw [hqis i.hom hi]
      refine hK b H ⟨?_⟩
      have hM : IsIso (HomologicalComplex.homologyMap (M.ιTruncLE b) b) := by
        have := M.quasiIsoAt_ιTruncLE b b le_rfl
        infer_instance
      exact (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) b H).symm ≪≫
        ((HomologicalComplex.homologyFunctor E _ b).mapIso i).symm ≪≫
        @asIso _ _ _ _ (HomologicalComplex.homologyMap (M.ιTruncLE b) b) hM ≪≫
        (asIso (HomologicalComplex.homologyMap (K.πTruncGE b) b)).symm

variable {A : Type u'} [Category.{v'} A] [Abelian A]
  (T : CochainComplex E ℤ ⥤ CochainComplex A ℤ) [T.PreservesZeroMorphisms]
  (hT : ∀ S : ShortComplex (CochainComplex E ℤ), S.ShortExact → (S.map T).ShortExact)
  (hTq : ∀ {K L : CochainComplex E ℤ} (f : K ⟶ L), QuasiIso f → QuasiIso (T.map f))

include hT hTq in
/-- A property closed under isomorphisms and extensions in exact sequences holds for the
cohomology of `T K` if it does for the values at the cohomology objects of `K`. -/
theorem prop_homology_of_bounded (P : A → Prop) (hiso : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hzero : ∀ {X : A}, IsZero X → P X)
    (hext : ∀ {S : ShortComplex A}, S.Exact → P S.X₁ → P S.X₃ → P S.X₂)
    {a b : ℤ} (K : CochainComplex E ℤ) [K.IsGE a] [K.IsLE b]
    (hK : ∀ (p : ℤ) (H : E), Nonempty (H ≅ K.homology p) → ∀ n,
      P ((T.obj ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H)).homology n))
    (n : ℤ) : P ((T.obj K).homology n) := by
  refine induction_truncation (a := a) (b := b) (fun K => ∀ n, P ((T.obj K).homology n))
    (fun n => hzero ((T ⋙ HomologicalComplex.homologyFunctor A _ n).map_isZero (isZero_zero _)))
    (fun {K L} f hf => ?_) (fun S hS h₁ h₃ n => hext ((hT S hS).homology_exact₂ n) (h₁ n) (h₃ n))
    K hK n
  have := hTq f hf
  exact ⟨fun h n => hiso (asIso (HomologicalComplex.homologyMap (T.map f) n)) (h n),
    fun h n => hiso (asIso (HomologicalComplex.homologyMap (T.map f) n)).symm (h n)⟩

include hT hTq in
/-- A natural transformation that is a quasi-isomorphism at the cohomology objects of `K` placed
in their degrees is one at `K`. -/
theorem quasiIso_app_of_bounded {T' : CochainComplex E ℤ ⥤ CochainComplex A ℤ}
    [T'.PreservesZeroMorphisms]
    (hT' : ∀ S : ShortComplex (CochainComplex E ℤ), S.ShortExact → (S.map T').ShortExact)
    (hTq' : ∀ {K L : CochainComplex E ℤ} (f : K ⟶ L), QuasiIso f → QuasiIso (T'.map f))
    (τ : T ⟶ T') {a b : ℤ} (K : CochainComplex E ℤ) [K.IsGE a] [K.IsLE b]
    (hK : ∀ (p : ℤ) (H : E), Nonempty (H ≅ K.homology p) →
      QuasiIso (τ.app ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H))) :
    QuasiIso (τ.app K) := by
  refine induction_truncation (a := a) (b := b) (fun K => QuasiIso (τ.app K)) ?_
    (fun {K L} f hf => ?_) (fun S hS h₁ h₃ => ?_) K hK
  · exact ⟨fun i => ⟨⟨0, ((T ⋙ HomologicalComplex.homologyFunctor A _ i).map_isZero
        (isZero_zero _)).eq_of_src _ _,
      ((T' ⋙ HomologicalComplex.homologyFunctor A _ i).map_isZero
        (isZero_zero _)).eq_of_src _ _⟩⟩⟩
  · have := hTq f hf
    have := hTq' f hf
    constructor
    · intro h
      have : QuasiIso (T.map f ≫ τ.app L) := by
        rw [τ.naturality]
        infer_instance
      exact quasiIso_of_comp_left (T.map f) (τ.app L)
    · intro h
      have : QuasiIso (τ.app K ≫ T'.map f) := by
        rw [← τ.naturality]
        infer_instance
      exact quasiIso_of_comp_right (τ.app K) (T'.map f)
  · exact AlternatingCech.quasiIso_τ₂_of_shortExact (S.mapNatTrans τ) (hT S hS) (hT' S hS) h₁ h₃

end CochainComplex
