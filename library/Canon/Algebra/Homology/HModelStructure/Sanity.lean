/-
Tests of the projective model structure on unbounded chain complexes.
-/
import Canon.Algebra.Homology.HModelStructure
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# Tests: the projective fibrations of unbounded chain complexes

The epimorphisms in every degree are the maps with the right lifting property against the acyclic
cofibrations.  The complexes are indexed by the integers, so no degree is exempt: the zero map to a
ring in degree zero does not lift.
-/

noncomputable section

namespace ChainComplex.ProjectiveFibrationTest

open CategoryTheory Limits HomotopicalAlgebra
open scoped ChainComplex.modelCategoryProjective ZeroObject

universe u

variable {R : Type u} [Ring R] {S : Type u} (deg : S → ℤ)

/-- A direct sum of discs: the complex of free modules with one generator in degree `deg s` for
each `s`, and its boundary as another. -/
abbrev discs : ChainComplex (ModuleCat.{u} R) ℤ where
  X k := ModuleCat.of R ({s : S // deg s = k ∨ deg s = k + 1} →₀ R)
  d i j := ModuleCat.ofHom (Finsupp.linearCombination R fun s =>
    if h : deg s = i ∧ i = j + 1 then Finsupp.single ⟨s, .inr (h.1.trans h.2)⟩ 1 else 0)
  shape i j hij := by
    ext s
    simp [show i ≠ j + 1 from fun h => hij h.symm]
  d_comp_d' i j k hij hjk := by
    ext s
    have h : ¬ (deg s = i ∧ deg s = j) := fun h => by
      have : j + 1 = i := hij
      omega
    by_cases hs : deg s = i ∧ i = j + 1 <;> simp [hs]

variable {deg} {K L : ChainComplex (ModuleCat.{u} R) ℤ}

theorem discs_ext {M : ModuleCat.{u} R} {k : ℤ} {φ ψ : (discs (R := R) deg).X k ⟶ M}
    (h : ∀ s : {s : S // deg s = k ∨ deg s = k + 1},
      φ.hom (Finsupp.single s 1) = ψ.hom (Finsupp.single s 1)) : φ = ψ :=
  ModuleCat.hom_ext (Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s))

/-- The map out of a sum of discs with given values at the generators. -/
def ofValues (x : ∀ s, K.X (deg s)) : discs (R := R) deg ⟶ K where
  f k := ModuleCat.ofHom (Finsupp.linearCombination R fun s =>
    (K.d (deg s) k).hom (x s) + if h : deg s = k then (K.XIsoOfEq h).hom.hom (x s) else 0)
  comm' i j hij := by
    refine discs_ext fun ⟨s, hs⟩ => ?_
    obtain rfl : j + 1 = i := hij
    by_cases h : deg s = j + 1 <;> simp [h, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]

/-- The generator of a disc. -/
def gen (s : S) : (discs (R := R) deg).X (deg s) :=
  Finsupp.single ⟨s, .inl rfl⟩ 1

theorem ofValues_gen (x : ∀ s, K.X (deg s)) (s : S) :
    ((ofValues x).f (deg s)).hom (gen s) = x s := by
  simp [ofValues, gen]

theorem hom_ext_gen {φ ψ : discs (R := R) deg ⟶ K}
    (h : ∀ s, (φ.f (deg s)).hom (gen s) = (ψ.f (deg s)).hom (gen s)) : φ = ψ := by
  ext k : 1
  refine discs_ext fun ⟨s, hs⟩ => ?_
  obtain rfl | hs := hs
  · exact h s
  · have e : (Finsupp.single ⟨s, .inr hs⟩ 1 : (discs (R := R) deg).X k) =
        ((discs (R := R) deg).d (deg s) k).hom (gen s) := by
      simp [gen, hs]
    rw [e, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← ModuleCat.hom_comp, ← φ.comm, ← ψ.comm, ModuleCat.hom_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, h]

variable (K) in
/-- The map from the discs with a generator for every element of a complex. -/
def cover : discs (R := R) (Sigma.fst : (Σ n, K.X n) → ℤ) ⟶ K :=
  ofValues Sigma.snd

/-- A map through which the cover factors is an epimorphism in every degree. -/
theorem epi_of_comp_eq_cover {φ : discs (R := R) (Sigma.fst : (Σ n, L.X n) → ℤ) ⟶ K} {p : K ⟶ L}
    (h : φ ≫ p = cover L) (n : ℤ) : Epi (p.f n) :=
  (ModuleCat.epi_iff_surjective _).2 fun y => ⟨(φ.f n).hom (gen (⟨n, y⟩ : Σ n, L.X n)), by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, h]
    exact ofValues_gen _ (⟨n, y⟩ : Σ n, L.X n)⟩

/-- The inclusion of a complex into its sum with discs has the left lifting property against the
maps that are epimorphisms in every degree. -/
theorem hasLiftingProperty_inl (A : ChainComplex (ModuleCat.{u} R) ℤ) {p : K ⟶ L}
    (hp : ∀ n, Epi (p.f n)) :
    HasLiftingProperty (biprod.inl : A ⟶ A ⊞ discs (R := R) deg) p := by
  refine ⟨fun {u v} sq => ?_⟩
  have hs : ∀ s, ∃ x : K.X (deg s), (p.f (deg s)).hom x =
      ((biprod.inr ≫ v).f (deg s)).hom (gen s) :=
    fun s => (ModuleCat.epi_iff_surjective _).1 (hp _) _
  choose x hx using hs
  refine ⟨⟨⟨biprod.desc u (ofValues x), by simp, ?_⟩⟩⟩
  refine biprod.hom_ext' _ _ (by simpa using sq.w) (hom_ext_gen fun s => ?_)
  rw [biprod.inr_desc_assoc, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ofValues_gen, hx]

variable (R deg) in
/-- A sum of discs is contractible. -/
def discsContraction : Homotopy (𝟙 (discs (R := R) deg)) 0 where
  hom i j := ModuleCat.ofHom (Finsupp.linearCombination R fun s =>
    if h : deg s = j ∧ j = i + 1 then Finsupp.single ⟨s, .inl h.1⟩ 1 else 0)
  zero i j hij := by
    ext s
    simp [show j ≠ i + 1 from fun h => hij h.symm]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    refine discs_ext fun ⟨s, hs⟩ => ?_
    obtain rfl | hs := hs
    · simp
    · simp [hs]

/-- Adding a sum of discs does not change the homology. -/
theorem quasiIso_inl (A : ChainComplex (ModuleCat.{u} R) ℤ) :
    QuasiIso (biprod.inl : A ⟶ A ⊞ discs (R := R) deg) :=
  homotopyEquivalences_le_quasiIso _ _ _ ⟨{
    hom := biprod.inl
    inv := biprod.fst
    homotopyHomInvId := Homotopy.ofEq (by simp)
    homotopyInvHomId := (Homotopy.equivSubZero.symm ((Homotopy.ofEq
      (sub_eq_iff_eq_add'.2 biprod.total.symm)).trans
        ((((Homotopy.ofEq (by simp)).trans
          (((discsContraction R deg).compLeft biprod.snd).compRight biprod.inr)).trans
            (Homotopy.ofEq (by simp)))))).symm }, rfl⟩

/-- The inclusion of a complex into its sum with discs is an acyclic cofibration. -/
theorem trivialCofibrations_inl (A : ChainComplex (ModuleCat.{u} R) ℤ) :
    trivialCofibrations _ (biprod.inl : A ⟶ A ⊞ discs (R := R) deg) :=
  ⟨fun _ _ _ hp => hasLiftingProperty_inl A hp.1, quasiIso_inl A⟩

variable (R) in
/-- **The projective fibrations of unbounded chain complexes**, the epimorphisms in every degree,
are the maps with the right lifting property against the acyclic cofibrations. -/
theorem rlp_trivialCofibrations :
    (trivialCofibrations (ChainComplex (ModuleCat.{u} R) ℤ)).rlp = fibrations _ := by
  ext X Y p
  constructor
  · intro hp
    have := hp _ (trivialCofibrations_inl (deg := (Sigma.fst : (Σ n, Y.X n) → ℤ)) X)
    have sq : CommSq (𝟙 X) biprod.inl p (biprod.desc p (cover Y)) := ⟨by simp⟩
    exact epi_of_comp_eq_cover (φ := biprod.inr ≫ sq.lift) (by simp)
  · intro hp A B i hi
    have hq : trivialFibrations _ (biprod.desc i (cover B)) :=
      ⟨epi_of_comp_eq_cover (φ := biprod.inr) (by simp), by
        have := quasiIso_inl (deg := (Sigma.fst : (Σ n, B.X n) → ℤ)) A
        have h : QuasiIso (biprod.inl ≫ biprod.desc i (cover B)) := by
          rw [biprod.inl_desc]
          exact hi.2
        exact quasiIso_of_comp_left biprod.inl (biprod.desc i (cover B))⟩
    have := hi.1 _ hq
    have := hasLiftingProperty_inl (deg := (Sigma.fst : (Σ n, B.X n) → ℤ)) A hp
    exact (RetractArrow.ofLeftLiftingProperty (f := i) (i := biprod.inl)
      (p := biprod.desc i (cover B)) (by simp)).leftLiftingProperty p

/-- The zero map to a nonzero ring in degree zero does not have the right lifting property against
the acyclic cofibrations: there is no exempt lowest degree. -/
theorem not_rlp_zero [Nontrivial R] : ¬ (trivialCofibrations _).rlp
    (0 : (0 : ChainComplex (ModuleCat.{u} R) ℤ) ⟶
      (HomologicalComplex.single _ _ 0).obj (ModuleCat.of R R)) := by
  rw [rlp_trivialCofibrations]
  intro h
  have h0 := (@IsZero.of_epi_eq_zero _ _ _ _ _ _ (h 0) rfl).of_iso
    (HomologicalComplex.singleObjXSelf (.down ℤ) 0 (ModuleCat.of R R)).symm
  exact not_subsingleton R (ModuleCat.subsingleton_of_isZero h0)

end ChainComplex.ProjectiveFibrationTest

end
