import Canon.CategoryTheory.Skeletal.Conventions
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe v u

open CategoryTheory Limits ZeroObject

namespace ModuleCat.Complexes

/-- The complex `ℤ` concentrated in degree `0`. -/
noncomputable abbrev intAtZero : Complexes ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- `1 → 0` is a differential of homological `ℤ`-graded complexes. -/
lemma rel_one_zero : (ComplexShape.down ℤ).Rel 1 0 := by simp

/-- The contractible complex `ℤ --id--> ℤ` in degrees `1` and `0`. -/
noncomputable abbrev idDouble : Complexes ℤ :=
  HomologicalComplex.double (𝟙 (ModuleCat.of ℤ ℤ)) rel_one_zero

/-- The zero complex. -/
noncomputable abbrev zeroCx : Complexes ℤ := HomologicalComplex.zero

/-- `ℤ` is a nonzero `ℤ`-module. -/
lemma not_isZero_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  intro h
  exact zero_ne_one (@Subsingleton.elim ℤ h 0 1)

/-- The zero complex is exact in every degree. -/
lemma zeroCx_exactAt (n : ℤ) : zeroCx.ExactAt n :=
  HomologicalComplex.ExactAt.of_isZero (K := zeroCx) (i := n)
    (show IsZero (0 : ModuleCat.{0} ℤ) from isZero_zero _)

/-- `ℤ --id--> ℤ` is exact in every degree. -/
lemma idDouble_exactAt (n : ℤ) : idDouble.ExactAt n := by
  by_cases h1 : n = 1
  · subst h1
    rw [HomologicalComplex.exactAt_iff' (K := idDouble) (i := 2) (j := 1) (k := 0)
      (hi := by simp) (hk := by simp),
      ShortComplex.exact_iff_mono (S := idDouble.sc' 2 1 0)
        (hf := HomologicalComplex.double_d_eq_zero₀ (𝟙 (ModuleCat.of ℤ ℤ)) rel_one_zero 2 1
          (by norm_num))]
    show Mono (idDouble.d 1 0)
    rw [HomologicalComplex.double_d (𝟙 (ModuleCat.of ℤ ℤ)) rel_one_zero (by norm_num)]
    infer_instance
  by_cases h0 : n = 0
  · subst h0
    rw [HomologicalComplex.exactAt_iff' (K := idDouble) (i := 1) (j := 0) (k := -1)
      (hi := by simp) (hk := by simp),
      ShortComplex.exact_iff_epi (S := idDouble.sc' 1 0 (-1))
        (hg := HomologicalComplex.double_d_eq_zero₀ (𝟙 (ModuleCat.of ℤ ℤ)) rel_one_zero 0 (-1)
          (by norm_num))]
    show Epi (idDouble.d 1 0)
    rw [HomologicalComplex.double_d (𝟙 (ModuleCat.of ℤ ℤ)) rel_one_zero (by norm_num)]
    infer_instance
  exact HomologicalComplex.ExactAt.of_isZero (K := idDouble) (i := n)
    (HomologicalComplex.isZero_double_X (𝟙 (ModuleCat.of ℤ ℤ)) rel_one_zero n h1 h0)

/-- The zero map `0 ⟶ ℤ[0]` is not a weak equivalence of `Mod_ℤ`: `ℤ[0]` has nonzero homology
in degree `0`. -/
theorem not_quasiIso_zero_intAtZero : ¬ quasiIso ℤ (0 : zeroCx ⟶ intAtZero) := by
  intro h
  have h0 : QuasiIsoAt (0 : zeroCx ⟶ intAtZero) 0 := by
    have : QuasiIso (0 : zeroCx ⟶ intAtZero) := h
    infer_instance
  rw [quasiIsoAt_iff_exactAt _ _ (zeroCx_exactAt 0),
    HomologicalComplex.exactAt_iff_isZero_homology] at h0
  exact not_isZero_int (h0.of_iso
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0 _).symm)

/-- `Mod_ℤ` inverts more than the isomorphisms of chain complexes: the map from the zero
complex to the contractible complex `ℤ --id--> ℤ` is a quasi-isomorphism but not an
isomorphism. -/
theorem exists_quasiIso_not_isIso :
    ∃ (K L : Complexes ℤ) (f : K ⟶ L), quasiIso ℤ f ∧ ¬ IsIso f := by
  refine ⟨zeroCx, idDouble, 0, ?_, ?_⟩
  · show QuasiIso _
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_exactAt _ _ (zeroCx_exactAt n)]
    exact idDouble_exactAt n
  · intro h
    have e : zeroCx.X 1 ≅ idDouble.X 1 :=
      (HomologicalComplex.eval _ _ 1).mapIso (asIso (0 : zeroCx ⟶ idDouble))
    exact not_isZero_int ((show IsZero (zeroCx.X 1) from isZero_zero _).of_iso
      ((HomologicalComplex.doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) rel_one_zero).symm ≪≫ e.symm))

end ModuleCat.Complexes

namespace CommRingCat.ModulePair

/-- The pair `(ℤ, ℤ)`. -/
noncomputable abbrev intPair : ModulePair.{0} :=
  ⟨CommRingCat.of ℤ, ModuleCat.of ℤ ℤ⟩

/-- The pair `(ℚ, ℚ)`. -/
noncomputable abbrev ratPair : ModulePair.{0} :=
  ⟨CommRingCat.of ℚ, ModuleCat.of ℚ ℚ⟩

/-- Morphisms of `Ring+` go in the direction of the ring map: there is a morphism
`(ℤ, ℤ) ⟶ (ℚ, ℚ)` over the inclusion `ℤ → ℚ`, sent by `G0` to that inclusion. -/
theorem exists_hom_int_rat : ∃ φ : intPair ⟶ ratPair,
    ModulePair.forget.map φ = CommRingCat.ofHom (Int.castRingHom ℚ) :=
  ⟨⟨CommRingCat.ofHom (Int.castRingHom ℚ),
    (0 : ModuleCat.of ℤ ℤ ⟶
      (ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj (ModuleCat.of ℚ ℚ))⟩, rfl⟩

/-- There is no morphism `(ℚ, ℚ) ⟶ (ℤ, ℤ)` in `Ring+`, since there is no ring map `ℚ → ℤ`. -/
theorem isEmpty_hom_rat_int : IsEmpty (ratPair ⟶ intPair) := by
  refine ⟨fun φ => ?_⟩
  have h : φ.base.hom (1 / 2) + φ.base.hom (1 / 2) = 1 := by
    rw [← map_add, add_halves, map_one]
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x + x = 1 := ⟨_, h⟩
  omega

/-- Restricting the zero module along any ring map gives a zero module. -/
lemma isZero_restrictScalars_punit {A : CommRingCat.{0}} (f : A ⟶ CommRingCat.of PUnit.{1}) :
    IsZero ((ModuleCat.restrictScalars f.hom).obj (ModuleCat.of PUnit.{1} PUnit.{1})) :=
  haveI : Subsingleton ((ModuleCat.restrictScalars f.hom).obj
      (ModuleCat.of PUnit.{1} PUnit.{1})) := inferInstanceAs (Subsingleton PUnit)
  ModuleCat.isZero_of_subsingleton _

/-- The pair `(0, 0)` of the zero ring and its zero module is terminal in `Ring+`: the zero
ring and the zero module are allowed, and the fiber map into `0` is unique. -/
noncomputable def isTerminalZero :
    IsTerminal (⟨CommRingCat.of PUnit.{1}, ModuleCat.of PUnit.{1} PUnit.{1}⟩ : ModulePair.{0}) :=
  IsTerminal.ofUniqueHom
    (fun X => ⟨punitIsTerminal.from X.base,
      (isZero_restrictScalars_punit (punitIsTerminal.from X.base)).from_ _⟩)
    (fun X φ => by
      have h : φ.base = punitIsTerminal.from X.base := punitIsTerminal.hom_ext _ _
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ h ?_
      exact (isZero_restrictScalars_punit φ.base).eq_of_tgt _ _)

end CommRingCat.ModulePair

namespace FintypeCat

/-- Every object of `Fin_{≤0}` is the empty set. -/
theorem isEmpty_of_boundedCard_zero (X : BoundedCard.{0} 0) : IsEmpty X.obj :=
  Finite.card_eq_zero_iff.mp (Nat.le_zero.mp X.property)

/-- `{0, …, n-1}` is an object of `Fin_{≤n}` and `{0, …, n}` is not: the bound is inclusive
and counts elements. -/
theorem cardLE_fin (n : ℕ) :
    cardLE n (FintypeCat.of (Fin n)) ∧ ¬ cardLE n (FintypeCat.of (Fin (n + 1))) := by
  refine ⟨?_, ?_⟩
  · show Nat.card (Fin n) ≤ n
    simp
  · show ¬ Nat.card (Fin (n + 1)) ≤ n
    simp

/-- In `Fin^inj` there is no morphism from `Fin 2` to `Fin 1`. -/
theorem isEmpty_inj_hom_two_one :
    IsEmpty ((⟨FintypeCat.of (Fin 2)⟩ : Inj.{0}) ⟶ ⟨FintypeCat.of (Fin 1)⟩) := by
  refine ⟨fun f => ?_⟩
  have h : (0 : Fin 2) = 1 := f.property (Subsingleton.elim (α := Fin 1) _ _)
  exact absurd h (by decide)

/-- Every endomorphism in `Fin^inj` is a bijection (the sets are finite). -/
theorem bijective_of_inj_endo (X : Inj.{0}) (f : X ⟶ X) : Function.Bijective f.hom :=
  Finite.injective_iff_bijective.mp f.property

/-- The empty set is an object of `Fin^inj`, and it is initial. -/
noncomputable def isInitialEmpty : IsInitial (⟨FintypeCat.of PEmpty⟩ : Inj.{0}) :=
  IsInitial.ofUniqueHom
    (fun Y => ⟨FintypeCat.homMk PEmpty.elim, fun a => PEmpty.elim a⟩)
    (fun Y f => by
      ext a
      exact PEmpty.elim a)

end FintypeCat

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- In every category, (isomorphisms, all morphisms) is an orthogonal factorization system. -/
theorem isOrthogonalFactorizationSystem_isomorphisms_top :
    IsOrthogonalFactorizationSystem (isomorphisms C) ⊤ where
  rlp := by
    ext X Y p
    refine ⟨fun _ => trivial, fun _ A B i hi => ?_⟩
    have : IsIso i := hi
    infer_instance
  llp := by
    ext A B i
    refine ⟨fun h => ?_, fun hi X Y p _ => ?_⟩
    · have := h i trivial
      have sq : CommSq (𝟙 A) i i (𝟙 B) := ⟨by simp⟩
      exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩
    · have : IsIso i := hi
      infer_instance
  hasFactorization := ⟨fun {X _} f =>
    ⟨{ Z := X, i := 𝟙 X, p := f, hi := (inferInstance : IsIso (𝟙 X)), hp := trivial }⟩⟩
  lift_unique := by
    intro A B X Y i p hi hp l₁ l₂ h₁ h₂
    have : IsIso i := hi
    exact (cancel_epi i).mp h₁

/-- Left cancellation, which needs uniqueness of fillers: if `f` and `f ≫ g` lie in `E`, so
does `g`. -/
theorem IsOrthogonalFactorizationSystem.of_comp_left {E M : MorphismProperty C}
    [h : IsOrthogonalFactorizationSystem E M] {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
    (hf : E f) (hfg : E (f ≫ g)) : E g := by
  rw [← llp_eq_of_wfs E M]
  rw [← llp_eq_of_wfs E M] at hfg
  intro X Y p hp
  constructor
  intro u v sq
  have := hfg p hp
  have sq' : CommSq (f ≫ u) (f ≫ g) p v := ⟨by rw [Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨⟨sq'.lift, ?_, sq'.fac_right⟩⟩⟩
  exact h.lift_unique f p hf hp _ _ (by rw [← Category.assoc]; exact sq'.fac_left)
    (by rw [Category.assoc, sq'.fac_right, sq.w])

/-- The empty map of finite sets. -/
def emptyToUnit : FintypeCat.of PEmpty.{1} ⟶ FintypeCat.of PUnit.{1} :=
  FintypeCat.homMk PEmpty.elim

/-- (isomorphisms, isomorphisms) is not an orthogonal factorization system on finite sets: the
empty map `∅ → *` does not factor through isomorphisms. -/
theorem not_isOrthogonalFactorizationSystem_isomorphisms_isomorphisms :
    ¬ IsOrthogonalFactorizationSystem (isomorphisms FintypeCat.{0})
      (isomorphisms FintypeCat.{0}) := by
  intro h
  obtain ⟨d⟩ := h.hasFactorization.nonempty_mapFactorizationData emptyToUnit
  have := d.hi
  have := d.hp
  have : IsIso emptyToUnit := by
    rw [← d.fac]
    infer_instance
  exact PEmpty.elim (inv emptyToUnit PUnit.unit)

/-- The image factorization `X ↠ range f ↪ Y` of a map of sets, with surjective first
factor and injective second factor. -/
def typeImageFactorization {X Y : Type} (f : X ⟶ Y) :
    MapFactorizationData (epimorphisms Type) (monomorphisms Type) f where
  Z := Set.range f
  i := TypeCat.ofHom (Set.rangeFactorization f)
  p := TypeCat.ofHom Subtype.val
  fac := rfl
  hi := (ofHom_epi_iff_surjective _).2 Set.rangeFactorization_surjective
  hp := (ofHom_mono_iff_injective _).2 Subtype.val_injective

/-- Every map of sets factors as a surjection followed by an injection. -/
instance typeHasFactorizationEpiMono :
    HasFactorization (epimorphisms Type) (monomorphisms Type) where
  nonempty_mapFactorizationData f := ⟨typeImageFactorization f⟩

/-- A surjection has the left lifting property against an injection (lift
`b ↦ u (a)` for any `a` over `b`; well defined by injectivity of `p`). -/
theorem typeHasLiftingProperty_of_surjective_of_injective {A B X Y : Type} (i : A ⟶ B)
    (p : X ⟶ Y) (hi : Function.Surjective i) (hp : Function.Injective p) :
    HasLiftingProperty i p where
  sq_hasLift {u v} sq := by
    have w : ∀ a, p (u a) = v (i a) := fun a => types_congr_hom sq.w a
    refine ⟨⟨⟨TypeCat.ofHom (fun b => u (Function.surjInv hi b)), ?_, ?_⟩⟩⟩
    · refine ConcreteCategory.hom_ext _ _ fun a => ?_
      show u (Function.surjInv hi (i a)) = u a
      apply hp
      rw [w, w, Function.surjInv_eq hi]
    · refine ConcreteCategory.hom_ext _ _ fun b => ?_
      show p (u (Function.surjInv hi b)) = v b
      rw [w, Function.surjInv_eq hi]

/-- Epimorphisms and monomorphisms form an orthogonal factorization system on the category of
sets: the image factorization, lifting by surjectivity on the left and injectivity on the right,
and uniqueness of the filler by surjectivity of the left side (Schommer-Pries Lemma 2.62 at
`n = 0`). -/
instance instOFS_typeEpiMono :
    IsOrthogonalFactorizationSystem (epimorphisms Type) (monomorphisms Type) :=
  { IsWeakFactorizationSystem.mk' (epimorphisms Type) (monomorphisms Type) (fun i p hi hp =>
      typeHasLiftingProperty_of_surjective_of_injective i p ((epi_iff_surjective i).1 hi)
        ((mono_iff_injective p).1 hp)) with
    lift_unique := by
      intro A B X Y i p hi hp l₁ l₂ h₁ h₂
      have : Epi i := hi
      exact (cancel_epi i).mp h₁ }

/-- The constant map `Fin 3 → Fin 2` with value `0`; its image `{0}` is a proper
subset. -/
def constFin32 : (Fin 3 : Type) ⟶ Fin 2 := TypeCat.ofHom fun _ => 0

/-- The system is not one of the trivial ones `(iso, all)`, `(all, iso)`: the image
factorization of `constFin32` has a surjective-but-not-injective `E`-part (`3 → 1` points) and
an injective-but-not-surjective `M`-part (`{0} ↪ Fin 2`), so neither factor is an
isomorphism. -/
theorem typeImageFactorization_constFin32_not_isIso :
    ¬ IsIso (typeImageFactorization constFin32).i ∧
      ¬ IsIso (typeImageFactorization constFin32).p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [isIso_iff_bijective] at h
    dsimp only [typeImageFactorization] at h
    have h01 : (0 : Fin 3) = 1 := h.1 (Subtype.ext rfl)
    exact absurd h01 (by decide)
  · rw [isIso_iff_bijective] at h
    dsimp only [typeImageFactorization] at h
    obtain ⟨⟨y, x, hx⟩, hy⟩ := h.2 1
    have h01 : (0 : Fin 2) = 1 := hx.trans hy
    exact absurd h01 (by decide)

/-- `E ≠ M`: the successor map `ℕ → ℕ` is an injection that is not a surjection. -/
theorem epimorphisms_ne_monomorphisms_type : epimorphisms Type ≠ monomorphisms Type := by
  intro h
  have hs : monomorphisms Type (TypeCat.ofHom Nat.succ : ℕ ⟶ ℕ) :=
    (ofHom_mono_iff_injective _).2 Nat.succ_injective
  rw [← h] at hs
  obtain ⟨n, hn⟩ := (ofHom_epi_iff_surjective _).1 hs 0
  exact Nat.succ_ne_zero n hn

end CategoryTheory.MorphismProperty

namespace FintypeCat

/-- A two-element set is an object of `Fin_{≤2}`: the bound is inclusive, so a set with exactly
`n` elements has cardinality at most `n`. Catches a strict bound `Nat.card X < n`.
Catalogue: qt-not-category-of-finite-sets-of-bounded-cardinality. -/
theorem cardLE_two_fin_two : cardLE 2 (FintypeCat.of (Fin 2)) := by
  show Nat.card (Fin 2) ≤ 2
  simp

end FintypeCat

namespace CategoryTheory.MorphismProperty

/-- On finite sets, (isomorphisms, all morphisms) is an orthogonal factorization system. A
uniqueness clause that forgets the condition `i ≫ l₁ = i ≫ l₂` fails here: the two maps
`* → {0, 1}` agree after the non-injective map `{0, 1} → *` but differ.
Catalogue: qt-def-orthogonal-factorization-system. -/
theorem isOrthogonalFactorizationSystem_isomorphisms_top_fintypeCat :
    IsOrthogonalFactorizationSystem (isomorphisms FintypeCat.{0}) ⊤ :=
  isOrthogonalFactorizationSystem_isomorphisms_top

end CategoryTheory.MorphismProperty

namespace CategoryTheory

/-- Mathlib's `Skeletal C` agrees with the source's notion of a skeletal category: two objects
are isomorphic exactly when they are equal.
Catalogue: qt-def-skeletal-category. -/
theorem skeletal_agreement (C : Type u) [Category.{v} C] :
    Skeletal C ↔ ∀ X Y : C, (Nonempty (X ≅ Y) ↔ X = Y) := by
  refine ⟨fun h X Y => ⟨fun e => h e, fun e => e ▸ ⟨Iso.refl X⟩⟩, fun h X Y e => ?_⟩
  exact (h X Y).mp e

end CategoryTheory

namespace SSet

open Simplicial

/-- Mathlib's `SSet.Quasicategory S` is Joyal's quasi-category (weak Kan complex) of the
source: every inner horn `Λ[n, i] → S`, `0 < i < n`, extends to a simplex `Δ[n] → S`.
Catalogue: qt-not-model-and-translation-conventions-for-categories-used-throug. -/
theorem quasicategory_agreement (S : SSet) :
    Quasicategory S ↔ ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 1)⦄, 0 < i → i < Fin.last n →
      ∀ σ₀ : (Λ[n, i] : SSet) ⟶ S, ∃ σ : Δ[n] ⟶ S, σ₀ = Λ[n, i].ι ≫ σ :=
  ⟨fun _ _ _ h0 hn σ₀ => Quasicategory.hornFilling h0 hn σ₀,
    fun H => ⟨fun _ _ σ₀ h0 hn => H h0 hn σ₀⟩⟩

end SSet

namespace IsAlgClosed

open Polynomial

/-- Mathlib's `IsAlgClosed k` is the source's ⸢algebraically closed field⸣: every polynomial
of nonzero degree over `k` has a root in `k`.
Catalogue: qt-not-standing-conventions-base-field-cardinality-weak-structure. -/
theorem isAlgClosed_agreement (k : Type u) [Field k] :
    IsAlgClosed k ↔ ∀ p : k[X], p.degree ≠ 0 → ∃ x, p.IsRoot x :=
  ⟨fun _ p hp => IsAlgClosed.exists_root p hp,
    fun H => IsAlgClosed.of_exists_root k fun p _ hp => H p (degree_pos_of_irreducible hp).ne'⟩

end IsAlgClosed

attribute [local simp] FintypeCat.cardLE
