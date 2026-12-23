import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

universe v u v' u'

namespace CategoryTheory

open Limits ZeroObject

section SimpleObjects

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The isomorphism class of `X` lies in `O(C)` exactly when `X` is simple. -/
theorem mk_mem_simpleIsoClasses_iff (X : C) :
    Quotient.mk (isIsomorphicSetoid C) X ∈ simpleIsoClasses C ↔ Simple X := by
  constructor
  · rintro ⟨Y, hY, h⟩
    obtain ⟨e⟩ := Quotient.exact h
    exact Simple.of_iso e.symm
  · intro h
    exact ⟨X, h, rfl⟩

/-- The isomorphism class of a zero object is not in `O(C)`. -/
theorem mk_notMem_simpleIsoClasses_of_isZero {X : C} (hX : IsZero X) :
    Quotient.mk (isIsomorphicSetoid C) X ∉ simpleIsoClasses C := by
  rw [mk_mem_simpleIsoClasses_iff]
  intro h
  exact Simple.not_isZero X hX

end SimpleObjects

section Image

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Every quotient of some `F X` lies in `Im F`. -/
theorem subquotientImage_of_epi (F : C ⥤ D) (X : C) {Y : D} (p : F.obj X ⟶ Y) [Epi p] :
    F.subquotientImage Y :=
  ⟨X, F.obj X, 𝟙 _, p, inferInstance, inferInstance⟩

/-- Every subobject of some `F X` lies in `Im F`. -/
theorem subquotientImage_of_mono (F : C ⥤ D) (X : C) {Y : D} (i : Y ⟶ F.obj X) [Mono i] :
    F.subquotientImage Y :=
  ⟨X, Y, i, 𝟙 _, inferInstance, inferInstance⟩

/-- The image of the zero functor contains only zero objects. -/
theorem isZero_of_subquotientImage_const_zero [HasZeroMorphisms D] [HasZeroObject D] {Y : D}
    (hY : ((Functor.const C).obj (0 : D)).subquotientImage Y) : IsZero Y := by
  obtain ⟨X, W, i, p, hi, hp⟩ := hY
  exact IsZero.of_epi p (IsZero.of_mono i (isZero_zero D))

end Image

section Socle

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every simple subobject of `X` lies in the socle of `X`. -/
theorem le_socle {X : C} [IsNoetherianObject X] (T : Subobject X) [Simple (T : C)] :
    T ≤ socle X := by
  classical
  let M : Set (Subobject X) :=
    {S | ∃ s : Finset (Subobject X), (∀ T ∈ s, Simple (T : C)) ∧ s.sup id = S}
  have hne : M.Nonempty := ⟨⊥, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
  obtain ⟨s, hs, hm⟩ : socle X ∈ M := wellFounded_gt.min_mem M hne
  have hmem : T ⊔ socle X ∈ M := by
    refine ⟨insert T s, fun U hU => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hU with rfl | hU
      · infer_instance
      · exact hs U hU
    · rw [Finset.sup_insert, hm]
      rfl
  have hnlt : ¬ socle X < T ⊔ socle X := wellFounded_gt.not_lt_min M hmem
  have heq : socle X = T ⊔ socle X :=
    (le_sup_right.lt_or_eq).resolve_left hnlt
  rw [heq]
  exact le_sup_left

/-- The socle of `X` lies in every subobject containing all simple subobjects of `X`. -/
theorem socle_le {X : C} [IsNoetherianObject X] (S : Subobject X)
    (h : ∀ T : Subobject X, Simple (T : C) → T ≤ S) : socle X ≤ S := by
  let M : Set (Subobject X) :=
    {S | ∃ s : Finset (Subobject X), (∀ T ∈ s, Simple (T : C)) ∧ s.sup id = S}
  have hne : M.Nonempty := ⟨⊥, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
  obtain ⟨s, hs, hm⟩ : socle X ∈ M := wellFounded_gt.min_mem M hne
  rw [← hm]
  exact Finset.sup_le fun T hT => h T (hs T hT)

/-- An object without simple subobjects has socle `⊥`. -/
theorem socle_eq_bot {X : C} [IsNoetherianObject X]
    (h : ∀ T : Subobject X, ¬ Simple (T : C)) : socle X = ⊥ :=
  le_bot_iff.1 (socle_le ⊥ fun T hT => absurd hT (h T))

/-- A simple object is its own socle. -/
theorem socle_eq_top_of_simple (X : C) [IsNoetherianObject X] [Simple X] : socle X = ⊤ := by
  have : Simple ((⊤ : Subobject X) : C) := Simple.of_iso (asIso (⊤ : Subobject X).arrow)
  exact top_le_iff.1 (le_socle ⊤)

variable [∀ Y : C, IsNoetherianObject Y]

/-- The socle filtration is increasing: `X_n ⊆ X_{n+1}`. -/
theorem socleFiltration_le_succ (X : C) (n : ℕ) :
    socleFiltration X n ≤ socleFiltration X (n + 1) := by
  refine Subobject.le_of_factors ((pullback_factors_iff _ _ _).2 ?_)
  rw [cokernel.condition]
  exact Subobject.factors_zero

/-- If `X / X_n` is its own socle (e.g. is simple), then `X_{n+1} = X`. -/
theorem socleFiltration_succ_eq_top {X : C} (n : ℕ)
    (h : socle (cokernel (socleFiltration X n).arrow) = ⊤) : socleFiltration X (n + 1) = ⊤ := by
  simp only [socleFiltration, h, Subobject.pullback_top]

/-- A simple object is reached in one step: `X_1 = X`. -/
theorem socleFiltration_one_of_simple (X : C) [Simple X] : socleFiltration X 1 = ⊤ := by
  apply socleFiltration_succ_eq_top
  have : IsIso (cokernel.π (socleFiltration X 0).arrow) :=
    cokernel.π_of_zero Subobject.bot_arrow
  have : Simple (cokernel (socleFiltration X 0).arrow) :=
    Simple.of_iso (asIso (cokernel.π (socleFiltration X 0).arrow)).symm
  exact socle_eq_top_of_simple _

/-- A zero object has Loewy length `0`. -/
theorem loewyLength_eq_zero_of_isZero {X : C} (hX : IsZero X) : loewyLength X = 0 := by
  have := Subobject.subsingleton_of_isZero hX
  refine le_antisymm ?_ bot_le
  have h0 : socleFiltration X 0 = ⊤ := Subsingleton.elim _ _
  exact (iInf₂_le 0 h0).trans_eq Nat.cast_zero

/-- A simple object has Loewy length `1`. -/
theorem loewyLength_eq_one_of_simple (X : C) [Simple X] : loewyLength X = 1 := by
  have : Nontrivial (Subobject X) := Subobject.nontrivial_of_not_isZero (Simple.not_isZero X)
  refine le_antisymm ((iInf₂_le 1 (socleFiltration_one_of_simple X)).trans_eq Nat.cast_one) ?_
  refine le_iInf₂ fun n hn => ?_
  rcases n with _ | n
  · exact absurd hn bot_ne_top
  · exact_mod_cast Nat.succ_pos n

/-- Simple objects lie in `C_0`. -/
theorem coradicalFiltration_zero_of_simple (X : C) [Simple X] : coradicalFiltration C 0 X := by
  change loewyLength X ≤ ((0 : ℕ) : ℕ∞) + 1
  rw [loewyLength_eq_one_of_simple]
  simp

/-- Zero objects lie in every `C_i`. -/
theorem coradicalFiltration_of_isZero {X : C} (hX : IsZero X) (i : ℕ) :
    coradicalFiltration C i X := by
  change loewyLength X ≤ (i : ℕ∞) + 1
  rw [loewyLength_eq_zero_of_isZero hX]
  simp

/-- The coradical filtration is increasing: `C_i ⊆ C_{i+1}`. -/
theorem coradicalFiltration_mono (i : ℕ) (X : C) (hX : coradicalFiltration C i X) :
    coradicalFiltration C (i + 1) X := by
  change loewyLength X ≤ ((i + 1 : ℕ) : ℕ∞) + 1
  exact hX.trans (by push_cast; gcongr; exact le_self_add)

end Socle

/-- No nonzero `ℤ`-module embedding in `ℤ` is simple (multiplication by `2 a` would be onto). -/
theorem not_simple_of_mono_int {A : ModuleCat.{0} ℤ} (f : A ⟶ ModuleCat.of ℤ ℤ) [Mono f] :
    ¬ Simple A := by
  intro hA
  have hf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
  obtain ⟨x, hx⟩ : ∃ x : A, x ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton A := ⟨fun a b => (h a).trans (h b).symm⟩
    exact Simple.not_isZero A (ModuleCat.isZero_of_subsingleton A)
  have ha : f.hom x ≠ 0 := fun h => hx (hf (h.trans (map_zero _).symm))
  have h2a : (2 * f.hom x : ℤ) ≠ 0 := mul_ne_zero two_ne_zero ha
  let g : A ⟶ A := ModuleCat.ofHom ((2 * f.hom x) • LinearMap.id)
  have hg (y : A) : f.hom (g.hom y) = 2 * f.hom x * f.hom y := by
    simp [g, map_zsmul]
    ring
  have : Mono g := (ModuleCat.mono_iff_injective g).2 fun y z hyz => hf <| by
    have := congrArg f.hom hyz
    rw [hg, hg] at this
    exact mul_left_cancel₀ h2a this
  have hg0 : g ≠ 0 := fun h => by
    have := hg x
    rw [h] at this
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at this
    exact mul_ne_zero h2a ha this.symm
  have : IsIso g := (Simple.mono_isIso_iff_nonzero g).2 hg0
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective g).1 inferInstance x
  have h1 := hg y
  rw [hy] at h1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * m = 1 := ⟨f.hom y, mul_left_cancel₀ ha (by linarith)⟩
  omega

/-- The field `𝔽₂` is a simple object of `FGModuleCat 𝔽₂`. -/
theorem simple_zmod_two : Simple (FGModuleCat.of (ZMod 2) (ZMod 2)) :=
  { mono_isIso_iff_nonzero := fun {Y} f _ => by
      constructor
      · intro _ h0
        subst h0
        have h : 𝟙 (FGModuleCat.of (ZMod 2) (ZMod 2)) = 0 := by
          rw [← IsIso.inv_hom_id (0 : Y ⟶ _), comp_zero]
        have := congrArg (fun φ => φ.hom.hom (1 : ZMod 2)) h
        simp at this
      · intro h0
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra h
          push Not at h
          exact h0 (FGModuleCat.hom_ext (LinearMap.ext h))
        have h1 : f.hom.hom y = 1 := by
          generalize f.hom.hom y = z at hy ⊢
          fin_cases z
          · exact absurd rfl hy
          · rfl
        have hs : Function.Surjective f.hom.hom := fun c =>
          ⟨c • y, by rw [map_smul, h1, smul_eq_mul, mul_one]⟩
        have : Epi f := (forget₂ (FGModuleCat.{0} (ZMod 2)) (ModuleCat.{0} (ZMod 2))).epi_of_epi_map
          ((ModuleCat.epi_iff_surjective _).2 hs)
        exact isIso_of_mono_of_epi f }

/-- `ℤ` is a nonzero `ℤ`-module that is not simple, so its class is not in `O(ModuleCat ℤ)`.
Catches a carrier keeping all nonzero classes. Catalogue: qt-not-o-c-the-set-of-simple-objects. -/
theorem mk_int_notMem_simpleIsoClasses :
    Quotient.mk (isIsomorphicSetoid (ModuleCat.{0} ℤ)) (ModuleCat.of ℤ ℤ) ∉
      simpleIsoClasses (ModuleCat.{0} ℤ) := by
  rw [mk_mem_simpleIsoClasses_iff]
  exact not_simple_of_mono_int (𝟙 _)

/-- In the poset `ℕ`, `1` is a quotient of the subobject `0` of `F X = 0` for the constant functor
at `0`, though no `F X` has `1` as a subobject. Catches dropping quotients.
Catalogue: qt-def-image-of-an-exact-functor. -/
theorem one_mem_subquotientImage_const_zero :
    ((Functor.const ℕ).obj (0 : ℕ)).subquotientImage (1 : ℕ) :=
  ⟨0, 0, 𝟙 _, homOfLE zero_le_one, inferInstance, ⟨fun _ _ _ => Subsingleton.elim _ _⟩⟩

/-- In the poset `{⊥, a, b}` (`a`, `b` incomparable, no point above both), `b` is a quotient of
the subobject `⊥` of `F X = a` for the constant functor at `a`, so `b` lies in `Im F`. Guards
against the order being swapped in the definition: then `b` and `a` would need a common point
above them.
Catalogue: qt-def-image-of-an-exact-functor. -/
theorem inr_mem_subquotientImage_const_inl :
    ((Functor.const (WithBot (Unit ⊕ Unit))).obj
        ((Sum.inl () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))).subquotientImage
      ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit)) :=
  ⟨⊥, ⊥, homOfLE bot_le, homOfLE bot_le, ⟨fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ _ _ => Subsingleton.elim _ _⟩⟩

/-- `ℤ` has no simple submodule, so its socle is `0` (not `ℤ`). Catches joining nonzero
subobjects. Catalogue: qt-def-socle-of-an-object. -/
theorem socle_int_eq_bot [IsNoetherianObject (ModuleCat.of ℤ ℤ)] :
    socle (ModuleCat.of ℤ ℤ) = ⊥ :=
  socle_eq_bot fun T hT => not_simple_of_mono_int T.arrow hT

/-- In a category where every object has finite length, the socle filtration of every object
reaches `X`. Catches a filtration that stops at the socle. Catalogue: qt-def-socle-filtration. -/
theorem exists_socleFiltration_eq_top {C : Type 1} [Category.{0} C] [Abelian C]
    [∀ Y : C, IsNoetherianObject Y] [∀ Y : C, IsArtinianObject Y] (X : C) :
    ∃ n, socleFiltration X n = ⊤ := by
  by_contra hne
  push Not at hne
  refine not_strictMono_of_isNoetherianObject (socleFiltration X) (strictMono_nat_of_lt_succ
    fun n => lt_of_le_of_ne (socleFiltration_le_succ X n) fun heq => ?_)
  have hQ : ¬ IsZero (cokernel (socleFiltration X n).arrow) := fun hz => by
    have : Epi (socleFiltration X n).arrow := Preadditive.epi_of_isZero_cokernel _ hz
    have : IsIso (socleFiltration X n).arrow := isIso_of_mono_of_epi _
    exact hne n (Subobject.eq_top_of_isIso_arrow _)
  obtain ⟨T, hT⟩ := exists_simple_subobject hQ
  have hle := le_socle T
  have hP := Subobject.isPullback (cokernel.π (socleFiltration X n).arrow)
    (socle (cokernel (socleFiltration X n).arrow))
  have hw : ((Subobject.pullback (cokernel.π (socleFiltration X n).arrow)).obj
      (socle (cokernel (socleFiltration X n).arrow))).arrow ≫
        cokernel.π (socleFiltration X n).arrow = 0 := by
    rw [show (Subobject.pullback (cokernel.π (socleFiltration X n).arrow)).obj
      (socle (cokernel (socleFiltration X n).arrow)) = socleFiltration X n from heq.symm]
    exact cokernel.condition _
  have : Epi (Subobject.pullbackπ (cokernel.π (socleFiltration X n).arrow)
      (socle (cokernel (socleFiltration X n).arrow))) := by
    have := Abelian.epi_pullback_of_epi_g (socle (cokernel (socleFiltration X n).arrow)).arrow
      (cokernel.π (socleFiltration X n).arrow)
    rw [← hP.isoPullback_hom_fst]
    exact epi_comp _ _
  have h0 : (socle (cokernel (socleFiltration X n).arrow)).arrow = 0 := by
    rw [← cancel_epi (Subobject.pullbackπ (cokernel.π (socleFiltration X n).arrow) _), hP.w, hw,
      comp_zero]
  exact Simple.not_isZero _ (IsZero.of_mono_eq_zero T.arrow
    (by rw [← Subobject.ofLE_arrow hle, h0, comp_zero]))

/-- The statement above at every universe: in a category (objects in any universe, morphisms in any
universe) where every object has finite length, the socle filtration of every object reaches `X`.
Catches a filtration that stops at the socle. Catalogue: qt-def-socle-filtration. -/
theorem exists_socleFiltration_eq_top_univ {C : Type u} [Category.{v} C] [Abelian C]
    [∀ Y : C, IsNoetherianObject Y] [∀ Y : C, IsArtinianObject Y] (X : C) :
    ∃ n, socleFiltration X n = ⊤ := by
  by_contra hne
  push Not at hne
  refine not_strictMono_of_isNoetherianObject (socleFiltration X) (strictMono_nat_of_lt_succ
    fun n => lt_of_le_of_ne (socleFiltration_le_succ X n) fun heq => ?_)
  have hQ : ¬ IsZero (cokernel (socleFiltration X n).arrow) := fun hz => by
    have : Epi (socleFiltration X n).arrow := Preadditive.epi_of_isZero_cokernel _ hz
    have : IsIso (socleFiltration X n).arrow := isIso_of_mono_of_epi _
    exact hne n (Subobject.eq_top_of_isIso_arrow _)
  obtain ⟨T, hT⟩ := exists_simple_subobject hQ
  have hle := le_socle T
  have hP := Subobject.isPullback (cokernel.π (socleFiltration X n).arrow)
    (socle (cokernel (socleFiltration X n).arrow))
  have hw : ((Subobject.pullback (cokernel.π (socleFiltration X n).arrow)).obj
      (socle (cokernel (socleFiltration X n).arrow))).arrow ≫
        cokernel.π (socleFiltration X n).arrow = 0 := by
    rw [show (Subobject.pullback (cokernel.π (socleFiltration X n).arrow)).obj
      (socle (cokernel (socleFiltration X n).arrow)) = socleFiltration X n from heq.symm]
    exact cokernel.condition _
  have : Epi (Subobject.pullbackπ (cokernel.π (socleFiltration X n).arrow)
      (socle (cokernel (socleFiltration X n).arrow))) := by
    have := Abelian.epi_pullback_of_epi_g (socle (cokernel (socleFiltration X n).arrow)).arrow
      (cokernel.π (socleFiltration X n).arrow)
    rw [← hP.isoPullback_hom_fst]
    exact epi_comp _ _
  have h0 : (socle (cokernel (socleFiltration X n).arrow)).arrow = 0 := by
    rw [← cancel_epi (Subobject.pullbackπ (cokernel.π (socleFiltration X n).arrow) _), hP.w, hw,
      comp_zero]
  exact Simple.not_isZero _ (IsZero.of_mono_eq_zero T.arrow
    (by rw [← Subobject.ofLE_arrow hle, h0, comp_zero]))

/-- Over the zero ring every module is zero, of Loewy length `0` (not `1`). Catches counting the
terms of the filtration. Catalogue: qt-def-loewy-length. -/
theorem loewyLength_punit_eq_zero [∀ Y : ModuleCat.{0} PUnit.{1}, IsNoetherianObject Y]
    (X : ModuleCat.{0} PUnit.{1}) : loewyLength X = 0 :=
  have : Subsingleton X := Module.subsingleton PUnit.{1} X
  loewyLength_eq_zero_of_isZero (ModuleCat.isZero_of_subsingleton X)

/-- `𝔽₂` is simple, of Loewy length `1`, so lies in `C_0` of `FGModuleCat 𝔽₂`. Catches the index
shift `C_i = {Lw ≤ i}`.
Catalogue: qt-def-coradical-filtration-of-a-locally-finite-abelian-category. -/
theorem coradicalFiltration_zero_zmod_two [∀ Y : FGModuleCat.{0} (ZMod 2), IsNoetherianObject Y] :
    coradicalFiltration (FGModuleCat.{0} (ZMod 2)) 0 (FGModuleCat.of (ZMod 2) (ZMod 2)) :=
  have := simple_zmod_two
  coradicalFiltration_zero_of_simple _

/-- Over the zero ring every module is zero, so lies in `C_0`. Catches `C_i` taken as the stratum
`Lw = i + 1`. Catalogue: qt-def-coradical-filtration-of-a-locally-finite-abelian-category. -/
theorem coradicalFiltration_zero_punit [∀ Y : ModuleCat.{0} PUnit.{1}, IsNoetherianObject Y]
    (X : ModuleCat.{0} PUnit.{1}) : coradicalFiltration (ModuleCat.{0} PUnit.{1}) 0 X :=
  have : Subsingleton X := Module.subsingleton PUnit.{1} X
  coradicalFiltration_of_isZero (ModuleCat.isZero_of_subsingleton X) 0

/-- The class of the simple module `𝔽₂` lies in `O(FGModuleCat 𝔽₂)`. Catches a carrier that loses
the simple classes. Catalogue: qt-not-o-c-the-set-of-simple-objects. -/
theorem mk_zmod_two_mem_simpleIsoClasses :
    Quotient.mk (isIsomorphicSetoid (FGModuleCat.{0} (ZMod 2)))
        (FGModuleCat.of (ZMod 2) (ZMod 2)) ∈
      simpleIsoClasses (FGModuleCat.{0} (ZMod 2)) :=
  (mk_mem_simpleIsoClasses_iff _).2 simple_zmod_two

/-- `ℤ / 2` is a quotient of `ℤ = F X` for the constant functor at `ℤ` on `ℤ`-modules, so it lies
in `Im F`, though it is not a submodule of `ℤ`. Catches dropping quotients at a nonzero functor.
Catalogue: qt-def-image-of-an-exact-functor. -/
theorem zmod_two_mem_subquotientImage_const_int :
    ((Functor.const (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).subquotientImage
      (ModuleCat.of ℤ (ZMod 2)) :=
  ⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, 𝟙 _,
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap, inferInstance,
    (ModuleCat.epi_iff_surjective _).2 fun y => by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (n := 2) y
      exact ⟨a, rfl⟩⟩

/-- The simple module `𝔽₂` has Loewy length `1` (not `2`). Catches counting the terms of the
filtration at a nonzero object. Catalogue: qt-def-loewy-length. -/
theorem loewyLength_zmod_two_eq_one [∀ Y : FGModuleCat.{0} (ZMod 2), IsNoetherianObject Y] :
    loewyLength (FGModuleCat.of (ZMod 2) (ZMod 2)) = 1 :=
  have := simple_zmod_two
  loewyLength_eq_one_of_simple _

/-- The simple module `𝔽₂`, of Loewy length `1`, lies in `C_1` as well as in `C_0`. Catches `C_i`
taken as the stratum `Lw = i + 1` at a nonzero object.
Catalogue: qt-def-coradical-filtration-of-a-locally-finite-abelian-category. -/
theorem coradicalFiltration_one_zmod_two [∀ Y : FGModuleCat.{0} (ZMod 2), IsNoetherianObject Y] :
    coradicalFiltration (FGModuleCat.{0} (ZMod 2)) 1 (FGModuleCat.of (ZMod 2) (ZMod 2)) :=
  coradicalFiltration_mono 0 _ coradicalFiltration_zero_zmod_two

section Steps

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An isomorphism `e : X ⟶ Q` carries the socle of `X` into the socle of `Q`.
Catalogue: qt-def-socle-of-an-object -/
theorem socle_le_pullback_of_isIso {X Q : C} [IsNoetherianObject X] [IsNoetherianObject Q]
    (e : X ⟶ Q) [IsIso e] : socle X ≤ (Subobject.pullback e).obj (socle Q) := by
  refine socle_le _ fun P hP => ?_
  have : Simple ((Subobject.mk (P.arrow ≫ e) : Subobject Q) : C) :=
    Simple.of_iso (Subobject.underlyingIso (P.arrow ≫ e))
  have hle : Subobject.mk (P.arrow ≫ e) ≤ socle Q := le_socle _
  exact Subobject.le_of_factors (Limits.pullback_factors e (socle Q) P.arrow
    (Subobject.factors_of_le _ hle (Subobject.mk_factors_self _)))

/-- Isomorphism invariance: the preimage of the socle of `Q` under an isomorphism `X ⟶ Q` is the
socle of `X`.
Catalogue: qt-def-socle-of-an-object -/
theorem pullback_socle_of_isIso {X Q : C} [IsNoetherianObject X] [IsNoetherianObject Q]
    (e : X ⟶ Q) [IsIso e] : (Subobject.pullback e).obj (socle Q) = socle X := by
  refine le_antisymm ?_ (socle_le_pullback_of_isIso e)
  calc (Subobject.pullback e).obj (socle Q)
      ≤ (Subobject.pullback e).obj ((Subobject.pullback (inv e)).obj (socle X)) :=
        (Subobject.pullback e).monotone (socle_le_pullback_of_isIso (inv e))
    _ = socle X := by
        rw [← Subobject.pullback_comp, IsIso.hom_inv_id, Subobject.pullback_id]

variable [∀ Y : C, IsNoetherianObject Y]

/-- The filtration starts at `X_0 = 0`.
Catalogue: qt-def-socle-filtration -/
theorem socleFiltration_zero (X : C) : socleFiltration X 0 = ⊥ :=
  rfl

/-- The socle filtration is monotone.
Catalogue: qt-def-socle-filtration -/
theorem socleFiltration_monotone (X : C) : Monotone (socleFiltration X) :=
  monotone_nat_of_le_succ (socleFiltration_le_succ X)

/-- A step after a zero step is the socle: if `X_n = 0` then `X_{n+1} = soc X`.
Catalogue: qt-def-socle-filtration -/
theorem socleFiltration_succ_of_eq_bot {X : C} {n : ℕ} (h : socleFiltration X n = ⊥) :
    socleFiltration X (n + 1) = socle X := by
  change (Subobject.pullback (cokernel.π (socleFiltration X n).arrow)).obj
    (socle (cokernel (socleFiltration X n).arrow)) = socle X
  rw [h]
  have : IsIso (cokernel.π (⊥ : Subobject X).arrow) := cokernel.π_of_zero Subobject.bot_arrow
  exact pullback_socle_of_isIso _

/-- The first step of the filtration is the socle: `X_1 = soc X` (not `X`).
Catalogue: qt-def-socle-filtration -/
theorem socleFiltration_one (X : C) : socleFiltration X 1 = socle X :=
  socleFiltration_succ_of_eq_bot (socleFiltration_zero X)

/-- `Lw(X) ≤ n` exactly when the socle filtration has reached `X` at step `n`.
Catalogue: qt-def-loewy-length -/
theorem loewyLength_le_iff (X : C) (n : ℕ) :
    loewyLength X ≤ n ↔ socleFiltration X n = ⊤ := by
  constructor
  · intro h
    by_contra hn
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ loewyLength X := by
      refine le_iInf₂ fun m hm => Nat.cast_le.2 ?_
      by_contra hlt
      have hmn := socleFiltration_monotone X (not_lt.1 hlt)
      rw [hm] at hmn
      exact hn (top_le_iff.1 hmn)
    have := Nat.cast_le.1 (hge.trans h)
    omega
  · intro h
    exact iInf₂_le n h

/-- `Lw(X) = 0` exactly for zero objects.
Catalogue: qt-def-loewy-length -/
theorem loewyLength_eq_zero_iff (X : C) : loewyLength X = 0 ↔ IsZero X := by
  have key := loewyLength_le_iff X 0
  rw [Nat.cast_zero, nonpos_iff_eq_zero, socleFiltration_zero] at key
  rw [key]
  constructor
  · intro h
    by_contra hX
    have := Subobject.nontrivial_of_not_isZero hX
    exact bot_ne_top h
  · intro hX
    have := Subobject.subsingleton_of_isZero hX
    exact Subsingleton.elim _ _

end Steps

section FiniteLength

variable {C : Type u} [Category.{v} C] [Abelian C] [∀ Y : C, IsNoetherianObject Y]
  [∀ Y : C, IsArtinianObject Y]

/-- When every object has finite length, the socle filtration strictly increases until it
reaches `X`: `X_n ≠ X` implies `X_n < X_{n+1}`.
Catalogue: qt-def-socle-filtration -/
theorem socleFiltration_lt_succ {X : C} {n : ℕ} (hn : socleFiltration X n ≠ ⊤) :
    socleFiltration X n < socleFiltration X (n + 1) := by
  refine lt_of_le_of_ne (socleFiltration_le_succ X n) fun heq => ?_
  have hQ : ¬ IsZero (cokernel (socleFiltration X n).arrow) := fun hz => by
    have : Epi (socleFiltration X n).arrow := Preadditive.epi_of_isZero_cokernel _ hz
    have : IsIso (socleFiltration X n).arrow := isIso_of_mono_of_epi _
    exact hn (Subobject.eq_top_of_isIso_arrow _)
  obtain ⟨T, hT⟩ := exists_simple_subobject hQ
  have hle := le_socle T
  have hP := Subobject.isPullback (cokernel.π (socleFiltration X n).arrow)
    (socle (cokernel (socleFiltration X n).arrow))
  have hw : ((Subobject.pullback (cokernel.π (socleFiltration X n).arrow)).obj
      (socle (cokernel (socleFiltration X n).arrow))).arrow ≫
        cokernel.π (socleFiltration X n).arrow = 0 := by
    rw [show (Subobject.pullback (cokernel.π (socleFiltration X n).arrow)).obj
      (socle (cokernel (socleFiltration X n).arrow)) = socleFiltration X n from heq.symm]
    exact cokernel.condition _
  have : Epi (Subobject.pullbackπ (cokernel.π (socleFiltration X n).arrow)
      (socle (cokernel (socleFiltration X n).arrow))) := by
    have := Abelian.epi_pullback_of_epi_g (socle (cokernel (socleFiltration X n).arrow)).arrow
      (cokernel.π (socleFiltration X n).arrow)
    rw [← hP.isoPullback_hom_fst]
    exact epi_comp _ _
  have h0 : (socle (cokernel (socleFiltration X n).arrow)).arrow = 0 := by
    rw [← cancel_epi (Subobject.pullbackπ (cokernel.π (socleFiltration X n).arrow) _), hP.w, hw,
      comp_zero]
  exact Simple.not_isZero _ (IsZero.of_mono_eq_zero T.arrow
    (by rw [← Subobject.ofLE_arrow hle, h0, comp_zero]))

/-- In a category where every object has finite length, the Loewy length is finite: the `⊤`
branch of `loewyLength` is unreachable there (termination in the printed regime).
Catalogue: qt-def-loewy-length -/
theorem loewyLength_ne_top (X : C) : loewyLength X ≠ ⊤ := by
  obtain ⟨n, hn⟩ : ∃ n, socleFiltration X n = ⊤ := by
    by_contra hne
    push Not at hne
    exact not_strictMono_of_isNoetherianObject (socleFiltration X)
      (strictMono_nat_of_lt_succ fun n => socleFiltration_lt_succ (hne n))
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) ((loewyLength_le_iff X n).2 hn)

end FiniteLength

/-- In `FGModuleCat R`, a subobject is determined by the range of its arrow, and a larger
subobject has a larger range. -/
theorem strictMono_range_arrow {R : Type} [CommRing R] [IsNoetherianRing R]
    (Y : FGModuleCat.{0} R) :
    StrictMono fun S : Subobject Y => LinearMap.range S.arrow.hom.hom := by
  have inj : ∀ {A B : FGModuleCat.{0} R} (f : A ⟶ B) [Mono f], Function.Injective f.hom.hom :=
    fun f _ => (ModuleCat.mono_iff_injective _).1
      ((forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).map_mono f)
  intro S T hST
  have hle : LinearMap.range S.arrow.hom.hom ≤ LinearMap.range T.arrow.hom.hom := by
    rintro _ ⟨s, rfl⟩
    exact ⟨(Subobject.ofLE S T hST.le).hom.hom s, by rw [← Subobject.ofLE_arrow hST.le]; rfl⟩
  refine lt_of_le_of_ne hle fun heq => hST.ne ?_
  have hsurj : Function.Surjective (Subobject.ofLE S T hST.le).hom.hom := by
    intro t
    have heq' : LinearMap.range S.arrow.hom.hom = LinearMap.range T.arrow.hom.hom := heq
    obtain ⟨s, hs⟩ : T.arrow.hom.hom t ∈ LinearMap.range S.arrow.hom.hom := heq' ▸ ⟨t, rfl⟩
    refine ⟨s, inj T.arrow ?_⟩
    rw [← hs, ← Subobject.ofLE_arrow hST.le]; rfl
  have : Epi (Subobject.ofLE S T hST.le) :=
    (forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).epi_of_epi_map
      ((ModuleCat.epi_iff_surjective _).2 hsurj)
  have : IsIso (Subobject.ofLE S T hST.le) := isIso_of_mono_of_epi _
  exact Subobject.eq_of_comm (asIso (Subobject.ofLE S T hST.le)) (Subobject.ofLE_arrow _)

/-- A finitely generated module over a Noetherian ring is a Noetherian object. -/
theorem isNoetherianObject_fgModuleCat {R : Type} [CommRing R] [IsNoetherianRing R]
    (Y : FGModuleCat.{0} R) : IsNoetherianObject Y :=
  ⟨(strictMono_range_arrow Y).wellFoundedGT⟩

/-- A finitely generated module over a finite Noetherian ring is an Artinian object. -/
theorem isArtinianObject_fgModuleCat {R : Type} [CommRing R] [IsNoetherianRing R] [Finite R]
    (Y : FGModuleCat.{0} R) : IsArtinianObject Y :=
  have : Finite Y := Module.finite_of_finite R
  have : IsArtinian R Y := isArtinian_of_finite
  ⟨(strictMono_range_arrow Y).wellFoundedLT⟩

/-- Over a nontrivial ring `R`, the module `R` is not a zero object of `FGModuleCat R`. -/
theorem not_isZero_fgModuleCat_self {R : Type} [CommRing R] [IsNoetherianRing R] [Nontrivial R] :
    ¬ IsZero (FGModuleCat.of R R) := fun hz => by
  have := congrArg (fun φ : FGModuleCat.of R R ⟶ _ => φ.hom.hom (1 : R)) (hz.eq_of_src (𝟙 _) 0)
  simp at this

/-- No finitely generated abelian group embedding in `ℤ` is simple in `FGModuleCat ℤ`. -/
theorem not_simple_of_mono_int_fg {A : FGModuleCat.{0} ℤ} (f : A ⟶ FGModuleCat.of ℤ ℤ)
    [Mono f] : ¬ Simple A := by
  intro hA
  have e : ∀ {B D : FGModuleCat.{0} ℤ} (n : ℤ) (g : B ⟶ D), (n • g).hom = n • g.hom :=
    fun n g => map_zsmul InducedCategory.homAddEquiv n g
  have hf : Function.Injective f.hom.hom := (ModuleCat.mono_iff_injective _).1
    ((forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map_mono f)
  obtain ⟨x, hx⟩ : ∃ x : A, x ≠ 0 := by
    by_contra h
    push Not at h
    refine Simple.not_isZero A ((IsZero.iff_id_eq_zero A).2 ?_)
    exact FGModuleCat.hom_ext (LinearMap.ext fun y => by simp [h y])
  have ha : f.hom.hom x ≠ 0 := fun h => hx (hf (h.trans (map_zero _).symm))
  have h2a : (2 * f.hom.hom x : ℤ) ≠ 0 := mul_ne_zero two_ne_zero ha
  let g : A ⟶ A := (2 * f.hom.hom x) • 𝟙 A
  have hg (y : A) : f.hom.hom (g.hom.hom y) = 2 * f.hom.hom x * f.hom.hom y := by
    simp [g, e, map_zsmul]
    ring
  have hginj : Function.Injective g.hom.hom := fun y z hyz =>
    hf (mul_left_cancel₀ h2a (by rw [← hg, ← hg, hyz]))
  have : Mono g := (forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 hginj)
  have hg0 : g ≠ 0 := fun h => by
    have := hg x
    rw [h] at this
    have h0 : (0 : A ⟶ A).hom.hom x = 0 := rfl
    rw [h0, map_zero] at this
    exact mul_ne_zero h2a ha this.symm
  have : IsIso g := (Simple.mono_isIso_iff_nonzero g).2 hg0
  have hy : g.hom.hom ((inv g).hom.hom x) = x :=
    congrArg (fun φ : A ⟶ A => φ.hom.hom x) (IsIso.inv_hom_id g)
  have h1 := hg ((inv g).hom.hom x)
  rw [hy] at h1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * m = 1 :=
    ⟨f.hom.hom ((inv g).hom.hom x), mul_left_cancel₀ ha (by linarith)⟩
  omega

/-- The abelian group `ℤ/2` is a simple object of `FGModuleCat ℤ`: a nonzero map into it is
onto. -/
theorem simple_zmod_two_int_fg : Simple (FGModuleCat.of ℤ (ZMod 2)) :=
  { mono_isIso_iff_nonzero := fun {Y} f _ => by
      have key : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      constructor
      · intro _ h0
        subst h0
        have h : 𝟙 (FGModuleCat.of ℤ (ZMod 2)) = 0 := by
          rw [← IsIso.inv_hom_id (0 : Y ⟶ _), comp_zero]
        have := congrArg (fun φ => φ.hom.hom (1 : ZMod 2)) h
        simp at this
      · intro h0
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra h
          push Not at h
          exact h0 (FGModuleCat.hom_ext (LinearMap.ext h))
        have h1 : f.hom.hom y = 1 := key _ hy
        have hs : Function.Surjective f.hom.hom := fun c => by
          rcases eq_or_ne c 0 with rfl | hc
          · exact ⟨0, map_zero _⟩
          · exact ⟨y, h1.trans (key c hc).symm⟩
        have : Epi f := (forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).epi_of_epi_map
          ((ModuleCat.epi_iff_surjective _).2 hs)
        exact isIso_of_mono_of_epi f }

/-- In `ℤ/4` a chain of subobjects `⊥ < a < b` ends at `b = ⊤` (so there is no chain
`⊥ < a < b < c`): otherwise the ranges of the arrows of `⊥ < a < b < ⊤` would be additive
subgroups of `ZMod 4` of four different orders. The hypotheses hold at `a = 2ℤ/4`, `b = ⊤`. -/
theorem eq_top_of_bot_lt_of_lt_subobject_zmod_four
    {a b : Subobject (FGModuleCat.of (ZMod 4) (ZMod 4))} (ha : ⊥ < a) (hab : a < b) :
    b = ⊤ := by
  by_contra hne
  have hbc : b < ⊤ := lt_top_iff_ne_top.2 hne
  set c : Subobject (FGModuleCat.of (ZMod 4) (ZMod 4)) := ⊤
  have hφ : ∀ {S T : Subobject (FGModuleCat.of (ZMod 4) (ZMod 4))}, S < T →
      SetLike.coe (LinearMap.range S.arrow.hom.hom) ⊂
        SetLike.coe (LinearMap.range T.arrow.hom.hom) :=
    fun h => SetLike.coe_ssubset_coe.2 (strictMono_range_arrow _ h)
  have h0 : 0 < (SetLike.coe (LinearMap.range
      (⊥ : Subobject (FGModuleCat.of (ZMod 4) (ZMod 4))).arrow.hom.hom)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨0, Submodule.zero_mem _⟩
  have h1 := Set.ncard_lt_ncard (hφ ha)
  have h2 := Set.ncard_lt_ncard (hφ hab)
  have h3 := Set.ncard_lt_ncard (hφ hbc)
  have h4 := Set.ncard_le_ncard (Set.subset_univ (SetLike.coe (LinearMap.range c.arrow.hom.hom)))
  have hcard : Nat.card (FGModuleCat.of (ZMod 4) (ZMod 4)) = 4 := Nat.card_zmod 4
  rw [Set.ncard_univ, hcard] at h4
  have hdvd := AddSubgroup.card_addSubgroup_dvd_card
    (LinearMap.range b.arrow.hom.hom).toAddSubgroup
  rw [hcard] at hdvd
  have hb : Nat.card (LinearMap.range b.arrow.hom.hom).toAddSubgroup = 3 := by
    change (SetLike.coe (LinearMap.range b.arrow.hom.hom)).ncard = 3
    omega
  rw [hb] at hdvd
  omega

/-- `ℤ` is a Noetherian object of `ModuleCat ℤ` (the binder of `socle_int_eq_bot` is met), and
under that instance the socle of `ℤ` is `0` and is not `ℤ`: the subobject lattice of `ℤ` is not
a singleton, so the value `⊥` is not forced. False for a socle that joins the nonzero subobjects
(value `⊤`).
Catalogue: qt-def-socle-of-an-object -/
theorem isNoetherianObject_moduleCat_int :
    ∃ h : IsNoetherianObject (ModuleCat.of ℤ ℤ),
      @socle _ _ _ (ModuleCat.of ℤ ℤ) h = ⊥ ∧ @socle _ _ _ (ModuleCat.of ℤ ℤ) h ≠ ⊤ := by
  have h : IsNoetherianObject (ModuleCat.of ℤ ℤ) := by
    rw [isNoetherianObject_iff_not_strictMono]
    intro f hf
    exact not_strictMono_of_wellFoundedGT (α := Submodule ℤ ℤ)
      (fun n => ModuleCat.subobjectModule _ (f n))
      ((ModuleCat.subobjectModule _).strictMono.comp hf)
  have hnz : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun hz => by
    have := (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of ℤ ℤ)).1 hz
    exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)
  have := Subobject.nontrivial_of_not_isZero hnz
  refine ⟨h, socle_int_eq_bot, ?_⟩
  rw [socle_int_eq_bot]
  exact bot_ne_top

/-- Every finite-dimensional `𝔽₂`-vector space is a Noetherian object (the hypothesis of the definitions at
`𝔽₂` is met), and under that instance the simple object `𝔽₂` lies in `C_0` with Loewy length
exactly `1` (not `0`, the value at a zero object, and not `⊤`, the value when the filtration
never reaches `X`).
Catalogue: qt-def-coradical-filtration-of-a-locally-finite-abelian-category -/
theorem isNoetherianObject_fgModuleCat_zmod_two :
    ∃ h : ∀ Y : FGModuleCat.{0} (ZMod 2), IsNoetherianObject Y,
      @coradicalFiltration (FGModuleCat.{0} (ZMod 2)) _ _ h 0
          (FGModuleCat.of (ZMod 2) (ZMod 2)) ∧
        @loewyLength (FGModuleCat.{0} (ZMod 2)) _ _ h (FGModuleCat.of (ZMod 2) (ZMod 2)) = 1 := by
  have h : ∀ Y : FGModuleCat.{0} (ZMod 2), IsNoetherianObject Y :=
    fun Y => isNoetherianObject_fgModuleCat Y
  exact ⟨h, coradicalFiltration_zero_zmod_two, loewyLength_zmod_two_eq_one⟩

/-- Every finitely generated `ℤ/4`-module is a Noetherian object.
Catalogue: qt-def-socle-filtration -/
theorem isNoetherianObject_fgModuleCat_zmod_four (Y : FGModuleCat.{0} (ZMod 4)) :
    IsNoetherianObject Y :=
  isNoetherianObject_fgModuleCat Y

/-- Every finitely generated abelian group is a Noetherian object of `FGModuleCat ℤ`.
Catalogue: qt-def-loewy-length -/
theorem isNoetherianObject_fgModuleCat_int (Y : FGModuleCat.{0} ℤ) : IsNoetherianObject Y :=
  isNoetherianObject_fgModuleCat Y

section ConcreteRegime

attribute [local instance] isNoetherianObject_fgModuleCat_zmod_four
  isArtinianObject_fgModuleCat isNoetherianObject_fgModuleCat_int

/-- The socle of `ℤ/4` is not all of `ℤ/4`: every simple subobject is killed by `2`.
Catalogue: qt-def-socle-of-an-object -/
theorem socle_zmod_four_ne_top : socle (FGModuleCat.of (ZMod 4) (ZMod 4)) ≠ ⊤ := by
  have e : ∀ {A B : FGModuleCat.{0} (ZMod 4)} (n : ℤ) (f : A ⟶ B), (n • f).hom = n • f.hom :=
    fun n f => map_zsmul InducedCategory.homAddEquiv n f
  have hfour : ∀ A : FGModuleCat.{0} (ZMod 4), ((2 : ℤ) • 𝟙 A) ≫ ((2 : ℤ) • 𝟙 A) = 0 := by
    intro A
    ext x
    simp only [Preadditive.comp_zsmul, Category.comp_id, e]
    have h4 : (4 : ℕ) • x = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 4)]
      exact (congrArg (· • x) (by decide : ((4 : ℕ) : ZMod 4) = 0)).trans (zero_smul _ x)
    rw [smul_smul]
    simpa using h4
  have hg0 : (2 : ℤ) • 𝟙 (FGModuleCat.of (ZMod 4) (ZMod 4)) ≠ 0 := by
    intro h
    have := congrArg (fun φ => φ.hom.hom (1 : ZMod 4)) h
    simp only [e] at this
    simp at this
    exact absurd this (by decide)
  have hsimple : ∀ T : Subobject (FGModuleCat.of (ZMod 4) (ZMod 4)),
      Simple (T : FGModuleCat (ZMod 4)) → T ≤ kernelSubobject ((2 : ℤ) • 𝟙 _) := by
    intro T _
    refine le_kernelSubobject _ _ ?_
    have h2 : (2 : ℤ) • 𝟙 (T : FGModuleCat (ZMod 4)) = 0 := by
      by_contra hne
      have := mono_of_nonzero_from_simple hne
      exact hne ((cancel_mono ((2 : ℤ) • 𝟙 (T : FGModuleCat (ZMod 4)))).1
        ((hfour _).trans zero_comp.symm))
    rw [Preadditive.comp_zsmul, Category.comp_id, ← Category.id_comp T.arrow,
      ← Preadditive.zsmul_comp, h2, zero_comp]
  have hsoc : socle (FGModuleCat.of (ZMod 4) (ZMod 4)) ≤ kernelSubobject ((2 : ℤ) • 𝟙 _) :=
    socle_le _ hsimple
  intro htop
  rw [htop] at hsoc
  apply hg0
  rw [← cancel_epi (⊤ : Subobject (FGModuleCat.of (ZMod 4) (ZMod 4))).arrow, comp_zero,
    ← Subobject.ofLE_arrow hsoc, Category.assoc, kernelSubobject_arrow_comp, comp_zero]

/-- `X_1 ≠ X` for `X = ℤ/4`. Catches the filtration that jumps to `X` (`X_{n+1} = X`).
Catalogue: qt-def-socle-filtration -/
theorem socleFiltration_one_zmod_four_ne_top :
    socleFiltration (FGModuleCat.of (ZMod 4) (ZMod 4)) 1 ≠ ⊤ := by
  rw [socleFiltration_one]
  exact socle_zmod_four_ne_top

/-- `X_2 = X` for `X = ℤ/4`: the filtration `0 < X_1 < X_2` cannot grow further in `ℤ/4`.
Catalogue: qt-def-socle-filtration -/
theorem socleFiltration_two_zmod_four :
    socleFiltration (FGModuleCat.of (ZMod 4) (ZMod 4)) 2 = ⊤ := by
  by_contra h2
  have : Fact (1 < 4) := ⟨by norm_num⟩
  have := Subobject.nontrivial_of_not_isZero (not_isZero_fgModuleCat_self (R := ZMod 4))
  have h0 : socleFiltration (FGModuleCat.of (ZMod 4) (ZMod 4)) 0 ≠ ⊤ := by
    rw [socleFiltration_zero]
    exact bot_ne_top
  have ha := socleFiltration_lt_succ h0
  rw [socleFiltration_zero] at ha
  exact h2 (eq_top_of_bot_lt_of_lt_subobject_zmod_four ha
    (socleFiltration_lt_succ socleFiltration_one_zmod_four_ne_top))

/-- Every finitely generated `ℤ/4`-module is an Artinian object (it is finite), so with
`isNoetherianObject_fgModuleCat_zmod_four` every object of the model `FGModuleCat (ZMod 4)` has
finite length, but the model is not linear over a field (the endomorphisms of `ℤ/4` form `ℤ/4`,
a vector space over no field), so it is not a locally finite category in the printed sense.
There the socle filtration of `ℤ/4` is the printed chain (1.10) with `n = 2`, strict at each
step: `X_0 < X_1 < X_2 = X`. The middle term is neither `⊥` nor `⊤`. The first strict step needs
the Artinian instance: in `FGModuleCat ℤ` it fails at `ℤ` (`socleFiltration_int_fg`).
Catalogue: qt-def-socle-filtration -/
theorem isArtinianObject_fgModuleCat_zmod_four :
    (∀ Y : FGModuleCat.{0} (ZMod 4), IsArtinianObject Y) ∧
      socleFiltration (FGModuleCat.of (ZMod 4) (ZMod 4)) 0 <
        socleFiltration (FGModuleCat.of (ZMod 4) (ZMod 4)) 1 ∧
      socleFiltration (FGModuleCat.of (ZMod 4) (ZMod 4)) 1 <
        socleFiltration (FGModuleCat.of (ZMod 4) (ZMod 4)) 2 ∧
      socleFiltration (FGModuleCat.of (ZMod 4) (ZMod 4)) 2 = ⊤ := by
  have : Fact (1 < 4) := ⟨by norm_num⟩
  have := Subobject.nontrivial_of_not_isZero (not_isZero_fgModuleCat_self (R := ZMod 4))
  have h0 : socleFiltration (FGModuleCat.of (ZMod 4) (ZMod 4)) 0 ≠ ⊤ := by
    rw [socleFiltration_zero]
    exact bot_ne_top
  exact ⟨fun Y => isArtinianObject_fgModuleCat Y, socleFiltration_lt_succ h0,
    socleFiltration_lt_succ socleFiltration_one_zmod_four_ne_top, socleFiltration_two_zmod_four⟩

/-- `ℤ/4` has Loewy length `2`. Catches the filtration that jumps to `X` (value `1`) and the
count of terms (value `3`).
Catalogue: qt-def-loewy-length -/
theorem loewyLength_zmod_four : loewyLength (FGModuleCat.of (ZMod 4) (ZMod 4)) = 2 := by
  refine le_antisymm ?_ ?_
  · exact (loewyLength_le_iff _ 2).2 socleFiltration_two_zmod_four
  · by_contra h
    have h1 : loewyLength (FGModuleCat.of (ZMod 4) (ZMod 4)) ≤ ((1 : ℕ) : ℕ∞) :=
      Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using not_le.1 h)
    exact socleFiltration_one_zmod_four_ne_top ((loewyLength_le_iff _ 1).1 h1)

/-- `ℤ/4` is not in `C_0`. Catches the all-true coradical predicate and the upward shift
`C_i = {Lw ≤ i + 2}`.
Catalogue: qt-def-coradical-filtration-of-a-locally-finite-abelian-category -/
theorem not_coradicalFiltration_zero_zmod_four :
    ¬ coradicalFiltration (FGModuleCat.{0} (ZMod 4)) 0 (FGModuleCat.of (ZMod 4) (ZMod 4)) := by
  change ¬ loewyLength (FGModuleCat.of (ZMod 4) (ZMod 4)) ≤ ((0 : ℕ) : ℕ∞) + 1
  rw [loewyLength_zmod_four]
  norm_num

/-- `ℤ/4` is in `C_1`. Catches the index shift `C_i = {Lw ≤ i}` and the stratum `Lw = i`.
Catalogue: qt-def-coradical-filtration-of-a-locally-finite-abelian-category -/
theorem coradicalFiltration_one_zmod_four :
    coradicalFiltration (FGModuleCat.{0} (ZMod 4)) 1 (FGModuleCat.of (ZMod 4) (ZMod 4)) := by
  change loewyLength (FGModuleCat.of (ZMod 4) (ZMod 4)) ≤ ((1 : ℕ) : ℕ∞) + 1
  rw [loewyLength_zmod_four]
  norm_num

/-- `ℤ` has socle `0` in `FGModuleCat ℤ`.
Catalogue: qt-def-socle-of-an-object -/
theorem socle_int_fg_eq_bot : socle (FGModuleCat.of ℤ ℤ) = ⊥ :=
  le_bot_iff.1 (socle_le ⊥ fun T hT => absurd hT (not_simple_of_mono_int_fg T.arrow))

/-- The socle filtration of `ℤ` in `FGModuleCat ℤ` is `0` at every step.
Catalogue: qt-def-socle-filtration -/
theorem socleFiltration_int_fg (n : ℕ) : socleFiltration (FGModuleCat.of ℤ ℤ) n = ⊥ := by
  induction n with
  | zero => exact socleFiltration_zero _
  | succ n ih => rw [socleFiltration_succ_of_eq_bot ih, socle_int_fg_eq_bot]

/-- `ℤ` in `FGModuleCat ℤ` has Loewy length `⊤`. Any statement that reads `loewyLength` as a
number works in a regime where every object has finite length, where `loewyLength_ne_top` holds.
Catalogue: qt-def-loewy-length -/
theorem loewyLength_junk_at_int : loewyLength (FGModuleCat.of ℤ ℤ) = ⊤ := by
  by_contra h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  have := Subobject.nontrivial_of_not_isZero (not_isZero_fgModuleCat_self (R := ℤ))
  have htop := (loewyLength_le_iff _ n).1 hn.symm.le
  rw [socleFiltration_int_fg] at htop
  exact bot_ne_top htop

/-- The module's binder block (abelian, every object Noetherian, nothing Artinian asked) is met
by the nonzero category `FGModuleCat ℤ`, and under that instance the Loewy length takes a finite
nonzero value and the value `⊤` in the one category: `1` at the simple object `ℤ/2` and `⊤` at
`ℤ`. Over the zero ring every object is zero and
every value is forced.
Catalogue: qt-def-loewy-length -/
theorem loewyLength_zmod_two_int_fg :
    ∃ h : ∀ Y : FGModuleCat.{0} ℤ, IsNoetherianObject Y,
      @loewyLength (FGModuleCat.{0} ℤ) _ _ h (FGModuleCat.of ℤ (ZMod 2)) = 1 ∧
        @loewyLength (FGModuleCat.{0} ℤ) _ _ h (FGModuleCat.of ℤ ℤ) = ⊤ := by
  have := simple_zmod_two_int_fg
  exact ⟨isNoetherianObject_fgModuleCat_int, loewyLength_eq_one_of_simple _,
    loewyLength_junk_at_int⟩

/-- `ℤ`, of Loewy length `⊤` in `FGModuleCat ℤ`, lies in no `C_i`. Catches the all-true
coradical predicate at an object of infinite length, and a `⊤` read as a finite length.
Catalogue: qt-def-coradical-filtration-of-a-locally-finite-abelian-category -/
theorem not_coradicalFiltration_int_fg (i : ℕ) :
    ¬ coradicalFiltration (FGModuleCat.{0} ℤ) i (FGModuleCat.of ℤ ℤ) := by
  change ¬ loewyLength (FGModuleCat.of ℤ ℤ) ≤ (i : ℕ∞) + 1
  rw [loewyLength_junk_at_int, top_le_iff]
  exact WithTop.add_ne_top.2 ⟨ENat.natCast_ne_top i, ENat.one_ne_top⟩

end ConcreteRegime

section SimpleClasses

/-- A field `k` is a simple object of the category of finite-dimensional vector spaces over `k`:
a non-zero linear map into `k` is onto. -/
theorem simple_field (k : Type) [Field k] : Simple (FGModuleCat.of k k) :=
  { mono_isIso_iff_nonzero := fun {Y} f _ => by
      constructor
      · intro _ h0
        subst h0
        have h : 𝟙 (FGModuleCat.of k k) = 0 := by
          rw [← IsIso.inv_hom_id (0 : Y ⟶ _), comp_zero]
        have := congrArg (fun φ => φ.hom.hom (1 : k)) h
        simp at this
      · intro h0
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra h
          push Not at h
          exact h0 (FGModuleCat.hom_ext (LinearMap.ext h))
        have hs : Function.Surjective f.hom.hom := fun c =>
          ⟨(c / f.hom.hom y) • y, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hy]⟩
        have : Epi f := (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).epi_of_epi_map
          ((ModuleCat.epi_iff_surjective _).2 hs)
        exact isIso_of_mono_of_epi f }

/-- The value of `O(C)` for finite-dimensional vector spaces over a field `k`: the class of `k`
is its only element, since a simple vector space is spanned by any of its non-zero vectors. -/
theorem simpleIsoClasses_fgModuleCat (k : Type) [Field k] :
    simpleIsoClasses (FGModuleCat.{0} k) =
      {Quotient.mk (isIsomorphicSetoid (FGModuleCat.{0} k)) (FGModuleCat.of k k)} := by
  ext c
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [Set.mem_singleton_iff]
    obtain ⟨v, hv⟩ : ∃ v : X, v ≠ 0 := by
      by_contra h
      push Not at h
      refine id_nonzero X (FGModuleCat.hom_ext (LinearMap.ext fun x => ?_))
      rw [h x]
      exact (h _).trans (h _).symm
    let g : FGModuleCat.of k k ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X v)
    have hinj : Function.Injective g.hom.hom := fun a b hab => by
      have h1 : a • v = b • v := hab
      exact smul_left_injective k hv h1
    have : Mono g := (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).2 hinj)
    have hg : g ≠ 0 := fun h0 => by
      have h1 := congrArg (fun φ => φ.hom.hom (1 : k)) h0
      have h2 : (1 : k) • v = 0 := h1
      rw [one_smul] at h2
      exact hv h2
    have : IsIso g := (Simple.mono_isIso_iff_nonzero g).2 hg
    exact Quotient.sound ⟨(asIso g).symm⟩
  · rintro rfl
    exact ⟨FGModuleCat.of k k, simple_field k, rfl⟩

/-- The zero vector space is not simple, so its class is missing from `O(C)` for
finite-dimensional vector spaces: the class of `k` is not the class of `0`. -/
theorem mk_punit_notMem_simpleIsoClasses_fgModuleCat (k : Type) [Field k] :
    Quotient.mk (isIsomorphicSetoid (FGModuleCat.{0} k)) (FGModuleCat.of k PUnit) ∉
      simpleIsoClasses (FGModuleCat.{0} k) := by
  rw [mk_mem_simpleIsoClasses_iff]
  intro h
  have h0 : 𝟙 (FGModuleCat.of k PUnit) = 0 :=
    FGModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)
  exact id_nonzero _ h0

/-- The subset `O(C)` of the classes of all objects is in bijection with the quotient
`TensorCat.SimpleClass C` of the simple objects by isomorphism: the two descriptions of the set
of isomorphism classes of simple objects agree. -/
noncomputable def simpleClassEquiv (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    TensorCat.SimpleClass C ≃ simpleIsoClasses C :=
  Equiv.ofBijective
    (Quotient.lift (fun X : {X : C // Simple X} =>
        (⟨Quotient.mk (isIsomorphicSetoid C) X.1, X.1, X.2, rfl⟩ : simpleIsoClasses C))
      (fun X Y h => Subtype.ext (Quotient.sound h)))
    ⟨by
      rintro ⟨X⟩ ⟨Y⟩ h
      have h' : Quotient.mk (isIsomorphicSetoid C) X.1 = Quotient.mk (isIsomorphicSetoid C) Y.1 :=
        congrArg Subtype.val h
      obtain ⟨e⟩ := Quotient.exact h'
      exact Quotient.sound ⟨e⟩, by
      rintro ⟨c, X, hX, rfl⟩
      exact ⟨Quotient.mk _ ⟨X, hX⟩, rfl⟩⟩

/-- Under the bijection the class `TensorCat.SimpleClass.mk X` of a simple object `X` goes to
the isomorphism class of `X` among all objects. -/
theorem simpleClassEquiv_mk (C : Type u) [Category.{v} C] [HasZeroMorphisms C] (X : C)
    [Simple X] :
    (simpleClassEquiv C (TensorCat.SimpleClass.mk X) : Quotient (isIsomorphicSetoid C)) =
      Quotient.mk (isIsomorphicSetoid C) X := rfl

end SimpleClasses

end CategoryTheory
