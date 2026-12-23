import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.DerivedGeometry.PerfectStacks.CofreeDescent
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Dualisable twists on a quotient stack

Let `q : X ⟶ X/G` be the atlas, with `q_* q^* M = M ⊗ A`, and let the unit lie in the thick
envelope of the objects `W ⊗ A`.  Then every object lies in the thick envelope of pushforwards, so
the maps between sheaves on `X/G` form small sets as soon as those on `X` do.  If moreover `A` is
built from dualisable objects `V a` and pullbacks of dualisable objects `G k` generate `X`, where
dualisable objects are compact, then the shifted twists `(G k ⊗ Vd a)⟦n⟧` form a small family of
dualisable objects that detects zero objects.

See more: BFN, proof of Proposition 3.21 and Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.small_hom_of_envelope`: smallness of maps.
* `DerivedGeometry.PerfectStacks.exists_dualisable_twists`: the family.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open CategoryTheory.Triangulated.CompactThick
open scoped ZeroObject

universe w v u v₂ u₂

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects into which all maps form small sets make up a thick subcategory. -/
abbrev smallTargets : ObjectProperty C := fun M => ∀ a : C, Small.{w} (a ⟶ M)

instance : (smallTargets.{w} : ObjectProperty C).IsStableUnderRetracts :=
  ⟨fun {X Y} h hY a =>
    have := hY a
    small_of_injective (f := fun f : a ⟶ X => f ≫ h.i) fun f g hfg => by
      have := congrArg (· ≫ h.r) hfg
      simpa using this⟩

/-- The objects into which all maps form small sets are closed under shifts and extensions. -/
theorem isTriangulated_smallTargets [IsTriangulated C] :
    (smallTargets.{w} : ObjectProperty C).IsTriangulated :=
  have hmap : ∀ {a b M N : C} (_ : a ≅ b) (_ : M ≅ N), Small.{w} (a ⟶ M) → Small.{w} (b ⟶ N) :=
    fun e e' _ => small_map (e.homCongr e').symm
  have : (smallTargets.{w} : ObjectProperty C).IsClosedUnderIsomorphisms :=
    ⟨fun e hM a => hmap (Iso.refl a) e (hM a)⟩
  { exists_zero := ⟨0, isZero_zero C, fun a =>
      have : Subsingleton (a ⟶ (0 : C)) := ⟨fun f g => (isZero_zero C).eq_of_tgt f g⟩
      small_subsingleton _⟩
    isStableUnderShiftBy := fun n => ⟨fun M hM a =>
      have := hM ((shiftEquiv C n).inverse.obj a)
      small_map ((shiftEquiv C n).symm.toAdjunction.homEquiv a M).symm⟩
    toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ a => by
      have := h₁ a
      have := h₃ a
      classical
      let R := {r : a ⟶ T.obj₃ // ∃ f : a ⟶ T.obj₂, f ≫ T.mor₂ = r}
      have : Small.{w} R := small_of_injective Subtype.val_injective
      refine small_of_surjective (f := fun p : R × (a ⟶ T.obj₁) => p.1.2.choose + p.2 ≫ T.mor₁)
        fun f => ?_
      let r : R := ⟨f ≫ T.mor₂, f, rfl⟩
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT (f - r.2.choose)
        (by rw [Preadditive.sub_comp, r.2.choose_spec, sub_self])
      exact ⟨(r, g), by dsimp only; rw [← hg, add_sub_cancel]⟩ }

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  [IsTriangulated C] {D : Type u₂} [Category.{v₂} D] {q : C ⥤ D} {qs : D ⥤ C} (adj : q ⊣ qs)
  {A : C} (proj : q ⋙ qs ≅ tensorRight A)

omit [MonoidalPreadditive C] in
include adj proj in
/-- **Maps between sheaves on the quotient form small sets** when those on the atlas do. -/
theorem small_hom_of_envelope [LocallySmall.{w} D]
    (hone : ObjectProperty.triangEnvelope (fun I : C => ∃ W, Nonempty (I ≅ W ⊗ A)) (𝟙_ C))
    (a M : C) : Small.{w} (a ⟶ M) := by
  have := isTriangulated_smallTargets.{w} (C := C)
  let Q : ObjectProperty C := (smallTargets.{w}).inverseImage (tensorLeft M)
  have : Q.IsStableUnderRetracts :=
    ⟨fun h hY => (smallTargets.{w}).prop_of_retract (h.map (tensorLeft M)) hY⟩
  have hle : ObjectProperty.triangEnvelope (fun I : C => ∃ W, Nonempty (I ≅ W ⊗ A)) ≤ Q :=
    (ObjectProperty.triangEnvelope_le_iff _).2 fun I ⟨W, ⟨i⟩⟩ =>
      (smallTargets.{w}).prop_of_iso (whiskerLeftIso M i ≪≫ (α_ M W A).symm ≪≫
        (proj.app (M ⊗ W)).symm).symm fun b => small_map (adj.homEquiv b _).symm
  have : Small.{w} (a ⟶ M ⊗ 𝟙_ C) := hle _ hone a
  exact small_map ((Iso.refl a).homCongr (ρ_ M)).symm

variable [∀ M : C, (tensorRight M).CommShift ℤ] [HasCoproducts.{w} C]
  [∀ (M : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft M)]
  [∀ (M : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight M)]
  [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [HasCoproducts.{w} D]
  [MonoidalCategory D] [q.Additive] [q.CommShift ℤ] [q.Monoidal]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) q]

omit [IsTriangulated C] in
include adj proj in
/-- **The twists**: a small family of dualisable objects detecting zero objects on the quotient. -/
theorem exists_dualisable_twists
    (hone : ObjectProperty.triangEnvelope (fun I : C => ∃ W, Nonempty (I ≅ W ⊗ A)) (𝟙_ C))
    (hcons : ∀ M : C, IsZero (q.obj M) → IsZero M)
    (hline : ∀ n : ℤ, ∃ L : C, Nonempty (ExactPairing ((𝟙_ C)⟦n⟧) L))
    (hcX : ∀ N N' : D, ExactPairing N N' → factorsFiniteSums.{w} D N)
    {κ ι : Type w} (G : κ → C) (hG : ∀ k, ∃ d, Nonempty (ExactPairing (G k) d))
    (hgen : ∀ N : D, (∀ k (n : ℤ) (f : (q.obj (G k))⟦n⟧ ⟶ N), f = 0) → IsZero N)
    (V Vd : ι → C) [∀ a, ExactPairing (Vd a) (V a)]
    (hV : ∀ a (n : ℤ), ∃ b, Nonempty ((V a)⟦n⟧ ≅ V b))
    (hA : ObjectProperty.localizingClosure.{w} (fun I => ∃ a, Nonempty (I ≅ V a)) A) :
    ∃ (σ : Type w) (T : σ → C), (∀ s, ∃ d, Nonempty (ExactPairing (T s) d)) ∧
      ∀ Z, (∀ s, Subsingleton (T s ⟶ Z)) → IsZero Z := by
  choose Gd hGd using hG
  have hqG : ∀ k, factorsFiniteSums.{w} D (q.obj (G k)) := fun k =>
    have := (hGd k).some
    hcX _ _ (Functor.Monoidal.mapExactPairing q (G k) (Gd k))
  have hdual : ∀ k a (n : ℤ), ∃ d, Nonempty (ExactPairing ((G k ⊗ Vd a)⟦n⟧) d) := fun k a n => by
    have := (hGd k).some
    obtain ⟨L, ⟨_⟩⟩ := hline n
    exact ⟨L ⊗ V a ⊗ Gd k, ⟨exactPairingCongrLeft (X' := (G k ⊗ Vd a) ⊗ (𝟙_ C)⟦n⟧)
      ((shiftFunctor C n).mapIso (ρ_ (G k ⊗ Vd a)).symm ≪≫
        (((tensorLeft (G k ⊗ Vd a)).commShiftIso n).app (𝟙_ C)).symm)⟩⟩
  refine ⟨(κ × ι) × ULift.{w} ℤ, fun p => (G p.1.1 ⊗ Vd p.1.2)⟦p.2.down⟧,
    fun p => hdual p.1.1 p.1.2 p.2.down, fun Z hZ => ?_⟩
  exact isZero_of_twists adj proj hone hcons G V Vd hV hA hqG hgen fun k a n f =>
    (hZ ((k, a), ULift.up n)).elim f 0

end DerivedGeometry.PerfectStacks
