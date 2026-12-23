import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Shapes
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Unions
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.GroupoidSquare

/-!
# Levels of chains of disjoint boxes

Enlarging the members of a family of sets of boxes is a weak equivalence on the nerves of chains of
every length, for the renumberings that keep flats, if it is one of spaces of flags: over a shape it
is the map of orders of flags. An isotopy that keeps the flats gives such a weak equivalence.

## Main results

* `FactorizationHomology.BoxesInOne.isWeakEquivalence_map_level_of_flags`
-/

open CategoryTheory Set InfinityCat
open Canon (IsWeakEquivalence ChainLevel)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.BoxesInOne

variable {n : ℕ} {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))} {𝒰 𝒱 : Set (Set (RnBox n))} {k : ℕ}

/-- Enlarging the members. -/
def map (hle : ∀ M ∈ 𝒰, ∃ N ∈ 𝒱, M ⊆ N) : BoxesInOne 𝒰 ⥤ BoxesInOne 𝒱 :=
  Monotone.functor (f := fun s => ⟨s.1, s.2.elim fun M hM => (hle M hM.1).imp fun _ hN =>
    ⟨hN.1, fun a => hN.2 (hM.2 a)⟩⟩) fun _ _ h => h

/-- Enlarging the members keeps the renumberings that keep flats. -/
theorem keepsFlats_map (hle : ∀ M ∈ 𝒰, ∃ N ∈ 𝒱, M ⊆ N) ⦃s t : BoxesInOne 𝒰⦄ (f : s ⟶ t)
    (hf : keepsFlats S 𝒯 𝒰 f) : keepsFlats S 𝒯 𝒱 ((map hle).map f) :=
  hf

/-- A functor between empty categories gives a weak equivalence of nerves. -/
theorem isWeakEquivalence_nerveMap_of_isEmpty {C D : Type} [Category.{0} C] [Category.{0} D]
    [IsEmpty C] [IsEmpty D] (F : C ⥤ D) : IsWeakEquivalence (nerveMap F) := by
  have : F.Faithful := ⟨fun {a} => (IsEmpty.false a).elim⟩
  have : F.Full := ⟨fun {a} => (IsEmpty.false a).elim⟩
  have : F.EssSurj := ⟨fun d => isEmptyElim d⟩
  have : F.IsEquivalence := { }
  exact Canon.isWeakEquivalence_nerveMap F

/-- **Enlarging the members gives weak equivalences of levels** if it gives weak equivalences of
orders of flags. -/
theorem isWeakEquivalence_map_level_of_flags (hle : ∀ M ∈ 𝒰, ∃ N ∈ 𝒱, M ⊆ N)
    (h𝒰 : ∀ M ∈ 𝒰, IsLowerSet M) (h𝒱 : ∀ M ∈ 𝒱, IsLowerSet M)
    (h : ∀ x : ComposableArrows FinPtd.{0} k, IsWeakEquivalence (nerveMap
      (BoxForest.keptInclusion (F := chainForest x) (S := S) (𝒯 := 𝒯) hle))) :
    IsWeakEquivalence (nerveMap (ChainLevel.map (map hle)
      (keepsFlats_map (S := S) (𝒯 := 𝒯) hle) k)) := by
  refine ChainLevel.isWeakEquivalence_map_of_fibres (map hle) (keepsFlats_map hle)
    (idx' := shapeFunctor 𝒱) isIso_shapeFunctor_map liftsIsosIn_shapeFunctor
    liftsIsosIn_shapeFunctor k fun g => ?_
  obtain ⟨x⟩ := g
  by_cases hx : IsTotal x
  · let Φ : (chainForest x).KeptFlag S 𝒯 𝒰 ⥤
        (ChainLevel.map (map hle) (keepsFlats_map (S := S) (𝒯 := 𝒯) hle) k ⋙
          ChainLevel.shape (shapeFunctor 𝒱) isIso_shapeFunctor_map k).Fiber ⟨x⟩ := toFibre S 𝒯 hx h𝒰
    have : Φ.IsEquivalence := isEquivalence_toFibre hx h𝒰
    have : (toFibre S 𝒯 hx h𝒱).IsEquivalence := isEquivalence_toFibre hx h𝒱
    let fib := ChainLevel.fibreMap (map hle) (keepsFlats_map (S := S) (𝒯 := 𝒯) hle)
      (idx' := shapeFunctor 𝒱) isIso_shapeFunctor_map k ⟨x⟩
    have key : Φ ⋙ fib = BoxForest.keptInclusion hle ⋙ toFibre S 𝒯 hx h𝒱 :=
      CategoryTheory.Functor.ext
        (fun z => Subtype.ext (congrArg WideSubcategory.mk
          (CategoryTheory.Functor.hext (fun _ => rfl)
            fun _ _ _ => heq_of_eq (Subsingleton.elim _ _))))
        fun _ _ _ => Subtype.ext (Subsingleton.elim _ _)
    refine (Canon.isWeakEquivalence_nerveMap Φ).comp_iff_right.1 ?_
    have e : nerveMap Φ ≫ nerveMap fib = nerveMap (BoxForest.keptInclusion hle) ≫
        nerveMap (toFibre S 𝒯 hx h𝒱) :=
      (rfl : _ = nerveMap (Φ ⋙ fib)).trans ((congrArg nerveMap key).trans rfl)
    show IsWeakEquivalence (nerveMap Φ ≫ nerveMap fib)
    rw [e]
    exact (h x).comp (Canon.isWeakEquivalence_nerveMap _)
  · have : IsEmpty ((ChainLevel.shape (shapeFunctor 𝒱)
        (isIso_shapeFunctor_map (S := S) (𝒯 := 𝒯)) k).Fiber ⟨x⟩) :=
      ⟨fun c => hx (isTotal_of_shape c.2)⟩
    have : IsEmpty ((ChainLevel.map (map hle) (keepsFlats_map (S := S) (𝒯 := 𝒯) hle) k ⋙
        ChainLevel.shape (shapeFunctor 𝒱) isIso_shapeFunctor_map k).Fiber ⟨x⟩) :=
      ⟨fun c => this.false ⟨(ChainLevel.map (map hle) (keepsFlats_map hle) k).obj c.1, c.2⟩⟩
    exact isWeakEquivalence_nerveMap_of_isEmpty _

section Opens

variable {L : Set (RnBox n)} (hL : IsBoxBasis L) (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)
  {U V : Set (Fin n → ℝ)}

theorem singleton_boxesInside_le (h : U ⊆ V) :
    ∀ M ∈ ({boxesInside L U} : Set (Set (RnBox n))), ∃ N ∈ ({boxesInside L V} : Set _), M ⊆ N := by
  rintro _ rfl
  exact ⟨_, rfl, boxesInside_mono L h⟩

/-- Enlarging an open set, on levels. -/
abbrev levelMap (S : Fin n → Finset ℝ) (𝒯 : Set (Set (Fin n))) (L : Set (RnBox n))
    {U V : Set (Fin n → ℝ)} (h : U ⊆ V) (k : ℕ) :
    nerve (ChainLevel (keepsFlats S 𝒯 {boxesInside L U}) k) ⟶
      nerve (ChainLevel (keepsFlats S 𝒯 {boxesInside L V}) k) :=
  nerveMap (ChainLevel.map (map (singleton_boxesInside_le h))
    (keepsFlats_map (S := S) (𝒯 := 𝒯) _) k)

include hL in
theorem mem_pointsIn_iff {ι : Type} {F : BoxForest ι} {P : Set (Set (Fin n → ℝ))}
    (hP : ∀ W ∈ P, IsOpen W) {c : F.Root → Fin n → ℝ} :
    c ∈ F.pointsIn (boxesInside L '' P) ↔ ∃ W ∈ P, ∀ r, c r ∈ W := by
  constructor
  · rintro ⟨_, ⟨W, hW, rfl⟩, h⟩
    exact ⟨W, hW, fun r => let ⟨b, hb, hc⟩ := h r; hb.2 hc⟩
  · rintro ⟨W, hW, h⟩
    refine ⟨_, ⟨W, hW, rfl⟩, fun r => ?_⟩
    obtain ⟨b, hb, hc⟩ := hL.exists_mem_inside (hP W hW) (h r)
    exact ⟨b, hb, hc ▸ b.center_mem⟩

include hL honce

/-- **An isotopy that keeps the flats gives weak equivalences of levels**, for the disjoint boxes
inside opens of a family. -/
theorem isWeakEquivalence_level_of_isotopy {P : Set (Set (Fin n → ℝ))} (e : 𝒰 = boxesInside L '' P)
    (hle : ∀ M ∈ 𝒰, ∃ N ∈ ({boxesInside L V} : Set (Set (RnBox n))), M ⊆ N)
    (hP : ∀ W ∈ P, IsOpen W) (hV : IsOpen V) (h : I × (Fin n → ℝ) → Fin n → ℝ)
    (hc : ContinuousOn h (univ ×ˢ V)) (h₀ : ∀ x ∈ V, h (0, x) = x)
    (hinj : ∀ t, InjOn (fun x => h (t, x)) V)
    (hflat : ∀ t, ∀ x ∈ V, ∀ T ∈ 𝒯, (∀ d ∈ T, h (t, x) d ∈ S d) ↔ ∀ d ∈ T, x d ∈ S d)
    (hhV : ∀ t, MapsTo (fun x => h (t, x)) V V)
    (hhP : ∀ t, ∀ W ∈ P, MapsTo (fun x => h (t, x)) W W)
    (h₁ : ∀ F : Set (Fin n → ℝ), F.Finite → F ⊆ V → ∃ W ∈ P, MapsTo (fun x => h (1, x)) F W)
    (k : ℕ) :
    IsWeakEquivalence (nerveMap (ChainLevel.map (map hle)
      (keepsFlats_map (S := S) (𝒯 := 𝒯) hle) k)) := by
  subst e
  have h𝒰 : ∀ M ∈ boxesInside L '' P, IsLowerSet M := by
    rintro _ ⟨W, -, rfl⟩
    exact hL.lower_inside W
  have h𝒱 : ∀ M ∈ ({boxesInside L V} : Set (Set (RnBox n))), IsLowerSet M := by
    rintro _ rfl
    exact hL.lower_inside V
  have honce' : ∀ M ∈ ({boxesInside L V} : Set (Set (RnBox n))), ∀ b ∈ M, b.MeetsOnce S 𝒯 := by
    rintro _ rfl b hb
    exact honce b hb.1
  have hV' : ⋃ N ∈ ({boxesInside L V} : Set (Set (RnBox n))), ⋃ b ∈ N, b.set ⊆ V := by
    simp only [mem_singleton_iff, iUnion_iUnion_eq_left]
    exact iUnion₂_subset fun b hb => hb.2
  refine isWeakEquivalence_map_level_of_flags hle h𝒰 h𝒱 fun x => ?_
  have e𝒰 {c : (chainForest x).Root → Fin n → ℝ} := mem_pointsIn_iff hL (F := chainForest x)
    hP (c := c)
  have e𝒱 {c : (chainForest x).Root → Fin n → ℝ} :
      c ∈ (chainForest x).pointsIn {boxesInside L V} ↔ ∀ r, c r ∈ V := by
    rw [← image_singleton, mem_pointsIn_iff hL (by rintro _ rfl; exact hV)]
    simp
  refine BoxForest.isWeakEquivalence_keptInclusion hle h𝒰 h𝒱 honce'
    (BoxForest.isWeakEquivalence_keptIn hle honce' h (hc.mono (prod_mono_right hV')) ?_
      (fun t => (hinj t).mono hV') ?_ (fun t c hc => e𝒱.2 fun r => hhV t (e𝒱.1 hc r))
      (fun t c hc => e𝒰.2 ((e𝒰.1 hc).imp fun W hW => ⟨hW.1, fun r => hhP t W hW.1 (hW.2 r)⟩))
      fun c hc => e𝒰.2 ((h₁ (range c) (finite_range c) (range_subset_iff.2 (e𝒱.1 hc))).imp
        fun W hW => ⟨hW.1, fun r => hW.2 ⟨r, rfl⟩⟩))
  · rintro _ rfl b hb x hx
    exact h₀ x (hb.2 hx)
  · rintro t _ rfl b hb x hx
    exact hflat t x (hb.2 hx)

/-- **Families in members of a Weiss family give all levels.** -/
theorem isWeakEquivalence_level_of_weiss {P : Set (Set (Fin n → ℝ))}
    (hP : ∀ W ∈ P, IsOpen W ∧ W ⊆ U) (hU : IsOpen U)
    (hfin : ∀ F : Set (Fin n → ℝ), F.Finite → F ⊆ U → ∃ W ∈ P, F ⊆ W) (k : ℕ) :
    IsWeakEquivalence (nerveMap (ChainLevel.map (map (𝒰 := boxesInside L '' P)
      (𝒱 := {boxesInside L U}) (by
        rintro _ ⟨W, hW, rfl⟩
        exact ⟨_, rfl, boxesInside_mono L (hP W hW).2⟩))
      (keepsFlats_map (S := S) (𝒯 := 𝒯) _) k)) :=
  isWeakEquivalence_level_of_isotopy hL honce rfl _ (fun W hW => (hP W hW).1) hU Prod.snd
    continuous_snd.continuousOn (fun _ _ => rfl) (fun _ => injOn_id _) (fun _ _ _ _ _ => Iff.rfl)
    (fun _ => mapsTo_id _) (fun _ _ _ => mapsTo_id _) hfin k

end Opens

end FactorizationHomology.BoxesInOne
