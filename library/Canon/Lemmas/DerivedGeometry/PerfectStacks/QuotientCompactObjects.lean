import Canon.Lemmas.DerivedGeometry.PerfectStacks.QuotientCompact
import Canon.Lemmas.InfinityCat.CompactObjects.HomCommutesCompact
import Canon.Lemmas.InfinityCat.CompactObjects.StableHomotopy

/-!
# Compact objects seen on the atlas of a quotient stack

Let `f : C ⟶ D` be the pullback to the atlas, preserving filtered colimits, between stable
infinity-categories, and let the homotopy category of `C` be monoidal triangulated, tensor
products being induced by endofunctors of `C` that preserve filtered colimits.  If the unit lies
in the thick envelope of the objects `W ⊗ A`, an object of `C` is compact as soon as the shifts of
its pullback are.

See more: Ben-Zvi–Francis–Nadler, proof of Proposition 3.21.

## Main results

* `DerivedGeometry.PerfectStacks.isCardinalCompact_aleph0_of_pullback`: the descent.
-/

universe w u v₁ u₁

open CategoryTheory Limits Pretriangulated SSet Simplicial MonoidalCategory InfinityCat
  InfinityFoundations CategoryTheory.Triangulated

namespace DerivedGeometry.PerfectStacks

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
  [HasShift (hoFunctor.obj C) ℤ] [Preadditive (hoFunctor.obj C)]
  [HasShift (hoFunctor.obj D) ℤ] [Preadditive (hoFunctor.obj D)]
  {M : Type u₁} [Category.{v₁} M] [Preadditive M] [HasShift M ℤ] [HasZeroObject M]
  [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M] [MonoidalCategory M]
  [MonoidalPreadditive M] [∀ X : M, (tensorLeft X).CommShift ℤ]
  [∀ X : M, (tensorLeft X).IsTriangulated]

/-- An object is compact when the shifts of its pullback to the atlas are. -/
theorem isCardinalCompact_aleph0_of_pullback
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (hC : IsStableCategory C)
    (hcol : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    {U : hoFunctor.obj C ⥤ M} [U.Full] [U.Faithful] [U.Additive] [U.CommShift ℤ]
    {f : C ⟶ D} (hf : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) →
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → PreservesColimitsOfShape K f)
    {q : M ⥤ hoFunctor.obj D} [q.Additive] [q.CommShift ℤ]
    (e : U ⋙ q ≅ (hoFunctor.map f).toFunctor) {qs : hoFunctor.obj D ⥤ M} (adj : q ⊣ qs)
    {A : M} (proj : q ⋙ qs ≅ tensorRight A) [(tensorRight A).CommShift ℤ]
    (hone : ObjectProperty.triangEnvelope (fun I : M => ∃ W, Nonempty (I ≅ W ⊗ A)) (𝟙_ M))
    (htw : ∀ W : M, ∃ G : C ⟶ C, (∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) →
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → PreservesColimitsOfShape K G) ∧
        Nonempty (U ⋙ tensorRight W ≅ (hoFunctor.map G).toFunctor ⋙ U))
    {x : C _⦋0⦌} (hx : ∀ (n : ℤ) (z : D _⦋0⦌),
      Nonempty (hoObj z ≅ ((hoFunctor.map f).toFunctor.obj (hoObj x))⟦n⟧) →
        SSet.IsCardinalCompact.{w} Cardinal.aleph0 z) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x := by
  refine isCardinalCompact_aleph0_of_homCommutes φ hC hcol fun K hKs hKf h y hh n => ?_
  have := hKf.1
  have := isFilteredOrEmpty_homotopyCategory hKf
  obtain ⟨k₀⟩ := SSet.IsCardinalFiltered.nonempty_vertex le_rfl hKf
  have : IsFiltered ((truncation 2).obj K).HomotopyCategory :=
    { nonempty := ⟨Truncated.HomotopyCategory.mk k₀⟩ }
  let _ : Preadditive ((truncation 2).obj D).HomotopyCategory :=
    inferInstanceAs (Preadditive (hoFunctor.obj D))
  have key : HomCommutes U (hoCocone h hh.1) ((U.obj (hoObj x))⟦n⟧) := by
    refine homCommutes_of_pullback adj proj hone (fun W m => ?_) n
    obtain ⟨G, hG, ⟨i⟩⟩ := htw W
    have hG' := hG K hKs hKf h y hh
    have hf' := hf K hKs hKf _ _ hG'
    refine HomCommutes.of_natIso ((Functor.isoWhiskerLeft _ e.symm) ≪≫
      (Functor.associator _ U q).symm ≪≫ Functor.isoWhiskerRight i.symm q) ?_
    obtain ⟨z, hz⟩ : ∃ z, hoObj z = q.obj ((U.obj (hoObj x))⟦m⟧) :=
      Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj D) _
    refine .of_iso (eqToIso hz) ?_
    refine (homCommutes_mapHomotopyCategory_comp_iff G _ hh.1 hG'.1).2
      (HomCommutes.of_natIso (Functor.rightUnitor _)
      ((homCommutes_mapHomotopyCategory_comp_iff f (𝟭 _) hG'.1 hf'.1).2
        (homCommutes_of_isCardinalCompact hKf hf' (hx m z ⟨eqToIso hz ≪≫
          (q.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso (e.app _)⟩))))
  have key' := HomCommutes.of_iso ((U.commShiftIso n).app (hoObj x)).symm key
  refine ⟨fun g => ?_, fun k g hg => ?_⟩
  · obtain ⟨k, l, hl⟩ := key'.1 (U.map g)
    refine ⟨k, U.preimage l, U.map_injective ?_⟩
    refine (U.map_comp _ _).trans ?_
    rw [U.map_preimage]
    exact hl
  · obtain ⟨k', l, hl⟩ := key'.2 k (U.map g) (by
      refine (U.map_comp _ _).symm.trans ?_
      exact (congrArg U.map hg).trans (U.map_zero _ _))
    exact ⟨k', l, U.map_injective ((U.map_comp _ _).trans (hl.trans (U.map_zero _ _).symm))⟩

end DerivedGeometry.PerfectStacks
