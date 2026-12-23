/-
Adjoints of labelled arrows along natural spans and in labelled 3-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointArrows
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsTwo
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.Levels

/-!
# Adjoints of labelled arrows along natural spans

If the first two members of an index of a natural span over a pair span have adjoints, so has
the third. In a presented space: a centred bimodule functor induced on presented composites
along a 1-morphism has adjoints when the two functors that induce it have; composites of
functors keep adjoints and isomorphic functors share them.

* `BraidedDualizability.Reading.IsPairSpan.hasAdjointCells_spanReading`
* `BraidedDualizability.Reading.hasAdjointCells_threeCell_induced`
* `BraidedDualizability.Reading.hasAdjointCells_threeCell_comp`, `hasAdjointCells_threeCell_iso`,
  `hasAdjointCells_threeCell_of_isIso`
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.Reading

section Span

variable {n : ℕ} {P A B C : NUpleSimplicialSpace.{v} (n + 2)} {α : P ⟶ A} {β : P ⟶ B}
  {γ : P ⟶ C} {T : Type*} {S : T → T → Type*} {F : T → A.Obj × B.Obj × C.Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
    (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}

/-- If the first two members of an index of a natural span over a pair span have adjoints, so
has the third. -/
theorem IsPairSpan.hasAdjointCells_spanReading (h : IsPairSpan α β)
    (hC : IsCompleteNFoldSegal C) (R : SpanReading α β γ F Fm) {τ τ' : T} (s : S τ τ')
    (hA : HasAdjointCells (A.cells 1) (cellOfArrow (Fm s).1))
    (hB : HasAdjointCells (B.cells 1) (cellOfArrow (Fm s).2.1)) :
    HasAdjointCells (C.cells 1) (cellOfArrow (Fm s).2.2) := by
  obtain ⟨u, h₁, h₂, h₃⟩ := R.exists_lift s
  obtain ⟨t, ht⟩ := hoCat.mk_bijective.2 (R.witness τ)
  obtain ⟨t', ht'⟩ := hoCat.mk_bijective.2 (R.witness τ')
  obtain ⟨u₀, hu⟩ := hoCat.exists_homMk_eq h.segal.isSegalSpace_zeroSlice
    (eqToHom ht ≫ u ≫ eqToHom ht'.symm)
  -- the squares of the reading, between classes of arrows
  have key : ∀ {D : NUpleSimplicialSpace.{v} (n + 2)} (δ : P ⟶ D) (hD : IsCompleteNFoldSegal D)
      {x x' : D.Obj} (e : (hoCat.map δ).obj (R.witness τ) ≅ hoCat.mk x)
      (e' : (hoCat.map δ).obj (R.witness τ') ≅ hoCat.mk x') {g : (D.homSpace x x').Obj}
      (_ : (hoCat.map δ).map u ≫ e'.hom = e.hom ≫ hoCat.homMk g),
      HasAdjointCells (D.cells 1) (cellOfArrow g) ↔
        HasAdjointCells (D.cells 1) (cellOfArrow (objMap (homSpaceMap δ t t') u₀)) := by
    intro D δ hD x x' e e' g he
    obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hD.1.isSegalSpace_zeroSlice
      (show hoCat.mk (objMap δ t) ≅ hoCat.mk x from (hoCat.map δ).mapIso (eqToIso ht) ≪≫ e).hom
    obtain ⟨a', ha'⟩ := hoCat.exists_homMk_eq hD.1.isSegalSpace_zeroSlice
      (show hoCat.mk (objMap δ t') ≅ hoCat.mk x' from (hoCat.map δ).mapIso (eqToIso ht') ≪≫ e').hom
    have : IsIso (hoCat.homMk a) := ha ▸ inferInstance
    have : IsIso (hoCat.homMk a') := ha' ▸ inferInstance
    have hsq : hoCat.homMk (objMap (homSpaceMap δ t t') u₀) ≫ hoCat.homMk a' =
        hoCat.homMk a ≫ hoCat.homMk g := by
      rw [ha, ha']
      change hoCat.homMk (objMap (homSpaceMap δ t t') u₀) ≫ (hoCat.map δ).map (eqToHom ht') ≫ e'.hom
        = ((hoCat.map δ).map (eqToHom ht) ≫ e.hom) ≫ hoCat.homMk g
      rw [← hoCat.map_map_homMk δ u₀, hu, Category.assoc ((hoCat.map δ).map (eqToHom ht)), ← he]
      simp only [Functor.map_comp]
      refine (Category.assoc _ _ _).trans (congrArg ((hoCat.map δ).map (eqToHom ht) ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg ((hoCat.map δ).map u ≫ ·) ?_)))
      refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ e'.hom)
        (((hoCat.map δ).map_comp _ _).symm.trans ?_)) (Category.id_comp _))
      exact (congrArg (hoCat.map δ).map (eqToIso ht').inv_hom_id).trans
        ((hoCat.map δ).map_id _)
    refine ⟨fun hg => ?_, fun hu' => hasAdjointCells_of_square hD hsq hu'⟩
    obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hD.1.isSegalSpace_zeroSlice (inv (hoCat.homMk a))
    obtain ⟨c', hc'⟩ := hoCat.exists_homMk_eq hD.1.isSegalSpace_zeroSlice (inv (hoCat.homMk a'))
    have : IsIso (hoCat.homMk c) := hc ▸ inferInstance
    have : IsIso (hoCat.homMk c') := hc' ▸ inferInstance
    refine hasAdjointCells_of_square hD (a := c) (b := c') ?_ hg
    rw [hc, hc', IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, hsq]
  have hu₁ := (key α h.fst_complete (R.first τ) (R.first τ') h₁).1 hA
  have hu₂ := (key β h.snd_complete (R.second τ) (R.second τ') h₂).1 hB
  exact (key γ hC (R.third τ) (R.third τ') h₃).2 (h.hasAdjointCells_arrow γ u₀ hu₁ hu₂)

/-- The same, at a named length of indices. -/
theorem IsPairSpan.hasAdjointCells_spanReadingTwo {P A B C : NUpleSimplicialSpace.{v} 2}
    {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C} {F : T → A.Obj × B.Obj × C.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
    (h : IsPairSpan α β) (hC : IsCompleteNFoldSegal C) (R : SpanReading α β γ F Fm) {τ τ' : T}
    (s : S τ τ') (hA : HasAdjointCells (A.cells 1) (cellOfArrowTwo (Fm s).1))
    (hB : HasAdjointCells (B.cells 1) (cellOfArrowTwo (Fm s).2.1)) :
    HasAdjointCells (C.cells 1) (cellOfArrowTwo (Fm s).2.2) :=
  IsPairSpan.hasAdjointCells_spanReading (n := 0) h hC R s hA hB

end Span

section TwoFold

variable {X : NUpleSimplicialSpace.{v} 2}

/-- Composites keep adjoints, at a named length of indices. -/
theorem hasAdjointCells_of_comp_eqTwo (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    {f : (X.homSpace x y).Obj} {g : (X.homSpace y z).Obj} {h : (X.homSpace x z).Obj}
    (e : hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h)
    (hf : HasAdjointCells (X.cells 1) (cellOfArrowTwo f))
    (hg : HasAdjointCells (X.cells 1) (cellOfArrowTwo g)) :
    HasAdjointCells (X.cells 1) (cellOfArrowTwo h) :=
  hasAdjointCells_of_comp_eq (n := 0) hX e hf hg

/-- Arrows of one class share adjoints, at a named length of indices. -/
theorem hasAdjointCells_of_homMk_eqTwo (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {f g : (X.homSpace x y).Obj} (e : hoCat.homMk f = hoCat.homMk g)
    (hf : HasAdjointCells (X.cells 1) (cellOfArrowTwo f)) :
    HasAdjointCells (X.cells 1) (cellOfArrowTwo g) :=
  hasAdjointCells_of_homMk_eq (n := 0) hX e hf

/-- Invertible classes have adjoints, at a named length of indices. -/
theorem hasAdjointCells_of_isIsoTwo (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (f : (X.homSpace x y).Obj) [IsIso (hoCat.homMk f)] :
    HasAdjointCells (X.cells 1) (cellOfArrowTwo f) :=
  hasAdjointCells_of_isIso (n := 0) hX f

end TwoFold

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B) {X Y : S.Obj}

/-- Composable pairs of arrows, at a named length of indices. -/
theorem isPairSpan_compThree {X : NUpleSimplicialSpace.{v} 3} (hX : IsCompleteNFoldSegal X)
    (x y z : X.Obj) : IsPairSpan (X.compFirst x y z) (X.compSecond x y z) :=
  isPairSpan_comp hX x y z

/-- A functor induced on presented composites along a 1-morphism has adjoints when the two
functors that induce it have. -/
theorem hasAdjointCells_threeCell_induced {C D E : S.One X Y} (τ τ' : TwoTriple C D E)
    (f : S.Three τ.1.1 τ'.1.1) (g : S.Three τ.1.2.1 τ'.1.2.1) (h : S.Three τ.1.2.2 τ'.1.2.2)
    (hi : BimodCatB.IsInducedFunctor τ.2.toComposite τ'.2.toComposite f.1.toHom g.1.toHom
      h.1.toHom)
    (hf : HasAdjointCells _ (threeCell P f)) (hg : HasAdjointCells _ (threeCell P g)) :
    HasAdjointCells _ (threeCell P h) :=
  (isPairSpan_compThree (isComplete_oneHom P X Y) (P.one C) (P.one D)
    (P.one E)).hasAdjointCells_spanReadingTwo (isComplete_twoHom P C E) (twoReading P C D E)
      (τ := τ) (τ' := τ') ⟨(f, g, h), hi⟩ hf hg

variable {C D : S.One X Y} {M N Q : S.Two C D}

/-- A composite of two functors with adjoints has adjoints. -/
theorem hasAdjointCells_threeCell_comp (f : S.Three M N) (g : S.Three N Q)
    (hf : HasAdjointCells _ (threeCell P f)) (hg : HasAdjointCells _ (threeCell P g)) :
    HasAdjointCells _ (threeCell P ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩) :=
  hasAdjointCells_of_comp_eqTwo (isComplete_twoHom P C D) (threeClass_comp P f g) hf hg

/-- Isomorphic functors share adjoints. -/
theorem hasAdjointCells_threeCell_iso {f g : S.Three M N} (i : f.1 ≅ g.1)
    (hf : HasAdjointCells _ (threeCell P f)) : HasAdjointCells _ (threeCell P g) :=
  hasAdjointCells_of_homMk_eqTwo (isComplete_twoHom P C D)
    ((threeClass_eq_iff P f g).2 ⟨i⟩) hf

/-- A functor with an inverse up to isomorphism has adjoints. -/
theorem hasAdjointCells_threeCell_of_isIso (f : S.Three M N) (g : S.Three N M)
    (i : f.1 ≫ g.1 ≅ 𝟙 M.1) (j : g.1 ≫ f.1 ≅ 𝟙 N.1) :
    HasAdjointCells _ (threeCell P f) := by
  have : IsIso (threeClass P f) := ⟨threeClass P g,
    (threeClass_comp P f g).trans (((threeClass_eq_iff P _ _).2 ⟨i⟩).trans (threeClass_id P M)),
    (threeClass_comp P g f).trans (((threeClass_eq_iff P _ _).2 ⟨j⟩).trans (threeClass_id P N))⟩
  exact @hasAdjointCells_of_isIsoTwo _ (isComplete_twoHom P C D) _ _ (P.three f) this

end BraidedDualizability.Reading

end
