/-
Cells between a product algebra and a parallel 1-morphism, with correctors.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.RestrictionAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.LabelLevels
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Adjoints

/-!
# Cells from and to a product algebra with correctors

Let `p` be labelled by the product algebra of two objects and `f` any parallel labelled
1-morphism. The regular bimodule category of `f` restricted on either side gives `u : p ⟶ f`,
free of rank one on the right, and `v : f ⟶ p`, free of rank one on the left. As labelled
2-morphisms of the space they are adjoint on both sides. So if `u ≫ φ = t ≫ u` and
`φ ≫ v = v ≫ t` for an invertible `t`, an adjoint of a representative of `φ` gives a `W` with
the same two identities for the inverse of `t`.

* `BraidedDualizability.LevelOne.exists_cells_with_corrector`: the cells and the correctors.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j : (oneLabels P).Bicat C₀} {f g h : i ⟶ j}

/-- The label of a 1-morphism as an object of the bicategory of labelled 2-morphisms. -/
abbrev labelObj (f : i ⟶ j) :
    (twoLabels P i.val j.val).Bicat (twoComparison P i.val j.val) :=
  ⟨(oneLabels P).label C₀ f⟩

/-- A centred bimodule category as a 1-morphism of labelled 2-morphisms. -/
abbrev twoHom (M : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f)
    ((oneLabels P).label C₀ g)) : labelObj f ⟶ labelObj g :=
  M

/-- Two centred bimodule categories have one class exactly when they are isomorphic as labelled
2-morphisms. -/
theorem twoMor_eq_iff_nonempty_iso
    (M N : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f)
      ((oneLabels P).label C₀ g)) :
    twoMor P C₀ M = twoMor P C₀ N ↔ Nonempty (twoHom M ≅ twoHom N) := by
  let L := twoLabels P i.val j.val
  let K := twoComparison P i.val j.val
  refine ⟨fun e => ?_, fun ⟨e⟩ => congrArg ((oneLabels P).cell C₀) ?_⟩
  · obtain ⟨a⟩ := (twoClass_eq_iff P M N).1 (congrArg ((oneLabels P).cellHom C₀) e)
    exact ⟨⟨L.cell K (f := twoHom M) (g := twoHom N) a.hom,
      L.cell K (f := twoHom N) (g := twoHom M) a.inv,
      L.cellHom_injective K a.hom_inv_id, L.cellHom_injective K a.inv_hom_id⟩⟩
  · exact (twoClass_eq_iff P M N).2 ⟨⟨L.cellHom K e.hom, L.cellHom K e.inv,
      congrArg (L.cellHom K) e.hom_inv_id, congrArg (L.cellHom K) e.inv_hom_id⟩⟩

/-- Composition of labelled 2-morphisms gives composition of classes. -/
theorem twoMor_twoHom_comp
    (M : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g))
    (N : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ h)) :
    twoMor P C₀ M ≫ twoMor P C₀ N =
      twoMor P C₀ (f := f) (g := h) (twoComposite M N).1.2.2 :=
  twoMor_comp P (twoComposite M N).2

/-- An equation of composites of classes gives an isomorphism of composites. -/
theorem nonempty_iso_of_comp_eq {g' : i ⟶ j}
    {M : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)}
    {N : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ h)}
    {M' : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g')}
    {N' : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ g') ((oneLabels P).label C₀ h)}
    (e : twoMor P C₀ M ≫ twoMor P C₀ N = twoMor P C₀ M' ≫ twoMor P C₀ N') :
    Nonempty (twoHom M ≫ twoHom N ≅ twoHom M' ≫ twoHom N') :=
  (twoMor_eq_iff_nonempty_iso _ _).1
    ((twoMor_twoHom_comp M N).symm.trans (e.trans (twoMor_twoHom_comp M' N')))

/-- An isomorphism of composites gives an equation of composites of classes. -/
theorem comp_eq_of_iso {g' : i ⟶ j}
    {M : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)}
    {N : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ h)}
    {M' : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g')}
    {N' : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ g') ((oneLabels P).label C₀ h)}
    (e : twoHom M ≫ twoHom N ≅ twoHom M' ≫ twoHom N') :
    twoMor P C₀ M ≫ twoMor P C₀ N = twoMor P C₀ M' ≫ twoMor P C₀ N' :=
  (twoMor_twoHom_comp M N).trans
    (((twoMor_eq_iff_nonempty_iso _ _).2 ⟨e⟩).trans (twoMor_twoHom_comp M' N').symm)

/-- Representatives of an invertible class and of its inverse are adjoint. -/
theorem nonempty_adjunction_of_inverse
    {T : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)}
    {T' : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ f)}
    (h₁ : twoMor P C₀ T ≫ twoMor P C₀ T' = 𝟙 f)
    (h₂ : twoMor P C₀ T' ≫ twoMor P C₀ T = 𝟙 g) : Nonempty (twoHom T ⊣ twoHom T') := by
  obtain ⟨a⟩ := (twoMor_eq_iff_nonempty_iso
    ⟨CenteredBimod.regular ((oneLabels P).label C₀ f).1,
      S.two_regular ((oneLabels P).label C₀ f).2⟩ _).1
    ((twoMor_regular P).trans (h₁.symm.trans (twoMor_twoHom_comp T T')))
  obtain ⟨b⟩ := (twoMor_eq_iff_nonempty_iso _
    ⟨CenteredBimod.regular ((oneLabels P).label C₀ g).1,
      S.two_regular ((oneLabels P).label C₀ g).2⟩).1
    ((twoMor_twoHom_comp T' T).symm.trans (h₂.trans (twoMor_regular P).symm))
  let e : Bicategory.Equivalence (labelObj f) (labelObj g) :=
    Bicategory.Equivalence.mkOfAdjointifyCounit (f := twoHom T) (g := twoHom T') a b
  exact ⟨{ unit := e.unit.hom
           counit := e.counit.hom
           left_triangle := e.left_triangle_hom
           right_triangle := e.right_triangle_hom }⟩

variable (hS : S.IsBrFus) {W : BrTensCat k}
  (π : BrTensCat.Product i.val.1 j.val.1.bop W) {p : i ⟶ j}

include hS

/-- **Cells with correctors.** For `p` labelled by a product algebra and `f` parallel to it there
are cells `u : p ⟶ f` and `v : f ⟶ p`, free of rank one on the right and on the left, such that
every endomorphism they carry to an invertible `t` has a corrector for the inverse of `t`. -/
theorem exists_cells_with_corrector
    (hp : ((oneLabels P).label C₀ p).1 = TwoCells.productAlg π) (f : i ⟶ j) :
    ∃ (u : p ⟶ f) (v : f ⟶ p), HasRightGenerator P u ∧ HasLeftGenerator P v ∧
      ∀ (φ : f ⟶ f) (t : p ⟶ p) [IsIso t], u ≫ φ = t ≫ u → φ ≫ v = v ≫ t →
        ∃ W : f ⟶ f, u ≫ W = inv t ≫ u ∧ W ≫ v = v ≫ inv t := by
  obtain ⟨C, hC⟩ := p
  subst hp
  let F := (oneLabels P).label C₀ f
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π F.1
  let K := twoComparison P i.val j.val
  let D : (twoLabels P i.val j.val).Bicat K := labelObj f
  have hadj : ∀ {a b : (twoLabels P i.val j.val).Bicat K} (x : a ⟶ b),
      IsLeftAdjoint x ∧ IsRightAdjoint x :=
    fun x => TwoCells.isLeftAdjoint_and_isRightAdjoint_label hS x
  obtain ⟨⟨huv⟩, ⟨hvu⟩⟩ := nonempty_adjunctions_restricted (π := π) (hS := hS) (D := D) e hadj
  let p₀ : i ⟶ j := ⟨TwoCells.productAlg π, hC⟩
  let Mu : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ p₀) F :=
    ⟨TwoCells.restrictLeft e (CenteredBimod.regular F.1),
      TwoCells.two_restrictLeft e hS i.val.2 j.val.2 (S.two_regular F.2)⟩
  let Mv : S.Two (X := i.val) (Y := j.val) F ((oneLabels P).label C₀ p₀) :=
    ⟨TwoCells.restrictRight e (CenteredBimod.regular F.1),
      two_restrictRight_regular π hS (C := F) e⟩
  refine ⟨twoMor P C₀ (f := p₀) (g := f) Mu, twoMor P C₀ (f := f) (g := p₀) Mv,
    ⟨Mu, rfl, 𝟙_ F.1.carrier, isEquivalence_actionLeft_unit F.1.toTensCat⟩,
    ⟨Mv, rfl, 𝟙_ F.1.carrier, @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (rightUnitorNatIso F.1.carrier).symm CategoryTheory.Equivalence.refl.isEquivalence_functor⟩,
    fun φ t ht h₁ h₂ => ?_⟩
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P φ
  obtain ⟨T, rfl⟩ := exists_twoMor_eq P t
  obtain ⟨T', hT'⟩ := exists_twoMor_eq P (inv (twoMor P C₀ T))
  obtain ⟨hT⟩ := nonempty_adjunction_of_inverse (T := T) (T' := T')
    ((congrArg (twoMor P C₀ T ≫ ·) hT').trans (IsIso.hom_inv_id _))
    ((congrArg (· ≫ twoMor P C₀ T) hT').trans (IsIso.inv_hom_id _))
  obtain ⟨hl, -⟩ := hadj (twoHom M)
  let N := Bicategory.rightAdjoint (twoHom M)
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := ThreeCells.exists_corrector_iso huv hvu
    (Bicategory.Adjunction.ofIsLeftAdjoint (twoHom M)) hT
    (nonempty_iso_of_comp_eq h₁) (nonempty_iso_of_comp_eq h₂)
  refine ⟨twoMor P C₀ N, ?_, ?_⟩
  · exact (comp_eq_of_iso a).trans (congrArg (· ≫ twoMor P C₀ (f := p₀) (g := f) Mu) hT')
  · exact (comp_eq_of_iso b).trans (congrArg (twoMor P C₀ (f := f) (g := p₀) Mv ≫ ·) hT')

end BraidedDualizability.LevelOne

end
