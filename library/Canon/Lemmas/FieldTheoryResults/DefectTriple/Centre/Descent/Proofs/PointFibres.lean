/-
Sections over the fibres of a fibration.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.TrianglesOverObject
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreFibration

/-!
# Sections over the fibres of a fibration

A weak equivalence of fibrations over a Kan complex is one on the preimages of a point.  So a
model `μ` of the total space of a fibration, over a model `e` of its base, restricts to a model of
the part over a part of the base modelled by the fibre of a fibration on the source of `e`.

## Main results

* `Canon.IsWeakEquivalence.fromPreimage_ofSimplex`
* `Canon.IsWeakEquivalence.fromPreimage_of_models`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.IsWeakEquivalence

variable {A E F M M' : SSet.{u}}

/-- A weak equivalence of fibrations over a Kan complex is one on the preimages of a point. -/
theorem fromPreimage_ofSimplex [SSet.KanComplex F] {f : E ⟶ F} {g : A ⟶ F} [Fibration f]
    [Fibration g] {φ : A ⟶ E} (w : φ ≫ f = g) (hφ : IsWeakEquivalence φ) (p : F _⦋0⦌) :
    IsWeakEquivalence (((SSet.Subcomplex.ofSimplex p).preimage f).fromPreimage φ) := by
  subst w
  have := kanComplex_point.{u}
  let c : (Δ[0] : SSet.{u}) ⟶ F := SSet.const p
  let eA := (isPullback_preimage_ofSimplex (φ ≫ f) p).isoPullback
  let eE := (isPullback_preimage_ofSimplex f p).isoPullback
  have h := pullback_map_left (f := φ ≫ f) (f' := f) hφ rfl c
  refine (comp_iff_left (IsWeakEquivalence.of_isIso eE.hom)).1 ?_
  refine Eq.mp (congrArg IsWeakEquivalence ?_) ((IsWeakEquivalence.of_isIso eA.hom).comp h)
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans (((congrArg (eA.hom ≫ ·)
      (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm).trans ?_)
    rw [IsPullback.isoPullback_hom_fst]
    exact ((SSet.Subcomplex.fromPreimage_ι _ φ).symm.trans (congrArg
      (((SSet.Subcomplex.ofSimplex p).preimage f).fromPreimage φ ≫ ·)
      (IsPullback.isoPullback_hom_fst (isPullback_preimage_ofSimplex f p)).symm)).trans
        (Category.assoc _ _ _).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem fromPreimage_comp {Z : SSet.{u}} (B : E.Subcomplex) (a : M' ⟶ Z) (z : Z ⟶ E)
    {μ : M' ⟶ E} (h : a ≫ z = μ) (ha : IsWeakEquivalence ((B.preimage z).fromPreimage a))
    (hz : IsWeakEquivalence (B.fromPreimage z)) : IsWeakEquivalence (B.fromPreimage μ) := by
  subst h
  let i : (B.preimage (a ≫ z) : SSet.{u}) ⟶ ((B.preimage z).preimage a : SSet.{u}) :=
    SSet.Subcomplex.homOfLE fun _ _ hx ↦ hx
  have : IsIso i := ⟨SSet.Subcomplex.homOfLE fun _ _ hx ↦ hx,
    (cancel_mono (B.preimage (a ≫ z)).ι).1 rfl, (cancel_mono ((B.preimage z).preimage a).ι).1 rfl⟩
  have e : B.fromPreimage (a ≫ z) =
      i ≫ (B.preimage z).fromPreimage a ≫ B.fromPreimage z := by
    rw [← cancel_mono B.ι]
    simp only [Category.assoc, SSet.Subcomplex.fromPreimage_ι,
      SSet.Subcomplex.fromPreimage_ι_assoc]
    exact (SSet.Subcomplex.homOfLE_ι_assoc _ _).symm
  rw [e]
  exact (IsWeakEquivalence.of_isIso i).comp (ha.comp hz)

/-- Let `μ` model the total space of a fibration `q` over a model `e` of its base, and let a part
`H` of the base be modelled by the preimage of a point along a fibration.  Then the preimage of
that point models the part of the total space over `H`. -/
theorem fromPreimage_of_models [SSet.KanComplex A] [SSet.KanComplex M] [SSet.KanComplex F]
    {q : E ⟶ A} [Fibration q] {e : M ⟶ A} (he : IsWeakEquivalence e) {H : A.Subcomplex}
    [SSet.KanComplex (H : SSet.{u})] (hH : IsWeakEquivalence (H.fromPreimage e))
    {η : M ⟶ F} [Fibration η] {p : F _⦋0⦌}
    (hη : H.preimage e = (SSet.Subcomplex.ofSimplex p).preimage η)
    {φ : M' ⟶ M} [Fibration (φ ≫ η)] {μ : M' ⟶ E} (hμ : IsWeakEquivalence μ)
    (w : μ ≫ q = φ ≫ e) : IsWeakEquivalence ((H.preimage q).fromPreimage μ) := by
  let z := pullback.fst q e
  let s := pullback.snd q e
  have hz : IsWeakEquivalence z := of_isPullback he (IsPullback.of_hasPullback q e)
  let a : M' ⟶ pullback q e := pullback.lift μ φ w
  have ha : IsWeakEquivalence a := (comp_iff_left hz).1 ((pullback.lift_fst μ φ w).symm ▸ hμ)
  -- the part of the fibre product over `H`
  have hN : SSet.KanComplex (H.preimage e : SSet.{u}) := hη ▸ kanComplex_preimage_ofSimplex η p
  have hs : (H.preimage q).preimage z = ((SSet.Subcomplex.ofSimplex p).preimage (s ≫ η)) := by
    refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ?_)
    show q.app m (z.app m x) ∈ H.obj m ↔
      s.app m x ∈ ((SSet.Subcomplex.ofSimplex p).preimage η).obj m
    rw [show q.app m (z.app m x) = e.app m (s.app m x) from
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := q) (g := e)) m) x,
      ← hη]
    rfl
  have : Fibration (H.fromPreimage q) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.of_isPullback (SSet.isPullback_fromPreimage q H)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  let t : ((H.preimage q).preimage z : SSet.{u}) ⟶ (H.preimage e : SSet.{u}) :=
    SSet.Subcomplex.lift (((H.preimage q).preimage z).ι ≫ s) (by
      rintro m - ⟨x, rfl⟩
      show e.app m (s.app m x.1) ∈ H.obj m
      exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := q) (g := e)) m) x.1).symm
          (show q.app m (z.app m x.1) ∈ H.obj m from x.2))
  have sq : IsPullback ((H.preimage q).fromPreimage z) t (H.fromPreimage q)
      (H.fromPreimage e) := by
    refine IsPullback.mk' ?_ (fun C u u' h₁ h₂ ↦ ?_) fun C u v h ↦ ?_
    · rw [← cancel_mono H.ι]
      simp only [Category.assoc, SSet.Subcomplex.fromPreimage_ι, t,
        SSet.Subcomplex.fromPreimage_ι_assoc]
      exact congrArg (((H.preimage q).preimage z).ι ≫ ·) (pullback.condition (f := q) (g := e))
    · rw [← cancel_mono ((H.preimage q).preimage z).ι]
      apply pullback.hom_ext
      · have := h₁ =≫ (H.preimage q).ι
        simpa only [Category.assoc, SSet.Subcomplex.fromPreimage_ι] using this
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        have ht : t ≫ (H.preimage e).ι = ((H.preimage q).preimage z).ι ≫ s :=
          SSet.Subcomplex.lift_ι _ _
        exact (congrArg (u ≫ ·) ht.symm).trans (((Category.assoc _ _ _).symm.trans
          ((h₂ =≫ _).trans (Category.assoc _ _ _))).trans (congrArg (u' ≫ ·) ht))
    · have h' : (u ≫ (H.preimage q).ι) ≫ q = (v ≫ (H.preimage e).ι) ≫ e := by
        simpa only [Category.assoc, SSet.Subcomplex.fromPreimage_ι] using h =≫ H.ι
      let l : C ⟶ pullback q e := pullback.lift _ _ h'
      have hl : SSet.Subcomplex.range l ≤ (H.preimage q).preimage z := by
        rintro m - ⟨x, rfl⟩
        show z.app m (l.app m x) ∈ (H.preimage q).obj m
        exact Set.mem_of_eq_of_mem
          (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ h') m) x)
          (u.app m x).2
      refine ⟨SSet.Subcomplex.lift l hl, ?_, ?_⟩
      · rw [← cancel_mono (H.preimage q).ι, Category.assoc, SSet.Subcomplex.fromPreimage_ι,
          SSet.Subcomplex.lift_ι_assoc]
        exact pullback.lift_fst _ _ h'
      · rw [← cancel_mono (H.preimage e).ι, Category.assoc]
        simp only [t]
        exact pullback.lift_snd _ _ h'
  have h₁ : IsWeakEquivalence ((H.preimage q).fromPreimage z) := of_isPullback hH sq
  have h₂ : IsWeakEquivalence (((H.preimage q).preimage z).fromPreimage a) := by
    have : Fibration s := (SSet.modelCategoryQuillen.fibration_iff _).2
      (MorphismProperty.pullback_snd _ _ ((SSet.modelCategoryQuillen.fibration_iff _).1 ‹_›))
    have : Fibration (s ≫ η) := inferInstance
    rw [hs]
    exact fromPreimage_ofSimplex (pullback.lift_snd_assoc μ φ w η) ha p
  exact fromPreimage_comp (H.preimage q) a z (pullback.lift_fst μ φ w) h₂ h₁

end Canon.IsWeakEquivalence
