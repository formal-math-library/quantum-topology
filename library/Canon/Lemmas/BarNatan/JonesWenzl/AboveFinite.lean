import Canon.BarNatan.DottedOperationAbove
import Canon.Lemmas.BarNatan.JonesWenzl.AboveRelist

/-!
# Planar arc diagrams on complexes of finite length

On complexes of finite length the operation of a planar arc diagram on complexes bounded above is
the operation of Bar-Natan on formal complexes.

## Main results

* `BarNatan.nonempty_boundedAboveOperation_iso_complexOperation`
* `BarNatan.ArcDiagram.nonempty_aboveComplexOp_iso_dottedComplexOp`
-/

open CategoryTheory Limits

namespace BarNatan

universe v v' u u'

/-- A summand in one of finitely many degrees, none of them zero. -/
def flatSummand {A : Type u} [Category.{v} A] [Preadditive A] {K : CochainComplex (Mat_ A) ℤ}
    {S : Finset ℤ} (hS : ∀ p ∈ S, ¬ IsZero (K.X p)) (x : (flatObj K S).ι) : ComplexSummand K :=
  ⟨⟨x.1, hS _ x.1.2⟩, x.2⟩

section

variable {A : Type u} [Category.{v} A] [Preadditive A] {K : CochainComplex (Mat_ A) ℤ}
  {S : Finset ℤ} (hS : ∀ p ∈ S, ¬ IsZero (K.X p))

/-- Different summands stay different. -/
theorem flatSummand_injective : Function.Injective (flatSummand hS) := by
  rintro ⟨⟨p, hp⟩, j⟩ ⟨⟨q, hq⟩, j'⟩ h
  obtain rfl : p = q := congrArg (fun z : ComplexSummand K => (z.1 : ℤ)) h
  exact congrArg (Sigma.mk _) (eq_of_heq (Sigma.mk.inj h).2)

/-- The entries of the identity between the summands in finitely many degrees. -/
theorem id_flatObj_apply (x y : (flatObj K S).ι) : (𝟙 (flatObj K S) : Mat_.Hom _ _) x y =
    summandId K (flatSummand hS x) (flatSummand hS y) := by
  by_cases h : x = y
  · subst h
    rw [Mat_.id_apply_self, summandId, dif_pos rfl]
    rfl
  · rw [Mat_.id_apply_of_ne _ x y h, summandId, dif_neg (h <| flatSummand_injective hS ·)]
    rfl

end

/-- **On complexes of finite length** the operation on complexes bounded above is the operation on
formal complexes. -/
theorem nonempty_boundedAboveOperation_iso_complexOperation {ι : Type} [Fintype ι] [LinearOrder ι]
    {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] {E : Type u'}
    [Category.{v'} E] [Preadditive E] {F : (∀ i, C i) ⥤ E} (hF : IsSlotAdditive F)
    (Ω : ∀ i, Kom (Mat_ (C i))) (hΩ : ∀ i, boundedAbove (Ω i).obj) :
    Nonempty (boundedAboveOperation F hF (Or.inl rfl) (fun i => (Ω i).obj) hΩ ≅
      (complexOperation F Ω).obj) := by
  have hS (i : ι) (p : ℤ) : p ∈ nonzeroDegrees (Ω i) ↔ ¬ IsZero ((Ω i).obj.X p) :=
    Set.Finite.mem_toFinset _
  let σ (r : ℤ) (x : (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι) :
      AboveIndex (fun i => (Ω i).obj) r := ⟨fun i => flatSummand (fun p => (hS i p).1) (x.1 i), x.2⟩
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => AboveIndex (fun i => (Ω i).obj) r)
    (O := fun r t => F.obj fun i => ((Ω i).obj.X (t.1 i).1).X (t.1 i).2) (fun r t => t) σ
    (fun r => Function.injective_id) (fun r x y h => ?_) (fun r t => Iso.refl _)
    (fun r x => Iso.refl _) (fun r t ht => absurd rfl (ht t)) (fun r t ht => ?_)
    (fun r s t t' => aboveEntry F (fun i => (Ω i).obj) t.1 t'.1) (fun r s _ x y => ?_)
    (fun r s _ x y => ?_)⟩
  · exact Subtype.ext (funext fun i =>
      flatSummand_injective (fun p => (hS i p).1) (congrFun (congrArg Subtype.val h) i))
  · exact absurd rfl (ht ⟨fun i => ⟨⟨(t.1 i).1, (hS i _).2 (t.1 i).1.2⟩, (t.1 i).2⟩, t.2⟩)
  · exact (Category.comp_id _).trans
      ((boundedAboveOperation_d_eq hF _ hΩ x y).trans (Category.id_comp _).symm)
  · refine (Category.comp_id _).trans (((operationComplex_d_apply hF _ _ r s x y).trans ?_).trans
      (Category.id_comp _).symm)
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (congrArg F.map (funext fun l => ?_))
    split_ifs
    · rfl
    · exact id_flatObj_apply (fun p => (hS l p).1) _ _

/-- **On complexes of finite length** the operation of a planar arc diagram on complexes bounded
above is Bar-Natan's complex `D(Ω₁, …, Ω_d)`. -/
theorem ArcDiagram.nonempty_aboveComplexOp_iso_dottedComplexOp {R : Type} [CommRing R] {d : ℕ}
    {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (hΩ : ∀ i, boundedAbove (Ω i).obj) :
    Nonempty (D.aboveComplexOp hD (Or.inl rfl) (fun i => (Ω i).obj) hΩ ≅
      (D.dottedComplexOp hD Ω).obj) :=
  nonempty_boundedAboveOperation_iso_complexOperation _ Ω hΩ

end BarNatan
