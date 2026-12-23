/-
The universal property of the box product of orthogonal spectra.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Diagram
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Suspension
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.WeakHausdorff

/-!
# The universal property of the box product

A pairing of two orthogonal spectra `X` and `Y` with values in `Z` is a family of functions
`X(ℝᵈ) × Y(ℝᵉ) → Z(ℝᵈ ⊕ ℝᵉ)`, continuous on compactly generated products, that is natural for the
morphisms of `O`.  The box product `X □ Y` carries the universal pairing with values in the spectra
with weak Hausdorff levels.

## Main definitions

* `Pairing`: the pairings.
* `universalPairing`: the pairing `(x, y) ↦ [id, x, y]` with values in `X □ Y`.

## Main statements

* `bijective_postcomp`: the universal property.
-/

open CategoryTheory KTop Topology
open scoped OnePoint

noncomputable section

namespace ComplementaryLemmas.BoxProduct

/-- A pairing of two orthogonal spectra with values in a third one. -/
structure Pairing (X Y Z : CoordinateFreeOrthogonalSpectrum.{0}) where
  /-- The function `X(ℝᵈ) × Y(ℝᵉ) → Z(ℝᵈ ⊕ ℝᵉ)`. -/
  toFun (d e : ℕ) : X.X (real d) → Y.X (real e) → Z.X (realSum d e)
  kContinuous_toFun (d e : ℕ) :
    KContinuous.{0} fun p : X.X (real d) × Y.X (real e) => toFun d e p.1 p.2
  toFun_act {d d' e e' : ℕ}
    (τ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d')))
    (τ' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin e)) (EuclideanSpace ℝ (Fin e')))
    (x : X.X (real d)) (y : Y.X (real e)) :
    toFun d' e' (X.act _ _ x τ) (Y.act _ _ y τ') = Z.act _ _ (toFun d e x y) (τ.lpSum τ')

variable {X Y Z W : CoordinateFreeOrthogonalSpectrum.{0}}

@[ext]
theorem Pairing.ext {b c : Pairing X Y Z} (h : ∀ d e x y, b.toFun d e x y = c.toFun d e x y) :
    b = c := by
  obtain ⟨f, _, _⟩ := b
  obtain ⟨g, _, _⟩ := c
  congr
  funext d e x y
  exact h d e x y

/-- A pairing followed by a morphism. -/
def Pairing.postcomp (b : Pairing X Y Z) (φ : Z ⟶ W) : Pairing X Y W where
  toFun d e x y := φ.f _ (b.toFun d e x y)
  kContinuous_toFun d e _ g := (φ.continuous_f _).comp (b.kContinuous_toFun d e g)
  toFun_act τ τ' x y := by rw [b.toFun_act, φ.f_act]

/-- The pairing `(x, y) ↦ [id, x, y]` with values in the box product. -/
def universalPairing (X Y : CoordinateFreeOrthogonalSpectrum.{0}) :
    Pairing X Y (X.boxProductSpectrum Y) where
  toFun _ _ := X.boxPairing Y
  kContinuous_toFun d e _ g := (X.isQuotientMap_boxPoint Y).continuous.comp
    ((continuous_sigmaMk (i := (d, e))).comp (continuous_const.prodMk
      ((IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KTest.{0}) g).2 g.continuous)))
  toFun_act {d d' e e'} τ τ' x y := by
    have h := X.boxPoint_eq Y (U := ⟨realSum d' e'⟩) (Or.inl ⟨(d, e), (d', e'),
      OrthogonalEmbeddingSpace.id _, τ, τ', x, y, rfl, rfl⟩)
    refine h.symm.trans (congrArg (fun φ => X.boxPoint Y (U := ⟨realSum d' e'⟩)
      ⟨(d, e), φ, toK (x, y)⟩) ?_)
    exact (Category.comp_id (obj := OrthogonalEmbeddingCat.{0}) (X := ⟨realSum d e⟩)
      (Y := ⟨realSum d' e'⟩) (τ.lpSum τ')).trans (Category.id_comp
        (obj := OrthogonalEmbeddingCat.{0}) (X := ⟨realSum d e⟩) (Y := ⟨realSum d' e'⟩)
          (τ.lpSum τ')).symm

theorem boxPairing_base_left {d e : ℕ} (y : Y.X (real e)) :
    X.boxPairing Y (X.base (real d)) y = (X.boxProductSpectrum Y).base _ :=
  X.boxPoint_eq Y (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)

theorem boxPairing_base_right {d e : ℕ} (x : X.X (real d)) :
    X.boxPairing Y x (Y.base (real e)) = (X.boxProductSpectrum Y).base _ :=
  X.boxPoint_eq Y (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)

/-- The levels of the box product of two orthogonal spectra are weak Hausdorff. -/
instance weakHausdorffSpace_boxProductSpectrum (X Y : CoordinateFreeOrthogonalSpectrum.{0})
    (V : LinearIsometryEquivCat.{0}) : WeakHausdorffSpace.{0} ((X.boxProductSpectrum Y).X V) :=
  weakHausdorffSpace_weakHausdorffification _

/-- The function on the terms of the box product given by a pairing: `(φ, x, y) ↦ φ b(x, y)`. -/
def termDesc (b : Pairing X Y Z) (U : OrthogonalEmbeddingCat.{0}) (a : X.BoxTerm Y U) :
    Z.X U.as :=
  Z.act (realSum a.1.1 a.1.2) U.as (b.toFun a.1.1 a.1.2 (fromK a.2.2).1 (fromK a.2.2).2) a.2.1

theorem continuous_termDesc (b : Pairing X Y Z) (U : OrthogonalEmbeddingCat.{0}) :
    Continuous (termDesc b U) := by
  refine continuous_sigma fun d => (Z.continuous_act (realSum d.1 d.2) U.as).comp
    (Continuous.prodMk ?_ continuous_fst)
  exact ((WithGeneratedByTopology.continuous_from_iff (X := KTest.{0})
    fun q : WithGeneratedByTopology KTest.{0} (X.X (real d.1) × Y.X (real d.2)) =>
      b.toFun d.1 d.2 (fromK q).1 (fromK q).2).2
        fun _ g => b.kContinuous_toFun d.1 d.2 g).comp continuous_snd

/-- A pairing sends the basepoints to the basepoint. -/
theorem Pairing.toFun_base (b : Pairing X Y Z) (d e : ℕ) (x : X.X (real d)) (y : Y.X (real e)) :
    b.toFun d e (X.base _) y = Z.base _ ∧ b.toFun d e x (Y.base _) = Z.base _ := by
  constructor
  · have h := b.toFun_act (d := d) (d' := d) (∞ : OrthogonalEmbeddingSpace _ _)
      (OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin e))) (X.base (real d)) y
    rw [X.act_infty, Y.act_id] at h
    exact h.trans (Z.act_infty _ _ _)
  · have h := b.toFun_act (e := e) (e' := e)
      (OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin d)))
      (∞ : OrthogonalEmbeddingSpace _ _) x (Y.base (real e))
    rw [Y.act_infty, X.act_id] at h
    exact h.trans (Z.act_infty _ _ _)

theorem termDesc_base (b : Pairing X Y Z) {U : OrthogonalEmbeddingCat.{0}} {a : X.BoxTerm Y U}
    (h : X.IsBoxBase Y a) : termDesc b U a = Z.base U.as := by
  rcases h with h | h | h
  · exact (congrArg (Z.act _ _ _) h).trans (Z.act_infty _ _ _)
  · exact (congrArg (Z.act _ _ · a.2.1) ((congrArg (b.toFun _ _ · _) h).trans
      (b.toFun_base _ _ (X.base _) _).1)).trans (Z.act_base _ _ _)
  · exact (congrArg (Z.act _ _ · a.2.1) ((congrArg (b.toFun _ _ _) h).trans
      (b.toFun_base _ _ _ (Y.base _)).2)).trans (Z.act_base _ _ _)

theorem termDesc_eq (b : Pairing X Y Z) {U : OrthogonalEmbeddingCat.{0}} {a a' : X.BoxTerm Y U}
    (h : X.BoxRel Y U a a') : termDesc b U a = termDesc b U a' := by
  obtain ⟨d, e, φ, τ, τ', x, y, rfl, rfl⟩ | ⟨h, h'⟩ := h
  · exact (Z.act_comp _ _ _ _ _ _).symm.trans
      (congrArg (Z.act _ _ · φ) (b.toFun_act τ τ' x y).symm)
  · exact (termDesc_base b h).trans (termDesc_base b h').symm

/-- The morphism out of the box product given by a pairing: `[φ, x, y] ↦ φ b(x, y)`. -/
def boxDesc [∀ V, WeakHausdorffSpace.{0} (Z.X V)] (b : Pairing X Y Z) :
    X.boxProductSpectrum Y ⟶ Z :=
  have hc (V : LinearIsometryEquivCat.{0}) : Continuous fun z : X.boxQuotient Y ⟨V⟩ =>
      Quot.lift (termDesc b ⟨V⟩) (fun _ _ => termDesc_eq b) z :=
    continuous_quot_lift _ (continuous_termDesc b ⟨V⟩)
  { f := fun V => Quotient.lift (Quot.lift (termDesc b ⟨V⟩) fun _ _ => termDesc_eq b)
      fun _ _ h => eq_of_weakHausdorffSetoid (hc V) h
    continuous_f := fun V => (hc V).quotient_lift _
    f_base := fun V => termDesc_base b (U := ⟨V⟩) (Or.inl rfl)
    f_act := fun V W => (X.isQuotientMap_boxPoint Y).surjective.forall.2 fun a g =>
      (Z.act_comp (realSum a.1.1 a.1.2) V W _ a.2.1 g).symm }

theorem boxDesc_boxPairing [∀ V, WeakHausdorffSpace.{0} (Z.X V)] (b : Pairing X Y Z) {d e : ℕ}
    (x : X.X (real d)) (y : Y.X (real e)) :
    (boxDesc b).f _ (X.boxPairing Y x y) = b.toFun d e x y :=
  Z.act_id _ _

/-- A point of the box product is the image of a value of the universal pairing. -/
theorem boxPoint_eq_act {V : LinearIsometryEquivCat.{0}} (a : X.BoxTerm Y ⟨V⟩) :
    X.boxPoint Y a = (X.boxProductSpectrum Y).act _ V
      (X.boxPairing Y (fromK a.2.2).1 (fromK a.2.2).2) a.2.1 :=
  congrArg (fun φ => X.boxPoint Y (U := ⟨V⟩) ⟨a.1, φ, a.2.2⟩)
    (Category.id_comp (obj := OrthogonalEmbeddingCat.{0}) (X := ⟨realSum a.1.1 a.1.2⟩) (Y := ⟨V⟩)
      a.2.1).symm

/-- Two morphisms with the same components are equal. -/
theorem hom_ext {φ ψ : Z ⟶ W} (h : ∀ V z, φ.f V z = ψ.f V z) : φ = ψ := by
  have hf : φ.f = ψ.f := funext fun V => funext (h V)
  cases φ
  cases ψ
  congr

/-- Two morphisms out of the box product that agree on the universal pairing are equal. -/
theorem boxProduct_hom_ext {φ ψ : X.boxProductSpectrum Y ⟶ Z}
    (h : ∀ {d e : ℕ} (x : X.X (real d)) (y : Y.X (real e)),
      φ.f _ (X.boxPairing Y x y) = ψ.f _ (X.boxPairing Y x y)) : φ = ψ :=
  hom_ext fun _ => (X.isQuotientMap_boxPoint Y).surjective.forall.2 fun a => by
    rw [boxPoint_eq_act, φ.f_act, ψ.f_act, h]

/-- **The universal property of the box product**: for `Z` with weak Hausdorff levels, the morphisms
`X □ Y ⟶ Z` are the pairings of `X` and `Y` with values in `Z`. -/
theorem bijective_postcomp [∀ V, WeakHausdorffSpace.{0} (Z.X V)] :
    Function.Bijective fun φ : X.boxProductSpectrum Y ⟶ Z => (universalPairing X Y).postcomp φ :=
  ⟨fun _ _ h => boxProduct_hom_ext fun x y => congrArg (fun b => b.toFun _ _ x y) h,
    fun b => ⟨boxDesc b, Pairing.ext fun _ _ => boxDesc_boxPairing b⟩⟩

end ComplementaryLemmas.BoxProduct
