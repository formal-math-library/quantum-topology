/-
Group-like transport: algebra maps, and sums of commuting coefficient families.
-/
import Canon.Lemmas.Analysis.FlatTransport.Algebra

/-!
# Group-like transport

The transport with values in an algebra is natural in the algebra.  For two families of
coefficients that commute with each other the transport of their sum is the product of their
transports.  Hence, if an algebra map sends every coefficient to the sum of its images under two
commuting maps, as a coproduct does for primitive coefficients, it sends the transport to the
product of the two images: the transport is group-like.

## Main results

* `FlatTransport.map_algTransport`: naturality.
* `FlatTransport.IsAlgFlat.algTransport_add`: sums of commuting families.
* `FlatTransport.IsAlgFlat.map_algTransport_of_primitive`: group-likeness.
-/

open Set

noncomputable section

namespace FlatTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Type*} [Fintype P]
  {A : Type*} [Ring A] [Algebra ℂ A] {C : Type*} [Ring C] [Algebra ℂ C]
  {η : P → E → E →L[ℂ] ℂ} {X : Set E}

/-- An algebra map sends the series of a curve to the series of the images. -/
lemma map_algSeries (φ : A →ₐ[ℂ] C) (T : P → A) (c : ℝ → E) (a b : ℝ) :
    PowerSeries.map φ.toRingHom (algSeries η T c a b) = algSeries η (φ ∘ T) c a b := by
  ext k
  simp [algSeries, wordProd, map_list_prod, List.map_ofFn, Function.comp_def]

/-- An algebra map sends the transport to the transport of the images. -/
theorem map_algTransport (φ : A →ₐ[ℂ] C) (T : P → A) (X : Set E) (f : ℝ → E) :
    PowerSeries.map φ.toRingHom (algTransport η T X f) = algTransport η (φ ∘ T) X f := by
  have key : ∀ (z : ℕ → E) (i : ℕ), PowerSeries.map φ.toRingHom (algPolyProd η T z i) =
      algPolyProd η (φ ∘ T) z i := fun z i => by
    induction i with
    | zero => simp [algPolyProd]
    | succ i ih => rw [algPolyProd, map_mul, ih, map_algSeries, algPolyProd]
  rw [algTransport, algTransport]
  split_ifs with h
  · exact key _ _
  · exact map_one _

/-- Flatness is kept by algebra maps. -/
theorem IsAlgFlat.map {T : P → A} (h : IsAlgFlat η T X) (φ : A →ₐ[ℂ] C) :
    IsAlgFlat η (φ ∘ T) X where
  differentiableOn := h.differentiableOn
  closed := h.closed
  comm x hx u v := by
    simpa only [Function.comp_apply, map_sum, map_smul] using (h.comm x hx u v).map φ

/-- For two commuting families of coefficients the transport of the sum is the product. -/
theorem IsAlgFlat.algTransport_add {T T' : P → A} (h : IsAlgFlat η T X) (h' : IsAlgFlat η T' X)
    (hc : ∀ p q, Commute (T p) (T' q)) (hX : IsOpen X) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) (hfX : MapsTo f (Icc 0 1) X) :
    algTransport η (T + T') X f = algTransport η T X f * algTransport η T' X f := by
  have hsum : IsAlgFlat η (T + T') X := by
    refine ⟨h.differentiableOn, h.closed, fun x hx u v => ?_⟩
    have hc' : ∀ u v, Commute (∑ p, η p x u • T p) (∑ p, η p x v • T' p) := fun u v =>
      Commute.sum_left _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ =>
        ((hc p q).smul_left _).smul_right _
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    exact ((h.comm x hx u v).add_right (hc' u v)).add_left
      (((hc' v u).symm).add_right (h'.comm x hx u v))
  obtain ⟨N, hN⟩ := exists_isFine hX hf hfX
  rw [hsum.algTransport_eq_algPolyProd hX hN, h.algTransport_eq_algPolyProd hX hN,
    h'.algTransport_eq_algPolyProd hX hN]
  refine PowerSeries.ext fun m => ?_
  set U : P ⊕ P → A := Sum.elim T T'
  set S : P → ShiftOp U m := fun p => shiftGen U m (.inl p)
  set S' : P → ShiftOp U m := fun p => shiftGen U m (.inr p)
  have hS : ∀ p, Acts U m (S p) 1 (T p) := fun p => acts_shiftGen (T := U) (Sum.inl p)
  have hS' : ∀ p, Acts U m (S' p) 1 (T' p) := fun p => acts_shiftGen (T := U) (Sum.inr p)
  have hext : ∀ {y y' : ShiftOp U m} {a : A} {i : ℕ}, Acts U m y i a → Acts U m y' i a →
      y = y' := fun {y y' a i} hy hy' => ContinuousLinearMap.ext fun z => by
    obtain ⟨z, rfl⟩ := (shiftEquiv U m).surjective z
    exact (shiftEquiv U m).symm.injective (Subtype.ext ((hy z).trans (hy' z).symm))
  have hval : ∀ {V : P → ShiftOp U m} {W : P → A}, (∀ p, Acts U m (V p) 1 (W p)) →
      ∀ x w, Acts U m (formOf η V x w) 1 (∑ p, η p x w • W p) := fun {V W} hV x w => by
    rw [formOf_apply]
    exact Acts.sum fun p _ => (hV p).smul _
  have hflat : ∀ {V : P → ShiftOp U m} {W : P → A}, (∀ p, Acts U m (V p) 1 (W p)) →
      IsAlgFlat η W X → IsFlat (formOf η V) X := fun {V W} hV hW =>
    isFlat_formOf hX hW.differentiableOn hW.closed fun x hx u v =>
      hext ((hval hV x u).mul (hval hV x v))
        ((hW.comm x hx u v).eq ▸ (hval hV x v).mul (hval hV x u))
  have hadd : formOf η (S + S') = fun x => formOf η S x + formOf η S' x :=
    funext fun x => ContinuousLinearMap.ext fun w => by
      simp [formOf_apply, smul_add, Finset.sum_add_distrib]
  have hcom : ∀ x ∈ X, ∀ y ∈ X, ∀ u v, Commute (formOf η S x u) (formOf η S' y v) := by
    intro x _ y _ u v
    have hc' : Commute (∑ p, η p x u • T p) (∑ p, η p y v • T' p) :=
      Commute.sum_left _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ =>
        ((hc p q).smul_left _).smul_right _
    exact hext ((hval hS x u).mul (hval hS' y v))
      (hc'.eq ▸ (hval hS' y v).mul (hval hS x u))
  have h1 := actsSeries_polyProd (S := S + S') (U := T + T') h.continuousOn
    (fun p => (hS p).add (hS' p)) hN N le_rfl
  have h2 := (actsSeries_polyProd h.continuousOn hS hN N le_rfl).mul
    (actsSeries_polyProd h.continuousOn hS' hN N le_rfl)
  have e := transport_add (hflat hS h) (hflat hS' h') hX hcom hf hfX
  rw [transport_eq_polyProd (hflat hS h) hN, transport_eq_polyProd (hflat hS' h') hN, ← hadd,
    transport_eq_polyProd (hflat (V := S + S') (fun p => (hS p).add (hS' p)) hsum) hN] at e
  exact (e ▸ h1).unique h2 le_rfl

/-- An algebra map that sends every coefficient to the sum of its images under two maps whose
images commute sends the transport to the product of the two images: for the two inclusions into
a tensor square this says that the transport is group-like. -/
theorem IsAlgFlat.map_algTransport_of_primitive {T : P → A} (h : IsAlgFlat η T X)
    (hX : IsOpen X) (φ ι₀ ι₁ : A →ₐ[ℂ] C) (hcomm : ∀ p q, Commute (ι₀ (T p)) (ι₁ (T q)))
    (hφ : ∀ p, φ (T p) = ι₀ (T p) + ι₁ (T p)) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) (hfX : MapsTo f (Icc 0 1) X) :
    PowerSeries.map φ.toRingHom (algTransport η T X f) =
      PowerSeries.map ι₀.toRingHom (algTransport η T X f) *
        PowerSeries.map ι₁.toRingHom (algTransport η T X f) := by
  rw [map_algTransport, map_algTransport, map_algTransport,
    show φ ∘ T = ι₀ ∘ T + ι₁ ∘ T from funext fun p => hφ p]
  exact (h.map _).algTransport_add (h.map _) hcomm hX hf hfX

end FlatTransport

end
