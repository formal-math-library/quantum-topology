/-
The map from the skein module to the values of a trace on the dotted cobordisms of degree `0`.
-/
import Canon.BarNatan.DottedShifted
import Canon.BarNatan.SkeinModule
import Canon.Lemmas.BarNatan.DottedCircle
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace

/-!
# Delooping, and the skein module in the traces of the dotted cobordisms of degree `0`

Proposition 10.10 of Bar-Natan, *Khovanov's homology for tangles and cobordisms*, compares the
skein module `S_k` with the trace group of the cobordisms of degree `0` between shifted
smoothings through a map `σ` that sends `q ^ m` times a crossingless tangle `O` to the identity
of `O{m}`.  This file constructs that map for the category `BarNatan.ShiftedDotted R k` of the
dotted cobordisms of degree `0`, with values in the target of any trace `τ` on it: an additive
map from the skein module that sends `q ^ m` times the class of a smoothing `O` to the value of
`τ` on the identity of `O{m}`.

The relations of the skein module hold among these values.

* Two smoothings with the same arcs and equally many loops are isomorphic, by the product
  cobordism that renames the loops (`BarNatan.ShiftedDotted.isoOfIso`), and a trace takes the
  same value on the identities of isomorphic objects.
* A loop counts `q + q⁻¹` by delooping: in `BarNatan.ShiftedDotted R k` a smoothing `O` with a
  circle beside it, shifted by `m`, is the direct sum of `O{m + 1}` and `O{m - 1}`.  For the
  circle alone these are the relations of `Canon.Lemmas.BarNatan.DottedCircle` between the disk
  and the dotted disk; they are carried beside `O` by the operation of the arc diagram of `O`
  with a hole that carries no marked point, `BarNatan.Smoothing.holeDiagram`, which is a
  functor and is additive.

## Main definitions and results

* `BarNatan.Smoothing.holeDiagram`, `BarNatan.Cob3Dotl.beside`: a smoothing as an arc diagram
  with an empty hole, and its operation on the morphisms of `Cob3Dotl R 0`.
* `BarNatan.ShiftedDotted.exists_deloop`: a loop may be removed at the cost of two degree shifts.
* `BarNatan.ShiftedDotted.trace_id_eq_of_card_eq`,
  `BarNatan.ShiftedDotted.trace_id_eq_add_of_card_eq_succ`: the two relations of the skein
  module among the values of a trace on identities.
* `BarNatan.SkeinModule.exists_addMonoidHom_trace_id`: the map from the skein module.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

namespace Smoothing

/-- The arcs and the loops of a smoothing, as an arc diagram with one hole that carries no
marked point: smoothings without boundary points placed into the hole lie beside the
smoothing. -/
def holeDiagram (O : Smoothing k) : ArcDiagram (Fin 1) (fun _ => 0) k where
  pair := Sum.map O.pair id
  pair_pair := by
    rintro (q | ⟨_, p⟩)
    · exact congrArg Sum.inl (O.pair_pair q)
    · exact p.elim0
  pair_ne := by
    rintro (q | ⟨_, p⟩) h
    · exact O.pair_ne q (Sum.inl_injective h)
    · exact p.elim0
  loops := Fintype.card O.Loop

/-- A hole without marked points does not affect planarity: the arc diagram of a smoothing with
such a hole is planar. -/
theorem holeDiagram_isDrawable (O : Smoothing k) : O.holeDiagram.IsDrawable := by
  have : IsEmpty (Σ _ : Fin 1, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  refine (ArcDiagram.isDrawable_congr (D := O.toArcDiagram) (D' := O.holeDiagram)
    (Equiv.sumCongr (Equiv.refl (Fin k)) (Equiv.equivOfIsEmpty _ _)) ?_ ?_).1
    O.toArcDiagram_isDrawable
  · rintro (q | y)
    · rfl
    · exact isEmptyElim y
  · rintro (q | y)
    · rfl
    · exact isEmptyElim y

variable (O : Smoothing k) (Q : Smoothing 0)

/-- The smoothing `O` with the smoothing `Q` without boundary points beside it has the arcs of
`O`. -/
theorem holeDiagram_smoothing_pair (q : Fin k) :
    (O.holeDiagram.smoothing fun _ => Q).pair q = O.pair q := by
  have ha := ArcDiagram.substArc_involutive O.holeDiagram fun _ => Q.toArcDiagram
  have hb := ArcDiagram.substSeam_involutive (ι := Fin 1) (ks := fun _ => 0) (k := k)
    (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)
  have h := eq_or_eq_through_of_curveSetoid ha hb (z := Sum.inl (Sum.inl q))
    (y := Sum.inl (Sum.inl (O.pair q))) rfl rfl (curveSetoid_apply_a ha hb _)
  rw [ArcDiagram.through_inl_inl] at h
  rw [O.holeDiagram_isDrawable.smoothing_pair]
  rcases h with h | h
  · exact absurd (Sum.inl_injective (Sum.inl_injective h)) (O.pair_ne q)
  · exact (Sum.inl_injective (Sum.inl_injective h)).symm

/-- Placing a smoothing without boundary points beside `O` creates no closed curve through a
marked point. -/
instance isEmpty_substLoop_holeDiagram :
    IsEmpty (O.holeDiagram.SubstLoop fun _ => Q.toArcDiagram) := by
  refine ⟨fun γ => ?_⟩
  obtain ⟨c, hc⟩ := γ
  induction c using Quotient.inductionOn with
  | _ z =>
    rcases z with (q | ⟨_, p⟩) | ⟨_, (p | y)⟩
    · exact hc _ rfl rfl
    · exact p.elim0
    · exact p.elim0
    · exact y.1.elim0

/-- The loops of the smoothing `O` with the smoothing `Q` beside it: as many as `O` has, and
the loops of `Q`. -/
def holeLoopEquiv :
    (O.holeDiagram.smoothing fun _ => Q).Loop ≃ Fin (Fintype.card O.Loop) ⊕ Q.Loop where
  toFun := Sum.elim Sum.inl (Sum.elim (fun s => Sum.inr s.2) fun γ => isEmptyElim γ)
  invFun := Sum.elim Sum.inl fun l => Sum.inr (Sum.inl ⟨0, l⟩)
  left_inv := by
    rintro (l | ⟨i, l⟩ | γ)
    · rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · exact isEmptyElim γ
  right_inv := by
    rintro (l | l) <;> rfl

/-- The smoothing `O` with the smoothing `Q` beside it has the loops of both. -/
theorem card_loop_holeDiagram_smoothing :
    Fintype.card (O.holeDiagram.smoothing fun _ => Q).Loop =
      Fintype.card O.Loop + Fintype.card Q.Loop := by
  rw [Fintype.card_congr (O.holeLoopEquiv Q), Fintype.card_sum, Fintype.card_fin]

end Smoothing

namespace Cob3Dotl

variable (R : Type) [CommRing R] (O : Smoothing k) {Q Q' Q'' : Smoothing 0}

/-- A morphism of `Cob3Dotl R 0` placed beside the identity of the smoothing `O`: the operation
on morphisms of the arc diagram of `O` with a hole without marked points. -/
noncomputable def beside (f : Cob3Dotl.of R Q ⟶ Cob3Dotl.of R Q') :
    Cob3Dotl.of R (O.holeDiagram.smoothing fun _ => Q) ⟶
      Cob3Dotl.of R (O.holeDiagram.smoothing fun _ => Q') :=
  O.holeDiagram.dotlMap R O.holeDiagram_isDrawable (X := fun _ => Cob3Dotl.of R Q)
    (Y := fun _ => Cob3Dotl.of R Q') fun _ => f

/-- An identity placed beside the identity of `O` is an identity. -/
theorem beside_id (Q : Smoothing 0) :
    beside R O (𝟙 (Cob3Dotl.of R Q)) = 𝟙 (Cob3Dotl.of R (O.holeDiagram.smoothing fun _ => Q)) :=
  O.holeDiagram.dotlMap_id R O.holeDiagram_isDrawable fun _ => Cob3Dotl.of R Q

/-- Placing morphisms beside the identity of `O` respects composition. -/
theorem beside_comp (f : Cob3Dotl.of R Q ⟶ Cob3Dotl.of R Q')
    (g : Cob3Dotl.of R Q' ⟶ Cob3Dotl.of R Q'') :
    beside R O (f ≫ g) = beside R O f ≫ beside R O g :=
  O.holeDiagram.dotlMap_comp R O.holeDiagram_isDrawable (X := fun _ => Cob3Dotl.of R Q)
    (Y := fun _ => Cob3Dotl.of R Q') (Z := fun _ => Cob3Dotl.of R Q'') (fun _ => f) fun _ => g

/-- Placing morphisms beside the identity of `O` is additive. -/
theorem beside_add (g h : Cob3Dotl.of R Q ⟶ Cob3Dotl.of R Q') :
    beside R O (g + h) = beside R O g + beside R O h := by
  have e := O.holeDiagram.dotlMap_update_add R O.holeDiagram_isDrawable
    (X := fun _ => Cob3Dotl.of R Q) (Y := fun _ => Cob3Dotl.of R Q') (fun _ => g) 0 g h
  have e1 : ∀ f : Cob3Dotl.of R Q ⟶ Cob3Dotl.of R Q',
      Function.update (β := fun _ : Fin 1 => (Cob3Dotl.of R Q ⟶ Cob3Dotl.of R Q'))
        (fun _ => g) 0 f = fun _ => f := fun f =>
    funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
  rw [e1, e1, e1] at e
  exact e

/-- The class of a dotted cobordism placed beside the identity of `O` is the class of the
dotted cobordism placed beside the product cobordism of `O`. -/
theorem beside_homMk (C : DottedCobordism Q Q') :
    beside R O (Cob3Dotl.homMk R C) = Cob3Dotl.homMk R (O.holeDiagram.dotMap fun _ => C) :=
  O.holeDiagram.dotlMap_homMk R O.holeDiagram_isDrawable fun _ => C

/-- The class of a dotted cobordism of degree `m - m'` between smoothings without boundary
points, placed beside the identity of `O`, is of degree `0` between the smoothings shifted by
`m` and by `m'`. -/
theorem beside_homMk_mem_shiftedHom (C : DottedCobordism Q Q') {m m' : ℤ}
    (h : C.deg = m - m') :
    beside R O (Cob3Dotl.homMk R C) ∈ Cob3Dotl.shiftedHom R
      ⟨Cob3Dotl.of R (O.holeDiagram.smoothing fun _ => Q), m⟩
      ⟨Cob3Dotl.of R (O.holeDiagram.smoothing fun _ => Q'), m'⟩ := by
  have h1 := Cob3Dotl.homMk_mem_homogeneous (R := R) (O.holeDiagram.dotMap fun _ => C)
  rw [O.holeDiagram.deg_dotMap O.holeDiagram_isDrawable, Fin.sum_univ_one, h] at h1
  rw [beside_homMk]
  exact h1

end Cob3Dotl

namespace ShiftedDotted

variable (R : Type) [CommRing R] {A : Type*} [AddCommGroup A]
  (τ : Preadditive.Trace (ShiftedDotted R k) A)

/-- A trace on the dotted cobordisms of degree `0` takes the same value on the identities of
two smoothings with the same arcs and equally many loops, shifted alike: they are isomorphic. -/
theorem trace_id_eq_of_card_eq {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop) (m : ℤ) :
    τ.toFun (of R O' m) (𝟙 _) = τ.toFun (of R O m) (𝟙 _) := by
  have e := isoOfIso R (Smoothing.Iso.ofCard (fun q => congrFun hp q) hc) (rfl : m = m)
  rw [← e.hom_inv_id, τ.comp_comm, e.inv_hom_id]

/-- **Delooping.**  A smoothing `O'` with the arcs of `O` and one loop more, shifted by `m`, is the
direct sum of `O` shifted by `m + 1` and of `O` shifted by `m - 1` in the dotted cobordisms of
degree `0`: the disk bounded by the loop, with a dot and without, gives the projections, the disk
without a dot and with one the inclusions. -/
theorem exists_deloop {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop + 1) (m : ℤ) :
    ∃ (p₁ : of R O' m ⟶ of R O (m + 1)) (i₁ : of R O (m + 1) ⟶ of R O' m)
      (p₂ : of R O' m ⟶ of R O (m - 1)) (i₂ : of R O (m - 1) ⟶ of R O' m),
      i₁ ≫ p₁ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := by
  let p₁ : of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 1) m ⟶
      of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 0) (m + 1) :=
    homMk R _ (Cob3Dotl.beside_homMk_mem_shiftedHom R O (DottedCobordism.cap 1)
      (DottedCobordism.deg_cap_one.trans (by ring)))
  let i₁ : of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 0) (m + 1) ⟶
      of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 1) m :=
    homMk R _ (Cob3Dotl.beside_homMk_mem_shiftedHom R O (DottedCobordism.cup 0)
      (DottedCobordism.deg_cup_zero.trans (by ring)))
  let p₂ : of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 1) m ⟶
      of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 0) (m - 1) :=
    homMk R _ (Cob3Dotl.beside_homMk_mem_shiftedHom R O (DottedCobordism.cap 0)
      (DottedCobordism.deg_cap_zero.trans (by ring)))
  let i₂ : of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 0) (m - 1) ⟶
      of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 1) m :=
    homMk R _ (Cob3Dotl.beside_homMk_mem_shiftedHom R O (DottedCobordism.cup 1)
      (DottedCobordism.deg_cup_one.trans (by ring)))
  have e₁ : i₁ ≫ p₁ = 𝟙 _ := (forget R k).map_injective
    ((Cob3Dotl.beside_comp R O _ _).symm.trans
      ((congrArg (Cob3Dotl.beside R O) (Cob3Dotl.homMk_cup_zero_comp_homMk_cap_one R)).trans
        (Cob3Dotl.beside_id R O _)))
  have e₂ : i₂ ≫ p₂ = 𝟙 _ := (forget R k).map_injective
    ((Cob3Dotl.beside_comp R O _ _).symm.trans
      ((congrArg (Cob3Dotl.beside R O) (Cob3Dotl.homMk_cup_one_comp_homMk_cap_zero R)).trans
        (Cob3Dotl.beside_id R O _)))
  have e : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := (forget R k).map_injective
    ((congrArg₂ (· + ·) (Cob3Dotl.beside_comp R O _ _).symm
        (Cob3Dotl.beside_comp R O _ _).symm).trans
      ((Cob3Dotl.beside_add R O _ _).symm.trans
        ((congrArg (Cob3Dotl.beside R O) (Cob3Dotl.homMk_cap_comp_homMk_cup_add R)).trans
          (Cob3Dotl.beside_id R O _))))
  let a (n : ℤ) : of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 0) n ≅ of R O n :=
    isoOfIso R (Smoothing.Iso.ofCard (O.holeDiagram_smoothing_pair _)
      ((O.card_loop_holeDiagram_smoothing _).trans
        (congrArg (Fintype.card O.Loop + ·) (Fintype.card_fin 0)))) rfl
  let b : of R O' m ≅ of R (O.holeDiagram.smoothing fun _ => Smoothing.circles 1) m :=
    isoOfIso R (Smoothing.Iso.ofCard
      (fun q => (congrFun hp q).trans (O.holeDiagram_smoothing_pair (Smoothing.circles 1) q).symm)
      (hc.trans ((O.card_loop_holeDiagram_smoothing _).trans
        (congrArg (Fintype.card O.Loop + ·) (Fintype.card_fin 1))).symm)) rfl
  refine ⟨b.hom ≫ p₁ ≫ (a _).hom, (a _).inv ≫ i₁ ≫ b.inv, b.hom ≫ p₂ ≫ (a _).hom,
    (a _).inv ≫ i₂ ≫ b.inv, ?_, ?_, ?_⟩
  · simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% e₁, Iso.inv_hom_id]
  · simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% e₂, Iso.inv_hom_id]
  · simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Preadditive.comp_add, ← Category.assoc p₁, ← Category.assoc p₂, ← Preadditive.add_comp,
      e, Category.id_comp, Iso.hom_inv_id]

/-- A trace on the dotted cobordisms of degree `0` takes on the identity of a smoothing `O'`
with the arcs of `O` and one loop more, shifted by `m`, the sum of its values on the identities
of `O` shifted by `m + 1` and by `m - 1`: a loop counts `q + q⁻¹`. -/
theorem trace_id_eq_add_of_card_eq_succ {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop + 1) (m : ℤ) :
    τ.toFun (of R O' m) (𝟙 _) =
      τ.toFun (of R O (m + 1)) (𝟙 _) + τ.toFun (of R O (m - 1)) (𝟙 _) := by
  obtain ⟨p₁, i₁, p₂, i₂, e₁, e₂, e⟩ := exists_deloop R hp hc m
  rw [← e, map_add, τ.comp_comm p₁ i₁, τ.comp_comm p₂ i₂, e₁, e₂]

end ShiftedDotted

namespace SkeinModule

open LaurentPolynomial

variable (R : Type) [CommRing R] {A : Type*} [AddCommGroup A]
  (τ : Preadditive.Trace (ShiftedDotted R k) A)

/-- The additive map on the Laurent polynomials that sends `q ^ m` to the value of the trace `τ`
on the identity of the smoothing `O` shifted by `m`. -/
noncomputable def traceCoeff (O : Smoothing k) : ℤ[T;T⁻¹] →+ A :=
  (Finsupp.liftAddHom fun m : ℤ =>
    (smulAddHom ℤ A).flip (τ.toFun (ShiftedDotted.of R O m) (𝟙 _))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- The value of `traceCoeff` at a monomial. -/
theorem traceCoeff_single (O : Smoothing k) (m a : ℤ) :
    traceCoeff R τ O (AddMonoidAlgebra.single m a) =
      a • τ.toFun (ShiftedDotted.of R O m) (𝟙 _) :=
  Finsupp.liftAddHom_apply_single _ m a

/-- Smoothings with the same arcs and equally many loops give the same map. -/
theorem traceCoeff_eq_of_card_eq {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop) :
    traceCoeff R τ O' = traceCoeff R τ O :=
  AddMonoidAlgebra.addMonoidHom_ext fun m a => by
    rw [traceCoeff_single, traceCoeff_single, ShiftedDotted.trace_id_eq_of_card_eq R τ hp hc]

/-- A further loop multiplies by `q + q⁻¹`. -/
theorem traceCoeff_eq_of_card_eq_succ {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop + 1) (p : ℤ[T;T⁻¹]) :
    traceCoeff R τ O' p = traceCoeff R τ O (p * (T 1 + T (-1))) := by
  have h : traceCoeff R τ O' =
      (traceCoeff R τ O).comp (AddMonoidHom.mulRight (T 1 + T (-1) : ℤ[T;T⁻¹])) :=
    AddMonoidAlgebra.addMonoidHom_ext fun m a => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, mul_add, T, T,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one,
        map_add, traceCoeff_single, traceCoeff_single, traceCoeff_single, ← smul_add,
        ← sub_eq_add_neg, ShiftedDotted.trace_id_eq_add_of_card_eq_succ R τ hp hc]
  rw [h]
  rfl

/-- The additive map on the formal combinations of smoothings that sends `q ^ m` times a
smoothing `O` to the value of the trace `τ` on the identity of `O` shifted by `m`. -/
noncomputable def traceSum : (Smoothing k →₀ ℤ[T;T⁻¹]) →+ A :=
  Finsupp.liftAddHom (traceCoeff R τ)

/-- The value of `traceSum` at a multiple of a smoothing with a coefficient. -/
theorem traceSum_smul_single (p c : ℤ[T;T⁻¹]) (O : Smoothing k) :
    traceSum R τ (p • Finsupp.single O c) = traceCoeff R τ O (p * c) := by
  rw [Finsupp.smul_single, smul_eq_mul]
  exact Finsupp.liftAddHom_apply_single _ O _

/-- The map `traceSum` vanishes on the relations of the skein module. -/
theorem traceSum_eq_zero_of_mem {x : Smoothing k →₀ ℤ[T;T⁻¹]} (hx : x ∈ skeinRelations k) :
    traceSum R τ x = 0 := by
  have key : ∀ p : ℤ[T;T⁻¹], traceSum R τ (p • x) = 0 := by
    refine Submodule.span_induction
      (p := fun x _ => ∀ p : ℤ[T;T⁻¹], traceSum R τ (p • x) = 0) ?_ ?_ ?_ ?_ hx
    · rintro x ⟨O, O', hp, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩ p
      · rw [smul_sub, map_sub, traceSum_smul_single, traceSum_smul_single,
          traceCoeff_eq_of_card_eq R τ hp hc, sub_self]
      · rw [smul_sub, map_sub, traceSum_smul_single, traceSum_smul_single, mul_one,
          traceCoeff_eq_of_card_eq_succ R τ hp hc, sub_self]
    · intro p
      rw [smul_zero, map_zero]
    · intro x y _ _ hx hy p
      rw [smul_add, map_add, hx p, hy p, add_zero]
    · intro a x _ hx p
      rw [smul_smul]
      exact hx (p * a)
  have h := key 1
  rwa [one_smul] at h

end SkeinModule

/-- **The map from the skein module to the values of a trace.**  For every trace `τ` on the
dotted cobordisms of degree `0` between shifted smoothings there is an additive map from the
skein module that sends `q ^ m` times the class of a smoothing `O` to the value of `τ` on the
identity of `O` shifted by `m`: a loop counts `q + q⁻¹` by delooping. -/
theorem SkeinModule.exists_addMonoidHom_trace_id (R : Type) [CommRing R] (k : ℕ) (A : Type*)
    [AddCommGroup A] (τ : Preadditive.Trace (ShiftedDotted R k) A) :
    ∃ σ : SkeinModule k →+ A, ∀ (O : Smoothing k) (m : ℤ),
      σ ((LaurentPolynomial.T m : LaurentPolynomial ℤ) • SkeinModule.mk O) =
        τ.toFun (ShiftedDotted.of R O m) (𝟙 _) := by
  refine ⟨QuotientAddGroup.lift (skeinRelations k).toAddSubgroup (SkeinModule.traceSum R τ)
    fun x hx => AddMonoidHom.mem_ker.2 (SkeinModule.traceSum_eq_zero_of_mem R τ hx), fun O m => ?_⟩
  change SkeinModule.traceSum R τ
    ((LaurentPolynomial.T m : LaurentPolynomial ℤ) • Finsupp.single O 1) = _
  rw [SkeinModule.traceSum_smul_single, mul_one, LaurentPolynomial.T,
    SkeinModule.traceCoeff_single, one_smul]

end BarNatan
