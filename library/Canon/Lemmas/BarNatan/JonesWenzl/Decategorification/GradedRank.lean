/-
The graded rank of the closure of a shifted smoothing, as a trace.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.ClosingCircles
import Canon.Lemmas.BarNatan.DottedRepresentable
import Canon.Lemmas.BarNatan.DottedDisksDegree
import Canon.Lemmas.BarNatan.DottedDegreePart
import Canon.Lemmas.BarNatan.TraceEuler
import Canon.BarNatan.ElementaryCobordism
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.LaurentSeries

/-!
# Graded ranks of closures

For a collection of circles `O` shifted by `m`, the morphisms of degree `0` from the empty
collection shifted by `j` to `O{m}` form a free module with basis the states of `O` of degree
`j - m`. So, over all `j`, their ranks are the coefficients of `q ^ m (q + q⁻¹) ^ c`, with `c`
the number of circles. Composed with the closing by a pairing `Q`, the trace of postcomposition
is a trace on the shifted smoothings with `k` boundary points, with these ranks as its
dimensions.

## Main definitions and results

* `BarNatan.ShiftedDotted.closedHomBasis`: the basis.
* `BarNatan.ShiftedDotted.closingTrace`, `BarNatan.ShiftedDotted.closingTrace_comm`: the trace.
* `BarNatan.ShiftedDotted.closingTrace_id`: its dimensions are the coefficients of
  `q ^ m (q + q⁻¹) ^ c`.
-/

open CategoryTheory HahnSeries

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The coefficient of `q ^ e` in `(q + q⁻¹) ^ c` counts the sets of circles `T`, among `c`
circles, with `c - 2|T| = e`. -/
theorem coeff_loop_pow (L : Type) [Fintype L] [DecidableEq L] (e : ℤ) :
    ((single (1 : ℤ) (1 : R) + single (-1) 1) ^ Fintype.card L).coeff e =
      ((Finset.univ.filter fun T : Finset L =>
        (Fintype.card L : ℤ) - 2 * T.card = e).card : R) := by
  rw [← Fintype.sum_pow_mul_eq_add_pow L (single (1 : ℤ) (1 : R)) (single (-1) 1),
    HahnSeries.coeff_sum, Finset.natCast_card_filter]
  · rw [← Fintype.sum_bijective compl compl_involutive.bijective _ _ fun T => rfl]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hT := Finset.card_le_univ T
    rw [single_pow, single_pow, single_mul_single, one_pow, one_pow, one_mul,
      HahnSeries.coeff_single, Finset.card_compl, Nat.sub_sub_self hT]
    have hs : (Fintype.card L - T.card) • (1 : ℤ) + T.card • (-1 : ℤ) =
        (Fintype.card L : ℤ) - 2 * T.card := by
      simp only [nsmul_eq_mul, mul_one, mul_neg]
      omega
    rw [hs]
    by_cases h : e = (Fintype.card L : ℤ) - 2 * T.card
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- The states of a collection of circles in a degree. -/
abbrev Smoothing.StatesOfDegree (O : Smoothing 0) (d : ℤ) : Type :=
  {T : Finset O.Loop // O.stateDegree T = d}

namespace Cob3Dotl

/-- The morphisms of degree `d` from the empty collection to a collection of circles are the
combinations of the dotted disks of the states of degree `d`. -/
theorem homogeneous_eq_span_dotDisks (O₀ O : Smoothing 0) [IsEmpty O₀.Loop] (d : ℤ) :
    Cob3Dotl.homogeneous R O₀ O d = Submodule.span R (Set.range fun T : O.StatesOfDegree d =>
      Cob3Dotl.homMk R (DottedCobordism.dotDisks O₀ O T.1)) := by
  refine le_antisymm (fun f hf => ?_) (Submodule.span_le.2 ?_)
  · rw [homogeneous_eq_homDeg] at hf
    rw [← degPart_of_mem R hf, ← (dottedDisksBasis R O₀ O).sum_repr f, map_sum]
    refine Submodule.sum_mem _ fun T _ => ?_
    rw [LinearMap.map_smul, dottedDisksBasis_apply]
    refine Submodule.smul_mem _ _ ?_
    have hdeg : (DottedCobordism.dotDisks O₀ O T).degree = O.stateDegree T :=
      (DottedCobordism.deg_eq_degree _).symm.trans (DottedCobordism.deg_dotDisks T)
    by_cases h : O.stateDegree T = d
    · rw [degPart_of_mem R (by rw [← h, ← hdeg]; exact homMk_mem_homDeg R _)]
      exact Submodule.subset_span ⟨⟨T, h⟩, rfl⟩
    · rw [degPart_of_mem_of_ne R (homMk_mem_homDeg R _) (hdeg ▸ h)]
      exact zero_mem _
  · rintro _ ⟨⟨T, hT⟩, rfl⟩
    exact (DottedCobordism.deg_dotDisks (O₀ := O₀) T).trans hT ▸ homMk_mem_homogeneous _

/-- The dotted disks of the states of degree `d` form a basis of the morphisms of degree `d`. -/
noncomputable def homogeneousBasis (O₀ O : Smoothing 0) [IsEmpty O₀.Loop] (d : ℤ) :
    Module.Basis (O.StatesOfDegree d) R (Cob3Dotl.homogeneous R O₀ O d) :=
  (Module.Basis.span ((dottedDisksBasis R O₀ O).linearIndependent.comp
    (fun T : O.StatesOfDegree d => T.1) Subtype.val_injective)).map
      (LinearEquiv.ofEq _ _ (by
        rw [homogeneous_eq_span_dotDisks]
        simp only [Function.comp_def, dottedDisksBasis_apply]))

end Cob3Dotl

namespace ShiftedDotted

/-- The empty collection of circles, shifted by `j`. -/
noncomputable abbrev emptyShifted (j : ℤ) : ShiftedDotted R 0 :=
  ShiftedDotted.of R (Smoothing.circles 0) j

/-- The empty collection of circles has no loop. -/
instance : IsEmpty (Smoothing.circles 0).Loop := inferInstanceAs (IsEmpty (Fin 0))

/-- The morphisms of degree `0` between shifted smoothings as morphisms of `Cob³•/l`,
linearly. -/
noncomputable def homLinearEquiv {k : ℕ} (X Y : ShiftedDotted R k) :
    (X ⟶ Y) ≃ₗ[R] Cob3Dotl.shiftedHom R X.obj Y.obj where
  __ := homEquiv R X Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The basis of the morphisms of degree `0` from a shifted empty collection of circles to a
shifted collection of circles: the dotted disks of the states of the right degree. -/
noncomputable def closedHomBasis (j : ℤ) (Y : ShiftedDotted R 0) :
    Module.Basis ((Cob3Dotl.smoothing R Y.obj.obj).StatesOfDegree (j - Y.obj.shift)) R
      (emptyShifted R j ⟶ Y) :=
  (Cob3Dotl.homogeneousBasis R (Smoothing.circles 0) (Cob3Dotl.smoothing R Y.obj.obj)
    (j - Y.obj.shift)).map (homLinearEquiv R (emptyShifted R j) Y).symm

/-- The morphisms out of a shifted empty collection of circles form a free module. -/
instance (j : ℤ) (Y : ShiftedDotted R 0) : Module.Free R (emptyShifted R j ⟶ Y) :=
  Module.Free.of_basis (closedHomBasis R j Y)

/-- The morphisms out of a shifted empty collection of circles form a finite module. -/
instance (j : ℤ) (Y : ShiftedDotted R 0) : Module.Finite R (emptyShifted R j ⟶ Y) :=
  Module.Finite.of_basis (closedHomBasis R j Y)

variable {k : ℕ}

/-- The trace of an endomorphism of a shifted smoothing in the degree `j` of the closure by `Q`:
the trace of postcomposition with its closure on the morphisms from the shifted empty collection. -/
noncomputable def closingTrace (Q : Smoothing k) (j : ℤ) (X : ShiftedDotted R k) :
    (X ⟶ X) →+ R where
  toFun f := LinearMap.trace R _ (Linear.rightComp R (emptyShifted R j) ((closeFunctor R Q).map f))
  map_zero' := by
    rw [Functor.map_zero, show Linear.rightComp R (emptyShifted R j)
      (0 : (closeFunctor R Q).obj X ⟶ (closeFunctor R Q).obj X) = 0 from
        LinearMap.ext fun g => (Limits.comp_zero (f := g)), map_zero]
  map_add' f g := by
    rw [Functor.map_add, show Linear.rightComp R (emptyShifted R j)
      ((closeFunctor R Q).map f + (closeFunctor R Q).map g) =
        Linear.rightComp R (emptyShifted R j) ((closeFunctor R Q).map f) +
          Linear.rightComp R (emptyShifted R j) ((closeFunctor R Q).map g) from
        LinearMap.ext fun u => Preadditive.comp_add _ _ _ u _ _, map_add]

/-- The closing trace is a trace. -/
theorem closingTrace_comm (Q : Smoothing k) (j : ℤ) {X Y : ShiftedDotted R k} (f : X ⟶ Y)
    (g : Y ⟶ X) :
    closingTrace R Q j X (f ≫ g) = closingTrace R Q j Y (g ≫ f) := by
  show LinearMap.trace R _ (Linear.rightComp R _ _) = LinearMap.trace R _ (Linear.rightComp R _ _)
  have key : ∀ {A B C : ShiftedDotted R 0} (u : A ⟶ B) (v : B ⟶ C),
      Linear.rightComp R (emptyShifted R j) (u ≫ v) =
        Linear.rightComp R (emptyShifted R j) v ∘ₗ Linear.rightComp R (emptyShifted R j) u :=
    fun u v => LinearMap.ext fun w => (Category.assoc w u v).symm
  rw [Functor.map_comp, Functor.map_comp, key, key]
  exact LinearMap.trace_comp_comm' _ _

/-- The dimension of a shifted smoothing for the closing trace is the coefficient of `q ^ j` in
`q ^ m (q + q⁻¹) ^ c`, with `c` the number of circles of the closure. -/
theorem closingTrace_id [Nontrivial R] (Q O : Smoothing k) (j m : ℤ) :
    closingTrace R Q j (of R O m) (𝟙 _) =
      ((single (1 : ℤ) (1 : R) + single (-1) 1) ^
        (Fintype.card Q.Loop + (Fintype.card O.Loop + Q.closingCircles O))).coeff (j - m) := by
  have hid : Linear.rightComp R (emptyShifted R j) ((closeFunctor R Q).map (𝟙 (of R O m))) =
      LinearMap.id := by
    rw [CategoryTheory.Functor.map_id]
    exact LinearMap.ext fun w => Category.comp_id w
  show LinearMap.trace R _ _ = _
  rw [hid]
  show LinearMap.trace R _ 1 = _
  rw [LinearMap.trace_one, Module.finrank_eq_card_basis (closedHomBasis R j _),
    ← Smoothing.card_closing_loop, coeff_loop_pow]
  congr 1
  rw [Fintype.card_subtype]
  show (Finset.univ.filter fun T : Finset (Q.closing.smoothing fun _ => O).Loop =>
    (Q.closing.smoothing fun _ => O).stateDegree T = j - ∑ _i : Fin 1, m).card = _
  simp [Smoothing.stateDegree]

/-- The closing trace vanishes on a shifted smoothing whose shift puts the degree out of
reach. -/
theorem closingTrace_eq_zero (Q O : Smoothing k) {j m : ℤ}
    (h : j + (Fintype.card Q.Loop + Fintype.card O.Loop + (k / 2 : ℕ) : ℕ) < m ∨
      m + (Fintype.card Q.Loop + Fintype.card O.Loop + (k / 2 : ℕ) : ℕ) < j) :
    closingTrace R Q j (of R O m) = 0 := by
  have : IsEmpty ((Cob3Dotl.smoothing R ((closeFunctor R Q).obj (of R O m)).obj.obj).StatesOfDegree
      (j - ((closeFunctor R Q).obj (of R O m)).obj.shift)) := by
    refine ⟨fun T => ?_⟩
    have h1 : (Q.closing.smoothing fun _ => O).stateDegree T.1 = j - ∑ _i : Fin 1, m := T.2
    let T' : Finset (Q.closing.smoothing fun _ => O).Loop := T.1
    have h1' : (Fintype.card (Q.closing.smoothing fun _ => O).Loop : ℤ) - 2 * (T'.card : ℤ) =
        j - ∑ _i : Fin 1, m := h1
    have h2 := Finset.card_le_univ T'
    have h3 := Q.card_closing_loop O
    have h4 := Q.two_mul_closingCircles_le O
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at h1'
    omega
  have : Subsingleton (emptyShifted R j ⟶ (closeFunctor R Q).obj (of R O m)) :=
    (closedHomBasis R j _).repr.toEquiv.subsingleton
  ext f
  show LinearMap.trace R _ _ = 0
  rw [Subsingleton.elim (Linear.rightComp R (emptyShifted R j) ((closeFunctor R Q).map f)) 0,
    map_zero]

end ShiftedDotted

end BarNatan
