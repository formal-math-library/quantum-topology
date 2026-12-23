/-
The coordinates of the torus, carried over to a flat manifold.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Basic

/-!
# The coordinates of the torus on a flat manifold

A flattening of the manifold `W` over the torus carries the coordinates of the torus to a map from
`ℝ³ × ℝ²` to the plane.  It is the projection away from a ball of `ℝ³`, it is at bounded distance
from the projection everywhere, and over the strip in which `W` is a product it is a trivial bundle.

## Main definitions

* `KirbySiebenmann.torusProjection h`: the coordinates of the torus, read in the flat space.
* `KirbySiebenmann.stripHomeomorph`: the product structure over the strip.

## Main results

* `KirbySiebenmann.IsFlattening.exists_torusProjection_eq`: it is the projection far out.
* `KirbySiebenmann.IsFlattening.exists_norm_torusProjection_sub_le`: it is at bounded distance from
  the projection.
-/

open Set PLBlob PLTopology

noncomputable section

namespace KirbySiebenmann

/-- The flat space as the product of the directions of the disc and of two directions of the torus,
in which the height `1 / 2` becomes zero. -/
def discCoordinates : (Fin 3 → ℝ) × ℝ × ℝ ≃ₜ (Fin 5 → ℝ) where
  toFun x := ![x.1 0, x.1 1, x.2.1, x.2.2 + 1 / 2, x.1 2]
  invFun y := (![y 0, y 1, y 4], y 2, y 3 - 1 / 2)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (by simp))
    fin_cases i <;> rfl
  right_inv y := funext fun i => by fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine .prodMk (continuous_pi fun i => ?_) (by fun_prop)
    fin_cases i <;> simp <;> fun_prop

theorem isPLOn_discCoordinates : IsPLOn discCoordinates univ := by
  refine isPLOn_pi fun i => ?_
  have h (j : Fin 3) : IsPLOn (fun x : (Fin 3 → ℝ) × ℝ × ℝ => x.1 j) univ :=
    isPLOn_of_isLinearMap (LinearMap.proj j ∘ₗ LinearMap.fst ℝ (Fin 3 → ℝ) (ℝ × ℝ)).isLinear _
  have h1 : IsPLOn (fun x : (Fin 3 → ℝ) × ℝ × ℝ => x.2.1) univ :=
    isPLOn_of_isLinearMap (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ (Fin 3 → ℝ) (ℝ × ℝ)).isLinear _
  have h2 : IsPLOn (fun x : (Fin 3 → ℝ) × ℝ × ℝ => x.2.2) univ :=
    isPLOn_of_isLinearMap (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ (Fin 3 → ℝ) (ℝ × ℝ)).isLinear _
  fin_cases i
  exacts [h 0, h 1, h1, h2.add (isPLOn_const _ _), h 2]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set ((Fin 5 → ℝ) × V)}
  (h : PLHomeo W (univ : Set (Fin 5 → ℝ)))

/-- The point of the manifold over a point of the flat space. -/
def preimagePoint (x : (Fin 3 → ℝ) × ℝ × ℝ) : W := h.symm ⟨discCoordinates x, trivial⟩

theorem apply_preimagePoint (x : (Fin 3 → ℝ) × ℝ × ℝ) :
    (h (preimagePoint h x)).1 = discCoordinates x :=
  congrArg Subtype.val (h.apply_symm_apply _)

theorem preimagePoint_symm_apply (w : W) : preimagePoint h (discCoordinates.symm (h w).1) = w :=
  (congrArg h.symm (Subtype.ext (discCoordinates.apply_symm_apply _))).trans
    (h.symm_apply_apply w)

theorem continuous_preimagePoint : Continuous (preimagePoint h) :=
  h.symm.isPL.continuous.comp (discCoordinates.continuous.subtype_mk _)

/-- The coordinates of the torus, read in the flat space. -/
def torusProjection (x : (Fin 3 → ℝ) × ℝ × ℝ) : ℝ × ℝ :=
  (discCoordinates.symm (preimagePoint h x).1.1).2

theorem continuous_torusProjection : Continuous (torusProjection h) :=
  (discCoordinates.symm.continuous.comp (continuous_fst.comp
    (continuous_subtype_val.comp (continuous_preimagePoint h)))).snd

theorem isAffineSelectionAt_torusProjection (x : (Fin 3 → ℝ) × ℝ × ℝ) :
    PL.IsAffineSelectionAt id (torusProjection h) x := by
  obtain ⟨A, hA⟩ := isPLOn_discCoordinates.2
  have h1 : PL.IsAffineSelectionAt id discCoordinates x := ⟨univ, Filter.univ_mem, A, hA⟩
  have h2 := ((isPL_iff.1 h.symm.isPL).2 ⟨discCoordinates x, trivial⟩).comp
    (f' := fun x => (⟨discCoordinates x, trivial⟩ : (univ : Set (Fin 5 → ℝ)))) h1
    (discCoordinates.continuous.subtype_mk _).continuousAt
  let a : (Fin 5 → ℝ) × V →ᵃ[ℝ] ℝ × ℝ :=
    (((LinearMap.proj 2).prod (LinearMap.proj 3)) ∘ₗ LinearMap.fst ℝ (Fin 5 → ℝ) V).toAffineMap -
      AffineMap.const ℝ _ (0, 1 / 2)
  refine (PL.isAffineSelectionAt_of_eventually_eq_affine (ι := id) a
    (.of_forall fun w => ?_)).comp (f' := fun x => (preimagePoint h x).1)
    (g := fun w => (discCoordinates.symm w.1).2) h2
    (continuous_subtype_val.comp (continuous_preimagePoint h)).continuousAt
  exact Prod.ext (sub_zero _).symm rfl

variable {h}

/-- Away from a ball the coordinates of the torus are those of the flat space. -/
theorem IsFlattening.exists_torusProjection_eq (hh : IsFlattening h) : ∃ R : ℝ, ∀ z s, R ≤ ‖z‖ →
    torusProjection h (z, s) = s := by
  obtain ⟨⟨R, hR⟩, C, hC⟩ := hh
  refine ⟨max 1 (R + C), fun z s hz => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, R + C ≤ |z j| := by
    by_contra! H
    exact hz.not_gt ((pi_norm_lt_iff (by positivity)).2 fun j => (H j).trans_le (le_max_right _ _))
  have hw (i : Fin 5) (hi : discCoordinates (z, s) i = z j) :
      R ≤ |(preimagePoint h (z, s)).1.1 i| := by
    have h1 := (norm_le_pi_norm _ i).trans (hC (preimagePoint h (z, s)))
    rw [apply_preimagePoint h, Pi.sub_apply, hi, Real.norm_eq_abs] at h1
    linarith [abs_sub_abs_le_abs_sub (z j) ((preimagePoint h (z, s)).1.1 i)]
  have e : (preimagePoint h (z, s)).1.1 = discCoordinates (z, s) := by
    rw [← apply_preimagePoint h, hR]
    fin_cases j
    exacts [.inl (hw 0 rfl), .inr (.inl (hw 1 rfl)), .inr (.inr (hw 4 rfl))]
  rw [torusProjection, e, Homeomorph.symm_apply_apply]

/-- The coordinates of the torus are at bounded distance from those of the flat space. -/
theorem IsFlattening.exists_norm_torusProjection_sub_le (hh : IsFlattening h) : ∃ C : ℝ, ∀ z s,
    ‖torusProjection h (z, s) - s‖ ≤ C := by
  obtain ⟨-, C, hC⟩ := hh
  refine ⟨C, fun z s => ?_⟩
  have h1 := hC (preimagePoint h (z, s))
  rw [apply_preimagePoint h, norm_sub_rev] at h1
  refine norm_prod_le_iff.2 ⟨(norm_le_pi_norm _ 2).trans h1,
    le_trans (le_of_eq (congrArg norm ?_)) ((norm_le_pi_norm _ 3).trans h1)⟩
  show (preimagePoint h (z, s)).1.1 3 - 1 / 2 - s.2 =
    (preimagePoint h (z, s)).1.1 3 - (s.2 + 1 / 2)
  ring

section Strip

variable {P : Set ((Fin 3 → ℝ) × V)} {Q : Type*} [TopologicalSpace Q] (e : P ≃ₜ Q)
  (hPW : ∀ x v, |x 3 - 1 / 2| < 1 / 10 → ((x, v) ∈ W ↔ (![x 0, x 1, x 4], v) ∈ P))

/-- The point of the manifold given by a point of the fibre and a point of the strip. -/
def stripLift (a : Q × {s : ℝ × ℝ // |s.2| < 1 / 10}) : W :=
  ⟨(discCoordinates ((e.symm a.1).1.1, a.2.1), (e.symm a.1).1.2), by
    refine (hPW _ _ ?_).2 ?_
    · simpa [discCoordinates] using a.2.2
    · exact (congrArg (fun z => (z, (e.symm a.1).1.2) ∈ P)
        (congrArg Prod.fst (discCoordinates.symm_apply_apply _))).mpr (e.symm a.1).2⟩

omit [NormedSpace ℝ V] in
theorem continuous_stripLift : Continuous (stripLift e hPW) := by
  have h1 : Continuous fun a : Q × {s : ℝ × ℝ // |s.2| < 1 / 10} => (e.symm a.1).1 :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_fst)
  exact .subtype_mk ((discCoordinates.continuous.comp
    (h1.fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk h1.snd) _

theorem torusProjection_stripLift (a : Q × {s : ℝ × ℝ // |s.2| < 1 / 10}) :
    torusProjection h (discCoordinates.symm (h (stripLift e hPW a)).1) = a.2.1 := by
  rw [torusProjection, preimagePoint_symm_apply, stripLift, Homeomorph.symm_apply_apply]

variable (h) in
/-- The point of the flat space given by a point of the fibre and a point of the strip. -/
def stripPoint (a : Q × {s : ℝ × ℝ // |s.2| < 1 / 10}) :
    {x // |(torusProjection h x).2| < 1 / 10} :=
  ⟨discCoordinates.symm (h (stripLift e hPW a)).1, by
    rw [torusProjection_stripLift]; exact a.2.2⟩

/-- The point of the fibre and that of the strip which belong to a point of the flat space. -/
def stripCoordinates (x : {x // |(torusProjection h x).2| < 1 / 10}) :
    Q × {s : ℝ × ℝ // |s.2| < 1 / 10} :=
  (e ⟨((discCoordinates.symm (preimagePoint h x).1.1).1, (preimagePoint h x).1.2),
    (hPW _ _ x.2).1 (preimagePoint h x).2⟩, ⟨torusProjection h x, x.2⟩)

theorem stripLift_stripCoordinates (x : {x // |(torusProjection h x).2| < 1 / 10}) :
    stripLift e hPW (stripCoordinates e hPW x) = preimagePoint h x := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [stripLift, stripCoordinates, Homeomorph.symm_apply_apply]
    exact discCoordinates.apply_symm_apply _
  · simp only [stripLift, stripCoordinates, Homeomorph.symm_apply_apply]

theorem stripPoint_stripCoordinates (x : {x // |(torusProjection h x).2| < 1 / 10}) :
    stripPoint h e hPW (stripCoordinates e hPW x) = x :=
  Subtype.ext (by
    show discCoordinates.symm (h (stripLift e hPW (stripCoordinates e hPW x))).1 = x.1
    rw [stripLift_stripCoordinates, apply_preimagePoint, Homeomorph.symm_apply_apply])

theorem stripCoordinates_stripPoint (a : Q × {s : ℝ × ℝ // |s.2| < 1 / 10}) :
    stripCoordinates e hPW (stripPoint h e hPW a) = a := by
  refine Prod.ext ((congrArg e (Subtype.ext ?_)).trans (e.apply_symm_apply a.1))
    (Subtype.ext (torusProjection_stripLift e hPW a))
  simp only [stripPoint, preimagePoint_symm_apply, stripLift, Homeomorph.symm_apply_apply]

theorem continuous_stripCoordinates : Continuous (stripCoordinates (h := h) e hPW) := by
  have h1 : Continuous fun x : {x // |(torusProjection h x).2| < 1 / 10} =>
      (preimagePoint h x.1).1 :=
    continuous_subtype_val.comp ((continuous_preimagePoint h).comp continuous_subtype_val)
  exact (e.continuous.comp (.subtype_mk
    ((discCoordinates.symm.continuous.comp h1.fst).fst.prodMk h1.snd) _)).prodMk
    (.subtype_mk ((continuous_torusProjection h).comp continuous_subtype_val) _)

variable (h) in
/-- The part of the flat space over the strip is the product of the fibre and the strip. -/
def stripHomeomorph :
    Q × {s : ℝ × ℝ // |s.2| < 1 / 10} ≃ₜ {x // |(torusProjection h x).2| < 1 / 10} where
  toFun := stripPoint h e hPW
  invFun := stripCoordinates e hPW
  left_inv := stripCoordinates_stripPoint e hPW
  right_inv := stripPoint_stripCoordinates e hPW
  continuous_toFun := (discCoordinates.symm.continuous.comp (continuous_subtype_val.comp
      (h.isPL.continuous.comp (continuous_stripLift e hPW)))).subtype_mk _
  continuous_invFun := continuous_stripCoordinates e hPW

theorem torusProjection_stripHomeomorph (y : Q) (s : {s : ℝ × ℝ // |s.2| < 1 / 10}) :
    torusProjection h (stripHomeomorph h e hPW (y, s)).1 = s.1 :=
  torusProjection_stripLift e hPW (y, s)

end Strip

end KirbySiebenmann
