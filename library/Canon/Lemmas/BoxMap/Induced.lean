/-
Values of the disjoint box map of a collection of little boxes.
-/
import Canon.BoxMap.Induced

/-!
# Values of disjoint box maps

The disjoint box map `BoxMap.induced s t e` is computed here at every point of the wedge: at
the base point, at a point of a box of `e`, and at a point outside all the open boxes of `e`.

## Main results

* `BoxMap.Wedge.ind`: a property of the points of a wedge holds when it holds for the base
  point and for the points `Wedge.mk x p`.
* `BoxMap.induced_mk_of_mem_Icc`: at a point `p` of the closed box `B_a`, the disjoint box map
  takes the value `Wedge.mk (t a) (rescale (e.lower a, e.upper a) p)`.
* `BoxMap.induced_mk_of_forall_not`: outside the open boxes the value is the base point.
-/

universe u v

namespace BoxMap

variable {k : ℕ} {A : Type*} {X : Type u} {Y : Type v}

/-- The coordinate of a rescaled point, for a point between the corners in that coordinate. -/
theorem coe_rescale_of_mem (b : (Fin k → ℝ) × (Fin k → ℝ)) (p : Fin k → unitInterval) (j : Fin k)
    (hlt : b.1 j < b.2 j) (h₁ : b.1 j ≤ p j) (h₂ : (p j : ℝ) ≤ b.2 j) :
    (rescale b p j : ℝ) = (p j - b.1 j) / (b.2 j - b.1 j) := by
  have hpos : 0 < b.2 j - b.1 j := sub_pos.2 hlt
  have h0 : 0 ≤ ((p j : ℝ) - b.1 j) / (b.2 j - b.1 j) := div_nonneg (sub_nonneg.2 h₁) hpos.le
  have h1 : ((p j : ℝ) - b.1 j) / (b.2 j - b.1 j) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  rw [rescale, Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩]

/-- Every point of a wedge is the base point or a point of a box. -/
theorem Wedge.ind {P : Wedge X k → Prop} (hbase : P Wedge.base) (hmk : ∀ x p, P (Wedge.mk x p))
    (z : Wedge X k) : P z := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | ⟨⟩
    · exact hmk x p
    · exact hbase

/-- In dimension zero every box is the one point of `ℝ^0`, so a collection of little boxes
exists only for an injective map. -/
theorem Config.injective_of_zero {s : A → X} (e : Config 0 s) : Function.Injective s := by
  intro a b hab
  by_contra hne
  have hmem : ∀ c, (fun _ : Fin 0 => (0 : ℝ)) ∈ Set.Icc (e.lower c) (e.upper c) := fun c =>
    ⟨fun j => j.elim0, fun j => j.elim0⟩
  exact Set.disjoint_left.1 (e.disjoint a b hne hab) (hmem a) (hmem b)

variable [Finite A] (s : A → X) (t : A → Y) (e : Config k s)

/-- The disjoint box map preserves the base point. -/
theorem induced_base : induced s t e Wedge.base = Wedge.base :=
  rfl

/-- The value of the disjoint box map at a point of the open box `B_a`. -/
theorem induced_mk_of_mem (a : A) (p : Fin k → unitInterval)
    (hp : ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j) :
    induced s t e (Wedge.mk (s a) p) =
      Wedge.mk (t a) (rescale (e.lower a, e.upper a) p) :=
  inducedAux_inl_of_mem s t e a p hp

/-- The disjoint box map sends a point outside all the open boxes to the base point. -/
theorem induced_mk_of_forall_not (x : X) (p : Fin k → unitInterval)
    (h : ∀ a, s a = x → ¬ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j) :
    induced s t e (Wedge.mk x p) = Wedge.base :=
  inducedAux_inl_of_forall_not s t e x p h

/-- The value of the disjoint box map at a point of the closed box `B_a`: the formula for the
open box also holds on the sides of the box, where both members are the base point. -/
theorem induced_mk_of_mem_Icc (a : A) (p : Fin k → unitInterval)
    (hp : ∀ j, e.lower a j ≤ p j ∧ (p j : ℝ) ≤ e.upper a j) :
    induced s t e (Wedge.mk (s a) p) =
      Wedge.mk (t a) (rescale (e.lower a, e.upper a) p) :=
  inducedAux_inl_of_mem_Icc s t e a p hp

/-- The disjoint box map sends the box `B_a` onto the sphere of `t a`. -/
theorem exists_induced_eq_mk (a : A) (p : Fin k → unitInterval) :
    ∃ q : Fin k → unitInterval, induced s t e (Wedge.mk (s a) q) = Wedge.mk (t a) p := by
  have hsub := (Set.Icc_subset_Icc_iff (fun i => (e.lower_lt_upper a i).le)).1 (e.subset_unit a)
  have hq : ∀ j, e.lower a j ≤ e.lower a j + p j * (e.upper a j - e.lower a j) ∧
      e.lower a j + p j * (e.upper a j - e.lower a j) ≤ e.upper a j := fun j => by
    have hw := sub_pos.2 (e.lower_lt_upper a j)
    have h0 := mul_nonneg (p j).2.1 hw.le
    have h1 := mul_le_mul_of_nonneg_right (p j).2.2 hw.le
    constructor <;> linarith
  refine ⟨fun j => ⟨e.lower a j + p j * (e.upper a j - e.lower a j),
    (hsub.1 j).trans (hq j).1, (hq j).2.trans (hsub.2 j)⟩, ?_⟩
  rw [induced_mk_of_mem_Icc s t e a _ hq]
  refine congrArg (Wedge.mk (t a)) (funext fun j => Subtype.ext ?_)
  rw [coe_rescale_of_mem _ _ j (e.lower_lt_upper a j) (hq j).1 (hq j).2]
  have hw := (sub_pos.2 (e.lower_lt_upper a j)).ne'
  change (e.lower a j + p j * (e.upper a j - e.lower a j) - e.lower a j) /
    (e.upper a j - e.lower a j) = p j
  field_simp
  ring

end BoxMap
