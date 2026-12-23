/-
Topology of wedges of spheres made of boxes, and joint continuity of the disjoint box map.
-/
import Canon.Lemmas.BoxMap.Comp
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuity of disjoint box maps

The disjoint box map `BoxMap.induced s t e z` is continuous in the collection of boxes `e`
and the point `z` of the wedge together, for finitely many labels. It is stated here for a
continuous family of collections of boxes with a locally compact space of parameters, which
is what the construction of spatial refinements uses; the wedge itself need not be locally
compact.

The file also describes the points of a wedge `BoxMap.Wedge X k` and its topology: which
points of the boxes are identified, that the wedge is a Hausdorff space, compact when `X` is
finite, and that for `k = 0` it is `X` with one more point.

## Main results

* `BoxMap.continuous_induced`: joint continuity of the disjoint box map.
* `BoxMap.Wedge.mk_eq_base_iff`, `BoxMap.Wedge.mk_eq_mk_iff`: the identifications made in the
  wedge.
* `BoxMap.Wedge.compactSpace`, `BoxMap.Wedge.t2Space`: the wedge is compact for finite `X`,
  and Hausdorff.
* `BoxMap.Wedge.equivOption`: the wedge of zero-dimensional spheres.
-/

universe u v

open Set Topology

namespace BoxMap

variable {k : ℕ} {A : Type*} {X : Type u} {Y : Type v}

variable [Finite A] {K : Type*} [TopologicalSpace K] (s : A → X) (t : A → Y)
  (e : K → Config k s)

/-- Joint continuity of the disjoint box map on one unit box. -/
theorem continuous_induced_mk (he : Continuous e) (x : X) :
    Continuous fun q : K × (Fin k → unitInterval) => induced s t (e q.1) (Wedge.mk x q.2) :=
  continuous_inducedAux_inl s t e he x

/-- **Joint continuity of the disjoint box map.** For a continuous family `e` of collections
of little boxes with finitely many labels, parametrised by a locally compact space, the
disjoint box map is continuous in the parameter and the point of the wedge together. -/
theorem continuous_induced [LocallyCompactSpace K] (he : Continuous e) :
    Continuous fun q : K × Wedge X k => induced s t (e q.1) q.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨q₀, ⟨x, p₀⟩ | u⟩
  · have hemb : IsOpenEmbedding (Prod.map (id : K → K)
        ((Sum.inl : _ → (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1}) ∘ Sigma.mk x)) :=
      IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inl.comp IsOpenEmbedding.sigmaMk)
    exact (hemb.continuousAt_iff (x := (q₀, p₀))).1
      (continuous_induced_mk s t e he x).continuousAt
  · have hemb : IsOpenEmbedding (Prod.map (id : K → K)
        (Sum.inr : PUnit.{u+1} → (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1})) :=
      IsOpenEmbedding.id.prodMap IsOpenEmbedding.inr
    exact (hemb.continuousAt_iff (x := (q₀, u))).1
      (continuous_const (y := (Wedge.base : Wedge Y k))).continuousAt

namespace Wedge

variable {k : ℕ} {X : Type u}

/-- Two points of the disjoint union of the boxes and the added point have the same image in
the wedge iff they are equal or both collapsed. -/
theorem quot_mk_eq_iff (a b : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1}) :
    (Quot.mk _ a : Wedge X k) = Quot.mk _ b ↔ a = b ∨ (Collapsed a ∧ Collapsed b) := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨h₁, h₂⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h₂, h₁⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨h₁, h₂⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨h₃, h₄⟩
        · exact Or.inr ⟨h₁, h₂⟩
        · exact Or.inr ⟨h₁, h₄⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

/-- A point of a box is the base point of the wedge iff one of its coordinates is `0` or
`1`. -/
theorem mk_eq_base_iff (x : X) (p : Fin k → unitInterval) :
    Wedge.mk x p = (Wedge.base : Wedge X k) ↔ ∃ j, p j = 0 ∨ p j = 1 := by
  refine (quot_mk_eq_iff _ _).trans ⟨?_, fun h => Or.inr ⟨h, trivial⟩⟩
  rintro (h | h)
  · exact absurd h Sum.inl_ne_inr
  · exact h.1

/-- Two points of boxes are the same point of the wedge iff they are the same point of the
same box or both lie on the boundaries of their boxes. -/
theorem mk_eq_mk_iff (x y : X) (p q : Fin k → unitInterval) :
    (Wedge.mk x p : Wedge X k) = Wedge.mk y q ↔
      (x = y ∧ p = q) ∨ ((∃ j, p j = 0 ∨ p j = 1) ∧ ∃ j, q j = 0 ∨ q j = 1) := by
  refine (quot_mk_eq_iff _ _).trans (or_congr ?_ Iff.rfl)
  rw [Sum.inl.injEq, Sigma.mk.injEq, heq_iff_eq]

/-- A wedge of finitely many spheres is compact. -/
instance compactSpace [Finite X] : CompactSpace (Wedge X k) :=
  inferInstanceAs (CompactSpace (Quot _))

/-- The wedge of zero-dimensional spheres over `X` is `X` with one more point. -/
def equivOption : Wedge X 0 ≃ Option X where
  toFun := Quot.lift (Sum.elim (fun q => some q.1) fun _ => none) (by
    rintro (⟨x, p⟩ | _) (⟨y, q⟩ | _) ⟨h₁, h₂⟩
    · exact absurd h₁ (by rintro ⟨j, -⟩; exact j.elim0)
    · exact absurd h₁ (by rintro ⟨j, -⟩; exact j.elim0)
    · exact absurd h₂ (by rintro ⟨j, -⟩; exact j.elim0)
    · rfl)
  invFun o := o.elim Wedge.base fun x => Wedge.mk x fun j => j.elim0
  left_inv z := by
    induction z using Quot.ind with
    | mk a =>
      rcases a with ⟨x, p⟩ | _
      · exact congrArg (Wedge.mk x) (funext fun j => j.elim0)
      · rfl
  right_inv o := by
    cases o <;> rfl

/-- A continuous function on the unit box that vanishes exactly on its boundary. -/
noncomputable def bump (p : Fin k → unitInterval) : ℝ :=
  ∏ j, (p j : ℝ) * (1 - (p j : ℝ))

/-- The bump function is nonnegative. -/
theorem bump_nonneg (p : Fin k → unitInterval) : 0 ≤ bump p :=
  Finset.prod_nonneg fun j _ => mul_nonneg (p j).2.1 (sub_nonneg.2 (p j).2.2)

/-- The bump function vanishes exactly on the boundary of the box. -/
theorem bump_eq_zero_iff (p : Fin k → unitInterval) : bump p = 0 ↔ ∃ j, p j = 0 ∨ p j = 1 := by
  unfold bump
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, -, hj⟩
    rcases mul_eq_zero.1 hj with h | h
    · exact ⟨j, Or.inl (Subtype.ext h)⟩
    · exact ⟨j, Or.inr (Subtype.ext (by simpa using (sub_eq_zero.1 h).symm))⟩
  · rintro ⟨j, hj | hj⟩
    · exact ⟨j, Finset.mem_univ _, by rw [hj]; simp⟩
    · exact ⟨j, Finset.mem_univ _, by rw [hj]; simp⟩

/-- The bump function is continuous. -/
theorem continuous_bump : Continuous (bump : (Fin k → unitInterval) → ℝ) := by
  unfold bump
  refine continuous_finsetProd _ fun j _ => ?_
  have hj : Continuous fun p : Fin k → unitInterval => (p j : ℝ) :=
    continuous_subtype_val.comp (continuous_apply j)
  exact hj.mul (continuous_const.sub hj)

/-- The coordinate functions of the wedge before the boundaries are collapsed: at the index
`(x₀, none)` the bump function of the box of `x₀`, and at `(x₀, some i)` the bump function
times the coordinate `i`; zero on the other boxes and at the added point. -/
noncomputable def coordAux (X : Type u) (k : ℕ) (i : X × Option (Fin k)) :
    (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} → ℝ
  | Sum.inl q =>
    open Classical in
    if q.1 = i.1 then bump q.2 * i.2.elim 1 fun j => (q.2 j : ℝ) else 0
  | Sum.inr _ => 0

/-- The coordinate functions vanish on the collapsed points. -/
theorem coordAux_of_collapsed (i : X × Option (Fin k))
    (a : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1}) (ha : Collapsed a) :
    coordAux X k i a = 0 := by
  classical
  rcases a with q | _
  · change (if q.1 = i.1 then bump q.2 * i.2.elim 1 fun j => (q.2 j : ℝ) else 0) = 0
    split_ifs
    · rw [(bump_eq_zero_iff q.2).2 ha, zero_mul]
    · rfl
  · rfl

/-- Real coordinates on the wedge, which together separate its points. -/
noncomputable def coord (X : Type u) (k : ℕ) (z : Wedge X k) (i : X × Option (Fin k)) : ℝ :=
  Quot.lift (coordAux X k i) (fun a b h =>
    (coordAux_of_collapsed i a h.1).trans (coordAux_of_collapsed i b h.2).symm) z

/-- The coordinates of the base point vanish. -/
theorem coord_base (i : X × Option (Fin k)) : coord X k Wedge.base i = 0 :=
  rfl

/-- The coordinates of a point of a box. -/
theorem coord_mk (x : X) (p : Fin k → unitInterval) (i : X × Option (Fin k)) :
    coord X k (Wedge.mk x p) i =
      open Classical in if x = i.1 then bump p * i.2.elim 1 fun j => (p j : ℝ) else 0 :=
  rfl

/-- The coordinates are continuous. -/
theorem continuous_coord : Continuous (coord X k) := by
  refine continuous_pi fun i => continuous_quot_lift _ ?_
  refine continuous_sum_dom.2 ⟨continuous_sigma fun x => ?_, continuous_const⟩
  change Continuous fun p : Fin k → unitInterval =>
    open Classical in if x = i.1 then bump p * i.2.elim 1 fun j => (p j : ℝ) else 0
  by_cases hx : x = i.1
  · simp only [if_pos hx]
    refine continuous_bump.mul ?_
    rcases i.2 with _ | j
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply j)
  · simp only [if_neg hx]
    exact continuous_const

/-- The coordinates separate the points of the wedge. -/
theorem coord_injective : Function.Injective (coord X k) := by
  classical
  have key : ∀ (x : X) (p : Fin k → unitInterval) (z : Wedge X k),
      (¬ ∃ j, p j = 0 ∨ p j = 1) → coord X k (Wedge.mk x p) = coord X k z → Wedge.mk x p = z := by
    intro x p z hp h
    have hb : bump p ≠ 0 := fun h0 => hp ((bump_eq_zero_iff p).1 h0)
    induction z using Wedge.ind with
    | hbase =>
      have h1 := congrFun h (x, none)
      rw [coord_mk, coord_base, if_pos rfl] at h1
      exact absurd (by simpa using h1) hb
    | hmk y q =>
      have h1 := congrFun h (x, none)
      rw [coord_mk, coord_mk, if_pos rfl] at h1
      by_cases hyx : y = x
      · subst hyx
        rw [if_pos rfl] at h1
        have hbq : bump p = bump q := by simpa using h1
        refine congrArg (Wedge.mk y) (funext fun j => Subtype.ext ?_)
        have h2 := congrFun h (y, some j)
        rw [coord_mk, coord_mk, if_pos rfl, if_pos rfl, ← hbq] at h2
        exact mul_left_cancel₀ hb h2
      · rw [if_neg hyx] at h1
        exact absurd (by simpa using h1) hb
  intro z z' h
  induction z using Wedge.ind with
  | hbase =>
    induction z' using Wedge.ind with
    | hbase => rfl
    | hmk y q =>
      by_cases hq : ∃ j, q j = 0 ∨ q j = 1
      · exact ((mk_eq_base_iff y q).2 hq).symm
      · exact (key y q _ hq h.symm).symm
  | hmk x p =>
    by_cases hp : ∃ j, p j = 0 ∨ p j = 1
    · rw [(mk_eq_base_iff x p).2 hp] at h ⊢
      induction z' using Wedge.ind with
      | hbase => rfl
      | hmk y q =>
        by_cases hq : ∃ j, q j = 0 ∨ q j = 1
        · exact ((mk_eq_base_iff y q).2 hq).symm
        · exact (key y q _ hq h.symm).symm
    · exact key x p z' hp h

/-- A wedge of spheres is a Hausdorff space. -/
instance t2Space : T2Space (Wedge X k) :=
  T2Space.of_injective_continuous coord_injective continuous_coord

end Wedge

end BoxMap
