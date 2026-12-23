/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Restriction
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.Reduction
import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for `Canon.KTheory.SurfaceCorrespondence.Restriction`

The cylinder joins a circle to itself, the pair of pants multiplies, the cylinder with two outgoing
ends is the antidiagonal up to gauge, the disc gives the identity element and a torus with one hole
a commutator.  Gluing two surfaces along a circle composes the correspondences.
-/

noncomputable section

namespace KTheory.SurfaceRestrictionSanity

open ConjugationTwisting SurfaceConnection
open scoped commutatorElement

/-! ### Values -/

section values

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- **The restriction of a gauge transformation acts on the incoming holonomies** by conjugation. -/
theorem transport_smul_eq_inHom {g p m : ℕ} (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m)
    (j : Fin p) : (u • x).transport (.inr (.inl j)) =
      inHom G p m u j * x.transport (.inr (.inl j)) * (inHom G p m u j)⁻¹ :=
  rfl

omit [IsTopologicalGroup G] in
open QuantisationTheory.SurfacePresentation in
/-- **It is the projection to the incoming circles.**  With a base point inside the surface and on
every circle, a gauge transformation `u` has a value `u.2.1 j` of its own at each incoming circle,
and restriction is the projection to these.  When the paths to the incoming circles are constant,
as here, `u` keeps them so exactly if these values are those of `inHom`. -/
theorem smul_expand_eq_expand_iff {g p m : ℕ} (u : G × (Fin p → G) × (Fin (m + 1) → G))
    (x y : SurfaceConnection G g p m) :
    u • BasedConnection.expand x = BasedConnection.expand y ↔
      u.1 = u.2.2 0 ∧ u.2.1 = inHom G p m u.2.2 ∧ u.2.2 • x = y := by
  have key : ∀ v : G × (Fin p → G) × (Fin (m + 1) → G),
      v • BasedConnection.expand x = BasedConnection.expand y →
        v.1 = v.2.2 0 ∧ v.2.1 = inHom G p m v.2.2 := fun v h => by
    have h₀ : v.1 * 1 * (v.2.2 0)⁻¹ = 1 :=
      congrArg (fun c : BasedConnection G g p m => c.outPath 0) h
    have h₁ : ∀ j, v.1 * 1 * (v.2.1 j)⁻¹ = 1 := fun j =>
      congrArg (fun c : BasedConnection G g p m => c.inPath j) h
    rw [mul_one, mul_inv_eq_one] at h₀
    refine ⟨h₀, funext fun j => ?_⟩
    have h₂ := h₁ j
    rw [mul_one, mul_inv_eq_one] at h₂
    exact h₂.symm.trans h₀
  refine ⟨fun h => ⟨(key u h).1, (key u h).2, ?_⟩, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  · rw [← BasedConnection.reduce_expand x, ← BasedConnection.reduce_smul, h,
      BasedConnection.reduce_expand]
  · obtain ⟨v, ⟨hv, h⟩, -⟩ := BasedConnection.existsUnique_smul (x := BasedConnection.expand x)
      (y := BasedConnection.expand y) (w := u.2.2)
      (by rw [BasedConnection.reduce_expand, BasedConnection.reduce_expand, h₃])
    have hu : u = v := Prod.ext (by rw [h₁, (key v h).1, hv])
      (Prod.ext (by rw [h₂, (key v h).2, hv]) hv.symm)
    rw [hu, h]

/-- A pair of pants multiplies the two incoming holonomies. -/
theorem outMap_pants (x : SurfaceConnection G 0 2 0) :
    ((outMap G 0 2 0).1 x 0).out =
      (((inMap G 0 2 0).1 x).out 1).out * (((inMap G 0 2 0).1 x).out 0).out := by
  change x.headHolonomy = x.transport (.inr (.inl 1)) * x.transport (.inr (.inl 0))
  simp [headHolonomy, List.ofFn_succ]

/-- **The pair of pants** with two incoming circles multiplies: its connections are pairs of group
elements with simultaneous conjugation, `π₋` is the identity on them and `π₊` the multiplication. -/
theorem exists_pants_homeomorph :
    ∃ e : SurfaceConnection G 0 2 0 ≃ₜ G × G,
      (∀ (u : Fin 1 → G) x, e (u • x) = (u 0 * (e x).1 * (u 0)⁻¹, u 0 * (e x).2 * (u 0)⁻¹)) ∧
      ∀ x, (((inMap G 0 2 0).1 x).out 1).out = (e x).1 ∧
        (((inMap G 0 2 0).1 x).out 0).out = (e x).2 ∧
        ((outMap G 0 2 0).1 x 0).out = (e x).1 * (e x).2 := by
  refine ⟨{ toFun := fun x => (x.transport (.inr (.inl 1)), x.transport (.inr (.inl 0)))
            invFun := fun y => (Sum.elim (fun _ => 1) (Sum.elim ![y.2, y.1] fun _ => 1), Fin.elim0)
            left_inv := fun x => Prod.ext (funext fun s => ?_) (funext fun k => k.elim0)
            right_inv := fun _ => rfl
            continuous_toFun := ((continuous_apply _).comp continuous_fst).prodMk
              ((continuous_apply _).comp continuous_fst)
            continuous_invFun := ?_ }, fun _ _ => rfl, fun x => ⟨rfl, rfl, outMap_pants x⟩⟩
  · rcases s with (s | s) | s | s
    · exact s.elim0
    · exact s.elim0
    · fin_cases s <;> rfl
    · exact s.elim0
  · refine (continuous_pi fun s => ?_).prodMk continuous_const
    rcases s with (s | s) | s | s
    · exact s.elim0
    · exact s.elim0
    · fin_cases s
      · exact continuous_snd
      · exact continuous_fst
    · exact s.elim0

/-- **The cylinder** joins a circle to itself: both restrictions are the holonomy. -/
theorem outMap_cylinder (x : SurfaceConnection G 0 1 0) :
    ((outMap G 0 1 0).1 x 0).out = (((inMap G 0 1 0).1 x).out 0).out := by
  change x.headHolonomy = x.transport (.inr (.inl 0))
  simp [headHolonomy]

/-- On a cylinder with two outgoing ends and trivial transport the holonomies are inverse. -/
theorem outMap_of_transport_eq_one {x : SurfaceConnection G 0 0 1}
    (hx : x.transport (.inr (.inr 0)) = 1) :
    ((outMap G 0 0 1).1 x 0).out = (((outMap G 0 0 1).1 x 1).out)⁻¹ := by
  change x.headHolonomy = (x.tailHolonomy 0)⁻¹
  simp [headHolonomy, List.ofFn_succ, hx]

/-- The connection of a cylinder with two outgoing ends with trivial transport and holonomy `d`
at the second end. -/
def antidiagonal (d : G) : SurfaceConnection G 0 0 1 :=
  (fun _ => 1, fun _ => d)

/-- **The cylinder with two outgoing ends** is the antidiagonal: up to gauge transformations its
connections are those with trivial transport, the gauge transformations between these are diagonal
conjugations, and they have inverse holonomies at the two ends. -/
theorem antidiagonal_spec :
    (∀ x : SurfaceConnection G 0 0 1, ∃ (u : Fin 2 → G) (d : G), u • x = antidiagonal d) ∧
      (∀ (d d' : G) (u : Fin 2 → G),
        u • antidiagonal d = antidiagonal d' ↔ u 1 = u 0 ∧ u 0 * d * (u 0)⁻¹ = d') ∧
      ∀ d : G, ((outMap G 0 0 1).1 (antidiagonal d) 0).out = d⁻¹ ∧
        ((outMap G 0 0 1).1 (antidiagonal d) 1).out = d := by
  have hs : ∀ {x y : SurfaceConnection G 0 0 1},
      x.transport (.inr (.inr 0)) = y.transport (.inr (.inr 0)) →
        x.tailHolonomy 0 = y.tailHolonomy 0 → x = y := fun {x y} h₁ h₂ =>
    Prod.ext (funext fun s => by
      rcases s with (i | i) | j | k
      · exact i.elim0
      · exact i.elim0
      · exact j.elim0
      · rwa [Subsingleton.elim k 0]) (funext fun k => by rwa [Subsingleton.elim k 0])
  refine ⟨fun x => ⟨![1, x.transport (.inr (.inr 0))],
    x.transport (.inr (.inr 0)) * x.tailHolonomy 0 * (x.transport (.inr (.inr 0)))⁻¹,
    hs ?_ rfl⟩, fun d d' u => ⟨fun h => ?_, fun h => hs ?_ ?_⟩,
    fun d => ⟨outMap_of_transport_eq_one rfl, rfl⟩⟩
  · change 1 * x.transport (.inr (.inr 0)) * (x.transport (.inr (.inr 0)))⁻¹ = 1
    rw [one_mul, mul_inv_cancel]
  · have h₁ : u 0 * 1 * (u 1)⁻¹ = 1 :=
      congrArg (fun x : SurfaceConnection G 0 0 1 => x.transport (.inr (.inr 0))) h
    have h₂ : u 1 * d * (u 1)⁻¹ = d' :=
      congrArg (fun x : SurfaceConnection G 0 0 1 => x.tailHolonomy 0) h
    rw [mul_one, mul_inv_eq_one] at h₁
    exact ⟨h₁.symm, h₁ ▸ h₂⟩
  · change u 0 * 1 * (u 1)⁻¹ = 1
    rw [h.1, mul_one, mul_inv_cancel]
  · change u 1 * d * (u 1)⁻¹ = d'
    rw [h.1, h.2]

/-- On the disc the holonomy is one. -/
theorem outMap_disc (x : SurfaceConnection G 0 0 0) : ((outMap G 0 0 0).1 x 0).out = 1 := by
  change x.headHolonomy = 1
  simp [headHolonomy]

/-- On a torus with one hole the holonomy is the inverse of the commutator of the two loops. -/
theorem outMap_torus (x : SurfaceConnection G 1 0 0) :
    ((outMap G 1 0 0).1 x 0).out =
      ⁅x.transport (.inl (.inl 0)), x.transport (.inl (.inr 0))⁆⁻¹ := by
  change x.headHolonomy = _
  simp [headHolonomy, List.ofFn_succ, commutatorElement_def, mul_assoc]

end values

/-! ### Gluing two surfaces along a circle -/

section glue

variable {G : Type*} {g h p q m : ℕ}

/-- The connection of a glued surface: the loops and paths of both surfaces but for the circle along
which they are glued. -/
def glue (x : SurfaceConnection G g p 0) (y : SurfaceConnection G h (q + 1) m) :
    SurfaceConnection G (h + g) (p + q) m :=
  (Sum.elim (Sum.elim
      (Fin.append (fun i => y.transport (.inl (.inl i))) fun i => x.transport (.inl (.inl i)))
      (Fin.append (fun i => y.transport (.inl (.inr i))) fun i => x.transport (.inl (.inr i))))
    (Sum.elim
      (Fin.append (fun j => x.transport (.inr (.inl j))) fun j => y.transport (.inr (.inl j.succ)))
      fun k => y.transport (.inr (.inr k))), y.tailHolonomy)

/-- The first part of a connection of a glued surface. -/
def cutFirst (z : SurfaceConnection G (h + g) (p + q) m) : SurfaceConnection G g p 0 :=
  (Sum.elim (Sum.elim (fun i => z.transport (.inl (.inl (Fin.natAdd h i))))
      fun i => z.transport (.inl (.inr (Fin.natAdd h i))))
    (Sum.elim (fun j => z.transport (.inr (.inl (Fin.castAdd q j)))) Fin.elim0), Fin.elim0)

theorem cutFirst_glue (x : SurfaceConnection G g p 0) (y : SurfaceConnection G h (q + 1) m) :
    cutFirst (glue x y) = x := by
  refine Prod.ext (funext fun s => ?_) (funext fun k => k.elim0)
  rcases s with (i | i) | j | k
  · exact Fin.append_right (fun i => y.transport (.inl (.inl i)))
      (fun i => x.transport (.inl (.inl i))) i
  · exact Fin.append_right (fun i => y.transport (.inl (.inr i)))
      (fun i => x.transport (.inl (.inr i))) i
  · exact Fin.append_left (fun j => x.transport (.inr (.inl j)))
      (fun j : Fin q => y.transport (.inr (.inl j.succ))) j
  · exact k.elim0

variable [Group G]

/-- The second part of a connection of a glued surface. -/
def cutSecond (z : SurfaceConnection G (h + g) (p + q) m) : SurfaceConnection G h (q + 1) m :=
  (Sum.elim (Sum.elim (fun i => z.transport (.inl (.inl (Fin.castAdd g i))))
      fun i => z.transport (.inl (.inr (Fin.castAdd g i))))
    (Sum.elim (Fin.cons (cutFirst z : SurfaceConnection G g p 0).headHolonomy
        fun j => z.transport (.inr (.inl (Fin.natAdd p j))))
      fun k => z.transport (.inr (.inr k))), z.tailHolonomy)

theorem glue_cut (z : SurfaceConnection G (h + g) (p + q) m) :
    glue (cutFirst z) (cutSecond z) = z := by
  refine Prod.ext (funext fun s => ?_) rfl
  rcases s with (i | i) | j | k
  · exact congrFun (Fin.append_castAdd_natAdd (f := fun i => z.transport (.inl (.inl i)))) i
  · exact congrFun (Fin.append_castAdd_natAdd (f := fun i => z.transport (.inl (.inr i)))) i
  · exact congrFun (Fin.append_castAdd_natAdd (f := fun i => z.transport (.inr (.inl i)))) j
  · rfl

theorem prod_ofFn_append {a b : ℕ} (f : Fin (a + b) → G) :
    (List.ofFn f).prod = (List.ofFn fun i => f (Fin.castAdd b i)).prod *
      (List.ofFn fun i => f (Fin.natAdd a i)).prod := by
  rw [← List.prod_append, ← List.ofFn_fin_append, Fin.append_castAdd_natAdd]

theorem headHolonomy_glue {x : SurfaceConnection G g p 0} {y : SurfaceConnection G h (q + 1) m}
    (hxy : x.headHolonomy = y.transport (.inr (.inl 0))) :
    (glue x y).headHolonomy = y.headHolonomy := by
  have hx : (y.transport (.inr (.inl 0)))⁻¹ = (List.ofFn fun i : Fin g =>
      x.transport (.inl (.inl i)) * x.transport (.inl (.inr i)) *
        (x.transport (.inl (.inl i)))⁻¹ * (x.transport (.inl (.inr i)))⁻¹).prod *
      (List.ofFn fun j : Fin p => (x.transport (.inr (.inl j)))⁻¹).prod := by
    rw [← hxy, headHolonomy, List.ofFn_zero, List.prod_nil, inv_one, mul_one, inv_inv]
  have hy := congrArg List.prod
    (List.ofFn_succ (f := fun j : Fin (q + 1) => (y.transport (.inr (.inl j)))⁻¹))
  rw [List.prod_cons, hx] at hy
  unfold headHolonomy
  rw [hy, prod_ofFn_append, prod_ofFn_append]
  simp only [glue, transport, Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right,
    tailHolonomy, mul_assoc]

/-- **Gluing composes the correspondences.**  Glue the outgoing circle of a surface of genus `g` to
the first incoming circle of one of genus `h`.  The connections of the glued surface are the pairs
with the same holonomy there, and they restrict to its circles as the two connections do. -/
theorem exists_glue [TopologicalSpace G] [IsTopologicalGroup G] (g h p q m : ℕ) :
    ∃ e : {xy : SurfaceConnection G g p 0 × SurfaceConnection G h (q + 1) m //
        (outMap G g p 0).1 xy.1 0 = ((inMap G h (q + 1) m).1 xy.2).out 0} ≃
          SurfaceConnection G (h + g) (p + q) m,
      (∀ xy, (outMap G (h + g) (p + q) m).1 (e xy) = (outMap G h (q + 1) m).1 xy.1.2) ∧
      ∀ xy, ((inMap G (h + g) (p + q) m).1 (e xy)).out = Fin.append ((inMap G g p 0).1 xy.1.1).out
        (Fin.tail ((inMap G h (q + 1) m).1 xy.1.2).out) := by
  refine ⟨{ toFun := fun xy => glue xy.1.1 xy.1.2
            invFun := fun z => ⟨(cutFirst z, cutSecond z), rfl⟩
            left_inv := ?_
            right_inv := glue_cut }, fun xy => ?_, fun xy => ?_⟩
  · rintro ⟨⟨x, y⟩, hxy⟩
    refine Subtype.ext (Prod.ext (cutFirst_glue x y) (Prod.ext (funext fun s => ?_) rfl))
    rcases s with (i | i) | j | k
    · exact Fin.append_left (fun i => y.transport (.inl (.inl i)))
        (fun i => x.transport (.inl (.inl i))) i
    · exact Fin.append_left (fun i => y.transport (.inl (.inr i)))
        (fun i => x.transport (.inl (.inr i))) i
    · induction j using Fin.cases with
      | zero =>
        exact (congrArg headHolonomy (cutFirst_glue x y)).trans (congrArg Conjugation.out hxy)
      | succ j =>
        exact Fin.append_right (fun j => x.transport (.inr (.inl j)))
          (fun j : Fin q => y.transport (.inr (.inl j.succ))) j
    · rfl
  · refine funext fun i => ?_
    induction i using Fin.cases with
    | zero =>
      exact congrArg Conjugation.mk (headHolonomy_glue (G := G) (congrArg Conjugation.out xy.2))
    | succ k => rfl
  · obtain ⟨⟨x, y⟩, -⟩ := xy
    refine funext fun j => ?_
    change Conjugation.mk (Fin.append (fun j => x.transport (.inr (.inl j)))
        (fun j : Fin q => y.transport (.inr (.inl j.succ))) j) =
      Fin.append (fun j => Conjugation.mk (x.transport (.inr (.inl j))))
        (fun j : Fin q => Conjugation.mk (y.transport (.inr (.inl j.succ)))) j
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left, Fin.append_left]
    | right j => rw [Fin.append_right, Fin.append_right]

end glue

end KTheory.SurfaceRestrictionSanity

end
