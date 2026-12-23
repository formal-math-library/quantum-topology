import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The divisor of a rational section of a line bundle

Let `X` be an integral locally Noetherian scheme and `L` an `𝒪_X`-module. A rational section of
`L` is given by a section over a non-empty open set. Near a point `x` where `L` has a frame `t`,
it is `a • t` with `a` in the function field, and the coefficient at `x` of its divisor is the
order of `a` at `x`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsTrivializingSection`: a section that
  freely generates `L` on its open set.
* `AlgebraicGeometry.Scheme.Modules.orderAt`: the coefficient of the divisor of a rational section.
* `AlgebraicGeometry.Scheme.Modules.sectionDegree`: the degree of that divisor over a base field.
-/

noncomputable section

open CategoryTheory Opposite Order

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L : X.Modules)

/-- The section `t` of `L` over `V` is a frame: on every open subset of `V` the multiples of its
restriction give each section exactly once. -/
def IsTrivializingSection {V : X.Opens} (t : Γ(L, V)) : Prop :=
  ∀ (W : X.Opens) (h : W ≤ V),
    Function.Bijective fun a : Γ(X, W) ↦ a • L.presheaf.map (homOfLE h).op t

theorem map_map_apply {U V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U) (s : Γ(L, U)) :
    L.presheaf.map (homOfLE hWV).op (L.presheaf.map (homOfLE hVU).op s) =
      L.presheaf.map (homOfLE (hWV.trans hVU)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem germToFunctionField_map [IsIntegral X] {V W : X.Opens} [Nonempty V] [Nonempty W]
    (h : W ≤ V) (a : Γ(X, V)) :
    X.germToFunctionField W (X.presheaf.map (homOfLE h).op a) = X.germToFunctionField V a :=
  X.presheaf.germ_res_apply (homOfLE h) _ _ a

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- The rational section of `L` given by `s` has order `n` at `x`: for some frame `t` of `L` near
`x` and some `a ≠ 0` one has `s = a • t` on a non-empty open set, and `a` has order `n` at `x`. -/
def HasOrderAt {U : X.Opens} (s : Γ(L, U)) (x : X) (n : ℤ) : Prop :=
  ∃ (V : X.Opens) (t : Γ(L, V)), x ∈ V ∧ L.IsTrivializingSection t ∧
    ∃ (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (_ : Nonempty W) (a : Γ(X, W)), a ≠ 0 ∧
      L.presheaf.map (homOfLE hU).op s = a • L.presheaf.map (homOfLE hV).op t ∧
      ord (X.germToFunctionField W a) x = n

variable {L}

/-- The order does not depend on the frame or on the open set where the section is compared
with it. -/
theorem HasOrderAt.unique {U : X.Opens} {s : Γ(L, U)} {x : X} {m n : ℤ}
    (hm : L.HasOrderAt s x m) (hn : L.HasOrderAt s x n) : m = n := by
  obtain ⟨V, t, hxV, ht, W, hU, hV, _, a, ha, hs, rfl⟩ := hm
  obtain ⟨V', t', hxV', ht', W', hU', hV', _, a', ha', hs', rfl⟩ := hn
  let N : X.Opens := V ⊓ V'
  have hxN : x ∈ N := ⟨hxV, hxV'⟩
  have : Nonempty N := ⟨⟨x, hxN⟩⟩
  have hVN : N ≤ V := inf_le_left
  have hV'N : N ≤ V' := inf_le_right
  obtain ⟨b, hb⟩ := (ht N hVN).2 (L.presheaf.map (homOfLE hV'N).op t')
  obtain ⟨c, hc⟩ := (ht' N hV'N).2 (L.presheaf.map (homOfLE hVN).op t)
  simp only at hb hc
  have hbc : IsUnit b := IsUnit.of_mul_eq_one c ((ht' N hV'N).1 (show
      (b * c) • L.presheaf.map (homOfLE hV'N).op t' =
        (1 : Γ(X, N)) • L.presheaf.map (homOfLE hV'N).op t' by rw [mul_smul, hc, hb, one_smul]))
  let M : X.Opens := W ⊓ W'
  have : Nonempty M := by
    have hW : genericPoint X ∈ W := (genericPoint_spec X).mem_open_set_iff W.2 |>.2 (by
      simpa [Set.nonempty_coe_sort] using ‹Nonempty W›)
    have hW' : genericPoint X ∈ W' := (genericPoint_spec X).mem_open_set_iff W'.2 |>.2 (by
      simpa [Set.nonempty_coe_sort] using ‹Nonempty W'›)
    exact ⟨⟨_, hW, hW'⟩⟩
  have hMN : M ≤ N := inf_le_inf hV hV'
  have h₁ := congrArg (L.presheaf.map (homOfLE (inf_le_left : M ≤ W)).op) hs
  have h₂ := congrArg (L.presheaf.map (homOfLE (inf_le_right : M ≤ W')).op) hs'
  have h₃ := congrArg (L.presheaf.map (homOfLE hMN).op) hb
  rw [map_smul, map_map_apply, map_map_apply] at h₁ h₂ h₃
  have key := (ht M (hMN.trans hVN)).1 (show
      X.presheaf.map (homOfLE (inf_le_left : M ≤ W)).op a •
        L.presheaf.map (homOfLE (hMN.trans hVN)).op t =
      (X.presheaf.map (homOfLE (inf_le_right : M ≤ W')).op a' *
        X.presheaf.map (homOfLE hMN).op b) • L.presheaf.map (homOfLE (hMN.trans hVN)).op t by
    rw [mul_smul, h₃, ← h₂]; exact h₁.symm)
  have e := congrArg (X.germToFunctionField M) key
  rw [map_mul, germToFunctionField_map, germToFunctionField_map, germToFunctionField_map] at e
  rw [e, ord_mul ((map_ne_zero_iff _ (germToFunctionField_injective X W')).2 ha')
    ((map_ne_zero_iff _ (germToFunctionField_injective X N)).2 hbc.ne_zero),
    ord_of_isUnit hbc hxN, add_zero]

variable (L)

open scoped Classical in
/-- The coefficient at `x` of the divisor of the rational section of `L` given by `s`: the order
at `x` of the coefficient of `s` in a frame of `L` near `x`. It does not depend on the frame
(`HasOrderAt.unique`).

See more: standard textbooks
Convention: the coefficient is set to 0 where no frame near x exists or the rational section is zero, which a line bundle and a non-zero rational section exclude, and at every point whose codimension is not one, the generic point included. -/
def orderAt {U : X.Opens} (s : Γ(L, U)) (x : X) : ℤ :=
  if h : ∃ n, L.HasOrderAt s x n then h.choose else 0

theorem orderAt_eq {U : X.Opens} {s : Γ(L, U)} {x : X} {n : ℤ} (h : L.HasOrderAt s x n) :
    L.orderAt s x = n := by
  classical
  rw [orderAt, dif_pos ⟨n, h⟩]
  exact (Exists.choose_spec ⟨n, h⟩).unique h

/-- The degree over the field `k` of the divisor of the rational section of `L` given by `s`:
the sum over the points of its coefficients, each times the degree of the residue field over `k`.

See more: standard textbooks
Convention: the sum is taken over all points, of which only those of codimension one count, is 0 if infinitely many terms are non-zero, and counts a residue field of infinite degree over k as 0; on a complete curve finitely many terms are non-zero and those residue fields are finite over k. -/
def sectionDegree {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) {U : X.Opens} (s : Γ(L, U)) : ℤ :=
  ∑ᶠ x : X, L.orderAt s x * f.residueDegree x

end AlgebraicGeometry.Scheme.Modules

end
