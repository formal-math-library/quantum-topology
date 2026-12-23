import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Topology.Convenient.HomSpace

open CategoryTheory unitInterval

universe w v u

noncomputable section

namespace ContinuousMap.Sanity

/-- `(x, k) ↦ x * k²`, a based map `ℝ ∧ ℝ → ℝ` (basepoints `0`), not symmetric in its two
arguments. -/
def mulSqSmash : {f : C(ℝ × ℝ, ℝ) // ∀ x k, x = 0 ∨ k = 0 → f (x, k) = 0} :=
  ⟨⟨fun p => p.1 * p.2 ^ 2, by fun_prop⟩, by
    rintro x k (rfl | rfl) <;>
      simp only [ContinuousMap.coe_mk, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]⟩

/-- The adjoint of `(x, k) ↦ x * k²` sends `2` to `k ↦ 2k²`, whose value at `3` is `18`
(the flipped convention `a(f)(x)(k) = f(k, x)` gives `12`). -/
theorem smashCurry_mulSqSmash : (smashCurry (0 : ℝ) (0 : ℝ) (0 : ℝ) mulSqSmash).1 2 3 = 18 := by
  show (2 : ℝ) * 3 ^ 2 = 18
  norm_num

variable {X K Z A B : Type u} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace Z]
  [TopologicalSpace A] [TopologicalSpace B]

/-- Characterisation: `a` is natural in `Z`: for `g : Z → Z'` (based at `g z₀`),
`a(g ∘ f)(x) = g ∘ a(f)(x)`. -/
theorem smashCurry_comp [LocallyCompactSpace K] (x₀ : X) (k₀ : K) (z₀ : Z) {Z' : Type u}
    [TopologicalSpace Z'] (g : C(Z, Z'))
    (f : {f : C(X × K, Z) // ∀ x k, x = x₀ ∨ k = k₀ → f (x, k) = z₀}) (x : X) :
    (smashCurry x₀ k₀ (g z₀) ⟨g.comp f.1, fun x k h => congrArg g (f.2 x k h)⟩).1 x =
      g.comp ((smashCurry x₀ k₀ z₀ f).1 x) :=
  rfl

/-- Degenerate: `[0,1]` is based at `0`, so the cone point `0 ∧ a` is the basepoint `[f a₀]`. -/
theorem mappingCone_conePoint (f : C(A, B)) (a₀ a : A) :
    (Quot.mk _ (.inl (0, a)) : ReducedCone f a₀) = mappingConeIncl f a₀ (f a₀) :=
  Quot.sound (Or.inl ⟨rfl, rfl⟩)

/-- Characterisation: the cone is reduced, the segment `t ∧ a₀` is the basepoint. -/
theorem mappingCone_reduced (f : C(A, B)) (a₀ : A) (t : I) :
    (Quot.mk _ (.inl (t, a₀)) : ReducedCone f a₀) = mappingConeIncl f a₀ (f a₀) :=
  Quot.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Characterisation: the free end `1 ∧ a` of the cone is glued to `f a`. -/
theorem mappingCone_glue (f : C(A, B)) (a₀ a : A) :
    (Quot.mk _ (.inl (1, a)) : ReducedCone f a₀) = mappingConeIncl f a₀ (f a) :=
  Quot.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Characterisation: `p ∘ i : B → C(f) → S¹ ∧ A` is constant at the basepoint. -/
theorem mappingConeProj_incl (f : C(A, B)) (a₀ : A) (b : B) :
    mappingConeProj f a₀ (mappingConeIncl f a₀ b) = Quot.mk _ (a₀, 0) :=
  rfl

/-- Characterisation: `i : ΩB → F(f)` is based, sending the constant loop to the basepoint
`(const, a₀)` of `F(f)`. -/
theorem homotopyFiberIncl_refl (f : C(A, B)) (a₀ : A) :
    homotopyFiberIncl f a₀ (Path.refl (f a₀)) = ⟨(const I (f a₀), a₀), rfl, rfl⟩ :=
  rfl

/-- Degenerate: over a point, `F(f) → A` is a bijection (every path in `PUnit` is constant). -/
theorem homotopyFiberProj_bijective_punit (f : C(A, PUnit.{u + 1})) (a₀ : A) :
    Function.Bijective (homotopyFiberProj f a₀) :=
  ⟨fun _ _ h => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) h),
    fun a => ⟨⟨(const I PUnit.unit, a), rfl, rfl⟩, rfl⟩⟩

/-- Characterisation: `p ∘ i : ΩB → F(f) → A` is constant at `a₀`. -/
theorem homotopyFiberProj_incl (f : C(A, B)) (a₀ : A) (ω : Path (f a₀) (f a₀)) :
    homotopyFiberProj f a₀ (homotopyFiberIncl f a₀ ω) = a₀ :=
  rfl

/-- Characterisation: `h̄(0, λ, a)` is the basepoint of `C(f)`. -/
theorem fiberConeComparison_zero (f : C(A, B)) (a₀ : A) (x : HomotopyFiber f a₀) :
    fiberConeComparison f a₀ (0, x) = mappingConeIncl f a₀ (f a₀) := by
  show (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [if_pos (by norm_num), Set.projIcc_of_le_left _ (by norm_num)]
  exact Quot.sound (Or.inl ⟨rfl, rfl⟩)

/-- Characterisation: `h̄(1, λ, a) = λ(0)` is the basepoint of `C(f)`. -/
theorem fiberConeComparison_one (f : C(A, B)) (a₀ : A) (x : HomotopyFiber f a₀) :
    fiberConeComparison f a₀ (1, x) = mappingConeIncl f a₀ (f a₀) := by
  show (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [if_neg (by norm_num), Set.projIcc_of_le_left _ (by norm_num)]
  exact congrArg (fun b => Quot.mk _ (Sum.inr b)) x.2.1

/-- Characterisation: the first half of `S¹` runs through the cone, `h̄(1/4, λ, a) = 1/2 ∧ a`. -/
theorem fiberConeComparison_quarter (f : C(A, B)) (a₀ : A) (x : HomotopyFiber f a₀) :
    fiberConeComparison f a₀ (⟨1 / 4, by norm_num, by norm_num⟩, x) =
      Quot.mk _ (.inl (⟨1 / 2, by norm_num, by norm_num⟩, x.1.2)) := by
  show (if (1 / 4 : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [if_pos (by norm_num), Set.projIcc_of_mem _ (by norm_num)]
  congr 3
  norm_num

/-- Characterisation: `h̄` sends `I × {base}` to the basepoint of `C(f)`, `h̄(t, const, a₀) = *`,
so `h` is well defined on `S¹ ∧ F(f)`. -/
theorem fiberConeComparison_base (f : C(A, B)) (a₀ : A) (t : I) :
    fiberConeComparison f a₀ (t, ⟨(const I (f a₀), a₀), rfl, rfl⟩) =
      mappingConeIncl f a₀ (f a₀) := by
  show (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  split_ifs
  exacts [Quot.sound (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl]

/-- Characterisation: `h` on the class `[λ, a, 1/4]` is the cone point `1/2 ∧ a`. -/
theorem fiberConeComparisonSusp_quarter (f : C(A, B)) (a₀ : A) (x : HomotopyFiber f a₀) :
    fiberConeComparisonSusp f a₀ (Quot.mk _ (x, ⟨1 / 4, by norm_num, by norm_num⟩)) =
      Quot.mk _ (.inl (⟨1 / 2, by norm_num, by norm_num⟩, x.1.2)) :=
  fiberConeComparison_quarter f a₀ x

/-- Characterisation: `h` is based: the class of `((const, a₀), 0)` goes to the class of `f a₀`. -/
theorem fiberConeComparisonSusp_base (f : C(A, B)) (a₀ : A) :
    fiberConeComparisonSusp f a₀ (Quot.mk _ (⟨(const I (f a₀), a₀), rfl, rfl⟩, 0)) =
      mappingConeIncl f a₀ (f a₀) :=
  fiberConeComparison_zero f a₀ _

/-- Characterisation: `h` is natural in `f`: a square `v ∘ f = f' ∘ u` gives
`φ : F(f) → F(f')`, `(λ, a) ↦ (v ∘ λ, u a)`, and `m : C(f) → C(f')`, `t ∧ a ↦ t ∧ u a`,
`b ↦ v b`, with `m ∘ h = h' ∘ (S¹ ∧ φ)`. -/
theorem fiberConeComparisonSusp_natural {A' B' : Type u} [TopologicalSpace A']
    [TopologicalSpace B'] (f : C(A, B)) (f' : C(A', B')) (u : C(A, A')) (v : C(B, B'))
    (hsq : ∀ a, v (f a) = f' (u a)) (a₀ : A) :
    ∃ (φ : C(HomotopyFiber f a₀, HomotopyFiber f' (u a₀)))
      (m : C(ReducedCone f a₀, ReducedCone f' (u a₀))),
      (∀ x, (φ x).1 = (v.comp x.1.1, u x.1.2)) ∧
      (∀ t a, m (Quot.mk _ (.inl (t, a))) = Quot.mk _ (.inl (t, u a))) ∧
      (∀ b, m (Quot.mk _ (.inr b)) = Quot.mk _ (.inr (v b))) ∧
      ∀ x t, m (fiberConeComparisonSusp f a₀ (Quot.mk _ (x, t))) =
        fiberConeComparisonSusp f' (u a₀) (Quot.mk _ (φ x, t)) := by
  refine ⟨⟨fun x => ⟨(v.comp x.1.1, u x.1.2), (congrArg v x.2.1).trans (hsq a₀),
      (congrArg v x.2.2).trans (hsq x.1.2)⟩, (((ContinuousMap.continuous_postcomp v).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (u.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩,
    ⟨Quot.lift (Sum.elim (fun p => Quot.mk _ (.inl (p.1, u p.2))) fun b => Quot.mk _ (.inr (v b)))
      ?_, continuous_quot_lift _ ((continuous_quot_mk.comp (continuous_inl.comp
        (continuous_fst.prodMk (u.continuous.comp continuous_snd)))).sumElim
        (continuous_quot_mk.comp (continuous_inr.comp v.continuous)))⟩,
    fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun x t => ?_⟩
  · rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    refine Quot.sound ?_
    rcases h with ⟨h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl⟩
    exacts [.inl ⟨h, hsq _⟩, .inr (.inl ⟨rfl, hsq _⟩), .inr (.inr ⟨h, hsq _⟩)]
  · show Quot.lift _ _ (if (t : ℝ) ≤ 1 / 2 then _ else _) = (if (t : ℝ) ≤ 1 / 2 then _ else _)
    split_ifs <;> rfl

/-- Dictionary: the printed `S¹ ∧ A`, the quotient of `I × A` by `{0,1} × A ∪ I × {a₀}` (circle
coordinate first), is homeomorphic to `PointedTopCat`'s suspension carrier, the quotient of `A × I`
(circle coordinate second), by `[t, a] ↦ [a, t]`, with `t` unreversed. -/
def printedSuspSwap (a₀ : A) :
    (Quot fun p q : I × A => (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = a₀) ∧ (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = a₀)) ≃ₜ
      Quot fun p q : A × I => PointedTopCat.SuspensionCollapsed a₀ p ∧
        PointedTopCat.SuspensionCollapsed a₀ q :=
  { toFun := Quot.lift (fun p => Quot.mk _ (p.2, p.1)) fun p q h => Quot.sound
      ⟨by rcases h.1 with h | h | h; exacts [.inr (.inl h), .inr (.inr h), .inl h],
        by rcases h.2 with h | h | h; exacts [.inr (.inl h), .inr (.inr h), .inl h]⟩
    invFun := Quot.lift (fun p => Quot.mk _ (p.2, p.1)) fun p q h => Quot.sound
      ⟨by rcases h.1 with h | h | h; exacts [.inr (.inr h), .inl h, .inr (.inl h)],
        by rcases h.2 with h | h | h; exacts [.inr (.inr h), .inl h, .inr (.inl h)]⟩
    left_inv := Quot.ind fun _ => rfl
    right_inv := Quot.ind fun _ => rfl
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap) }

/-- Dictionary: `p : C(f) → S¹ ∧ A` is the printed projection `p[t ∧ a] = [t, a]`, `p[b] = *`, into
the printed `S¹ ∧ A` (circle coordinate first, `t` unreversed), followed by `printedSuspSwap`. -/
theorem mappingConeProj_eq_printedSuspSwap_comp (f : C(A, B)) (a₀ : A) :
    ∃ p : C(ReducedCone f a₀, Quot fun p q : I × A =>
        (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = a₀) ∧ (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = a₀)),
      (∀ t a, p (Quot.mk _ (.inl (t, a))) = Quot.mk _ (t, a)) ∧
      (∀ b, p (Quot.mk _ (.inr b)) = Quot.mk _ (0, a₀)) ∧
      mappingConeProj f a₀ = (printedSuspSwap a₀ : C(_, _)).comp p := by
  refine ⟨⟨Quot.lift (Sum.elim (fun p => Quot.mk _ p) fun _ => Quot.mk _ (0, a₀)) ?_,
    continuous_quot_lift _ (continuous_quot_mk.sumElim continuous_const)⟩,
    fun _ _ => rfl, fun _ => rfl, ContinuousMap.ext (Quot.ind ?_)⟩
  · rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    refine Quot.sound ⟨?_, .inl rfl⟩
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [.inl rfl, .inr (.inr rfl), .inr (.inl rfl)]
  · rintro (_ | _) <;> rfl

/-- Dictionary: `h = fiberConeComparisonSusp` read on the printed `S¹ ∧ F(f)` (circle coordinate
first, `t` unreversed) through `printedSuspSwap` is the printed `h`, `[t, x] ↦ h̄(t, x)`; on the
carrier (circle coordinate second), `h[x, t] = h̄(t, x)`. -/
theorem fiberConeComparisonSusp_printedSuspSwap (f : C(A, B)) (a₀ : A) :
    ∃ h : C(Quot fun p q : I × HomotopyFiber f a₀ =>
        (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ⟨(const I (f a₀), a₀), rfl, rfl⟩) ∧
          (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = ⟨(const I (f a₀), a₀), rfl, rfl⟩), ReducedCone f a₀),
      (∀ t x, h (Quot.mk _ (t, x)) = fiberConeComparison f a₀ (t, x)) ∧
      (fiberConeComparisonSusp f a₀).comp (printedSuspSwap
        (⟨(const I (f a₀), a₀), rfl, rfl⟩ : HomotopyFiber f a₀) : C(_, _)) = h ∧
      ∀ x t, fiberConeComparisonSusp f a₀ (Quot.mk _ (x, t)) = fiberConeComparison f a₀ (t, x) :=
  ⟨(fiberConeComparisonSusp f a₀).comp (printedSuspSwap
    (⟨(const I (f a₀), a₀), rfl, rfl⟩ : HomotopyFiber f a₀) : C(_, _)), fun _ _ => rfl, rfl,
    fun _ _ => rfl⟩

/-- Dictionary (0.2), schema only: for `G`-generated spaces (schema in `G`; `ι : Type u`
excludes the family of all compact Hausdorff spaces of `Type u`; no `G` here gives compactly
generated spaces; for a `u`-small family `G`; the compactly generated case is not reached),
Mathlib's `curryEquiv` restricted to maps killing the wedge is a based law
`a(f)(x)(k) = f(x ∧ k)`, with no hypothesis on `K`. -/
theorem curryEquiv_smash {ι : Type u} (G : ι → Type u) [∀ i, TopologicalSpace (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i j, Topology.IsGeneratedBy G (G i × G j)]
    (x₀ : X) (k₀ : K) (z₀ : Z) :
    ∃ e : {g : Topology.ContinuousMapGeneratedBy G (X × K) Z //
          ∀ x k, x = x₀ ∨ k = k₀ → g (x, k) = z₀} ≃
        {h : Topology.ContinuousMapGeneratedBy G X (Topology.ContinuousMapGeneratedBy G K Z) //
          ∀ x k, x = x₀ ∨ k = k₀ → h x k = z₀},
      ∀ g x k, (e g).1 x k = g.1 (x, k) :=
  ⟨{ toFun := fun g => ⟨Topology.ContinuousMapGeneratedBy.curryEquiv
        (g.1.comp ⟨Prod.swap, continuous_swap.continuousGeneratedBy⟩), g.2⟩
     invFun := fun h => ⟨(Topology.ContinuousMapGeneratedBy.curryEquiv.symm h.1).comp
        ⟨Prod.swap, continuous_swap.continuousGeneratedBy⟩, h.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ _ => rfl⟩

/-- Characterisation: for `K` locally compact, `smashCurry` has the values of Mathlib's
`curryEquiv` (the source's `a` (values only, by `rfl`; not proved here) on `G`-generated
spaces) on every continuous based `f`. -/
theorem smashCurry_apply_curryEquiv {ι : Type u} (G : ι → Type u) [∀ i, TopologicalSpace (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i j, Topology.IsGeneratedBy G (G i × G j)]
    [LocallyCompactSpace K] (x₀ : X) (k₀ : K) (z₀ : Z)
    (f : {f : C(X × K, Z) // ∀ x k, x = x₀ ∨ k = k₀ → f (x, k) = z₀}) (x : X) (k : K) :
    (smashCurry x₀ k₀ z₀ f).1 x k = Topology.ContinuousMapGeneratedBy.curryEquiv (X := G)
      ⟨fun p : K × X => f.1 (p.2, p.1),
        (f.1.continuous.comp continuous_swap).continuousGeneratedBy⟩ x k :=
  rfl

section ConeRelation

open Classical in
/-- The retraction of `I × A ⊕ B` onto `B` that sends `t ∧ a` to `f a` for `t = 1` and to
the base point `f a₀` otherwise. It is constant on the classes of `ReducedConeRel`. -/
def coneRetract (f : C(A, B)) (a₀ : A) : I × A ⊕ B → B :=
  Sum.elim (fun p => if p.1 = 1 then f p.2 else f a₀) id

theorem coneRetract_rel (f : C(A, B)) (a₀ : A) {x y : I × A ⊕ B}
    (h : ReducedConeRel f a₀ x y) : coneRetract f a₀ x = coneRetract f a₀ y := by
  rcases x with ⟨t, a⟩ | b <;> rcases y with ⟨t', a'⟩ | b'
  · exact h.elim
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [coneRetract]
    · simp [coneRetract]
    · simp [coneRetract]
  · exact h.elim
  · exact h.elim

/-- Non-degeneracy on `B`: the inclusion `i : B → C(f)` is injective, so the cone does not
identify two points of the target. -/
theorem mappingConeIncl_injective (f : C(A, B)) (a₀ : A) :
    Function.Injective (mappingConeIncl f a₀) := fun _ _ h =>
  congrArg (Quot.lift (coneRetract f a₀) fun _ _ => coneRetract_rel f a₀) h

open Classical in
/-- The map of `I × A ⊕ B` that remembers the points `t ∧ a` in the interior of the
cone, those with `0 < t < 1` and `a ≠ a₀`, and forgets all the others. It is constant on the
classes of `ReducedConeRel`. -/
def coneInterior (a₀ : A) : I × A ⊕ B → Option (I × A) :=
  Sum.elim (fun p => if p.1 = 0 ∨ p.1 = 1 ∨ p.2 = a₀ then none else some p) fun _ => none

theorem coneInterior_rel (f : C(A, B)) (a₀ : A) {x y : I × A ⊕ B}
    (h : ReducedConeRel f a₀ x y) : coneInterior (B := B) a₀ x = coneInterior a₀ y := by
  rcases x with ⟨t, a⟩ | b <;> rcases y with ⟨t', a'⟩ | b'
  · exact h.elim
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [coneInterior]
    · simp [coneInterior]
    · simp [coneInterior]
  · exact h.elim
  · exact h.elim

open Classical in
/-- The point `t ∧ a` of the cone is the point `b` of `B` exactly in the three cases of the
definition: at the cone point `t = 0` and along the segment over the base point `a = a₀`, where
`b` is the base point `f a₀`, and at the free end `t = 1`, where `b = f a`. -/
theorem mk_inl_eq_mappingConeIncl_iff (f : C(A, B)) (a₀ a : A) (t : I) (b : B) :
    (Quot.mk _ (.inl (t, a)) : ReducedCone f a₀) = mappingConeIncl f a₀ b ↔
      ((t = 0 ∨ a = a₀) ∧ b = f a₀) ∨ (t = 1 ∧ b = f a) := by
  constructor
  · intro h
    have hr := congrArg (Quot.lift (coneRetract f a₀) fun _ _ => coneRetract_rel f a₀) h
    have hi := congrArg (Quot.lift (coneInterior a₀) fun _ _ => coneInterior_rel f a₀) h
    change (if t = 1 then f a else f a₀) = b at hr
    change (if t = 0 ∨ t = 1 ∨ a = a₀ then none else some (t, a)) = none at hi
    by_cases h1 : t = 1
    · rw [if_pos h1] at hr
      exact Or.inr ⟨h1, hr.symm⟩
    · rw [if_neg h1] at hr
      by_cases h0 : t = 0 ∨ a = a₀
      · exact Or.inl ⟨h0, hr.symm⟩
      · rw [if_neg (by tauto)] at hi
        exact absurd hi (Option.some_ne_none _)
  · rintro (⟨h0 | h0, rfl⟩ | ⟨h1, rfl⟩)
    · exact Quot.sound (Or.inl ⟨h0, rfl⟩)
    · exact Quot.sound (Or.inr (Or.inl ⟨h0, rfl⟩))
    · exact Quot.sound (Or.inr (Or.inr ⟨h1, rfl⟩))

open Classical in
/-- Non-degeneracy of the interior: two points `t ∧ a` and `t' ∧ a'` with `0 < t < 1` and
`a ≠ a₀` are identified in the cone only if they are equal. -/
theorem mk_inl_injective_of_interior (f : C(A, B)) (a₀ : A) {t t' : I} {a a' : A}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (ha : a ≠ a₀)
    (h : (Quot.mk _ (.inl (t, a)) : ReducedCone f a₀) = Quot.mk _ (.inl (t', a'))) :
    (t, a) = (t', a') := by
  have hi := congrArg (Quot.lift (coneInterior a₀) fun _ _ => coneInterior_rel f a₀) h
  change (if t = 0 ∨ t = 1 ∨ a = a₀ then none else some (t, a)) =
    (if t' = 0 ∨ t' = 1 ∨ a' = a₀ then none else some (t', a')) at hi
  rw [if_neg (by tauto)] at hi
  by_cases h' : t' = 0 ∨ t' = 1 ∨ a' = a₀
  · rw [if_pos h'] at hi
    exact absurd hi (Option.some_ne_none _)
  · rw [if_neg h'] at hi
    exact Option.some_injective _ hi

/-- Example: the cone of a map out of a point is its target, the inclusion `i : B → C(f)` being
a bijection. -/
theorem mappingConeIncl_bijective_of_unique [Unique A] (f : C(A, B)) (a₀ : A) :
    Function.Bijective (mappingConeIncl f a₀) := by
  refine ⟨mappingConeIncl_injective f a₀, fun x => ?_⟩
  induction x using Quot.ind with
  | mk x =>
    rcases x with ⟨t, a⟩ | b
    · exact ⟨f a₀, ((mk_inl_eq_mappingConeIncl_iff f a₀ a t (f a₀)).2
        (Or.inl ⟨Or.inr (Subsingleton.elim _ _), rfl⟩)).symm⟩
    · exact ⟨b, rfl⟩

/-- In the cone of the identity of the two-point space `{false, true}` based at `false`, the
cone point `0 ∧ true` is the base point. -/
theorem mappingConeRel_bool_zero :
    Quot.mk (ReducedConeRel (ContinuousMap.id Bool) false) (Sum.inl (0, true)) =
      Quot.mk _ (Sum.inr false) :=
  Quot.sound (Or.inl ⟨rfl, rfl⟩)

/-- In the cone of the identity of `{false, true}` based at `false`, the point `½ ∧ false` over
the base point is the base point. -/
theorem mappingConeRel_bool_base :
    Quot.mk (ReducedConeRel (ContinuousMap.id Bool) false)
        (Sum.inl ((⟨1 / 2, by norm_num, by norm_num⟩ : I), false)) =
      Quot.mk _ (Sum.inr false) :=
  Quot.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- In the cone of the identity of `{false, true}`, the free end `1 ∧ true` is glued to the
point `true` of the target. -/
theorem mappingConeRel_bool_one :
    Quot.mk (ReducedConeRel (ContinuousMap.id Bool) false) (Sum.inl (1, true)) =
      Quot.mk _ (Sum.inr true) :=
  Quot.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- The cone of the identity of `{false, true}` keeps the two points of the target apart. -/
theorem mappingConeRel_bool_inr_ne :
    Quot.mk (ReducedConeRel (ContinuousMap.id Bool) false) (Sum.inr true) ≠
      Quot.mk _ (Sum.inr false) := fun h =>
  Bool.noConfusion (mappingConeIncl_injective (ContinuousMap.id Bool) false h)

/-- In the cone of the identity of `{false, true}` based at `false`, the interior point
`½ ∧ true` is not a point of the target. -/
theorem mappingConeRel_bool_interior_ne (b : Bool) :
    Quot.mk (ReducedConeRel (ContinuousMap.id Bool) false)
        (Sum.inl ((⟨1 / 2, by norm_num, by norm_num⟩ : I), true)) ≠
      Quot.mk _ (Sum.inr b) := fun h => by
  have h' := (mk_inl_eq_mappingConeIncl_iff (ContinuousMap.id Bool) false true
    (⟨1 / 2, by norm_num, by norm_num⟩ : I) b).1 h
  rcases h' with ⟨h0 | h0, -⟩ | ⟨h1, -⟩
  · exact absurd (congrArg Subtype.val h0) (by norm_num)
  · exact Bool.noConfusion h0
  · exact absurd (congrArg Subtype.val h1) (by norm_num)

end ConeRelation

end ContinuousMap.Sanity

namespace GenLoop.Sanity

variable {X : Type u} [TopologicalSpace X] {x : X} {d : ℕ}

/-- A collapsed point `(ω, s)` of `ΩX × I` evaluates to the basepoint. -/
theorem eval_collapsed (q : Path x x × I)
    (h : PointedTopCat.SuspensionCollapsed (Path.refl x) q) : q.1 q.2 = x := by
  rcases h with h | h | h
  · rw [h]; rfl
  · rw [h]; exact q.1.source
  · rw [h]; exact q.1.target

/-- Characterisation (2.5): `f̂ = ε ∘ (S¹ ∧ f)`, `ε : S¹ ∧ ΩX → X` the evaluation
`[ω, s] ↦ ω(s)`. -/
theorem eval_suspCube (p : GenLoop (Fin d) (Path x x) (Path.refl x)) (t : Fin (d + 1) → I) :
    Quot.lift (fun q : Path x x × I => q.1 q.2) (fun a b h =>
      (eval_collapsed a h.1).trans (eval_collapsed b h.2).symm) (suspCube p t) = loopCube p t :=
  rfl

/-- Characterisation: in degree `0`, `α` sends the loop `γ` to the cube `t ↦ γ(t₀)`. -/
theorem loopCube_zero (p : GenLoop (Fin 0) (Path x x) (Path.refl x)) (t : Fin 1 → I) :
    loopCube p t = p.1 default (t 0) :=
  congrArg (fun q => p.1 q (t 0)) (Subsingleton.elim _ _)

/-- Characterisation: in degree `0`, `S¹ ∧ −` sends the point `y` to the cube `t ↦ [y, t₀]`. -/
theorem suspCube_zero (p : GenLoop (Fin 0) X x) (t : Fin 1 → I) :
    suspCube p t = Quot.mk _ (p.1 default, t 0) :=
  congrArg (fun q => Quot.mk _ (p.1 q, t 0)) (Subsingleton.elim _ _)

/-- Characterisation: the loop homomorphism on classes sends the trivial class of `π_d(ΩX)` to the
trivial class of `π_{d+1}(X)`. -/
theorem loopMap_const :
    HomotopyGroup.loopMap (⟦GenLoop.const⟧ : HomotopyGroup (Fin d) (Path x x) (Path.refl x)) =
      ⟦GenLoop.const⟧ :=
  congrArg _ (GenLoop.ext _ _ fun _ => rfl)

/-- Characterisation: the suspension homomorphism on classes sends the trivial class of `π_d(X)` to
the trivial class of `π_{d+1}(S¹ ∧ X)`. -/
theorem suspMap_const :
    HomotopyGroup.suspMap (⟦GenLoop.const⟧ : HomotopyGroup (Fin d) X x) = ⟦GenLoop.const⟧ :=
  congrArg _ (GenLoop.ext _ _ fun _ => Quot.sound ⟨.inl rfl, .inr (.inl rfl)⟩)

/-- Dictionary: `S¹ ∧ −` on cubes uses the identification of `mappingConeProj`: `suspMap` sends
`[p]` to the class of the cube `t ↦ [t₁, p(t₂, …)]` of the printed `S¹ ∧ X` (circle coordinate
first, unreversed) moved by `printedSuspSwap`, the same swap as `mappingConeProj`; so
`δ = (S¹ ∧ −)⁻¹ ∘ p_*` takes no further twist (not proved here). -/
theorem suspMap_printedSuspSwap (p : GenLoop (Fin d) X x) :
    ∃ q : GenLoop (Fin (d + 1)) (Quot fun a b : X × I =>
        PointedTopCat.SuspensionCollapsed x a ∧ PointedTopCat.SuspensionCollapsed x b)
        (Quot.mk _ (x, 0)),
      (∀ t, q t = ContinuousMap.Sanity.printedSuspSwap x (Quot.mk _ (t 0, p (Fin.tail t)))) ∧
      HomotopyGroup.suspMap (⟦p⟧ : HomotopyGroup (Fin d) X x) = ⟦q⟧ :=
  ⟨suspCube p, fun _ => rfl, rfl⟩

end GenLoop.Sanity

namespace SymmetricSpectrum.HomotopySetting.Sanity

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

/-- Characterisation: `δ` followed by `S¹ ∧ −` is `p_*` (the definition of `δ` in (2.11)). -/
theorem naiveConeConnecting_comp (k : ℤ) {X Y : C} (f : X ⟶ Y) [IsIso ((S.naiveSusp k).app X)] :
    S.naiveConeConnecting k f ≫ (S.naiveSusp k).app X =
      (S.naive (1 + k)).map (S.coneProj.app (Arrow.mk f)) := by
  simp only [naiveConeConnecting]
  exact (Category.assoc _ _ _).trans ((congrArg (fun g => (S.naive (1 + k)).map
    (S.coneProj.app (Arrow.mk f)) ≫ g) (asIso ((S.naiveSusp k).app X)).inv_hom_id).trans
      (Category.comp_id _))

/-- Characterisation: `π̂_{1+k} Y → π̂_{1+k} C(f) → π̂_k X` is zero. -/
theorem coneIncl_comp_naiveConeConnecting (k : ℤ) {X Y : C} (f : X ⟶ Y)
    [IsIso ((S.naiveSusp k).app X)] :
    (S.naive (1 + k)).map (S.coneIncl.app (Arrow.mk f)) ≫ S.naiveConeConnecting k f = 0 := by
  have h : (S.naive (1 + k)).map (S.coneIncl.app (Arrow.mk f)) ≫
      (S.naive (1 + k)).map (S.coneProj.app (Arrow.mk f)) = 0 :=
    (S.exact_naive_cone (1 + k) f).toIsComplex.zero 1
  simp only [naiveConeConnecting]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (asIso ((S.naiveSusp k).app X)).inv) h).trans Limits.zero_comp)

/-- Characterisation: `π̂_{1+k} Y → π̂_{1+k} C(f) → π̂_k X` is exact at `π̂_{1+k} C(f)` (the long
exact sequence of the mapping cone). -/
theorem exact_coneIncl_naiveConeConnecting (k : ℤ) {X Y : C} (f : X ⟶ Y)
    [IsIso ((S.naiveSusp k).app X)] :
    (ShortComplex.mk ((S.naive (1 + k)).map (S.coneIncl.app (Arrow.mk f)))
      (S.naiveConeConnecting k f) (coneIncl_comp_naiveConeConnecting S k f)).Exact := by
  let e := asIso ((S.naiveSusp k).app X)
  refine (ShortComplex.exact_iff_of_iso ?_).2 ((S.exact_naive_cone (1 + k) f).exact 1)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (naiveConeConnecting_comp S k f).symm)

/-- Characterisation: `δ ∘ α = i_*` (the definition of `δ` in (2.15)). -/
theorem naiveLoop_comp_naiveFiberConnecting (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (S.naiveLoop k).hom.app Y ≫ S.naiveFiberConnecting k f =
      (S.naive k).map (S.fiberIncl.app (Arrow.mk f)) := by
  rw [naiveFiberConnecting, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  rfl

/-- Characterisation: `π̂_{1+k} X → π̂_{1+k} Y → π̂_k F(f)` is zero. -/
theorem map_comp_naiveFiberConnecting (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (S.naive (1 + k)).map f ≫ S.naiveFiberConnecting k f = 0 :=
  (S.exact_naive_fiber k f).toIsComplex.zero 1

/-- Characterisation: `δ` is natural in `f`: a commutative square `φ : f ⟶ g` gives
`δ_g ∘ π̂_{1+k}(φ_Y) = π̂_k(F(φ)) ∘ δ_f`. -/
theorem naiveFiberConnecting_naturality (k : ℤ) {f g : Arrow C} (φ : f ⟶ g) :
    (S.naive (1 + k)).map φ.right ≫ S.naiveFiberConnecting k g.hom =
      S.naiveFiberConnecting k f.hom ≫ (S.naive k).map (S.fiber.map φ) := by
  have h₁ := (S.naiveLoop k).inv.naturality φ.right
  have h₂ := congrArg (S.naive k).map (S.fiberIncl.naturality φ)
  simp only [Functor.map_comp] at h₂
  simp only [naiveFiberConnecting]
  rw [reassoc_of% h₁]
  exact congrArg ((S.naiveLoop k).inv.app f.right ≫ ·) h₂

/-- Characterisation: `δ_{Y/X} ∘ c_* = δ_{C(f)}`. -/
theorem map_comp_naiveQuotientConnecting (k : ℤ) {X Y Q : C} (f : X ⟶ Y)
    (c : S.cone.obj (Arrow.mk f) ⟶ Q) [IsIso ((S.naiveSusp k).app X)]
    [IsIso ((S.naive (1 + k)).map c)] :
    (S.naive (1 + k)).map c ≫ S.naiveQuotientConnecting k f c = S.naiveConeConnecting k f := by
  rw [naiveQuotientConnecting, asIso_inv, IsIso.hom_inv_id_assoc]

/-- Degenerate: for `Q = C(f)` and `c` the identity, `δ_{Y/X} = δ_{C(f)}`. -/
theorem naiveQuotientConnecting_id (k : ℤ) {X Y : C} (f : X ⟶ Y) [IsIso ((S.naiveSusp k).app X)] :
    S.naiveQuotientConnecting k f (𝟙 _) = S.naiveConeConnecting k f := by
  have h := map_comp_naiveQuotientConnecting S k f (𝟙 _)
  rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- Characterisation: `π̂_{1+k} Y → π̂_{1+k} Q → π̂_k X`, the first map induced by `Y → C(f) → Q`,
is zero (the long exact sequence of the quotient). -/
theorem coneIncl_comp_naiveQuotientConnecting (k : ℤ) {X Y Q : C} (f : X ⟶ Y)
    (c : S.cone.obj (Arrow.mk f) ⟶ Q) [IsIso ((S.naiveSusp k).app X)]
    [IsIso ((S.naive (1 + k)).map c)] :
    (S.naive (1 + k)).map (S.coneIncl.app (Arrow.mk f) ≫ c) ≫ S.naiveQuotientConnecting k f c =
      0 := by
  rw [Functor.map_comp, Category.assoc, map_comp_naiveQuotientConnecting]
  exact coneIncl_comp_naiveConeConnecting S k f

/-- The data `(Sᵏ ∧ −, map(Sᵏ, −), Sᵏ ∧ − ⊣ map(Sᵏ, −), Sᵏ ∧ −)` from which the generalized
loop homomorphisms `α_(k,p)` are formed. -/
structure SphereSmash (k : ℕ) where
  /-- The functor `Sᵏ ∧ −`. -/
  smash : C ⥤ C
  /-- The functor `map(Sᵏ, −)`. -/
  map : C ⥤ C
  /-- The adjunction `Sᵏ ∧ − ⊣ map(Sᵏ, −)`. -/
  adj : smash ⊣ map
  /-- The homomorphism `Sᵏ ∧ − : π̂_l X → π̂_{k+l}(Sᵏ ∧ X)`. -/
  naiveSmash (l : ℤ) : S.naive l ⟶ smash ⋙ S.naive (k + l)

/-- The degree of the target of `α_(k,1)`. -/
theorem genLoop_degree_zero (k : ℕ) (l : ℤ) :
    (k : ℤ) + l = (((0 : ℕ) : ℤ) + 1) * k + l := by
  simp

/-- The degree of the target of `α_(k,p+2)`. -/
theorem genLoop_degree_succ (k p : ℕ) (l : ℤ) :
    (((0 : ℕ) : ℤ) + 1) * k + (((p : ℤ) + 1) * k + l) =
      (((p + 1 : ℕ) : ℤ) + 1) * k + l := by
  push_cast
  ring

/-- The degree of the target of `α_(1,1)`. -/
theorem genLoop_degree_circle (l : ℤ) :
    1 + l = (((0 : ℕ) : ℤ) + 1) * ((1 : ℕ) : ℤ) + l := by
  simp

variable {S} in
/-- `map(Sᵏ, −)` applied `p + 1` times. -/
def SphereSmash.mapIter {k : ℕ} (T : SphereSmash S k) : ℕ → C → C
  | 0, Y => T.map.obj Y
  | p + 1, Y => T.mapIter p (T.map.obj Y)

variable {S} in
/-- `α_(k,1)`, that is `Sᵏ ∧ −` followed by the evaluation. -/
def SphereSmash.genLoopOne {k : ℕ} (T : SphereSmash S k) (l : ℤ) (Y : C) :
    (S.naive l).obj (T.map.obj Y) ⟶ (S.naive ((((0 : ℕ) : ℤ) + 1) * k + l)).obj Y :=
  (T.naiveSmash l).app (T.map.obj Y) ≫ (S.naive (k + l)).map (T.adj.counit.app Y) ≫
    eqToHom (congrArg (fun m => (S.naive m).obj Y) (genLoop_degree_zero k l))

variable {S} in
/-- `genLoop p` is the generalized loop homomorphism `α_(k,p+1)`. -/
def SphereSmash.genLoop {k : ℕ} (T : SphereSmash S k) : (p : ℕ) → (l : ℤ) → (Y : C) →
    ((S.naive l).obj (T.mapIter p Y) ⟶ (S.naive (((p : ℤ) + 1) * k + l)).obj Y)
  | 0, l, Y => T.genLoopOne l Y
  | p + 1, l, Y => T.genLoop p l (T.map.obj Y) ≫ T.genLoopOne _ Y ≫
      eqToHom (congrArg (fun m => (S.naive m).obj Y) (genLoop_degree_succ k p l))

/-- Characterisation: `α_(k,1)` is `Sᵏ ∧ −` followed by `ev_*`. -/
theorem genLoop_zero {k : ℕ} (T : SphereSmash S k) (l : ℤ) (Y : C) :
    T.genLoop 0 l Y = (T.naiveSmash l).app (T.map.obj Y) ≫
      (S.naive (k + l)).map (T.adj.counit.app Y) ≫
        eqToHom (congrArg (fun m => (S.naive m).obj Y) (genLoop_degree_zero k l)) :=
  rfl

/-- Characterisation: `α_(k,2)` is `α_(k,1)` at `map(Sᵏ, Y)` followed by `α_(k,1)` at `Y`. -/
theorem genLoop_one {k : ℕ} (T : SphereSmash S k) (l : ℤ) (Y : C) :
    T.genLoop 1 l Y = T.genLoop 0 l (T.map.obj Y) ≫ T.genLoop 0 _ Y ≫
      eqToHom (congrArg (fun m => (S.naive m).obj Y) (genLoop_degree_succ k 0 l)) :=
  rfl

/-- The `k = 1` carrier `(S¹ ∧ −, Ω, S¹ ∧ − ⊣ Ω, S¹ ∧ −)` of the setting. -/
def circleSmash : SphereSmash S 1 where
  smash := S.susp
  map := S.loop
  adj := S.adj
  naiveSmash l := S.naiveSusp l

/-- Characterisation: for `k = 1`, `α_(1,1) : π̂_l(ΩY) → π̂_{1+l} Y` is the loop isomorphism `α`
(the naive triangle and the triangle identity `ΩY → ΩΣΩY → ΩY`). -/
theorem genLoop_circleSmash (l : ℤ) (Y : C) :
    (circleSmash S).genLoop 0 l Y = (S.naiveLoop l).hom.app Y ≫
      eqToHom (congrArg (fun m => (S.naive m).obj Y) (genLoop_degree_circle l)) := by
  have key : (S.naiveSusp l).app (S.loop.obj Y) ≫ (S.naive (1 + l)).map (S.adj.counit.app Y) =
      (S.naiveLoop l).hom.app Y := by
    have h := S.naiveSusp_comp_naiveLoop_inv_app l (S.loop.obj Y)
    rw [← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom] at h
    have n := (S.naiveLoop l).hom.naturality (S.adj.counit.app Y)
    dsimp only [Functor.comp_map] at n
    rw [h, Category.assoc]
    erw [← n]
    rw [← Category.assoc, ← Functor.map_comp]
    erw [S.adj.right_triangle_components]
    erw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  refine (genLoop_zero S (circleSmash S) l Y).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg
    (fun q : (S.naive l).obj (S.loop.obj Y) ⟶ (S.naive (1 + l)).obj Y =>
      q ≫ eqToHom (congrArg (fun m => (S.naive m).obj Y) (genLoop_degree_circle l))) key)

/-- Three commutative squares side by side. -/
theorem comp_three_squares {D : Type u} [Category.{v} D] {A A' B B' E E' G G' : D}
    {p : A ⟶ A'} {a' : A' ⟶ B'} {a : A ⟶ B} {q : B ⟶ B'} {b' : B' ⟶ E'} {b : B ⟶ E}
    {r : E ⟶ E'} {e' : E' ⟶ G'} {e : E ⟶ G} {s : G ⟶ G'} (h₁ : p ≫ a' = a ≫ q)
    (h₂ : q ≫ b' = b ≫ r) (h₃ : r ≫ e' = e ≫ s) :
    p ≫ a' ≫ b' ≫ e' = (a ≫ b ≫ e) ≫ s := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- The identifications of equal degrees are natural. -/
theorem naive_map_comp_eqToHom {Y Y' : C} (g : Y ⟶ Y') {a b : ℤ} (h : a = b) :
    (S.naive a).map g ≫ eqToHom (congrArg (fun m => (S.naive m).obj Y') h) =
      eqToHom (congrArg (fun m => (S.naive m).obj Y) h) ≫ (S.naive b).map g := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Characterisation: `α_(k,1)` is natural in `Y`. -/
theorem genLoop_zero_naturality {k : ℕ} (T : SphereSmash S k) (l : ℤ) {Y Y' : C} (g : Y ⟶ Y') :
    (S.naive l).map (T.map.map g) ≫ T.genLoop 0 l Y' = T.genLoop 0 l Y ≫ (S.naive _).map g := by
  have h₁ : (S.naive l).map (T.map.map g) ≫ (T.naiveSmash l).app (T.map.obj Y') =
      (T.naiveSmash l).app (T.map.obj Y) ≫ (S.naive (k + l)).map (T.smash.map (T.map.map g)) :=
    (T.naiveSmash l).naturality (T.map.map g)
  have h₂ : (S.naive (k + l)).map (T.smash.map (T.map.map g)) ≫
      (S.naive (k + l)).map (T.adj.counit.app Y') =
        (S.naive (k + l)).map (T.adj.counit.app Y) ≫ (S.naive (k + l)).map g :=
    ((S.naive (k + l)).map_comp (T.smash.map (T.map.map g)) (T.adj.counit.app Y')).symm.trans
      ((congrArg (S.naive (k + l)).map (T.adj.counit.naturality g)).trans
        ((S.naive (k + l)).map_comp (T.adj.counit.app Y) g))
  have h := comp_three_squares h₁ h₂ (naive_map_comp_eqToHom S g (genLoop_degree_zero k l))
  exact h

end SymmetricSpectrum.HomotopySetting.Sanity

namespace SymmetricSpectrum.HomotopySetting.Sanity.GradedPrep

open Limits

/-- ℤ-graded abelian groups. -/
abbrev Gr : Type 1 := Discrete ℤ ⥤ AddCommGrpCat.{0}

/-- `k ↦ 1 + k` on `Discrete ℤ`, inverse `k ↦ k - 1`. -/
def succEquiv : Discrete ℤ ≌ Discrete ℤ :=
  Discrete.equivalence ⟨fun k => 1 + k, fun k => k - 1, fun k => by simp, fun k => by simp⟩

/-- The shift equivalence of `Gr`: `(S¹ ∧ X)_k = X_{k-1}`, inverse `(ΩX)_k = X_{1+k}`. -/
def shiftEquiv : Gr ≌ Gr := succEquiv.congrLeft

/-- `ker a × coker b`. -/
def kc {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (a.hom.ker × (D ⧸ b.hom.range))

/-- The map `ker a × coker b → ker a' × coker b'` of compatible squares. -/
def kcMap {A B C D A' B' C' D' : AddCommGrpCat.{0}} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : kc a b ⟶ kc a' b' :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    ((p.hom.comp a.hom.ker.subtype).codRestrict a'.hom.ker fun x => by
      change a' (p x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply, x.2, map_zero])
    (QuotientAddGroup.map _ _ s.hom fun _ ⟨x, hx⟩ =>
      ⟨r x, by rw [← hx, ← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply]⟩))

/-- The homotopy fibre `F(f)_k = ker f_k × coker f_{1+k}`. -/
def fib (f : Arrow Gr) : Gr :=
  Discrete.functor fun k => kc (f.hom.app ⟨k⟩) (f.hom.app ⟨1 + k⟩)

/-- The homotopy fibre on arrows. -/
def fibFunctor : Arrow Gr ⥤ Gr where
  obj := fib
  map φ := Discrete.natTrans fun k => kcMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨1 + k.as⟩) (φ.right.app ⟨1 + k.as⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨_, y⟩
    induction y using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨_, y⟩
    induction y using QuotientAddGroup.induction_on
    rfl

/-- `coker a × ker b`. -/
def ck {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of ((B ⧸ a.hom.range) × b.hom.ker)

/-- The map `coker a × ker b → coker a' × ker b'` of compatible squares. -/
def ckMap {A B C D A' B' C' D' : AddCommGrpCat.{0}} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : ck a b ⟶ ck a' b' :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    (QuotientAddGroup.map _ _ q.hom fun _ ⟨x, hx⟩ =>
      ⟨p x, by rw [← hx, ← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply]⟩)
    ((r.hom.comp b.hom.ker.subtype).codRestrict b'.hom.ker fun x => by
      change b' (r x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply, x.2, map_zero]))

/-- The mapping cone `C(f)_k = coker f_k × ker f_{k-1}`. -/
def cone (f : Arrow Gr) : Gr :=
  Discrete.functor fun k => ck (f.hom.app ⟨k⟩) (f.hom.app ⟨k - 1⟩)

/-- The mapping cone on arrows. -/
def coneFunctor : Arrow Gr ⥤ Gr where
  obj := cone
  map φ := Discrete.natTrans fun k => ckMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨k.as - 1⟩) (φ.right.app ⟨k.as - 1⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨y, _⟩
    induction y using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨y, _⟩
    induction y using QuotientAddGroup.induction_on
    rfl

/-- `S¹ ∧ −`: `(S¹ ∧ X)_k = X_{k-1}`. -/
abbrev susp : Gr ⥤ Gr := shiftEquiv.functor

/-- `Ω`: `(ΩX)_k = X_{1+k}`. -/
abbrev loop : Gr ⥤ Gr := shiftEquiv.inverse

/-- `π_k X = X_k`. -/
abbrev naive (k : ℤ) : Gr ⥤ AddCommGrpCat.{0} := (evaluation _ _).obj ⟨k⟩

/-- The morphism `a ⟶ b` of `Discrete ℤ` for `a = b`. -/
def dh {a b : Discrete ℤ} (h : a.as = b.as) : a ⟶ b := eqToHom (Discrete.ext h)

/-- The inclusion `D → coker b → ker a × coker b`. -/
def kcIncl {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : D ⟶ kc a b :=
  AddCommGrpCat.ofHom ((AddMonoidHom.inr _ _).comp (QuotientAddGroup.mk' _))

/-- The projection `ker a × coker b → A`. -/
def kcProj {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : kc a b ⟶ A :=
  AddCommGrpCat.ofHom (a.hom.ker.subtype.comp (AddMonoidHom.fst _ _))

/-- The inclusion `B → coker a → coker a × ker b`. -/
def ckIncl {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : B ⟶ ck a b :=
  AddCommGrpCat.ofHom ((AddMonoidHom.inl _ _).comp (QuotientAddGroup.mk' _))

/-- The projection `coker a × ker b → C`. -/
def ckProj {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : ck a b ⟶ C :=
  AddCommGrpCat.ofHom (b.hom.ker.subtype.comp (AddMonoidHom.snd _ _))

/-- The inclusion `i : ΩY → F(f)`, `y ↦ (0, [y])`. -/
def fiberIncl : Arrow.rightFunc ⋙ loop ⟶ fibFunctor where
  app f := Discrete.natTrans fun k => kcIncl (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext (Subtype.ext (map_zero _).symm) rfl

/-- The projection `p : F(f) → X`, `(x, c) ↦ x`. -/
def fiberProj : fibFunctor ⟶ Arrow.leftFunc where
  app f := Discrete.natTrans fun k => kcProj (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- The inclusion `Y → C(f)`, `y ↦ ([y], 0)`. -/
def coneIncl : Arrow.rightFunc ⟶ coneFunctor where
  app f := Discrete.natTrans fun k => ckIncl (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext rfl (Subtype.ext (map_zero _).symm)

/-- The projection `C(f) → S¹ ∧ X`, `(c, x) ↦ x`. -/
def coneProj : coneFunctor ⟶ Arrow.leftFunc ⋙ susp where
  app f := Discrete.natTrans fun k => ckProj (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- Transport of kernels along a morphism of degrees. -/
def kerTr {X Y : Gr} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) :
    (f.app a).hom.ker →+ (f.app b).hom.ker :=
  ((X.map g).hom.comp (f.app a).hom.ker.subtype).codRestrict _ fun x => by
    change f.app b (X.map g x.1) = 0
    rw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply, x.2, map_zero]

/-- `F(f)_k → (Ω C(f))_k`, `(x, c) ↦ (-c, x)`. -/
def fiberToLoopConeApp (f : Arrow Gr) (k : Discrete ℤ) :
    kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) ⟶
      ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) :=
  AddCommGrpCat.ofHom (AddMonoidHom.prod ((-AddMonoidHom.id _).comp (AddMonoidHom.snd _ _))
    ((kerTr f.hom (dh (by simp))).comp (AddMonoidHom.fst _ _)))

/-- The inverse of `fiberToLoopConeApp`, `(c, x) ↦ (x, -c)`. -/
def fiberToLoopConeInv (f : Arrow Gr) (k : Discrete ℤ) :
    ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) ⟶
      kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) :=
  AddCommGrpCat.ofHom (AddMonoidHom.prod ((kerTr f.hom (dh (by simp))).comp (AddMonoidHom.snd _ _))
    ((-AddMonoidHom.id _).comp (AddMonoidHom.fst _ _)))

/-- The comparison `F(f) → Ω C(f)`. -/
def fiberToLoopCone : fibFunctor ⟶ coneFunctor ⋙ loop where
  app f := Discrete.natTrans fun k => fiberToLoopConeApp f k
  naturality f g φ := by
    ext k ⟨x, c⟩
    induction c using QuotientAddGroup.induction_on
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change QuotientAddGroup.mk (-_) = QuotientAddGroup.mk (φ.right.app _ (-_))
      rw [map_neg]
    · exact (NatTrans.naturality_apply φ.left _ x.1).symm

/-- The part of `ℤ` in degree `j` of `F_m Sⁿ`: all of `ℤ` if `j = n - m`, else `0`. -/
def freeSub (m n : ℕ) (j : ℤ) : AddSubgroup ℤ where
  carrier := {z | j ≠ (n : ℤ) - m → z = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

/-- The free spectrum `F_m Sⁿ`: `ℤ` in degree `n - m`, `0` elsewhere. -/
def free (m n : ℕ) : Gr := Discrete.functor fun j => AddCommGrpCat.of (freeSub m n j)

/-- The generator of `(F_m Sⁿ)_{n-m} = ℤ`. -/
def freeGen (m n : ℕ) : freeSub m n ((n : ℤ) - m) := ⟨1, fun h => absurd rfl h⟩

/-- The map `F_m Sⁿ → X` classifying `x ∈ X_{n-m}`. -/
def freeMap (m n : ℕ) (X : Gr) (x : X.obj ⟨(n : ℤ) - m⟩) : free m n ⟶ X :=
  Discrete.natTrans fun j => AddCommGrpCat.ofHom
    { toFun := fun g => if h : j.as = (n : ℤ) - m then (g : ℤ) • X.map (dh h.symm) x else 0
      map_zero' := by split_ifs <;> simp
      map_add' := fun g g' => by split_ifs <;> simp [add_smul] }

/-- Any two morphisms of `Discrete ℤ` with the same ends act alike. -/
theorem map_eq_map (X : Gr) {a b : Discrete ℤ} (g g' : a ⟶ b) : X.map g = X.map g' :=
  congrArg X.map (Subsingleton.elim _ _)

/-- Transporting a kernel element there and back is the identity. -/
theorem kerTr_kerTr {X Y : Gr} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) (g' : b ⟶ a)
    (x : (f.app a).hom.ker) : kerTr f g' (kerTr f g x) = x := by
  refine Subtype.ext ?_
  change X.map g' (X.map g x.1) = x.1
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, map_eq_map X _ (𝟙 _), X.map_id]
  rfl

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D) (w : ∀ x, b (a x) = 0)
    (h : ∀ y, b y = 0 → ∃ x, a x = y) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃)
    (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact) (h₂ : (ComposableArrows.mk₂ b c).Exact)
    (h₃ : (ComposableArrows.mk₂ c d).Exact) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- The graded model of the homotopy setting: `π̂_k X = X_k`, `S¹ ∧ −` and `Ω` the degree shifts,
`F(f)_k = ker f_k × coker f_{1+k}`, `C(f)_k = coker f_k × ker f_{k-1}`. -/
def gradedSetting : HomotopySetting.{0} Gr where
  naive := naive
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h := by
    have : ∀ k, IsIso (f.app k) := fun k => h k.as
    exact (NatIso.isIso_of_isIso_app f : IsIso f)
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive k _ _ f hf _ _ := by
    have : IsIso f := hf
    exact (inferInstance : IsIso ((naive k).map f))
  susp := susp
  loop := loop
  adj := shiftEquiv.toAdjunction
  stableEquivalence_susp f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (susp.map f))
  stableEquivalence_loop f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (loop.map f))
  stableEquivalence_unit X := (inferInstance : IsIso (shiftEquiv.unit.app X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp k :=
    { app := fun X => X.map (dh (show k = 1 + k - 1 by omega))
      naturality := fun _ _ f => (f.naturality _).symm }
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app k X := by
    simp [shiftEquiv]
    exact map_eq_map X _ _
  free := free
  freeClass m n X f := f.app ⟨(n : ℤ) - m⟩ (freeGen m n)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective m n X _ x := ⟨freeMap m n X x, by
    change (if h : (n : ℤ) - m = (n : ℤ) - m then ((1 : ℤ)) • X.map (dh h.symm) x else 0) = x
    rw [dif_pos rfl, one_smul, dh, eqToHom_refl, X.map_id]
    rfl⟩
  sphere := free 0 0
  sphereIso := Iso.refl _
  fiber := fibFunctor
  fiberIncl := fiberIncl
  fiberProj := fiberProj
  exact_naive_fiber k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _ (fun x => x.1.2) (fun y hy => ⟨(⟨y, hy⟩, 0), rfl⟩)
    · exact exact_mk₂ _ _
        (fun x => Prod.ext rfl ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩))
        (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.snd hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.2
        exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (fibFunctor.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := coneFunctor
  coneIncl := coneIncl
  coneProj := coneProj
  exact_naive_cone k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _
        (fun x => Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩) rfl)
        (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.fst hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.1
        exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩)
    · exact exact_mk₂ _ _ (fun x => x.2.2) (fun y hy => ⟨(0, ⟨y, hy⟩), rfl⟩)
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (coneFunctor.map φ))
  fiberToLoopCone := fiberToLoopCone
  stableEquivalence_fiberToLoopCone f := by
    have : ∀ k, IsIso ((fiberToLoopCone.app f).app k) := fun k =>
      ⟨fiberToLoopConeInv f k, by
        ext ⟨x, c⟩
        exact Prod.ext (kerTr_kerTr _ _ _ x) (neg_neg c), by
        ext ⟨c, x⟩
        exact Prod.ext (neg_neg c) (kerTr_kerTr _ _ _ x)⟩
    exact (NatIso.isIso_of_isIso_app (fiberToLoopCone.app f) : IsIso _)
  map_fiberIncl_comp_fiberToLoopCone k f := by
    ext y
    exact Prod.ext rfl (Subtype.ext ((map_zero _).trans neg_zero.symm))
  map_fiberToLoopCone_comp_loop_map_coneProj k f := by
    ext x
    change (f.left.map (dh (show k = 1 + k - 1 by omega))) x.1.1 =
      (shiftEquiv.unit.app f.left).app ⟨k⟩ x.1.1
    simp [shiftEquiv]
    rw [map_eq_map f.left (succEquiv.unit.app _) (dh (show k = 1 + k - 1 by omega))]
    rfl

end SymmetricSpectrum.HomotopySetting.Sanity.GradedPrep

namespace SymmetricSpectrum.HomotopySetting.Sanity

/-- Witness: the `k = 1` carrier `(S¹ ∧ −, Ω, S¹ ∧ − ⊣ Ω, S¹ ∧ −)` of Schwede (6.49) in the graded
model, where `S¹ ∧ −` is the degree shift `(S¹ ∧ X)_k = X_{k-1}` (not the identity), `Ω` its
inverse, the adjunction that of the shift equivalence, and `S¹ ∧ − : π̂_l X → π̂_{1+l}(S¹ ∧ X)` the
identification `X_l = X_{(1+l)-1}`; `α_(1,1)` is the loop isomorphism (`genLoop_circleSmash`).
Catalogue: ht-con-generalized-loop-isomorphism-k-p. -/
def shift_prepWitness : SphereSmash GradedPrep.gradedSetting 1 :=
  circleSmash GradedPrep.gradedSetting

/-- Non-degeneracy: the witness's `S¹ ∧ −` shifts degrees, `(S¹ ∧ X)_k = X_{k-1}`.
Catalogue: ht-con-generalized-loop-isomorphism-k-p. -/
theorem shift_prepWitness_smash_obj (X : GradedPrep.Gr) (k : ℤ) :
    (shift_prepWitness.smash.obj X).obj ⟨k⟩ = X.obj ⟨k - 1⟩ :=
  rfl

/-- Non-degeneracy: `S¹ ∧ 𝕊` (with `𝕊 = ℤ` in degree `0`) is non-zero in degree `1`, where `𝕊` is
zero; so the witness's `S¹ ∧ −` is not the identity.
Catalogue: ht-con-generalized-loop-isomorphism-k-p. -/
theorem shift_prepWitness_smash_ne_zero :
    ∃ x : (shift_prepWitness.smash.obj (GradedPrep.free 0 0)).obj ⟨1⟩, x ≠ 0 :=
  ⟨(⟨1, fun h => absurd (by norm_num) h⟩ : GradedPrep.freeSub 0 0 (1 - 1)),
    fun h => one_ne_zero (α := ℤ) (congrArg Subtype.val h)⟩

end SymmetricSpectrum.HomotopySetting.Sanity

namespace SSet.SymmetricSpectrum.Sanity

open MonoidalCategory CartesianMonoidalCategory Simplicial

/-- Agreement (A12 iii): the library's `suspension`/`loop` of a symmetric spectrum
of simplicial sets are Schwede's. `(ΩX)ₙ = Ω(Xₙ)` is the based loop object of `Xₙ`; `Σₙ` acts on
`Ω(Xₙ)` through its action on `Xₙ` and trivially on the circle (postcomposition only); the
structure map sends `ω ∧ t` to the loop `s ↦ σₙ(ω(s) ∧ t)`, i.e. `(ΩX)ₙ ∧ S¹ → Ω(Xₙ ∧ S¹)`,
`l ∧ t ↦ (s ↦ l(s) ∧ t)`, followed by `Ω(σₙ)`; and `(S¹ ∧ X)ₙ = Xₙ ∧ S¹`.
Catalogue: ht-def-loop-spectrum. -/
theorem loop_suspension_agreement (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) :
    (SSet.SymmetricSpectrum.loop X).X n = SSet.loopLevel (X.X n) (X.base n) ∧
    (SSet.SymmetricSpectrum.suspension X).X n = SSet.smashCube (X.X n) (X.base n) 1 ∧
    (∀ (k : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin n))
      (ω : (SSet.loopLevel (X.X n) (X.base n)).obj k),
        (((SSet.SymmetricSpectrum.loop X).act n γ).hom.app k ω).1 = ω.1 ≫ (X.act n γ).hom) ∧
    ∀ (k : SimplexCategoryᵒᵖ) (ω : (SSet.loopLevel (X.X n) (X.base n)).obj k)
      (t : Δ[1].obj k),
        (((SSet.SymmetricSpectrum.loop X).σ n).app k
          (@Prod.mk ((SSet.loopLevel (X.X n) (X.base n)).obj k) (Δ[1].obj k) ω t)).1 =
            lift ω.1 (fst _ _ ≫ yonedaEquiv.symm t) ≫ X.σ n :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end SSet.SymmetricSpectrum.Sanity
