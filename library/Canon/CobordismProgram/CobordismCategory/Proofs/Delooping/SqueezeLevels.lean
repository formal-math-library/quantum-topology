import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.NullLevels
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Squeeze
import Canon.CobordismProgram.Stabilisation.Proofs.LoopClass
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Empty levels and levels empty over the unit ball

Squeezing the first coordinates into the unit ball keeps heights and shrinks windows.  So the
families with chains of empty levels have in each degree the homotopy type of those with chains
of levels empty over the unit ball, for the families bounded below and for those of members
joined to the empty one.

## Main definitions

* `CobordismProgram.Delooping.IsSqueezable`: classes closed under squeezing.
* `CobordismProgram.Delooping.emptyToWindow`: the inclusion.

## Main results

* `CobordismProgram.Delooping.isSqueezable_lowerClass`, `isSqueezable_nullClass`.
* `CobordismProgram.Delooping.isWeakEquivalence_emptyToWindow`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter CobordismProgram.Submanifolds
open Canon (TopologicalSimplex)
open FamilyClass (intervalPoint simplexMap simplexMap_map intervalPoint_simplexMap_const)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {i : Fin N} {d : ℕ}

variable (i) in
/-- The point with given first `i` coordinates and the others zero. -/
def pad : EuclideanSpace ℝ (Fin (i : ℕ)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((EuclideanSpace.equiv (Fin N) ℝ).symm : (Fin N → ℝ) →L[ℝ] _).comp
    (ContinuousLinearMap.pi fun l =>
      if h : (l : ℕ) < i then EuclideanSpace.proj ⟨l, h⟩ else 0)

/-- The padded vector in the first coordinates. -/
theorem pad_of_lt {l : Fin N} (h : (l : ℕ) < i) (y : EuclideanSpace ℝ (Fin (i : ℕ))) :
    pad i y l = y ⟨l, h⟩ := by
  simp [pad, show l < i from h]

/-- The padded vector in the other coordinates. -/
theorem pad_of_le {l : Fin N} (h : (i : ℕ) ≤ l) (y : EuclideanSpace ℝ (Fin (i : ℕ))) :
    pad i y l = 0 := by
  simp [pad, show ¬l < i from h.not_gt]

/-- Padding is a section of the horizontal part. -/
theorem horizontal_pad (y : EuclideanSpace ℝ (Fin (i : ℕ))) : horizontal i (pad i y) = y :=
  PiLp.ext fun j => (horizontal_apply i _ j).trans (pad_of_lt j.2 y)

/-- The squeeze keeps the higher coordinates. -/
theorem squeeze_apply_of_le {l : Fin N} (h : (i : ℕ) ≤ l) (t : ℝ)
    (e : EuclideanSpace ℝ (Fin N)) : squeeze (horizontal i) (pad i) t e l = e l := by
  simp [squeeze, pad_of_le h]

/-- The squeeze increases no coordinate. -/
theorem abs_squeeze_apply_le (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) (l : Fin N) :
    |squeeze (horizontal i) (pad i) t e l| ≤ |e l| := by
  by_cases h : (l : ℕ) < i
  · have e₁ : squeeze (horizontal i) (pad i) t e l =
        squeezeFactor t (horizontal i e) * e l := by
      simp [squeeze, pad_of_lt h, horizontal_apply]
      ring
    rw [e₁, abs_mul, abs_of_pos (squeezeFactor_pos _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (squeezeFactor_le_one _ _)
  · rw [squeeze_apply_of_le (not_lt.1 h)]

variable (i) in
/-- The member squeezed in the first `i` coordinates. -/
def squeezeAt (t : ℝ) : Member D → Member D := squeezeMember (horizontal i) (pad i) t

/-- A squeezed point comes from a point whose coordinates are no larger. -/
theorem exists_of_mem_squeezeAt {t : ℝ} {μ : Member D} {e : EuclideanSpace ℝ (Fin N)}
    (he : e ∈ carrier (squeezeAt i t μ)) :
    ∃ z ∈ carrier μ, ‖horizontal i z‖ ≤ ‖horizontal i e‖ ∧ (t = 1 → ‖horizontal i z‖ ≤ 1) ∧
      (∀ l : Fin N, (i : ℕ) ≤ l → z l = e l) ∧ ∀ l, |z l| ≤ |e l| :=
  ⟨squeeze (horizontal i) (pad i) t e, (mem_carrier_squeezeMember (horizontal i) (pad i)).1 he,
    norm_squeeze_le horizontal_pad t e, fun ht => by
      subst ht
      exact (norm_squeeze_one_lt horizontal_pad e).le,
    fun _ hl => squeeze_apply_of_le hl t e, abs_squeeze_apply_le t e⟩

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {v : P → Member D} {f : P' → P}
  {τ : P' → ℝ}

/-- Squeezed confined families are confined families. -/
theorem isMember_squeezeAt {k : ℕ} (hk : (i : ℕ) ≤ k) (hv : (confinedClass D d k).IsMember v)
    (hf : Continuous f) (hτ : Continuous τ) :
    (confinedClass D d k).IsMember fun s => squeezeAt i (τ s) (v (f s)) := by
  refine ⟨isFamily_squeezeMember horizontal_pad hv.1 hf hτ, fun s₀ R => ?_⟩
  obtain ⟨C, hC⟩ := hv.2 (f s₀) R
  refine ⟨C, (hf.continuousAt.eventually hC).mono fun s hs e he hR l hl => ?_⟩
  obtain ⟨z, hz, -, -, hzl, hzle⟩ := exists_of_mem_squeezeAt he
  exact hzl l (hk.trans hl) ▸ hs z hz (fun m hm => (hzle m).trans (hR m hm)) l hl

/-- Squeezed families stay bounded below. -/
theorem isBoundedBelow_squeezeAt (hb : IsBoundedBelow i v) (hf : Continuous f) :
    IsBoundedBelow i fun s => squeezeAt i (τ s) (v (f s)) := fun s₀ R => by
  obtain ⟨c, hc⟩ := hb (f s₀) R
  refine ⟨c, (hf.continuousAt.eventually hc).mono fun s hs e he hR => ?_⟩
  obtain ⟨z, hz, -, -, hzl, hzle⟩ := exists_of_mem_squeezeAt he
  exact hzl i le_rfl ▸ hs z hz fun m hm => (hzle m).trans (hR m hm)

/-- Squeezing with a continuous strength keeps a class. -/
def IsSqueezable (i : Fin N) (G : FamilyClass (Member D)) : Prop :=
  ∀ {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] (v : P → Member D) (f : P' → P)
    (τ : P' → ℝ), G.IsMember v → Continuous f → Continuous τ →
      G.IsMember fun s => squeezeAt i (τ s) (v (f s))

variable (D i d)

/-- The lower class can be squeezed. -/
theorem isSqueezable_lowerClass : IsSqueezable i (lowerClass D i d) :=
  fun _ _ _ hv hf hτ => ⟨isMember_squeezeAt (Nat.le_succ _) hv.1 hf hτ,
    isBoundedBelow_squeezeAt hv.2 hf⟩

/-- The null class can be squeezed. -/
theorem isSqueezable_nullClass : IsSqueezable i (nullClass D i d) := fun v f τ hv hf hτ => by
  refine ⟨isMember_squeezeAt (Nat.le_succ _) hv.1 hf hτ, fun s => IsJoined.trans ?_ (hv.2 (f s))⟩
  refine IsJoined.symm ⟨fun u => squeezeAt i (τ s * u) (v (f s)),
    isMember_squeezeAt (f := fun _ : I => f s) (τ := fun u : I => τ s * u) (Nat.le_succ _) hv.1
      continuous_const (continuous_const.mul continuous_subtype_val), ?_, by simp⟩
  simp [squeezeAt]

variable {D} (G : FamilyClass (Member D))

/-- Squeezing by one minus the time on families with levels. -/
def squeezeLevels (hG : IsSqueezable i G) {C : ℝ → Member D → Prop}
    (hC : ∀ a t μ, C a μ → C a (squeezeAt i t μ)) (p : SimplexCategoryᵒᵖ) :
    (levels G C).obj p ⊗ Δ[1] ⟶ (levels G C).obj p where
  app L := ↾fun z => ⟨z.1.1,
    ⟨fun s => squeezeAt i (1 - (intervalPoint (simplexMap z.2 s) : ℝ)) (z.1.2.1 s),
      hG _ id _ z.1.2.2.1 continuous_id (continuous_const.sub
        (continuous_subtype_val.comp (intervalPoint.comp (simplexMap z.2)).continuous)),
      fun s k => hC _ _ _ (z.1.2.2.2 s k)⟩⟩
  naturality L L' α := by
    ext z
    refine sigmaSpace_ext (rfl : z.1.1 = z.1.1) (funext fun s => ?_)
    exact congrFun (congrArg (squeezeAt i) (congrArg (fun u : I => 1 - (u : ℝ))
      (congrArg intervalPoint (simplexMap_map α z.2 s)))) _

/-- Empty levels are empty over the unit ball. -/
def emptyToWindow : levels G (EmptyAt (height i)) ⟶ levels G (WindowEmptyAt D i) where
  app _ :=
    { app := fun _ => ↾fun x : Σ _, _ => (⟨x.1, x.2.1, x.2.2.1,
        fun s k e he _ => x.2.2.2 s k e he⟩ : Σ _, _)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

variable {i G}

/-- In each degree empty levels and levels empty over the unit ball give the same homotopy
type. -/
theorem isWeakEquivalence_emptyToWindow (hG : IsSqueezable i G) (p : SimplexCategoryᵒᵖ) :
    Canon.IsWeakEquivalence ((emptyToWindow i G).app p) := by
  let F := fun c : Fin (p.unop.len + 1) →o ℝ => levelClass G (EmptyAt (height i)) c
  let F' := fun c : Fin (p.unop.len + 1) →o ℝ => levelClass G (WindowEmptyAt D i) c
  have h₁ : ∀ {Q : Type} [TopologicalSpace Q] {c} (v : Q → Member D), (F' c).IsMember v →
      ∀ (τ : Q → ℝ), Continuous τ → (∀ s, τ s = 1) →
        (F c).IsMember fun s => squeezeAt i (τ s) (v s) :=
    fun v hv τ hτ hτ1 => ⟨hG v id τ hv.1 continuous_id hτ, fun s k e he hk => by
      obtain ⟨z, hz, -, hz1, hzl, -⟩ := exists_of_mem_squeezeAt he
      exact hv.2 s k z hz (hz1 (hτ1 s)) ((hzl i le_rfl).trans hk)⟩
  let g : (levels G (WindowEmptyAt D i)).obj p ⟶ (levels G (EmptyAt (height i))).obj p :=
    { app := fun L => ↾fun x : Σ _, _ => (⟨x.1, fun s => squeezeAt i 1 (x.2.1 s),
        h₁ x.2.1 x.2.2 _ continuous_const fun _ => rfl⟩ : Σ _, _)
      naturality := fun _ _ _ => rfl }
  have hE : ∀ a t μ, EmptyAt (height i) a μ → EmptyAt (height i) a (squeezeAt i t μ) :=
    fun a t μ hμ e he hk => by
      obtain ⟨y, hy, -, -, hyl, -⟩ := exists_of_mem_squeezeAt (D := D) he
      exact hμ y hy ((hyl i le_rfl).trans hk)
  have hW : ∀ a t μ, WindowEmptyAt D i a μ → WindowEmptyAt D i a (squeezeAt i t μ) :=
    fun a t μ hμ e he hn hk => by
      obtain ⟨y, hy, hyn, -, hyl, -⟩ := exists_of_mem_squeezeAt he
      exact hμ y hy (hyn.trans hn) ((hyl i le_rfl).trans hk)
  have h0 : ∀ (L : SimplexCategoryᵒᵖ) (s : TopologicalSimplex L.unop.len),
      (1 : ℝ) - intervalPoint (simplexMap (SSet.stdSimplex.const 1 0 L : (Δ[1] : SSet.{0}).obj L) s)
        = 1 := fun L s => by simp [intervalPoint_simplexMap_const]
  have h1 : ∀ (L : SimplexCategoryᵒᵖ) (s : TopologicalSimplex L.unop.len),
      (1 : ℝ) - intervalPoint (simplexMap (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L) s)
        = 0 := fun L s => by simp [intervalPoint_simplexMap_const]
  refine .of_homotopy_inverse _ g ?_ ?_
  · refine { h := squeezeLevels i G hG hE p, h₀ := ?_, h₁ := ?_, rel := ?_ }
    · ext L x
      exact sigmaSpace_ext (rfl : x.1 = x.1) (funext fun s => congrFun (congrArg (squeezeAt i) (h0 L s)) _)
    · ext L x
      exact sigmaSpace_ext (rfl : x.1 = x.1) (funext fun s =>
        (congrFun (congrArg (squeezeAt i) (h1 L s)) _).trans (squeezeMember_zero _ _ _))
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · refine { h := squeezeLevels i G hG hW p, h₀ := ?_, h₁ := ?_, rel := ?_ }
    · ext L x
      exact sigmaSpace_ext (rfl : x.1 = x.1) (funext fun s => congrFun (congrArg (squeezeAt i) (h0 L s)) _)
    · ext L x
      exact sigmaSpace_ext (rfl : x.1 = x.1) (funext fun s =>
        (congrFun (congrArg (squeezeAt i) (h1 L s)) _).trans (squeezeMember_zero _ _ _))
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

end CobordismProgram.Delooping
