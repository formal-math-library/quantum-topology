/-
The dimension of the cocycles of a surface group and the simple points of its representations.
-/
import Canon.Lemmas.Goldman.Ergodicity.Density
import Canon.Lemmas.Goldman.Symplectic.InvariantForm
import Canon.Lemmas.Goldman.Symplectic.Parametrization
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Canon.Lemmas.SU2Rep.Invariants
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Simple points of the representations of a surface group

For the group of a closed surface of genus `g` and an invariant nondegenerate form on the Lie
algebra, Goldman computes the dimension of the Zariski tangent space of `Hom(π, G)` at `φ` (page
204) and reads off the simple points.  Both facts are proved here for `Goldman.IsSmoothPoint` and
`Goldman.minimalInfinitesimalCentralizer`.

## Main results

* `Checks.finrank_cocycles₁_surfaceGroup`: the 1-cocycles have dimension
  `(2g - 1) dim V + dim V^Γ`.
* `Checks.finrank_H1_surfaceGroup`: `dim H¹ = (2g - 2) dim V + 2 dim V^Γ`.
* `Checks.h1_surfaceGroup`: `h¹(ρ) = 6g - 6 + 2 h⁰(ρ)` for a representation in `SU(2)`.
* `Checks.isSmoothPoint_iff_mem_minimalInfinitesimalCentralizer`: for `g ≥ 2` and a compact
  connected group the simple points are the representations with minimal infinitesimal
  centraliser.
-/

open Module groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace Checks

open Goldman

section Algebra

variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
  {g : ℕ} (e : Γ ≃* SurfaceGroup g) (ρ : Representation k Γ V)

/-- The cocycles of a surface group are the solutions of the linearised relation. -/
theorem nonempty_cocycles₁_equiv :
    Nonempty (cocycles₁ (Rep.of ρ) ≃ₗ[k] LinearMap.ker (relatorDifferential
      (ρ.comp e.symm.toMonoidHom : Representation k (SurfaceGroup g) V)
        (surfaceA g) (surfaceB g))) := by
  set σ : Representation k (SurfaceGroup g) V := ρ.comp e.symm.toMonoidHom with hσ
  set T := relatorDifferential σ (surfaceA g) (surfaceB g) with hT
  have hmul : ∀ (u : cocycles₁ (Rep.of ρ)) x y, u (e.symm (x * y)) =
      u (e.symm x) + σ x (u (e.symm y)) := fun u x y => by
    have h := (mem_cocycles₁_iff (A := Rep.of ρ) u).1 u.2 (e.symm x) (e.symm y)
    rw [map_mul, h, add_comm]
    rfl
  let Φ : cocycles₁ (Rep.of ρ) →ₗ[k] (Fin g → V) × (Fin g → V) :=
    { toFun := fun u => (fun i => u (e.symm (surfaceA g i)), fun i => u (e.symm (surfaceB g i)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Φ := fun u v h => by
    have h' := surfaceCocycle_ext (u := fun x => u (e.symm x)) (v := fun x => v (e.symm x))
      (hmul u) (hmul v) fun i =>
        ⟨congrFun (congrArg Prod.fst h) i, congrFun (congrArg Prod.snd h) i⟩
    exact cocycles₁_ext fun w => by simpa using congrFun h' (e w)
  have hrange : LinearMap.range Φ = LinearMap.ker T := by
    ext ξ
    constructor
    · rintro ⟨u, rfl⟩
      have h := relatorDifferential_apply_cocycle (u := fun x => u (e.symm x)) (hmul u)
        (a := surfaceA g) (b := surfaceB g)
      rw [commutatorPrefix_surface, map_one] at h
      exact h.symm.trans (cocycles₁_map_one u)
    · intro hξ
      obtain ⟨u, hu, huξ⟩ := exists_surfaceCocycle ξ hξ
      refine ⟨⟨fun w => u (e w), (mem_cocycles₁_iff (A := Rep.of ρ) _).2 fun x y => ?_⟩, ?_⟩
      · rw [map_mul, hu, add_comm]
        simp [hσ]
      · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · exact (congrArg u (e.apply_symm_apply _)).trans (huξ i).1
        · exact (congrArg u (e.apply_symm_apply _)).trans (huξ i).2
  exact ⟨(LinearEquiv.ofInjective Φ hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

variable [FiniteDimensional k V] {B : LinearMap.BilinForm k V}
  (hB : ∀ (w : Γ) (x y : V), B (ρ w x) (ρ w y) = B x y) (hn : B.Nondegenerate) (hr : B.IsRefl)

include e hB hn hr in
/-- **The Zariski tangent space**: the 1-cocycles of a surface group of genus `g` with values in a
representation that preserves a nondegenerate form have dimension `(2g - 1) dim V + dim V^Γ`. -/
theorem finrank_cocycles₁_surfaceGroup (hg : 1 ≤ g) :
    finrank k (cocycles₁ (Rep.of ρ)) = (2 * g - 1) * finrank k V + finrank k ρ.invariants := by
  set σ : Representation k (SurfaceGroup g) V := ρ.comp e.symm.toMonoidHom with hσ
  obtain ⟨Φ⟩ := nonempty_cocycles₁_equiv e ρ
  have hfix : fixedSpace σ (surfaceA g) (surfaceB g) = ρ.invariants := by
    ext z
    rw [Representation.mem_invariants]
    constructor
    · intro hz w
      have h := apply_eq_of_mem_closure hz (w := e w) (closure_surface_eq_top ▸ Subgroup.mem_top _)
      simpa [hσ] using h
    · exact fun hz => mem_fixedSpace.2 fun i => ⟨hz _, hz _⟩
  have h1 := (relatorDifferential σ (surfaceA g) (surfaceB g)).finrank_range_add_finrank_ker
  rw [range_relatorDifferential (ρ := σ) (B := B) (fun w x y => hB _ x y) hn hr, hfix,
    LinearMap.BilinForm.finrank_orthogonal hn, finrank_prod, finrank_pi_fintype] at h1
  have h2 : finrank k ρ.invariants ≤ finrank k V := Submodule.finrank_le _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [Φ.finrank_eq, ← hσ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [show 2 * (1 + m) - 1 = 2 * m + 1 by omega]
  have h3 : (2 * m + 1) * finrank k V + finrank k V =
      (1 + m) * finrank k V + (1 + m) * finrank k V := by ring
  omega

include e hB hn hr in
/-- The first cohomology has dimension `(2g - 2) dim V + 2 dim V^Γ`. -/
theorem finrank_H1_surfaceGroup (hg : 1 ≤ g) :
    finrank k (H1 (Rep.of ρ)) = (2 * g - 2) * finrank k V + 2 * finrank k ρ.invariants := by
  have hZ := finrank_cocycles₁_surfaceGroup e ρ hB hn hr hg
  obtain ⟨Φ⟩ := nonempty_cocycles₁_equiv e ρ
  have hfin : Module.Finite k (cocycles₁ (Rep.of ρ)) := Module.Finite.equiv Φ.symm
  have hπ : Function.Surjective (H1π (Rep.of ρ)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have h1 := (H1π (Rep.of ρ)).hom.finrank_range_add_finrank_ker
  have h2 := (d₀₁ (Rep.of ρ)).hom.finrank_range_add_finrank_ker
  have hker : LinearMap.ker (H1π (Rep.of ρ)).hom =
      (coboundaries₁ (Rep.of ρ)).submoduleOf (cocycles₁ (Rep.of ρ)) :=
    Submodule.ext fun u => H1π_eq_zero_iff u
  rw [LinearMap.range_eq_top.2 hπ, finrank_top, hker,
    (Submodule.submoduleOfEquivOfLe (coboundaries₁_le_cocycles₁ (Rep.of ρ))).finrank_eq] at h1
  rw [d₀₁_ker_eq_invariants] at h2
  have h3 : finrank k (H1 (Rep.of ρ)) + finrank k (coboundaries₁ (Rep.of ρ)) =
    finrank k (cocycles₁ (Rep.of ρ)) := h1
  have h4 : finrank k (coboundaries₁ (Rep.of ρ)) + finrank k ρ.invariants = finrank k V := h2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [show 2 * (1 + m) - 1 = 2 * m + 1 by omega] at hZ
  rw [show 2 * (1 + m) - 2 = 2 * m by omega]
  have h5 : (2 * m + 1) * finrank k V = 2 * m * finrank k V + finrank k V := by ring
  omega

/-- For every representation of a surface group in `SU(2)`, reducible or not,
`h¹(ρ) = 6g - 6 + 2 h⁰(ρ)`. -/
theorem h1_surfaceGroup (hg : 1 ≤ g) (e : Γ ≃* SurfaceGroup g)
    (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    SU2Rep.h1 ρ = 6 * g - 6 + 2 * SU2Rep.h0 ρ := by
  let B : LinearMap.BilinForm ℝ SU2Rep.su2 := LinearMap.mk₂ ℝ
    (fun X Y => ((X.1 * Y.1).trace).re) (fun X X' Y => by simp [add_mul])
    (fun r X Y => by simp) (fun X Y Y' => by simp [mul_add]) (fun r X Y => by simp)
  have hsym : ∀ X Y, B X Y = B Y X := fun X Y => by
    show ((X.1 * Y.1).trace).re = ((Y.1 * X.1).trace).re
    rw [Matrix.trace_mul_comm]
  have hnd : ∀ X, (∀ Y, B X Y = 0) → X = 0 := fun X hX =>
    by_contra fun h0 => SU2Rep.re_trace_mul_self_ne_zero X.2 (fun h => h0 (Subtype.ext h)) (hX X)
  have hinv : ∀ w X Y, B (SU2Rep.adRep ρ w X) (SU2Rep.adRep ρ w Y) = B X Y := fun w X Y => by
    have hw : (ρ w)⁻¹.1 * (ρ w).1 = 1 := congrArg Subtype.val (inv_mul_cancel (ρ w))
    show (((ρ w).1 * X.1 * (ρ w)⁻¹.1 * ((ρ w).1 * Y.1 * (ρ w)⁻¹.1)).trace).re = _
    rw [show (ρ w).1 * X.1 * (ρ w)⁻¹.1 * ((ρ w).1 * Y.1 * (ρ w)⁻¹.1) =
        (ρ w).1 * X.1 * ((ρ w)⁻¹.1 * (ρ w).1) * Y.1 * (ρ w)⁻¹.1 by simp only [mul_assoc], hw,
      mul_one, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hw, one_mul]
    rfl
  have h := finrank_H1_surfaceGroup e (SU2Rep.adRep ρ) hinv
    ⟨hnd, fun b hb => hnd b fun a => (hsym b a).trans (hb a)⟩ (fun X Y h => (hsym Y X).trans h) hg
  rw [SU2Rep.h1_eq_finrank_H1, h, SU2Rep.h0_eq_finrank_invariants, SU2Rep.finrank_su2]
  omega

end Algebra

section SimplePoints

open LieGroup LieGroup.ChartCalculus TopologicalSpace

/-- A definite symmetric form is positive, or its negative is. -/
theorem pos_or_neg_of_definite {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hs : ∀ a b, B a b = B b a) (hd : ∀ a, B a a = 0 → a = 0) :
    (∀ a, a ≠ 0 → 0 < B a a) ∨ ∀ a, a ≠ 0 → 0 < (-B) a a := by
  by_contra! ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
  have ha'' : B a a < 0 := lt_of_le_of_ne ha' fun h => ha (hd a h)
  have hb'' : 0 < B b b := lt_of_le_of_ne (by simpa using hb') fun h => hb (hd b h.symm)
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero (a := B b b) (b := 2 * B a b) (c := B a a)
    hb''.ne' ⟨Real.sqrt (discrim (B b b) (2 * B a b) (B a a)), (Real.mul_self_sqrt (by
      rw [discrim]
      nlinarith [sq_nonneg (B a b), mul_pos hb'' (neg_pos.2 ha'')])).symm⟩
  have h0 : a + t • b = 0 := hd _ (by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs b a]
    linarith)
  rw [eq_neg_of_add_eq_zero_left h0] at ha''
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at ha''
  nlinarith [mul_nonneg (mul_self_nonneg t) hb''.le]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}

/-- **Simple points**: a representation of a surface group of genus `g ≥ 2` in a compact connected
Lie group is a simple point exactly when its infinitesimal centraliser is as small as possible.  In
genus one this fails: two generic commuting elements of `SU(2)` give a simple point with a larger
centraliser. -/
theorem isSmoothPoint_iff_mem_minimalInfinitesimalCentralizer (hg : 2 ≤ g)
    (e : π ≃* SurfaceGroup g) (φ : π →* G) :
    IsSmoothPoint 𝓘(ℝ, E) φ ↔ φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π := by
  obtain ⟨B, hB, hsym, hpos⟩ : ∃ B : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b) ∧
      (∀ a b, B a b = B b a) ∧ ∀ a, a ≠ 0 → 0 < B a a := by
    obtain ⟨B, hB, hsym, hdef⟩ := exists_invariant_posDef E G
    rcases pos_or_neg_of_definite (B := B.toBilinForm) hsym hdef with h | h
    · exact ⟨B, hB, hsym, h⟩
    · exact ⟨-B, fun k a b => congrArg Neg.neg (hB k a b),
        fun a b => congrArg Neg.neg (hsym a b), h⟩
  have hnd : ∀ a, (∀ b, B a b = 0) → a = 0 := fun a ha => by
    by_contra h
    exact (hpos a h).ne' (ha a)
  refine ⟨?_, fun h => isSmoothPoint_of_mem_minimal e B hB hsym hnd h⟩
  rintro ⟨n, V, ψ, hψ, x, rfl, hx⟩
  have hE : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := ‹FiniteDimensional ℝ E›
  have hdim : ∀ η : π →* G, finrank ℝ (cocycles₁ (Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp η))) =
      (2 * g - 1) * finrank ℝ E +
        finrank ℝ (Representation.invariants ((adRepresentation 𝓘(ℝ, E) G).comp η)) := fun η =>
    finrank_cocycles₁_surfaceGroup e _ (B := B.toBilinForm)
      (fun w a b => (congrArg₂ (fun s t : E => B s t) (adRepresentation_apply (η w) a)
        (adRepresentation_apply (η w) b)).trans (hB (η w) a b))
      ⟨hnd, fun b hb => hnd b fun a => (hsym b a).trans (hb a)⟩
      (fun a b h => (hsym b a).trans h) (by omega)
  -- a tangent vector at `y` is a cocycle
  have hle : ∀ y : V,
      n ≤ finrank ℝ (cocycles₁ (Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp (ψ y)))) := fun y => by
    obtain ⟨Φ⟩ := nonempty_cocycles₁_equiv e ((adRepresentation 𝓘(ℝ, E) G).comp (ψ y))
    have := Module.Finite.equiv Φ.symm
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        cocycles₁ (Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp (ψ y))) :=
      { toFun := fun v => ⟨paramVariation (E := E) ψ y v, (mem_cocycles₁_iff
          (A := Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp (ψ y))) _).2 fun a b => by
            rw [hψ.paramVariation_mul, add_comm]
            exact congrArg (· + _) (adRepresentation_apply (ψ y a) _).symm⟩
        map_add' := fun v w => Subtype.ext (funext fun γ => map_add _ v w)
        map_smul' := fun r w => Subtype.ext (funext fun γ => map_smul _ r w) }
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv =>
      hψ.eq_zero_of_paramVariation y v fun γ => congrFun (congrArg Subtype.val hv) γ
    simpa using LinearMap.finrank_le_finrank_of_injective hL
  -- at `x` every cocycle is a tangent vector
  have hge : finrank ℝ (cocycles₁ (Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp (ψ x)))) ≤ n := by
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (π → GroupLieAlgebra 𝓘(ℝ, E) G) :=
      { toFun := fun v γ => show E from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun y => ψ y γ * (ψ x γ)⁻¹) x v
        map_add' := fun v w => funext fun γ => map_add (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, E) (fun y => ψ y γ * (ψ x γ)⁻¹) x) v w
        map_smul' := fun r w => funext fun γ => map_smul (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, E) (fun y => ψ y γ * (ψ x γ)⁻¹) x) r w }
    have hL : cocycles₁ (Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp (ψ x))) ≤ LinearMap.range L :=
      fun u hu => by
        obtain ⟨v, hv⟩ := hx u fun a b => ((mem_cocycles₁_iff _).1 hu a b).trans (add_comm _ _)
        exact ⟨v, (funext hv).symm⟩
    exact (Submodule.finrank_mono hL).trans ((LinearMap.finrank_range_le L).trans (by simp))
  -- some representation nearby has minimal centraliser
  let _ := homTopology π G
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (dense_minimalInfinitesimalCentralizer B hB hsym hpos hg
    e).inter_open_nonempty _ hψ.isOpen_range ⟨_, x, rfl⟩
  have hyfix : Representation.invariants ((adRepresentation 𝓘(ℝ, E) G).comp (ψ y)) =
      (adRepresentation 𝓘(ℝ, E) G).invariants := Submodule.ext fun X =>
    (Representation.mem_invariants _ X).trans
      ((hy X).trans (Representation.mem_invariants _ X).symm)
  have hxfix : (adRepresentation 𝓘(ℝ, E) G).invariants =
      Representation.invariants ((adRepresentation 𝓘(ℝ, E) G).comp (ψ x)) := by
    refine Submodule.eq_of_le_of_finrank_le (fun X hX => fun γ => hX (ψ x γ)) ?_
    have h1 := hle y
    rw [hdim, hyfix] at h1
    rw [hdim] at hge
    omega
  exact fun X => ((Representation.mem_invariants _ X).symm.trans
    (SetLike.ext_iff.1 hxfix X).symm).trans (Representation.mem_invariants _ X)

end SimplePoints

end Checks

end
