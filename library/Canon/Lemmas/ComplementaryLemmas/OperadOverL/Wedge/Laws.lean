import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Unique

/-!
# The laws of an algebra on the wedge of the powers of a spectrum

Let `C` be an operad over the linear isometries operad and `R = ⋁ C(n) ⋉ X^(n) / Σₙ`. Maps
`θ : C(k) ⋉ R^(k) → R` that extend the composition of `C` make `R` a `C`-algebra.

## Main definitions

* `ComplementaryLemmas.Wedge.ExtendsComp`: `θ(c; (d₁; x₁), …, (dₖ; xₖ)) = (c(d₁, …, dₖ); x)`.
* `ComplementaryLemmas.Wedge.wedgeAction`: the structure of a `C`-algebra.
-/

universe u

open CoordinateFree
open ComplementaryLemmas.LevelPoint (IsMulti)
open FoundationalLemmas.SphereLSpectrum (allLevels)

noncomputable section

namespace ComplementaryLemmas.Wedge

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {C : OperadOverL.{u, u} U}
  {X : Spectrum.{u, u} (allLevels U)}

variable (θ : ∀ k, SmashFamily (C.aug k) (fun _ => (wedge C X).obj) (wedge C X).obj)

/-- The maps `θ` extend the composition of `C`:
`θ(c; (d₁; x₁), …, (dₖ; xₖ)) = (c(d₁, …, dₖ); x)`. -/
def ExtendsComp : Prop :=
  ∀ {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
    (x : Fin (∑ i, js i) → LevelPoint X.obj),
      (θ k).onPoints c (fun i => (unit C X (js i)).onPoints (d i) fun l =>
        x (finSigmaFinEquiv ⟨i, l⟩)) = (unit C X _).onPoints (C.comp js c d) x

variable {θ}

/-- Functions of several points of the wedge along one linear isometry are equal when they are equal
on the points `(c; x₁, …, xₙ)`. -/
theorem eq_of_blocks {k : ℕ} {ξ : PiLp 2 (fun _ : Fin k => U) →ₗᵢ[ℝ] U}
    {Y : Spectrum.{u, u} (allLevels U)}
    {F G : (Fin k → LevelPoint (wedge C X).obj) → LevelPoint Y.obj} (hF : IsMulti ξ F)
    (hG : IsMulti ξ G) (h : ∀ (js : Fin k → ℕ) (d : ∀ i, C.ops (js i))
      (x : Fin (∑ i, js i) → LevelPoint X.obj),
      F (fun i => (unit C X (js i)).onPoints (d i) fun l => x (finSigmaFinEquiv ⟨i, l⟩)) =
        G fun i => (unit C X (js i)).onPoints (d i) fun l => x (finSigmaFinEquiv ⟨i, l⟩)) :
    F = G :=
  eq_of_unit hF hG fun js d x => by
    have := h js d fun m => x (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2
    have e i : (fun l => x (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩)).1
        (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩)).2) = x i := funext fun l =>
      congrArg (fun s : Σ i, Fin (js i) => x s.1 s.2) (finSigmaFinEquiv.symm_apply_apply ⟨i, l⟩)
    simpa only [e] using this

/-- `θ(cσ; p ∘ σ) = θ(c; p)`. -/
theorem extend_act (h : ExtendsComp θ) {k : ℕ} (c : C.ops k) (σ : Equiv.Perm (Fin k))
    (p : Fin k → LevelPoint (wedge C X).obj) :
    (θ k).onPoints (C.act c σ) (fun i => p (σ i)) = (θ k).onPoints c p := by
  refine congrFun (eq_of_blocks (((θ k).isMulti_onPoints (C.act c σ)).perm σ
    (SmashFamily.aug_act_apply C c σ)) ((θ k).isMulti_onPoints c) fun js d x => ?_) p
  have hc : relabel C.toSigmaObjectOverL σ (C.act c σ) = c := by
    rw [relabel_self, ← C.act_mul]
    exact (congrArg (C.act c) (mul_inv_cancel σ)).trans (C.act_one c)
  rw [h js c d x]
  conv_rhs => rw [← hc, C.comp_relabel_left, onPoints_relabel (unit_isInvariant C X)]
  refine Eq.trans ?_ (h (fun i => js (σ i)) (C.act c σ) (fun i => d (σ i)) _)
  refine congrArg (SmashFamily.onPoints _ _) (funext fun i =>
    congrArg (SmashFamily.onPoints _ _) (funext fun l => congrArg x ?_))
  simp

/-- `θ(1; p) = p`. -/
theorem extend_one (h : ExtendsComp θ) (p : LevelPoint (wedge C X).obj) :
    (θ 1).onPoints C.one (fun _ => p) = p := by
  refine congrFun (eq_of_blocks ((θ 1).isMulti_onPoints C.one) (SmashFamily.isMulti_one C)
    fun js d x => ?_) fun _ => p
  obtain ⟨j, rfl⟩ : ∃ j, js = fun _ => j := ⟨js 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨d, rfl⟩ : ∃ d', d = fun _ => d' := ⟨d 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  rw [h, C.one_comp, onPoints_relabel (unit_isInvariant C X)]
  refine congrArg (SmashFamily.onPoints _ _) (funext fun l => congrArg x ?_)
  simp

/-- `θ(c(d₁, …, dₖ); p) = θ(c; θ(d₁; p₁), …, θ(dₖ; pₖ))`. -/
theorem extend_comp (h : ExtendsComp θ) {k : ℕ} (js : Fin k → ℕ) (c : C.ops k)
    (d : ∀ i, C.ops (js i)) (p : Fin (∑ i, js i) → LevelPoint (wedge C X).obj) :
    (θ _).onPoints (C.comp js c d) p = (θ k).onPoints c fun i =>
      (θ (js i)).onPoints (d i) fun l => p (finSigmaFinEquiv ⟨i, l⟩) := by
  refine congrFun (eq_of_blocks ((θ _).isMulti_onPoints (C.comp js c d))
    (((θ k).isMulti_onPoints c).comp (C.aug_comp js c d) fun i =>
      (θ (js i)).isMulti_onPoints (d i)) fun ls e x => ?_) p
  rw [h ls, C.comp_assoc, onPoints_relabel (unit_isInvariant C X), ← h]
  refine congrArg (SmashFamily.onPoints _ _) (funext fun i => ?_)
  rw [← h]
  refine congrArg (SmashFamily.onPoints _ _) (funext fun l =>
    congrArg (SmashFamily.onPoints _ _) (funext fun r => congrArg x ?_))
  simp [Equiv.sigmaAssoc]

/-- The structure of a `C`-algebra on the wedge of the powers of `X` given by maps that extend the
composition of `C`. -/
def wedgeAction (h : ExtendsComp θ) : C.Action (wedge C X) :=
  SmashFamily.action θ (extend_act h) (extend_one h) (extend_comp h)

end ComplementaryLemmas.Wedge
