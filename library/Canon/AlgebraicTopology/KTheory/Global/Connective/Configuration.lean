import Canon.AlgebraicTopology.KTheory.Global.Connective.Fock
import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Images and products of configurations in the symmetric algebras

The configuration transported by an orthogonal matrix and the product of two configurations along
an injective choice of pairs of labels.
-/

open scoped InnerProductSpace
open MvPolynomial

noncomputable section

namespace GlobalKTheory

variable {n p k : ℕ} {L L' M : Type*} {l₀ : L} {l₀' : L'} {m₀ : M}

/-- The image of a configuration under an orthogonal matrix, with the label `b` carrying the image
of the subspace labelled `g b`. -/
def imageConfig (A : Matrix.orthogonalGroup (Fin n) ℝ) (g : M → L) (hg : Function.Injective g)
    (hg₀ : g m₀ = l₀) (E : OrthogonalConfiguration (Fock n) L l₀) :
    OrthogonalConfiguration (Fock n) M m₀ where
  space b := (E.space (g b)).map (Fock.act A.1).toLinearMap
  space_basepoint := by rw [hg₀, E.space_basepoint, Submodule.map_bot]
  pairwise_isOrtho a b hab := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, hy, rfl⟩
    show ⟪Fock.act A.1 y, Fock.act A.1 x⟫_ℂ = 0
    rw [Fock.inner_act A.2]
    exact (E.pairwise_isOrtho (hg.ne (Ne.symm hab))).inner_eq hy hx
  finiteDimensional_iSup := by
    have := E.finiteDimensional_iSup
    have := Module.Finite.map (⨆ a, E.space a) (Fock.act A.1).toLinearMap
    exact Submodule.finiteDimensional_of_le (S₂ := (⨆ a, E.space a).map (Fock.act A.1).toLinearMap)
      (iSup_le fun b => Submodule.map_mono (le_iSup E.space (g b)))

/-- The subspace `S · T` of `Sym(ℂᵏ)` for `S ⊆ Sym(ℂⁿ)` and `T ⊆ Sym(ℂᵖ)`, the image of
`S ⊗ T` under the multiplication. -/
def subspaceProduct (h : n + p = k) (S : Submodule ℂ (Fock n)) (T : Submodule ℂ (Fock p)) :
    Submodule ℂ (Fock k) :=
  S.map (Fock.incl (Fock.inlIdx h)).toLinearMap * T.map (Fock.incl (Fock.inrIdx h)).toLinearMap

/-- A product of members lies in the product subspace. -/
theorem mulMap_mem_subspaceProduct (h : n + p = k) {S : Submodule ℂ (Fock n)}
    {T : Submodule ℂ (Fock p)} {x : Fock n} {y : Fock p} (hx : x ∈ S) (hy : y ∈ T) :
    Fock.mulMap h x y ∈ subspaceProduct h S T :=
  Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)

/-- Induction for elements of a product subspace. -/
theorem subspaceProduct_induction (h : n + p = k) {S : Submodule ℂ (Fock n)}
    {T : Submodule ℂ (Fock p)} {C : Fock k → Prop}
    (hm : ∀ x ∈ S, ∀ y ∈ T, C (Fock.mulMap h x y)) (ha : ∀ u v, C u → C v → C (u + v)) {z : Fock k}
    (hz : z ∈ subspaceProduct h S T) : C z :=
  Submodule.mul_induction_on hz
    (fun u hu v hv => by
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      exact hm x hx y hy) ha

/-- The product of finite-dimensional subspaces is finite-dimensional. -/
theorem finiteDimensional_subspaceProduct (h : n + p = k) {S : Submodule ℂ (Fock n)}
    {T : Submodule ℂ (Fock p)} (hS : FiniteDimensional ℂ S) (hT : FiniteDimensional ℂ T) :
    FiniteDimensional ℂ (subspaceProduct h S T) :=
  (Submodule.fg_iff_finiteDimensional _).1
    ((((Submodule.fg_iff_finiteDimensional S).2 hS).map _).mul
      (((Submodule.fg_iff_finiteDimensional T).2 hT).map _))

/-- The product of two configurations: the label `b` carries `E_{(g b)₁} · F_{(g b)₂}`. -/
def prodConfig (h : n + p = k) (g : M → L × L') (hg : Function.Injective g)
    (hg₀ : g m₀ = (l₀, l₀')) (E : OrthogonalConfiguration (Fock n) L l₀)
    (F : OrthogonalConfiguration (Fock p) L' l₀') : OrthogonalConfiguration (Fock k) M m₀ where
  space b := subspaceProduct h (E.space (g b).1) (F.space (g b).2)
  space_basepoint := by
    simp only [hg₀, subspaceProduct, E.space_basepoint, Submodule.map_bot, Submodule.bot_mul]
  pairwise_isOrtho a b hab := by
    have hne : (g a).1 ≠ (g b).1 ∨ (g a).2 ≠ (g b).2 := by
      by_contra hcon
      simp only [not_or, not_not] at hcon
      exact hg.ne hab (Prod.ext hcon.1 hcon.2)
    intro z hz
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine subspaceProduct_induction h (C := fun z => ⟪u, z⟫_ℂ = 0) (fun x hx y hy => ?_)
      (fun v w hv hw => by rw [inner_add_right, hv, hw, add_zero]) hz
    refine subspaceProduct_induction h (C := fun u => ⟪u, _⟫_ℂ = 0) (fun x' hx' y' hy' => ?_)
      (fun v w hv hw => by rw [inner_add_left, hv, hw, add_zero]) hu
    rw [Fock.inner_mulMap]
    rcases hne with hne | hne
    · rw [(E.pairwise_isOrtho (Ne.symm hne)).inner_eq hx' hx, zero_mul]
    · rw [(F.pairwise_isOrtho (Ne.symm hne)).inner_eq hy' hy, mul_zero]
  finiteDimensional_iSup :=
    haveI := finiteDimensional_subspaceProduct h E.finiteDimensional_iSup F.finiteDimensional_iSup
    Submodule.finiteDimensional_of_le
      (S₂ := subspaceProduct h (⨆ a, E.space a) (⨆ b, F.space b))
      (iSup_le fun b => mul_le_mul' (Submodule.map_mono (le_iSup E.space (g b).1))
        (Submodule.map_mono (le_iSup F.space (g b).2)))

open scoped Classical in
/-- The configuration `[ℂ·1; v]`, empty for `v = ∞`. -/
def unitPoint (n : ℕ) (v : OnePoint (Fin n → ℝ)) :
    LabelledConfiguration (Fock n) (OnePoint (Fin n → ℝ)) OnePoint.infty where
  space a := if a = v ∧ a ≠ OnePoint.infty then ℂ ∙ (1 : Fock n) else ⊥
  space_basepoint := if_neg fun h => h.2 rfl
  pairwise_isOrtho a b hab := by
    dsimp only
    split_ifs with ha hb
    · exact absurd (ha.1.trans hb.1.symm) hab
    all_goals first | exact Submodule.isOrtho_bot_left | exact Submodule.isOrtho_bot_right
  finiteDimensional_iSup := Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ (1 : Fock n))
    (iSup_le fun a => by split_ifs; exacts [le_rfl, bot_le])

/-- The empty configuration in `C(Sym(ℂⁿ), Sⁿ)`. -/
def levelBase (n : ℕ) : LabelledConfiguration (Fock n) (OnePoint (Fin n → ℝ)) OnePoint.infty :=
  OrthogonalConfiguration.empty

/-- The components of a point of `Sᵏ` in `Sⁿ` and `Sᵖ`, for `n + p = k`. -/
def splitLabel (h : n + p = k) :
    OnePoint (Fin k → ℝ) → OnePoint (Fin n → ℝ) × OnePoint (Fin p → ℝ)
  | OnePoint.infty => (OnePoint.infty, OnePoint.infty)
  | (w : Fin k → ℝ) => ((w ∘ Fock.inlIdx h : Fin n → ℝ), (w ∘ Fock.inrIdx h : Fin p → ℝ))

/-- The components determine the point. -/
theorem splitLabel_injective (h : n + p = k) : Function.Injective (splitLabel h) := by
  intro v w hvw
  induction v using OnePoint.rec with
  | infty =>
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd (congrArg Prod.fst hvw) (OnePoint.infty_ne_coe _)
  | coe v =>
    induction w using OnePoint.rec with
    | infty => exact absurd (congrArg Prod.fst hvw) (OnePoint.coe_ne_infty _)
    | coe w =>
      have h1 := OnePoint.coe_injective (congrArg Prod.fst hvw)
      have h2 := OnePoint.coe_injective (congrArg Prod.snd hvw)
      subst h
      refine congrArg _ (funext fun i => ?_)
      exact Fin.addCases (fun a => congrFun h1 a) (fun b => congrFun h2 b) i

open scoped Matrix

/-- The preimage of a point of `Sⁿ` under an orthogonal matrix. -/
def pullLabel (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    OnePoint (Fin n → ℝ) → OnePoint (Fin n → ℝ) :=
  OnePoint.map (A.1ᵀ *ᵥ ·)

/-- Taking preimages under an orthogonal matrix is injective. -/
theorem pullLabel_injective (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Function.Injective (pullLabel A) := by
  refine Option.map_injective fun v w hvw => ?_
  have hA : A.1 * A.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2
  have h := congrArg (A.1 *ᵥ ·) hvw
  simpa only [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec] using h

/-- The action of an orthogonal matrix on `C(Sym(ℂⁿ), Sⁿ)`: the label `A v` carries the image of
the subspace labelled `v`. -/
def levelAct (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (E : LabelledConfiguration (Fock n) (OnePoint (Fin n → ℝ)) OnePoint.infty) :
    LabelledConfiguration (Fock n) (OnePoint (Fin n → ℝ)) OnePoint.infty :=
  imageConfig A (pullLabel A) (pullLabel_injective A) rfl E

/-- The product `C(Sym(ℂⁿ), Sⁿ) × C(Sym(ℂᵖ), Sᵖ) → C(Sym(ℂᵏ), Sᵏ)`: the label `(v, w)` carries
the product of the subspaces labelled `v` and `w`. -/
def levelMul (h : n + p = k)
    (E : LabelledConfiguration (Fock n) (OnePoint (Fin n → ℝ)) OnePoint.infty)
    (F : LabelledConfiguration (Fock p) (OnePoint (Fin p → ℝ)) OnePoint.infty) :
    LabelledConfiguration (Fock k) (OnePoint (Fin k → ℝ)) OnePoint.infty :=
  prodConfig h (splitLabel h) (splitLabel_injective h) rfl E F

end GlobalKTheory
