import Mathlib.LinearAlgebra.TensorProduct.Basic
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.DrinfeldCategory.AssociatorEval

/-!
# Rational forms of the algebras of Drinfeld associators

Let `L` be a commutative `ℚ`-algebra and `ρ : L → ℚ` a `ℚ`-linear form with `ρ 1 = 1`.  A
rational form of an `L`-algebra `S` is a `ℚ`-algebra map `c : S₀ → S` whose image spans `S`,
together with an `L`-algebra map `J : S → L ⊗ S₀` that is `1 ⊗ x` on `c x`.  Applying `ρ` to the
coefficients gives the rational part, a `ℚ`-linear retraction of `S` that is linear over the
image of `c`.  The free algebra, its tensor square and the algebra of horizontal chord diagrams
have rational forms.

## Main definitions

* `Associator.IsRationalForm c J`: the predicate.
* `Associator.ratRetract ρ J`, `Associator.ratPart ρ c J`: the retraction to the rational form
  and the rational part.
* `Associator.freeCast`, `Associator.squareCast`, `Associator.chordCast`: the three forms.
-/

open TensorProduct

namespace Associator

section Form

variable {L : Type*} [CommRing L] [Algebra ℚ L] {S : Type*} [Ring S] [Algebra L S] [Algebra ℚ S]
  [IsScalarTower ℚ L S] {S₀ : Type*} [Ring S₀] [Algebra ℚ S₀]

/-- A rational form of an algebra: the image of `c` spans and `J` sends `c x` to `1 ⊗ x`. -/
structure IsRationalForm (c : S₀ →ₐ[ℚ] S) (J : S →ₐ[L] L ⊗[ℚ] S₀) : Prop where
  /-- `J` inverts `c`. -/
  apply_cast : ∀ x, J (c x) = 1 ⊗ₜ x
  /-- The image of `c` spans. -/
  span_range : Submodule.span L (Set.range c) = ⊤

variable (ρ : L →ₗ[ℚ] ℚ)

/-- The retraction to a rational form. -/
noncomputable def ratRetract (J : S →ₐ[L] L ⊗[ℚ] S₀) : S →ₗ[ℚ] S₀ :=
  (TensorProduct.lid ℚ S₀).toLinearMap ∘ₗ LinearMap.rTensor S₀ ρ ∘ₗ
    (J.restrictScalars ℚ).toLinearMap

/-- The rational part of an element. -/
noncomputable def ratPart (c : S₀ →ₐ[ℚ] S) (J : S →ₐ[L] L ⊗[ℚ] S₀) : S →ₗ[ℚ] S :=
  c.toLinearMap ∘ₗ ratRetract ρ J

variable {c : S₀ →ₐ[ℚ] S} {J : S →ₐ[L] L ⊗[ℚ] S₀}

/-- The rational part is in the image of the form. -/
theorem ratPart_mem (x : S) : ratPart ρ c J x ∈ c.range :=
  ⟨_, rfl⟩

variable {ρ}

/-- The retraction on a multiple of a rational element. -/
theorem IsRationalForm.ratRetract_smul (h : IsRationalForm c J) (l : L) (x : S₀) :
    ratRetract ρ J (l • c x) = ρ l • x := by
  simp [ratRetract, h.apply_cast, TensorProduct.smul_tmul']

/-- The retraction is linear on the left over the rational elements. -/
theorem IsRationalForm.ratRetract_cast_mul (h : IsRationalForm c J) (x : S₀) (y : S) :
    ratRetract ρ J (c x * y) = x * ratRetract ρ J y := by
  simp only [ratRetract, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.restrictScalars_apply, map_mul, h.apply_cast, LinearEquiv.coe_coe]
  induction J y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [mul_add, map_add, ha, hb]
  | tmul l z => simp

/-- The retraction is linear on the right over the rational elements. -/
theorem IsRationalForm.ratRetract_mul_cast (h : IsRationalForm c J) (y : S) (x : S₀) :
    ratRetract ρ J (y * c x) = ratRetract ρ J y * x := by
  simp only [ratRetract, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.restrictScalars_apply, map_mul, h.apply_cast, LinearEquiv.coe_coe]
  induction J y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | tmul l z => simp

/-- The rational part is linear on the left over the rational elements. -/
theorem IsRationalForm.ratPart_mul_left (h : IsRationalForm c J) {w : S} (hw : w ∈ c.range)
    (y : S) : ratPart ρ c J (w * y) = w * ratPart ρ c J y := by
  obtain ⟨x, rfl⟩ := hw
  simp [ratPart, h.ratRetract_cast_mul]

/-- The rational part is linear on the right over the rational elements. -/
theorem IsRationalForm.ratPart_mul_right (h : IsRationalForm c J) (y : S) {w : S}
    (hw : w ∈ c.range) : ratPart ρ c J (y * w) = ratPart ρ c J y * w := by
  obtain ⟨x, rfl⟩ := hw
  simp [ratPart, h.ratRetract_mul_cast]

variable (hρ : ρ 1 = 1)
include hρ

/-- The retraction inverts the cast. -/
theorem IsRationalForm.ratRetract_cast (h : IsRationalForm c J) (x : S₀) :
    ratRetract ρ J (c x) = x := by
  simpa [hρ] using h.ratRetract_smul (ρ := ρ) 1 x

/-- The cast of a rational form is injective. -/
theorem IsRationalForm.cast_injective (h : IsRationalForm c J) : Function.Injective c :=
  Function.LeftInverse.injective (h.ratRetract_cast hρ)

/-- The rational part fixes the rational elements. -/
theorem IsRationalForm.ratPart_of_mem (h : IsRationalForm c J) {w : S} (hw : w ∈ c.range) :
    ratPart ρ c J w = w := by
  obtain ⟨x, rfl⟩ := hw
  simp [ratPart, h.ratRetract_cast hρ]

omit hρ in
/-- An algebra map that sends rational elements to rational elements commutes with the rational
parts. -/
theorem IsRationalForm.map_ratPart {S' : Type*} [Ring S'] [Algebra L S'] [Algebra ℚ S']
    [IsScalarTower ℚ L S'] {S₀' : Type*} [Ring S₀'] [Algebra ℚ S₀'] {c' : S₀' →ₐ[ℚ] S'}
    {J' : S' →ₐ[L] L ⊗[ℚ] S₀'} (h : IsRationalForm c J) (h' : IsRationalForm c' J')
    (g : S →ₐ[L] S') (hg : ∀ x, g (c x) ∈ c'.range) (y : S) :
    g (ratPart ρ c J y) = ratPart ρ c' J' (g y) := by
  suffices ∀ l : L, g (ratPart ρ c J (l • y)) = ratPart ρ c' J' (g (l • y)) by simpa using this 1
  have hy : y ∈ Submodule.span L (Set.range c) := by rw [h.span_range]; trivial
  induction hy using Submodule.span_induction with
  | mem z hz =>
    intro l
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨x', hx'⟩ := hg x
    have hgl : g (ρ l • c x) = ρ l • g (c x) := (g.restrictScalars ℚ).toLinearMap.map_smul _ _
    replace hx' : c' x' = g (c x) := hx'
    simp only [ratPart, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h.ratRetract_smul,
      map_smul g l, ← hx', h'.ratRetract_smul]
    rw [map_smul c, hgl, map_smul c', hx']
  | zero => simp
  | add a b _ _ ha hb => intro l; simp only [smul_add, map_add, ha l, hb l]
  | smul r a _ ha => intro l; simpa only [smul_smul] using ha (l * r)

omit hρ [IsScalarTower ℚ L S] in
/-- A rational form from generators in the image of `c`. -/
theorem isRationalForm_of_adjoin (hJ : ∀ x, J (c x) = 1 ⊗ₜ x) {G : Set S}
    (hG : Algebra.adjoin L G = ⊤) (hGc : G ⊆ Set.range c) : IsRationalForm c J := by
  refine ⟨hJ, top_le_iff.1 ?_⟩
  rw [← Algebra.top_toSubmodule, ← hG, Algebra.adjoin_eq_span]
  refine Submodule.span_mono fun x hx => ?_
  induction hx using Submonoid.closure_induction with
  | mem y hy => exact hGc hy
  | one => exact ⟨1, map_one c⟩
  | mul a b _ _ ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p * q, map_mul c p q⟩

end Form

section Free

variable (L : Type*) [CommRing L] [Algebra ℚ L] (X : Type*)

/-- The rational form of the free algebra. -/
noncomputable def freeCast : FreeAlgebra ℚ X →ₐ[ℚ] FreeAlgebra L X :=
  FreeAlgebra.lift ℚ (FreeAlgebra.ι L)

/-- The coordinates of the free algebra in its rational form. -/
noncomputable def freeCoord : FreeAlgebra L X →ₐ[L] L ⊗[ℚ] FreeAlgebra ℚ X :=
  FreeAlgebra.lift L fun x => 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ x

/-- The cast fixes the variables. -/
@[simp]
theorem freeCast_ι (x : X) : freeCast L X (FreeAlgebra.ι ℚ x) = FreeAlgebra.ι L x :=
  FreeAlgebra.lift_ι_apply _ _

/-- The free algebra over `ℚ` is a rational form of the free algebra. -/
theorem isRationalForm_free : IsRationalForm (freeCast L X) (freeCoord L X) := by
  refine isRationalForm_of_adjoin (fun x => ?_) (FreeAlgebra.adjoin_range_ι L X) ?_
  · have h : ((freeCoord L X).restrictScalars ℚ).comp (freeCast L X) =
        Algebra.TensorProduct.includeRight := by
      refine FreeAlgebra.hom_ext (funext fun x => ?_)
      simp [freeCoord]
    exact DFunLike.congr_fun h x
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, freeCast_ι L X x⟩

/-- The rational form of the tensor square of the free algebra. -/
noncomputable def squareCast :
    FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X →ₐ[ℚ] FreeAlgebra L X ⊗[L] FreeAlgebra L X :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft :
      FreeAlgebra L X →ₐ[L] _).restrictScalars ℚ).comp (freeCast L X))
    (((Algebra.TensorProduct.includeRight :
      FreeAlgebra L X →ₐ[L] _).restrictScalars ℚ).comp (freeCast L X))
    fun a b => by simp [Commute, SemiconjBy]

/-- The cast of a pure tensor. -/
@[simp]
theorem squareCast_tmul (a b : FreeAlgebra ℚ X) :
    squareCast L X (a ⊗ₜ[ℚ] b) = freeCast L X a ⊗ₜ[L] freeCast L X b := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ a b).trans ?_
  simp

/-- The two factors of the coordinates of the tensor square commute. -/
theorem commute_squareCoord (a b : FreeAlgebra L X) :
    Commute
      (Algebra.TensorProduct.map (AlgHom.id L L)
        (Algebra.TensorProduct.includeLeft :
          FreeAlgebra ℚ X →ₐ[ℚ] FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) (freeCoord L X a))
      (Algebra.TensorProduct.map (AlgHom.id L L)
        (Algebra.TensorProduct.includeRight :
          FreeAlgebra ℚ X →ₐ[ℚ] FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) (freeCoord L X b)) := by
  induction freeCoord L X a using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | tmul l u =>
    induction freeCoord L X b using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | tmul m v => simp [Commute, SemiconjBy, mul_comm l m]

/-- The coordinates of the tensor square in its rational form. -/
noncomputable def squareCoord : FreeAlgebra L X ⊗[L] FreeAlgebra L X →ₐ[L]
    L ⊗[ℚ] (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.map (AlgHom.id L L)
      (Algebra.TensorProduct.includeLeft :
        FreeAlgebra ℚ X →ₐ[ℚ] FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X)).comp (freeCoord L X))
    ((Algebra.TensorProduct.map (AlgHom.id L L)
      (Algebra.TensorProduct.includeRight :
        FreeAlgebra ℚ X →ₐ[ℚ] FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X)).comp (freeCoord L X))
    (commute_squareCoord L X)

/-- The tensor square over `ℚ` is a rational form of the tensor square. -/
theorem isRationalForm_square : IsRationalForm (squareCast L X) (squareCoord L X) := by
  have hf := isRationalForm_free L X
  refine ⟨fun x => ?_, top_le_iff.1 fun x hx => ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, TensorProduct.tmul_add]
    | tmul u v =>
      rw [squareCast_tmul, squareCoord]
      refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      simp [hf.apply_cast]
  · clear hx
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add p q hp hq => exact Submodule.add_mem _ hp hq
    | tmul u v =>
      have hu : u ∈ Submodule.span L (Set.range (freeCast L X)) := by
        rw [hf.span_range]; trivial
      have hv : v ∈ Submodule.span L (Set.range (freeCast L X)) := by
        rw [hf.span_range]; trivial
      induction hu using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨a, rfl⟩ := ha
        induction hv using Submodule.span_induction with
        | mem b hb =>
          obtain ⟨b, rfl⟩ := hb
          exact Submodule.subset_span ⟨a ⊗ₜ b, squareCast_tmul L X a b⟩
        | zero => simp
        | add p q _ _ hp hq => rw [tmul_add]; exact Submodule.add_mem _ hp hq
        | smul r p _ hp => rw [tmul_smul]; exact Submodule.smul_mem _ r hp
      | zero => simp
      | add p q _ _ hp hq => rw [add_tmul]; exact Submodule.add_mem _ hp hq
      | smul r p _ hp => rw [← smul_tmul']; exact Submodule.smul_mem _ r hp

/-- The coproduct commutes with the casts. -/
theorem freeComul_freeCast (x : FreeAlgebra ℚ X) :
    freeComul L X (freeCast L X x) = squareCast L X (freeComul ℚ X x) := by
  have h : ((freeComul L X).restrictScalars ℚ).comp (freeCast L X) =
      (squareCast L X).comp (freeComul ℚ X) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp [freeComul]
  exact DFunLike.congr_fun h x

variable {L}

/-- Values at rational elements are rational. -/
theorem lift_freeCast {S : Type*} [Ring S] [Algebra L S] [Algebra ℚ S] [IsScalarTower ℚ L S]
    {S₀ : Type*} [Ring S₀] [Algebra ℚ S₀] (c : S₀ →ₐ[ℚ] S) (a b : S₀)
    (x : FreeAlgebra ℚ (Fin 2)) :
    FreeAlgebra.lift L ![c a, c b] (freeCast L (Fin 2) x) =
      c (FreeAlgebra.lift ℚ ![a, b] x) := by
  have h : ((FreeAlgebra.lift L ![c a, c b]).restrictScalars ℚ).comp (freeCast L (Fin 2)) =
      c.comp (FreeAlgebra.lift ℚ ![a, b]) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp
  exact DFunLike.congr_fun h x

/-- The cast keeps the degree. -/
theorem freeCast_mem_gradedPart {d : ℕ} {x : FreeAlgebra ℚ X}
    (hx : x ∈ FreeAlgebra.gradedPart ℚ X d) :
    freeCast L X x ∈ FreeAlgebra.gradedPart L X d := by
  rw [FreeAlgebra.gradedPart] at hx ⊢
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ L (FreeAlgebra L X), pow_zero]
    exact Submodule.algebraMap_mem _
  | add a b i _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
  | mem_mul m hm i a _ ih =>
    have hm' : freeCast L X m ∈ Submodule.span L (Set.range (FreeAlgebra.ι L (X := X))) := by
      induction hm using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        rw [freeCast_ι]
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => simp
      | add p q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
      | smul r p _ hp =>
        rw [map_smul, ← IsScalarTower.algebraMap_smul L r (freeCast L X p)]
        exact Submodule.smul_mem _ _ hp
    rw [map_mul, Nat.succ_eq_add_one, pow_succ']
    exact Submodule.mul_mem_mul hm' ih

/-- The retraction keeps the degree. -/
theorem ratRetract_mem_gradedPart {ρ : L →ₗ[ℚ] ℚ} {d : ℕ} {x : FreeAlgebra L X}
    (hx : x ∈ FreeAlgebra.gradedPart L X d) :
    ratRetract ρ (freeCoord L X) x ∈ FreeAlgebra.gradedPart ℚ X d := by
  suffices ∀ l : L, ratRetract ρ (freeCoord L X) (l • x) ∈ FreeAlgebra.gradedPart ℚ X d by
    simpa using this 1
  have hf := isRationalForm_free L X
  rw [FreeAlgebra.gradedPart] at hx ⊢
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro l
    rw [Algebra.algebraMap_eq_smul_one, smul_smul, ← map_one (freeCast L X), hf.ratRetract_smul,
      pow_zero, ← Algebra.algebraMap_eq_smul_one]
    exact Submodule.algebraMap_mem _
  | add a b i _ _ iha ihb =>
    intro l
    rw [smul_add, map_add]
    exact Submodule.add_mem _ (iha l) (ihb l)
  | mem_mul m hm i a _ ih =>
    induction hm using Submodule.span_induction with
    | mem z hz =>
      intro l
      obtain ⟨j, rfl⟩ := hz
      rw [← mul_smul_comm, ← freeCast_ι, hf.ratRetract_cast_mul, Nat.succ_eq_add_one, pow_succ']
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨j, rfl⟩) (ih l)
    | zero => simp
    | add p q _ _ hp hq =>
      intro l
      rw [add_mul, smul_add, map_add]
      exact Submodule.add_mem _ (hp l) (hq l)
    | smul r p _ hp =>
      intro l
      rw [smul_mul_assoc, smul_smul]
      exact hp (l * r)

end Free

section Chord

open ChordDiagram.HorizontalAlgebra

variable (L : Type*) [CommRing L] [Algebra ℚ L] (n : ℕ)
  [Algebra ℚ (ChordDiagram.HorizontalAlgebra L n)]

omit [Algebra ℚ L] in
/-- The rational form of the algebra of horizontal chord diagrams. -/
noncomputable def chordCast :
    ChordDiagram.HorizontalAlgebra ℚ n →ₐ[ℚ] ChordDiagram.HorizontalAlgebra L n :=
  lift (fun c => ι L c) (fun i j l hij hil hjl => ι_mul_add i j l hij hil hjl)
    (fun i j l m hij hlm h1 h2 h3 h4 => ι_mul_ι_of_disjoint i j l m hij hlm h1 h2 h3 h4)

omit [Algebra ℚ L] in
/-- The cast sends chords to chords. -/
@[simp]
theorem chordCast_chord (i j : Fin n) (h : i ≠ j) :
    chordCast L n (chord ℚ i j h) = chord L i j h :=
  lift_chord _ _ _ i j h

/-- The coordinates of the algebra of horizontal chord diagrams in its rational form. -/
noncomputable def chordCoord : ChordDiagram.HorizontalAlgebra L n →ₐ[L]
    L ⊗[ℚ] ChordDiagram.HorizontalAlgebra ℚ n :=
  lift (fun c => 1 ⊗ₜ[ℚ] ι ℚ c)
    (fun i j l hij hil hjl => by
      rw [← tmul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        ι_mul_add i j l hij hil hjl])
    (fun i j l m hij hlm h1 h2 h3 h4 => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        ι_mul_ι_of_disjoint i j l m hij hlm h1 h2 h3 h4])

/-- The diagrams over `ℚ` form a rational form. -/
theorem isRationalForm_chord [IsScalarTower ℚ L (ChordDiagram.HorizontalAlgebra L n)] :
    IsRationalForm (chordCast L n) (chordCoord L n) := by
  refine isRationalForm_of_adjoin (fun x => ?_) (adjoin_range_ι (k := L) (n := n)) ?_
  · have h : ((chordCoord L n).restrictScalars ℚ).comp (chordCast L n) =
        Algebra.TensorProduct.includeRight := by
      refine algHom_ext fun x => ?_
      simp [chordCoord, chordCast]
    exact DFunLike.congr_fun h x
  · rintro _ ⟨x, rfl⟩
    exact ⟨ι ℚ x, lift_ι _ _ _ x⟩

end Chord

end Associator
