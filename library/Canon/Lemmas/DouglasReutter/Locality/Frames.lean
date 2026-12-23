/-
The labelled sums formed with other bases of the associator spaces.
-/
import Canon.Lemmas.DouglasReutter.Locality.Choices
import Canon.Lemmas.DouglasReutter.Moves.Contraction

/-!
# Weights formed with other bases

A frame gives every state on a tetrahedron a basis of its positive associator space with the
dual family in the negative one.  The weight of a 4-simplex is the sum over the states on it of
the 10j symbol at the vectors that the labels of its faces pick from their frames, and so it is
linear in the vector at every face and sees at each face one of the two vectors only.

* `DouglasReutter.Locality.Frame`: frames, with the standard one `DouglasReutter.Locality.stdFrame`.
* `DouglasReutter.Locality.complexSumWith`: the sum formed with a frame for every tetrahedron.
* `DouglasReutter.Locality.exists_linearMap_pentSum`: linearity in the vectors at one face.
* `DouglasReutter.Locality.weightWith_std`: the standard frame gives the weights.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal
open Function (update)
open scoped Classical

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {ω : Palette M}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

/-- A basis of the positive associator space of every state on a tetrahedron, with the dual
family in the negative one. -/
structure Frame (ω : Palette M) where
  /-- The basis. -/
  basis (τ : TetLabel ω) :
    Module.Basis (Fin (Module.finrank k (τ.left ⟶ τ.right))) k (τ.left ⟶ τ.right)
  /-- The dual family. -/
  dual (τ : TetLabel ω) : Fin (Module.finrank k (τ.left ⟶ τ.right)) → (τ.right ⟶ τ.left)
  /-- The family is dual to the basis under the trace pairing. -/
  pairing (τ : TetLabel ω) (i : Fin (Module.finrank k (τ.left ⟶ τ.right)))
    (a : τ.left ⟶ τ.right) :
    h.tracePairing S τ.right τ.left (dual τ i) a = (basis τ).repr a i

variable (ω) in
/-- The frame of the bases of the state sum. -/
noncomputable def stdFrame : Frame h S ω where
  basis τ := τ.posBasis h
  dual τ := τ.dualFamily h S
  pairing τ i a := by
    have := h.isPerfPair_tracePairing S τ.right τ.left
    exact (LinearMap.congr_fun ((h.tracePairing S τ.right τ.left).apply_symm_toPerfPair_self
      ((τ.posBasis h).coord i)) a).trans ((τ.posBasis h).coord_apply i a)

variable {h S}

/-- **Two frames give the same sum of a bilinear form at every state.** -/
theorem Frame.sum_eq (Φ Ψ : Frame h S ω) (τ : TetLabel ω)
    (β : (τ.left ⟶ τ.right) →ₗ[k] (τ.right ⟶ τ.left) →ₗ[k] k) :
    ∑ i, β (Φ.basis τ i) (Φ.dual τ i) = ∑ i, β (Ψ.basis τ i) (Ψ.dual τ i) :=
  (Moves.contraction_eq_sum h S τ.left τ.right _ _ (Φ.pairing τ) β).symm.trans
    (Moves.contraction_eq_sum h S τ.left τ.right _ _ (Ψ.pairing τ) β)

/-- The positive vector that a label picks at every state. -/
noncomputable def Frame.posVec (Φ : Frame h S ω) :
    Label ω k → ∀ τ : TetLabel ω, τ.left ⟶ τ.right
  | .inr (.inr ⟨τ, i⟩) => Pi.single τ (Φ.basis τ i)
  | _ => 0

/-- The negative vector that a label picks at every state. -/
noncomputable def Frame.negVec (Φ : Frame h S ω) :
    Label ω k → ∀ τ : TetLabel ω, τ.right ⟶ τ.left
  | .inr (.inr ⟨τ, i⟩) => Pi.single τ (Φ.dual τ i)
  | _ => 0

/-- A label picks a vector only at its own state. -/
theorem Frame.eq_zero_of_ne_ofTet (Φ : Frame h S ω) {l : Label ω k} {τ : TetLabel ω}
    (hl : ∀ i, l ≠ .ofTet τ i) : Φ.posVec l τ = 0 ∧ Φ.negVec l τ = 0 := by
  rcases l with a | t | ⟨τ', i⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · have hne : τ ≠ τ' := by
      rintro rfl
      exact hl i rfl
    exact ⟨Pi.single_eq_of_ne hne _, Pi.single_eq_of_ne hne _⟩

/-- A label picks its vector at its state. -/
theorem Frame.vec_ofTet (Φ : Frame h S ω) (τ : TetLabel ω)
    (i : Fin (Module.finrank k (τ.left ⟶ τ.right))) :
    Φ.posVec (.ofTet τ i) τ = Φ.basis τ i ∧ Φ.negVec (.ofTet τ i) τ = Φ.dual τ i :=
  ⟨Pi.single_eq_same _ _, Pi.single_eq_same _ _⟩

variable (h S)

variable (k) in
include k in
omit [IsAlgClosed k] in
/-- There are finitely many states on a tetrahedron. -/
theorem finite_tetLabel : Finite (TetLabel ω) := by
  have := finite_label (ω := ω) (k := k)
  have : Finite (TriLabel ω) := Finite.of_injective (fun t => (.inr (.inl t) : Label ω k))
    fun _ _ e => Sum.inl.inj (Sum.inr.inj e)
  exact
    Finite.of_injective (β := TriLabel ω × TriLabel ω × TriLabel ω × TriLabel ω)
      (fun τ => (⟨_, _, _, τ.t₀₁₂⟩, ⟨_, _, _, τ.t₀₂₃⟩, ⟨_, _, _, τ.t₁₂₃⟩, ⟨_, _, _, τ.t₀₁₃⟩))
      fun ⟨a, b, c, d, e, g, f₁, f₂, f₃, f₄⟩ ⟨a', b', c', d', e', g', g₁, g₂, g₃, g₄⟩ hab => by
        simp only [Prod.mk.injEq] at hab
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hab
        cases h₁
        cases h₂
        cases h₃
        cases h₄
        rfl

variable (k) in
include k in
omit [IsAlgClosed k] in
/-- There are finitely many states on a 4-simplex. -/
theorem finite_pentLabel : Finite (PentLabel ω) := by
  have := finite_tetLabel (ω := ω) k
  refine Finite.of_injective (fun Q : PentLabel ω => (Q.face₀, Q.face₂, Q.face₃, Q.face₁))
    fun Q Q' e => ?_
  simp only [Prod.mk.injEq] at e
  exact PentLabel.ext_faces e.1 e.2.1 e.2.2.1 e.2.2.2

/-- The 10j symbol of a state on a 4-simplex at the vectors `x` and `y` given at the faces. -/
noncomputable def symbolAt (ε : Bool) (Q : PentLabel ω)
    (x : Fin 5 → ∀ τ : TetLabel ω, τ.left ⟶ τ.right)
    (y : Fin 5 → ∀ τ : TetLabel ω, τ.right ⟶ τ.left) : k :=
  match ε with
  | true => Moves.posValue h S Q.t₀₁₂.1 Q.t₁₂₃.1 Q.t₂₃₄.1 Q.t₀₁₃.1 Q.t₀₂₃.1 Q.t₁₂₄.1 Q.t₁₃₄.1
      Q.t₀₁₄.1 Q.t₀₂₄.1 Q.t₀₃₄.1 (x 4 Q.face₄) (x 2 Q.face₂) (x 0 Q.face₀) (y 3 Q.face₃)
      (y 1 Q.face₁)
  | false => Moves.negValue h S Q.t₀₁₂.1 Q.t₁₂₃.1 Q.t₂₃₄.1 Q.t₀₁₃.1 Q.t₀₂₃.1 Q.t₁₂₄.1 Q.t₁₃₄.1
      Q.t₀₁₄.1 Q.t₀₂₄.1 Q.t₀₃₄.1 (x 1 Q.face₁) (x 3 Q.face₃) (y 0 Q.face₀) (y 2 Q.face₂)
      (y 4 Q.face₄)

/-- The symbol vanishes when a vector that it sees does. -/
theorem symbolAt_eq_zero {ε : Bool} {Q : PentLabel ω}
    {x : Fin 5 → ∀ τ : TetLabel ω, τ.left ⟶ τ.right}
    {y : Fin 5 → ∀ τ : TetLabel ω, τ.right ⟶ τ.left}
    (hz : (x 0 Q.face₀ = 0 ∧ y 0 Q.face₀ = 0) ∨ (x 1 Q.face₁ = 0 ∧ y 1 Q.face₁ = 0) ∨
      (x 2 Q.face₂ = 0 ∧ y 2 Q.face₂ = 0) ∨ (x 3 Q.face₃ = 0 ∧ y 3 Q.face₃ = 0) ∨
      (x 4 Q.face₄ = 0 ∧ y 4 Q.face₄ = 0)) :
    symbolAt h S ε Q x y = 0 := by
  rcases ε <;> simp only [symbolAt, Moves.posValue, Moves.negValue] <;>
    rcases hz with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hy]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₀ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero
  · rw [hx]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₁ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero
  · rw [hy]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₂ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero
  · rw [hx]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero
  · rw [hy]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₄ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero
  · rw [hx]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₀ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero
  · rw [hy]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₁ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero
  · rw [hx]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₂ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero
  · rw [hy]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero
  · rw [hx]
    exact (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₄ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)).map_zero

/-- The sum of the symbols over the states on a 4-simplex. -/
noncomputable def pentSum (ε : Bool) (x : Fin 5 → ∀ τ : TetLabel ω, τ.left ⟶ τ.right)
    (y : Fin 5 → ∀ τ : TetLabel ω, τ.right ⟶ τ.left) : k :=
  ∑ᶠ Q : PentLabel ω, symbolAt h S ε Q x y

variable {ε : Bool} {x : Fin 5 → ∀ τ : TetLabel ω, τ.left ⟶ τ.right}
  {y : Fin 5 → ∀ τ : TetLabel ω, τ.right ⟶ τ.left} {j : Fin 5}

/-- **The sum is linear in the vector that it sees at one face.**  It sees the positive one when
the sign is positive and the face even or both are not. -/
theorem exists_linearMap_pentSum (hj : ε = true ↔ Even (j : ℕ)) :
    ∃ L : (∀ τ : TetLabel ω, τ.left ⟶ τ.right) →ₗ[k] k, ∀ a b,
      pentSum h S ε (update x j a) (update y j b) = L a := by
  have := finite_pentLabel (ω := ω) k
  have := Fintype.ofFinite (PentLabel ω)
  suffices key : ∀ Q : PentLabel ω, ∃ L : (∀ τ : TetLabel ω, τ.left ⟶ τ.right) →ₗ[k] k,
      ∀ a b, symbolAt h S ε Q (update x j a) (update y j b) = L a by
    choose L hL using key
    refine ⟨∑ Q, L Q, fun a b => ?_⟩
    simp only [pentSum, finsum_eq_sum_of_fintype, hL, LinearMap.coe_sum, Finset.sum_apply]
  intro Q
  rcases ε <;> fin_cases j <;> (try exact absurd hj (by decide))
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₁ h _ _ _ _ _ _ _ _ _ _ (x 3 Q.face₃) (y 0 Q.face₀) (y 2 Q.face₂) (y 4 Q.face₄)))).comp
        (LinearMap.proj Q.face₁), fun a b => by simp [symbolAt, Moves.negValue]; rfl⟩
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ (x 1 Q.face₁) (y 0 Q.face₀) (y 2 Q.face₂) (y 4 Q.face₄)))).comp
        (LinearMap.proj Q.face₃), fun a b => by simp [symbolAt, Moves.negValue]; rfl⟩
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₀ h _ _ _ _ _ _ _ _ _ _ (x 4 Q.face₄) (x 2 Q.face₂) (y 3 Q.face₃) (y 1 Q.face₁)))).comp
        (LinearMap.proj Q.face₀), fun a b => by simp [symbolAt, Moves.posValue]; rfl⟩
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₂ h _ _ _ _ _ _ _ _ _ _ (x 4 Q.face₄) (x 0 Q.face₀) (y 3 Q.face₃) (y 1 Q.face₁)))).comp
        (LinearMap.proj Q.face₂), fun a b => by simp [symbolAt, Moves.posValue]; rfl⟩
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₄ h _ _ _ _ _ _ _ _ _ _ (x 2 Q.face₂) (x 0 Q.face₀) (y 3 Q.face₃) (y 1 Q.face₁)))).comp
        (LinearMap.proj Q.face₄), fun a b => by simp [symbolAt, Moves.posValue]; rfl⟩

/-- The sum is linear in the negative vector at the other faces. -/
theorem exists_linearMap_pentSum_dual (hj : ¬(ε = true ↔ Even (j : ℕ))) :
    ∃ L : (∀ τ : TetLabel ω, τ.right ⟶ τ.left) →ₗ[k] k, ∀ a b,
      pentSum h S ε (update x j a) (update y j b) = L b := by
  have := finite_pentLabel (ω := ω) k
  have := Fintype.ofFinite (PentLabel ω)
  suffices key : ∀ Q : PentLabel ω, ∃ L : (∀ τ : TetLabel ω, τ.right ⟶ τ.left) →ₗ[k] k,
      ∀ a b, symbolAt h S ε Q (update x j a) (update y j b) = L b by
    choose L hL using key
    refine ⟨∑ Q, L Q, fun a b => ?_⟩
    simp only [pentSum, finsum_eq_sum_of_fintype, hL, LinearMap.coe_sum, Finset.sum_apply]
  intro Q
  rcases ε <;> fin_cases j <;> (try exact absurd hj (by decide))
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₀ h _ _ _ _ _ _ _ _ _ _ (x 1 Q.face₁) (x 3 Q.face₃) (y 2 Q.face₂) (y 4 Q.face₄)))).comp
        (LinearMap.proj Q.face₀), fun a b => by simp [symbolAt, Moves.negValue]; rfl⟩
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₂ h _ _ _ _ _ _ _ _ _ _ (x 1 Q.face₁) (x 3 Q.face₃) (y 0 Q.face₀) (y 4 Q.face₄)))).comp
        (LinearMap.proj Q.face₂), fun a b => by simp [symbolAt, Moves.negValue]; rfl⟩
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₄ h _ _ _ _ _ _ _ _ _ _ (x 1 Q.face₁) (x 3 Q.face₃) (y 0 Q.face₀) (y 2 Q.face₂)))).comp
        (LinearMap.proj Q.face₄), fun a b => by simp [symbolAt, Moves.negValue]; rfl⟩
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₁ h _ _ _ _ _ _ _ _ _ _ (x 4 Q.face₄) (x 2 Q.face₂) (x 0 Q.face₀) (y 3 Q.face₃)))).comp
        (LinearMap.proj Q.face₁), fun a b => by simp [symbolAt, Moves.posValue]; rfl⟩
  · exact ⟨(IsLinearMap.mk' _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ (x 4 Q.face₄) (x 2 Q.face₂) (x 0 Q.face₀) (y 1 Q.face₁)))).comp
        (LinearMap.proj Q.face₃), fun a b => by simp [symbolAt, Moves.posValue]; rfl⟩

/-- The weight of a 4-simplex with the sign `ε` and the frames `Φ i` at its faces. -/
noncomputable def pentWeightWith (ε : Bool) (Φ : Fin 5 → Frame h S ω)
    (f : Fin 5 → Label ω k) : k :=
  pentSum h S ε (fun i => (Φ i).posVec (f i)) fun i => (Φ i).negVec (f i)

/-- Only states with the labels of the faces count. -/
theorem pentWeightWith_eq_of_eq (Φ : Fin 5 → Frame h S ω) {f : Fin 5 → Label ω k}
    {Q : PentLabel ω} {c₀ c₁ c₂ c₃ c₄}
    (hf : f = ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁, .ofTet Q.face₂ c₂, .ofTet Q.face₃ c₃,
      .ofTet Q.face₄ c₄]) :
    pentWeightWith h S ε Φ f =
      symbolAt h S ε Q (fun i => (Φ i).posVec (f i)) fun i => (Φ i).negVec (f i) := by
  have := finite_pentLabel (ω := ω) k
  refine finsum_eq_single _ Q fun Q' hne => symbolAt_eq_zero h S ?_
  by_contra hn
  simp only [not_or] at hn
  have fit : ∀ (i : Fin 5) (τ : TetLabel ω),
      ¬((Φ i).posVec (f i) τ = 0 ∧ (Φ i).negVec (f i) τ = 0) → ∃ c, f i = .ofTet τ c :=
    fun i τ hz => by_contra fun hc => hz ((Φ i).eq_zero_of_ne_ofTet fun c e => hc ⟨c, e⟩)
  obtain ⟨d₀, e₀⟩ := fit 0 _ hn.1
  obtain ⟨d₁, e₁⟩ := fit 1 _ hn.2.1
  obtain ⟨d₂, e₂⟩ := fit 2 _ hn.2.2.1
  obtain ⟨d₃, e₃⟩ := fit 3 _ hn.2.2.2.1
  subst hf
  simp only [Matrix.cons_val, Sum.inr.injEq, Sigma.mk.injEq] at e₀ e₁ e₂ e₃
  exact hne (PentLabel.ext_faces e₀.1.symm e₂.1.symm e₃.1.symm e₁.1.symm)

/-- Without a state on the faces the weight is zero. -/
theorem pentWeightWith_eq_zero (Φ : Fin 5 → Frame h S ω) {f : Fin 5 → Label ω k}
    (hf : ∀ (Q : PentLabel ω) c₀ c₁ c₂ c₃ c₄, f ≠ ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁,
      .ofTet Q.face₂ c₂, .ofTet Q.face₃ c₃, .ofTet Q.face₄ c₄]) :
    pentWeightWith h S ε Φ f = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun Q => symbolAt_eq_zero h S ?_
  by_contra hn
  simp only [not_or] at hn
  have fit : ∀ (i : Fin 5) (τ : TetLabel ω),
      ¬((Φ i).posVec (f i) τ = 0 ∧ (Φ i).negVec (f i) τ = 0) → ∃ c, f i = .ofTet τ c :=
    fun i τ hz => by_contra fun hc => hz ((Φ i).eq_zero_of_ne_ofTet fun c e => hc ⟨c, e⟩)
  obtain ⟨d₀, e₀⟩ := fit 0 _ hn.1
  obtain ⟨d₁, e₁⟩ := fit 1 _ hn.2.1
  obtain ⟨d₂, e₂⟩ := fit 2 _ hn.2.2.1
  obtain ⟨d₃, e₃⟩ := fit 3 _ hn.2.2.2.1
  obtain ⟨d₄, e₄⟩ := fit 4 _ hn.2.2.2.2
  exact hf Q d₀ d₁ d₂ d₃ d₄ (funext fun i => by fin_cases i <;> assumption)

/-- **The standard frame gives the weight of the state sum.** -/
theorem pentWeightWith_std (f : Fin 5 → Label ω k) :
    pentWeightWith h S ε (fun _ => stdFrame ω h S) f = pentWeight h S ε f := by
  by_cases hf : ∃ (Q : PentLabel ω) (c₀ : _) (c₁ : _) (c₂ : _) (c₃ : _) (c₄ : _),
      f = ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁, .ofTet Q.face₂ c₂, .ofTet Q.face₃ c₃,
        .ofTet Q.face₄ c₄]
  · obtain ⟨Q, c₀, c₁, c₂, c₃, c₄, hf⟩ := hf
    rw [pentWeightWith_eq_of_eq h S _ hf, pentWeight_eq h S ε Q c₀ c₁ c₂ c₃ c₄ hf, hf]
    cases ε <;> simp only [symbolAt, Matrix.cons_val, (Frame.vec_ofTet _ _ _).1,
      (Frame.vec_ofTet _ _ _).2] <;> rfl
  · simp only [not_exists] at hf
    rw [pentWeightWith_eq_zero h S _ fun Q c₀ c₁ c₂ c₃ c₄ => hf Q c₀ c₁ c₂ c₃ c₄,
      pentWeight_eq_zero h S ε fun Q c₀ c₁ c₂ c₃ c₄ => hf Q c₀ c₁ c₂ c₃ c₄]

variable {V : Type*} [LinearOrder V]

/-- The weight of a simplex formed with the frame `Φ t` at every tetrahedron `t`. -/
noncomputable def weightWith (R : Choice ω V) (Φ : Finset V → Frame h S ω) (σ : Finset V → ℤˣ)
    (f : Finset V → Label ω k) (s : Finset V) : k :=
  if h5 : s.card = 5 then
    pentWeightWith h S (decide (σ s = 1)) (fun i => Φ (s.erase (s.orderEmbOfFin h5 i)))
      fun i => f (s.erase (s.orderEmbOfFin h5 i))
  else weight h S R σ f s

/-- **The sum over a complex formed with frames.** -/
noncomputable def complexSumWith (R : Choice ω V) (Φ : Finset V → Frame h S ω)
    (σ : Finset V → ℤˣ) (D : Finset (Finset V)) (f₀ : Finset V → Label ω k) : k :=
  sumOver (labelled D) (fun f => ∏ s ∈ D, weightWith h S R Φ σ f s) f₀

/-- The standard frame gives the weights. -/
theorem weightWith_std (R : Choice ω V) (σ : Finset V → ℤˣ) (f : Finset V → Label ω k)
    (s : Finset V) : weightWith h S R (fun _ => stdFrame ω h S) σ f s = weight h S R σ f s := by
  rw [weightWith]
  split_ifs with h5
  · rw [pentWeightWith_std, weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_pos h5]
  · rfl

/-- The standard frame gives the sum. -/
theorem complexSumWith_std (R : Choice ω V) (σ : Finset V → ℤˣ) (D : Finset (Finset V))
    (f₀ : Finset V → Label ω k) :
    complexSumWith h S R (fun _ => stdFrame ω h S) σ D f₀ = complexSum h S R σ D f₀ :=
  sumOver_congr fun f _ => Finset.prod_congr rfl fun s _ => weightWith_std h S R σ f s

end DouglasReutter.Locality
