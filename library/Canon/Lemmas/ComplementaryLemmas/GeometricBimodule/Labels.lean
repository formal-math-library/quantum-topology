import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Circles

/-!
# The bimodule of a flat tangle, in the basis of labellings

The group `F(T)` of a flat tangle is free on the labellings of the circles of its closures by the
two basis vectors of `ℤ[X]/(X²)`, and so it is the group of the code of the tangle.
-/

open TangleB KhovanovArc LabelTensor
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ} {D : PD (2 * n) (2 * m)} {κ : TemperleyLiebB.Diagram (2 * n) (2 * m)}
  {T : FlatTangle m n} {s : D.State}

/-- The inclusion of a summand of `F(T)`. -/
def summandIncl (T : FlatTangle m n) (c : CrossinglessMatching m) (b : CrossinglessMatching n) :
    Khovanov.DiagramBimodule.Summand T c b →ₗ[ℤ] Khovanov.DiagramBimodule T :=
  DirectSum.lof ℤ _ (fun p : CrossinglessMatching m × CrossinglessMatching n =>
    Khovanov.DiagramBimodule.Summand T p.1 p.2) (c, b)

/-- The projection to a summand of `F(T)`. -/
def summandProj (T : FlatTangle m n) (c : CrossinglessMatching m) (b : CrossinglessMatching n) :
    Khovanov.DiagramBimodule T →ₗ[ℤ] Khovanov.DiagramBimodule.Summand T c b :=
  DirectSum.component ℤ _ (fun p : CrossinglessMatching m × CrossinglessMatching n =>
    Khovanov.DiagramBimodule.Summand T p.1 p.2) (c, b)

/-- The projection to a summand is the identity there. -/
theorem summandProj_incl_self (c : CrossinglessMatching m) (b : CrossinglessMatching n)
    (x : Khovanov.DiagramBimodule.Summand T c b) : summandProj T c b (summandIncl T c b x) = x := by
  simp [summandProj, summandIncl]

/-- The projection to a summand vanishes on the other summands. -/
theorem summandProj_incl_of_ne {c c' : CrossinglessMatching m} {b b' : CrossinglessMatching n}
    (h : ¬(c = c' ∧ b = b')) (x : Khovanov.DiagramBimodule.Summand T c b) :
    summandProj T c' b' (summandIncl T c b x) = 0 := by
  simp only [summandProj, summandIncl]
  rw [DirectSum.component.of, dif_neg]
  exact fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- The tensor of a labelling of the circles of the code. -/
def tangleVec (h : IsCode D κ T) (g : Generator D s) : Khovanov.DiagramBimodule T :=
  summandIncl T g.1.2.toCrossingless g.1.1.toCrossingless
    (LabelTensor.pure (g.2 ∘ (tangleCircleEquiv g.1.1 g.1.2 s h).symm))

/-- The coefficients of the labellings. -/
def ofTangle (h : IsCode D κ T) : Khovanov.DiagramBimodule T →ₗ[ℤ] (Generator D s → ℤ) :=
  LinearMap.pi fun g => (evalAt (g.2 ∘ (tangleCircleEquiv g.1.1 g.1.2 s h).symm)).comp
    (summandProj T g.1.2.toCrossingless g.1.1.toCrossingless)

attribute [local implicit_reducible] Generator

/-- The tensors of the labellings go to the standard basis. -/
theorem ofTangle_tangleVec (h : IsCode D κ T) (g : Generator D s) :
    ofTangle h (tangleVec h g) = Pi.single g 1 := by
  funext g'
  obtain ⟨⟨b, c⟩, ℓ⟩ := g
  obtain ⟨⟨b', c'⟩, ℓ'⟩ := g'
  show evalAt _ (summandProj T _ _ (summandIncl T _ _ _)) = _
  by_cases e : b = b' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := e
    rw [summandProj_incl_self, evalAt_pure, Pi.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · congr 1
      funext y
      simpa using congrFun e (tangleCircleEquiv b c s h y)
    · rw [eq_of_heq (Sigma.mk.inj e).2]
  · rw [summandProj_incl_of_ne fun h => e ⟨toCrossingless_injective h.2,
      toCrossingless_injective h.1⟩, map_zero, Pi.single_apply, if_neg]
    exact fun h => e ⟨(congrArg (fun v => v.1.1) h).symm, (congrArg (fun v => v.1.2) h).symm⟩

/-- An element is determined by its coefficients. -/
theorem ofTangle_injective (h : IsCode D κ T) :
    Function.Injective (ofTangle (s := s) h) := fun z z' hz => by
  refine DirectSum.ext_component ℤ fun ⟨c, b⟩ => ext_evalAt fun ℓ => ?_
  have h' := congrFun hz ⟨(Matching.ofCrossingless b, Matching.ofCrossingless c),
    fun q => ℓ (tangleCircleEquiv _ _ s h q)⟩
  have hℓ : (fun q => ℓ (tangleCircleEquiv (Matching.ofCrossingless b) (Matching.ofCrossingless c)
      s h q)) ∘ (tangleCircleEquiv (Matching.ofCrossingless b) (Matching.ofCrossingless c)
        s h).symm = ℓ :=
    funext fun q => by simp
  simp only [ofTangle, LinearMap.pi_apply, LinearMap.comp_apply, hℓ] at h'
  exact h'

/-- The coefficients of a combination of labellings. -/
theorem ofTangle_linearCombination (h : IsCode D κ T) (x : Generator D s → ℤ) :
    ofTangle h (Fintype.linearCombination ℤ (tangleVec h) x) = x := by
  funext g
  simp [Fintype.linearCombination_apply, map_sum, ofTangle_tangleVec, Pi.single_apply,
    Finset.sum_apply]

/-- The functions on the labellings are the group of the flat tangle. -/
def toTangle (h : IsCode D κ T) : (Generator D s → ℤ) ≃ₗ[ℤ] Khovanov.DiagramBimodule T where
  __ := Fintype.linearCombination ℤ (tangleVec h)
  invFun := ofTangle h
  left_inv := ofTangle_linearCombination h
  right_inv z := ofTangle_injective h (ofTangle_linearCombination h (ofTangle h z))

/-- The element with given coefficients. -/
theorem toTangle_apply (h : IsCode D κ T) (x : Generator D s → ℤ) :
    toTangle h x = ∑ g, x g • tangleVec h g :=
  Fintype.linearCombination_apply ℤ (tangleVec h) x

/-- A basis vector goes to the tensor of its labelling. -/
theorem toTangle_single (h : IsCode D κ T) (g : Generator D s) :
    toTangle h (Pi.single g 1) = tangleVec h g := by
  rw [toTangle_apply]
  simp [Pi.single_apply]

end ComplementaryLemmas.GeometricBimodule
