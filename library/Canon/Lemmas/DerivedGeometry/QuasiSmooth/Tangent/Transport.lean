import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.QuasiIsomorphism
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility

/-!
# Values on the linear complex along quasi-isomorphisms

A family of values on the generators of degree one that kills the linear differential stands for
a map of degree `-1` out of the differentials, and is trivial when it is a family on the
generators of degree zero after the linear differential.  Along a quasi-isomorphism these families
modulo the trivial ones correspond.

* `DerivedGeometry.exists_evalValues_linearD_of_retraction`: a family trivial after pulling back
  is trivial;
* `DerivedGeometry.exists_values_of_quasiIso`: every family on the source comes from the target.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open PathForms Amplitude

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B C : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GB : FreeGenerators B)

omit [Algebra ℚ k] in
/-- The values depend on the map only through `H₀`. -/
theorem evalValues_map_congr {f f' : A ⟶ C}
    (h : ∀ c, mapZeroHomology f c = mapZeroHomology f' c) (φ : GA.Index → C.zeroHomology)
    (z : GA.LinearModule) : evalValues GA f φ z = evalValues GA f' φ z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
  | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, hp, hq]
  | single i c => rw [evalValues_single, evalValues_single, h]

omit [Algebra ℚ k] in
/-- An additive function that is semilinear is given by its values on the generators. -/
theorem eq_evalValues_of_semilinear {f : A ⟶ C} (F : GA.LinearModule →+ C.zeroHomology)
    (hF : ∀ c z, F (c • z) = mapZeroHomology f c * F z) (z : GA.LinearModule) :
    F z = evalValues GA f (fun i => F (Finsupp.single i 1)) z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.map_zero]
  | add p q hp hq => rw [map_add, LinearMap.map_add, hp, hq]
  | single i c =>
    rw [evalValues_single, ← hF, Finsupp.smul_single_one]

omit [Algebra ℚ k] in
/-- A family supported in degree one only sees degree one. -/
theorem evalValues_eq_zero_of_degree {f : A ⟶ C} {φ : GA.Index → C.zeroHomology}
    (hφ : ∀ i, GA.degree i ≠ 1 → φ i = 0) {z : GA.LinearModule}
    (hz : ∀ i, GA.degree i = 1 → z i = 0) : evalValues GA f φ z = 0 :=
  (evalValues_congr GA f (φ' := 0) fun i hi => hφ i fun h => hi (hz i h)).trans
    (evalValues_zero GA f z)

/-- A family supported in degree one kills the linear differential if it kills that of the
generators of degree two. -/
theorem evalValues_linearD_eq_zero_of_gen {f : A ⟶ C} {φ : GA.Index → C.zeroHomology}
    (h₁ : ∀ i, GA.degree i ≠ 1 → φ i = 0)
    (h₂ : ∀ i, GA.degree i = 2 → evalValues GA f φ (GA.linearPart (A.obj.d (GA.gen i))) = 0)
    (z : GA.LinearModule) : evalValues GA f φ (GA.linearD z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.map_zero]
  | add p q hp hq => rw [map_add, LinearMap.map_add, hp, hq, add_zero]
  | single i c =>
    rw [GA.linearD_single, LinearMap.map_smulₛₗ]
    by_cases hi : GA.degree i = 2
    · rw [h₂ i hi, smul_zero]
    · rw [evalValues_eq_zero_of_degree GA h₁ fun j hj =>
        GA.linearPart_apply_eq_zero (A.obj.d_mem (GA.gen_mem i)) (by omega), smul_zero]

section Retraction

variable {φ : B ⟶ A} {g : A ⟶ B} {H : A ⟶ PathForms.obj A}
  (h₀ : H ≫ eval A 0 = g ≫ φ) (h₁ : H ≫ eval A 1 = 𝟙 A)
include h₀ h₁

/-- **Injectivity.** A family killing the linear differential whose pullback along a map with a
right inverse up to a path is trivial is itself trivial. -/
theorem exists_evalValues_linearD_of_retraction (f : A ⟶ C) (ω : GA.Index → C.zeroHomology)
    (hω : ∀ z, evalValues GA f ω (GA.linearD z) = 0) (ψ : GB.Index → C.zeroHomology)
    (hψ : ∀ x ∈ GB.linearPiece 1, evalValues GA f ω (linearComplexMap GA GB φ x) =
      evalValues GB (φ ≫ f) ψ (GB.linearD x)) :
    ∃ ψ' : GA.Index → C.zeroHomology, ∀ y ∈ GA.linearPiece 1,
      evalValues GA f ω y = evalValues GA f ψ' (GA.linearD y) := by
  let F : GA.LinearModule →+ C.zeroHomology :=
    AddMonoidHom.mk' (fun z => evalValues GB (φ ≫ f) ψ (linearComplexMap GB GA g z) +
      evalValues GA f ω (pathHomotopy GA GA H z)) fun a b => by
        simp only [LinearMap.map_add]
        abel
  have hF : ∀ c z, F (c • z) = mapZeroHomology f c * F z := fun c z => by
    have e₀ : mapZeroHomology (H ≫ eval A 0) c = c := (congrArg (mapZeroHomology · c) h₀).trans
      ((mapZeroHomology_comp_apply g φ c).trans (mapZeroHomology_retraction GA GB h₀ h₁ c))
    have e₁ : mapZeroHomology (φ ≫ f) (mapZeroHomology g c) = mapZeroHomology f c := by
      rw [mapZeroHomology_comp_apply, mapZeroHomology_retraction GA GB h₀ h₁]
    show evalValues GB (φ ≫ f) ψ (linearComplexMap GB GA g (c • z)) +
        evalValues GA f ω (pathHomotopy GA GA H (c • z)) = mapZeroHomology f c * (_ + _)
    rw [LinearMap.map_smulₛₗ (linearComplexMap GB GA g), LinearMap.map_smulₛₗ,
      LinearMap.map_smulₛₗ (pathHomotopy GA GA H), LinearMap.map_smulₛₗ, mul_add]
    exact congr_arg₂ (· + ·) (congrArg (· * _) e₁) (congrArg (fun x => mapZeroHomology f x * _) e₀)
  refine ⟨fun i => F (Finsupp.single i 1), fun y hy => ?_⟩
  refine Eq.trans ?_ (eq_evalValues_of_semilinear GA F hF _)
  show _ = evalValues GB (φ ≫ f) ψ (linearComplexMap GB GA g (GA.linearD y)) +
    evalValues GA f ω (pathHomotopy GA GA H (GA.linearD y))
  conv_lhs => rw [retraction_identity GA GB h₀ h₁ y]
  rw [LinearMap.map_add, LinearMap.map_add, hω, zero_add,
    hψ _ (linearComplexMap_mem_linearPiece GB GA hy), linearComplexMap_linearD]

end Retraction

/-- **Surjectivity.** Along a quasi-isomorphism `h : B → A`, every family on `B` with values in
`H₀(A)` that kills the linear differential comes from one on `A`, up to a trivial one. -/
theorem exists_values_of_quasiIso (h : B ⟶ A)
    (hinj : ∀ (m : ℤ), ∀ b ∈ B.obj.deg m, B.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
      h.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg (m + 1), B.obj.d c = b)
    (hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg m, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
        a = h.hom.toAlgHom b + A.obj.d c)
    (φ : GB.Index → A.zeroHomology) (hφ₁ : ∀ i, GB.degree i ≠ 1 → φ i = 0)
    (hφ₂ : ∀ z, evalValues GB h φ (GB.linearD z) = 0) :
    ∃ χ : GA.Index → A.zeroHomology, (∀ j, GA.degree j ≠ 1 → χ j = 0) ∧
      (∀ z, evalValues GA (𝟙 A) χ (GA.linearD z) = 0) ∧
      ∃ ψ : GB.Index → A.zeroHomology, ∀ x ∈ GB.linearPiece 1,
        evalValues GA (𝟙 A) χ (linearComplexMap GA GB h x) =
          evalValues GB h φ x + evalValues GB h ψ (GB.linearD x) := by
  obtain ⟨g, H, h₀, h₁, gi, gs⟩ := exists_quasiInverse GA hinj hsurj
  obtain ⟨g', H', h₀', h₁', -⟩ := exists_quasiInverse GB gi gs
  let χ : GA.Index → A.zeroHomology := fun j =>
    evalValues GB h φ (GB.linearPart (g.hom.toAlgHom (GA.gen j)))
  have hgh : ∀ c, mapZeroHomology (g ≫ h) c = mapZeroHomology (𝟙 A) c := fun c => by
    rw [mapZeroHomology_comp_apply, mapZeroHomology_retraction GA GB h₀ h₁]
    obtain ⟨a, -, rfl⟩ := GA.exists_classZero_eq c
    exact classZero_map GA GA (𝟙 A) a
  have hχ : ∀ y, evalValues GA (𝟙 A) χ y = evalValues GB h φ (linearComplexMap GB GA g y) :=
    fun y => (evalValues_map_congr GA hgh _ y).symm.trans
      (evalValues_linearComplexMap GA GB g h φ y).symm
  have hχd : ∀ y, evalValues GA (𝟙 A) χ (GA.linearD y) = 0 := fun y => by
    rw [hχ, linearComplexMap_linearD, hφ₂]
  refine ⟨χ, fun j hj => evalValues_eq_zero_of_degree GB hφ₁ fun l hl =>
    GB.linearPart_apply_eq_zero (g.hom.map_mem (GA.gen_mem j)) (by omega), hχd, ?_⟩
  -- the difference of the two families on `B`
  let ω : GB.Index → A.zeroHomology := fun i =>
    evalValues GA (𝟙 A) χ (GA.linearPart (h.hom.toAlgHom (GB.gen i))) - φ i
  have hω : ∀ z, evalValues GB h ω z =
      evalValues GA (𝟙 A) χ (linearComplexMap GA GB h z) - evalValues GB h φ z := fun z => by
    rw [show ω = (fun i => evalValues GA (𝟙 A) χ (GA.linearPart (h.hom.toAlgHom (GB.gen i)))) +
        -φ from funext fun i => sub_eq_add_neg _ _, evalValues_add, evalValues_neg,
      evalValues_linearComplexMap GB GA h (𝟙 A), Category.comp_id, sub_eq_add_neg]
  let F : GA.LinearModule →+ A.zeroHomology := AddMonoidHom.mk'
    (fun z => -evalValues GA (𝟙 A) χ (pathHomotopy GA GA H z)) fun a b => by
      simp only [LinearMap.map_add, neg_add]
  have hF : ∀ c z, F (c • z) = mapZeroHomology (g ≫ h) c * F z := fun c z => by
    show -evalValues GA (𝟙 A) χ (pathHomotopy GA GA H (c • z)) = mapZeroHomology (g ≫ h) c * -_
    rw [LinearMap.map_smulₛₗ (pathHomotopy GA GA H), LinearMap.map_smulₛₗ, mul_neg]
    refine congrArg (fun x => -(x * evalValues GA (𝟙 A) χ (pathHomotopy GA GA H z))) ?_
    refine (hgh _).symm.trans ?_
    rw [mapZeroHomology_comp_apply g h, mapZeroHomology_retraction GA GB h₀ h₁]
    exact congrArg (mapZeroHomology · c) h₀
  obtain ⟨ψ, hψ⟩ := exists_evalValues_linearD_of_retraction GB GA h₀' h₁' h ω
    (fun z => by rw [hω, linearComplexMap_linearD, hχd, hφ₂, sub_zero])
    (fun i => F (Finsupp.single i 1)) fun y hy => by
      rw [hω, ← hχ y, ← eq_evalValues_of_semilinear GA F hF]
      show _ - _ = -_
      have e := congrArg (evalValues GA (𝟙 A) χ) (retraction_identity GA GB h₀ h₁ y)
      rw [LinearMap.map_add, LinearMap.map_add, hχd, zero_add] at e
      rw [e]
      abel
  exact ⟨ψ, fun x hx => (sub_eq_iff_eq_add'.1 ((hω x).symm.trans (hψ x hx)))⟩

end DerivedGeometry
