/-
Scalars of framed diagrams and values of framed manifolds, computed from their codes.
-/
import Canon.Kuperberg.FramedObject.Witnesses.CodeValues
import Canon.Kuperberg.Presentation.Sanity
import Canon.Lemmas.Kuperberg.TypedCodeValue

/-!
# Scalars of framed diagrams, computed from their codes

A framed diagram of a closed manifold has the scalars which the rule gives to any one system of its
numbers. With this the scalars of the diagrams of genus one of the 3-sphere and of the product of
the 2-sphere and the circle are read off.
-/

namespace Kuperberg

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff MonObj ComonObj
open Integrals (IsDiagramValue)
open Integrals.IsDiagramValue (IsCodeValue)

universe v u

section Diagram

open Metric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] (P : Integrals H) (k : Type*) [Field k] [Linear k C]

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace B N] [IsManifold I ∞ N]
  {oN : Manifold.Orientation I N}
  {FN : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

variable {P k}

/-- Property. The circles of a diagram with a scalar form a Heegaard diagram on the two pieces:
these are handlebodies of the genus of the diagram which meet in their common boundary surface
and cover the manifold, which is therefore connected. -/
theorem isDiagramValue_isHeegaardDiagram {g : ℕ} {H₁ H₂ : Set N} {α β : Fin g → Circle → N}
    {z : k} (h : IsDiagramValue P.typed k oN FN H₁ H₂ α β z) :
    Manifold3.IsHeegaardDiagram g H₁ H₂ α β ∧ H₁ ∪ H₂ = Set.univ ∧ ConnectedSpace N := by
  obtain ⟨-, -, -, c, lower, upper, n, t, -, hcode, -⟩ := h
  exact ⟨hcode.2.1, hcode.2.1.isHeegaardSplitting.union_eq_univ,
    hcode.2.1.isHeegaardSplitting.connectedSpace⟩

/-- Property. The numbers of a framed Heegaard diagram of a closed manifold give a scalar of
the diagram. -/
theorem isDiagramValue_of_isCodeValue [CompactSpace N] [BoundarylessManifold I N] {g c : ℕ}
    {H₁ H₂ : Set N} {α β : Fin g → Circle → N} {lower upper : Fin g → ℝ × List (Fin c)}
    {n t : Fin c → ℤ} {z : k} (hcode : IsFramedHeegaardCode oN FN H₁ H₂ α β lower upper n t)
    (hz : IsCodeValue P.typed k lower upper n t z) : IsDiagramValue P.typed k oN FN H₁ H₂ α β z :=
  Integrals.isDiagramValue_iff.2
    ⟨inferInstance, inferInstance, c, lower, upper, n, t, hcode, hz⟩

/-- The numbers of a single lower or upper circle, which has the total rotation `θ` and meets the
crossings of the list `l` in this order. -/
abbrev oneCircle {c : ℕ} (θ : ℝ) (l : List (Fin c)) : Fin 1 → ℝ × List (Fin c) := fun _ => (θ, l)

/-- The fields of frames of a manifold modelled on `ℝ³`: a frame of the tangent space at every
point, with no condition of continuity or orientation. This is the type of the data only. A framing
is a field of frames with the property `Manifold.IsFraming`, which a framed Heegaard diagram asks
for (`Kuperberg.IsFramedHeegaardCode`) and which a field of frames need not have
(`Manifold.not_isFraming_euclidean_ite`). -/
abbrev FrameField (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Type _ :=
  (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : FrameField M} {H₁ H₂ : Set M}

variable (P k)

/-- Property (the choice of the numbers is harmless). On a closed manifold modelled on `ℝ³`,
the scalars of a framed diagram are the scalars which the rule gives for any one system of its
numbers: the numbers of a framed diagram are determined up to the names of the crossings, and
the contraction does not depend on these names. -/
theorem isDiagramValue_iff_isCodeValue [CompactSpace M]
    {g c : ℕ} {α β : Fin g → Circle → M} {lower upper : Fin g → ℝ × List (Fin c)}
    {n t : Fin c → ℤ} (hcode : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (z : k) :
    IsDiagramValue P.typed k o F H₁ H₂ α β z ↔ IsCodeValue P.typed k lower upper n t z := by
  refine ⟨fun h => ?_, isDiagramValue_of_isCodeValue hcode⟩
  obtain ⟨-, -, c', lower', upper', n', t', hcode', hval⟩ := Integrals.isDiagramValue_iff.1 h
  obtain ⟨-, el, mu, hel, hmu, hz⟩ := P.isCodeValue_typed_iff.1 hval
  obtain ⟨e, hl, hu, hnt⟩ := hcode.exists_equiv hcode'
  refine P.isCodeValue_typed_iff.2
    ⟨hcode.perm, el, mu, fun i => by rw [hel i, hl i], fun j => by rw [hmu j, hu j], ?_⟩
  have h1 : (List.ofFn fun i => (el i, (lower' i).2)) =
      (List.ofFn fun i => (el i, (lower i).2)).map (Prod.map id (List.map e)) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp [hl i]
  have h2 : (List.ofFn fun j => (mu j, (upper' j).2)) =
      (List.ofFn fun j => (mu j, (upper j).2)).map (Prod.map id (List.map e)) := by
    rw [List.map_ofFn]
    congr 1
    funext j
    simp [hu j]
  rw [hz, h1, h2, P.contraction_map e.injective]
  congr 1 <;> funext x <;> simp [hnt x]

/-- Value (one lower and one upper circle with one crossing). On a closed manifold modelled on
`ℝ³`, if the lower circle has the total rotation `el - 1/2`, the upper circle the total rotation
`1/2 - mu` and the crossing the integers `n` and `t`, the scalars of the diagram are those of
the twisted cointegral of index `el`, the map `𝒮 ^ (n + 1) ∘ T ^ t` of the crossing and the twisted
integral of index `mu` in a row, and no others: the numbers of a framed diagram are determined
up to the names of the crossings. -/
theorem isDiagramValue_iff_of_one_crossing [CompactSpace M]
    {α β : Fin 1 → Circle → M} {n t : Fin 1 → ℤ} {el mu : ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => ((el : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - (mu : ℝ), [(0 : Fin 1)])) n t) (z : k) :
    IsDiagramValue P.typed k o F H₁ H₂ α β z ↔
      z • 𝟙 (𝟙_ C) =
        P.twistedCointegral el ≫ P.crossing (n 0 + 1) (t 0) ≫ P.twistedIntegral mu := by
  constructor
  · intro h
    obtain ⟨-, -, c, lower, upper, n', t', hcode', hval⟩ := Integrals.isDiagramValue_iff.1 h
    obtain ⟨-, el', mu', hel, hmu, hz⟩ := P.isCodeValue_typed_iff.1 hval
    obtain ⟨e, hl, hu, hnt⟩ := hcode.exists_equiv hcode'
    have e1 : el' 0 = el := by
      have h1 := hel 0
      rw [hl 0] at h1
      exact_mod_cast sub_left_injective h1
    have e2 : mu' 0 = mu := by
      have h1 := hmu 0
      rw [hu 0] at h1
      have h2 : (mu' 0 : ℝ) = mu := by
        simp only at h1
        linarith
      exact_mod_cast h2
    rw [hz, P.contraction_ofFn_crossing el' mu' (fun i => (lower i).2)
      (fun j => (upper j).2) (e 0) (by simp [hl 0]) (by simp [hu 0]) (fun x => n' x + 1) t', e1, e2,
      (hnt 0).1, (hnt 0).2]
  · intro hz
    refine isDiagramValue_of_isCodeValue hcode ?_
    exact (isCodeValue_one_crossing_iff P k el mu _ _ rfl (by ring) n t z).2 hz

/-- The numbers of the diagram of genus one of the 3-sphere on the Clifford torus, framed by
`Kuperberg.cliffordFrame`, with the total rotations written as `el - 1/2` and `1/2 - mu`. -/
theorem isFramedHeegaardCode_cliffordFrame_int :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
      cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
      (fun _ => (((1 : ℤ) : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - ((0 : ℤ) : ℝ), [(0 : Fin 1)])) (fun _ => -1) (fun _ => 0) := by
  convert isFramedHeegaardCode_cliffordFrame.2 using 2 <;> norm_num

/-- The numbers of the diagram on the Clifford torus with its upper circle reversed, with the
total rotations written as `el - 1/2` and `1/2 - mu`. -/
theorem isFramedHeegaardCode_cliffordFrame_upper_inv_int :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
      cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
      (fun _ u => cliffordUpperCircle u⁻¹) (fun _ => (((1 : ℤ) : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - ((1 : ℤ) : ℝ), [(0 : Fin 1)])) (fun _ => 0) (fun _ => 0) := by
  convert isFramedHeegaardCode_cliffordFrame_upper_inv using 2 <;> norm_num

/-- The numbers of the diagram on the Clifford torus with its lower circle reversed, with the
total rotations written as `el - 1/2` and `1/2 - mu`. -/
theorem isFramedHeegaardCode_cliffordFrame_lower_inv_int :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
      cliffordUpperTorus (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹)
      (fun _ => cliffordUpperCircle) (fun _ => (((0 : ℤ) : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - ((0 : ℤ) : ℝ), [(0 : Fin 1)])) (fun _ => -2) (fun _ => 0) := by
  convert isFramedHeegaardCode_cliffordFrame_lower_inv using 2 <;> norm_num

/-- Example and value (the 3-sphere, genus one, one crossing). For the framing
`Kuperberg.cliffordFrame` of the 3-sphere, the diagram of genus one on the Clifford torus, with
the lower circle `u ↦ (u, -1) / √2` and the upper circle `u ↦ (-1, u) / √2`, has the total
rotations `1/2`, `1/2` and `n = -1`, `t = 0` at its one crossing. So the lower circle carries
the twisted cointegral of index `1`, the source's `e_{1/2}`, the upper circle the twisted
integral of index `0`, the source's `μ_{-1/2}`, and the crossing the identity: the scalars of
the diagram are those of `μ_{-1/2} ∘ e_{1/2}`. -/
theorem isDiagramValue_clifford_iff (z : k) :
    IsDiagramValue P.typed k (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        z ↔
      z • 𝟙 (𝟙_ C) = P.twistedCointegral 1 ≫ P.crossing 0 0 ≫ P.twistedIntegral 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact isDiagramValue_iff_of_one_crossing P k isFramedHeegaardCode_cliffordFrame_int z

end Diagram

section DiagramFG

open Hopf Metric

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : FrameField M} {H₁ H₂ : Set M}

/-- Value (one crossing, Hopf algebras). For the Hopf object of a finite-dimensional Hopf
algebra with the system of integrals of a normalised pair, a framed diagram with one lower
circle, one upper circle and one crossing has the scalar `μ_{mu}(S^{n + 1} T^t e_{el})` and no
other. -/
theorem isDiagramValue_toIntegrals_iff_of_one_crossing [CompactSpace M]
    (P₀ : IntegralPair k A) {α β : Fin 1 → Circle → M}
    {n t : Fin 1 → ℤ} {el mu : ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => ((el : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - (mu : ℝ), [(0 : Fin 1)])) n t) (z : k) :
    IsDiagramValue P₀.toIntegrals.typed k o F H₁ H₂ α β z ↔
      z = twistedIntegral P₀ mu (crossingMap P₀ (n 0 + 1) (t 0) (twistedCointegral P₀ el)) := by
  rw [isDiagramValue_iff_of_one_crossing P₀.toIntegrals k hcode, toIntegrals_twistedCointegral,
    toIntegrals_twistedIntegral, toIntegrals_crossing_int]
  change _ = fgVector _ ≫ fgEnd _ ≫ fgForm _ ↔ _
  rw [fgEnd_comp_fgForm, fgVector_comp_fgForm]
  exact (smul_id_fg_injective (k := k)).eq_iff

end DiagramFG

section TypedFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H : C} [HopfObj H] {L : C} {P : TypedIntegrals H L} {k : Type*} [Field k] [Linear k C] {z : k}
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- Property (integrals of any type). The scalar of a framed Heegaard diagram which presents a mean
of two framings is a value of the manifold with the first one. -/
theorem typedFramedValue_of_isDiagramValue {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} (hF : IsPresentedFraming o F G H₁ H₂ α β)
    (hz : IsDiagramValue P k o F H₁ H₂ α β z) : P.IsFramedValue k o F z :=
  ⟨F, G, g, H₁, H₂, α, β,
    Manifold.FramingHomotopic.refl (isPresentedFraming_isHeegaardDiagram hF).1, hF, hz⟩

end TypedFramed

section SphereCircle

open Hopf Metric SphereCircle

/-- Example (the numbers of this diagram). The framed diagram of genus one of the product of
the 2-sphere and the circle has a lower circle of total rotation `-1/2`, an upper circle of
total rotation `1/2` and no crossings: the numbers of the source's computation on this manifold
(p. 34). -/
theorem isFramedHeegaardCode_sphereCircle (n t : Fin 0 → ℤ) :
    IsFramedHeegaardCode SphereCircle.orientation SphereCircle.frame lowerBody upperBody
      lowerCircle upperCircle (fun _ => (-(1 / 2), ([] : List (Fin 0))))
      (fun _ => (1 / 2, [])) n t :=
  SphereCircle.isFramedHeegaardCode n t

/-- Value (every Hopf object). A scalar of the rule for one lower circle of total rotation
`-1/2` and one upper circle of total rotation `1/2` which do not meet is a scalar of the diagram
of genus one of the product of the 2-sphere and the circle and a value of this framed
manifold. -/
theorem isFramedValue_sphereCircle_of_isCodeValue {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H : C} [HopfObj H]
    (P : Integrals H) {k : Type*} [Field k] [Linear k C] {n t : Fin 0 → ℤ} {z : k}
    (hz : IsCodeValue P.typed k (fun _ : Fin 1 => (-(1 / 2), [])) (fun _ => (1 / 2, [])) n t z) :
    IsDiagramValue P.typed k SphereCircle.orientation SphereCircle.frame lowerBody upperBody
        lowerCircle upperCircle z ∧
      P.IsFramedValue k SphereCircle.orientation SphereCircle.frame z := by
  have := SphereCircle.boundarylessManifold
  have hc := isFramedHeegaardCode_sphereCircle n t
  have h := isDiagramValue_of_isCodeValue hc hz
  obtain ⟨G, hG⟩ := isPresentedFraming_iff.2 ⟨⟨0, _, _, n, t, hc⟩, SphereCircle.isPresented⟩
  exact ⟨h, typedFramedValue_of_isDiagramValue hG h⟩

end SphereCircle

end Kuperberg
