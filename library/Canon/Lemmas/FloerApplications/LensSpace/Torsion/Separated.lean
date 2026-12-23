/-
The torsion identity from the gluing matrices of two separated links.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Separation.Peripheral
import Canon.Lemmas.FloerApplications.LensSpace.Torsion.Identity
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.TubeSnoc

/-!
# The torsion identity of separated cores

Let a homeomorphism of the complements of `(K, c)` and `(A, J)`, `A` the great circle, exchange
the tubes by the matrices `(p, 1; r, s)` at `K` and `(p, -q)` at the meridian of `c`, the tubes of
`K` and `A` being cut out of zero-framed ones.  With `l = lk (A, J)`, `f` the framing of the tube
of `J` and `b = s - f`, the meridians go to `(-l, b)` and `(p, -q l)`; the parallel of `K` shows
`lk (K, c) = l` and `p b = q l² + 1`.  So the Alexander polynomial of `K` satisfies the torsion
identity.

## Main results

* `FarFloer.LensSpace.exists_torsion_identity_linkingNumber`: at `k = lk (A, J)`.
* `FarFloer.LensSpace.exists_torsion_identity_of_separated`.
-/

open scoped Manifold LaurentPolynomial unitInterval
open Metric AddMonoidAlgebra FundamentalGroup

noncomputable section

namespace FarFloer.LensSpace

open Knot

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map that carries one loop onto another carries a transported class to a transported class. -/
theorem exists_map_transport_eq (f : C(X, Y)) {y x : X} {y' : Y} (γ : Path y y) (γ' : Path y' y')
    (h : ∀ t, f (γ t) = γ' t) (δ : Path y x) :
    ∃ δ' : Path y' (f x), FundamentalGroup.map f x
        (fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk γ))) =
      fundamentalGroupMulEquivOfPath δ' (fromPath (Path.Homotopic.Quotient.mk γ')) := by
  obtain rfl : y' = f y := by rw [← γ'.source, ← h 0, γ.source]
  obtain rfl : γ' = γ.map f.continuous := Path.ext (funext fun t => (h t).symm)
  exact ⟨δ.map f.continuous, FundamentalGroup.map_fundamentalGroupMulEquivOfPath f δ _⟩

/-- A homomorphism to an abelian group does not see the path along which a class is transported. -/
theorem monoidHom_transport_eq {A : Type*} [CommGroup A] {y x : X}
    (ψ : FundamentalGroup X x →* A) (δ δ' : Path y x) (g : FundamentalGroup X y) :
    ψ (fundamentalGroupMulEquivOfPath δ g) = ψ (fundamentalGroupMulEquivOfPath δ' g) := by
  simpa only [Abelianization.lift_apply_of] using
    congrArg (Abelianization.lift ψ) (abelianization_mulEquivOfPath_eq δ δ' g)

/-- The radial diffeomorphism onto a disc keeps `1` on the positive real axis. -/
theorem exists_univBall_one {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : ℝ, 0 < a ∧ OpenPartialHomeomorph.univBall (0 : ℂ) ρ 1 = (a : ℂ) := by
  refine ⟨ρ * (Real.sqrt 2)⁻¹, by positivity, ?_⟩
  simp [OpenPartialHomeomorph.univBall, hρ, OpenPartialHomeomorph.univUnitBall, Complex.real_smul]
  norm_num

/-- Gluing two tubes by an integral matrix carries torus loops to torus loops. -/
theorem map_torusLoop_of_glue {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (U : Tube L) (U' : Tube L') (c : L.complement → L'.complement) {i j : Fin 2} {A B C D : ℤ}
    (h : ∀ (y : L.complement) (a b u : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          U i (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      (c y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = U' j ((A : ℝ) * a + (B : ℝ) * b,
        Complex.exp ((u : ℂ) + (((C : ℝ) * b + (D : ℝ) * a : ℝ) : ℂ) * Complex.I)))
    (a b : ℤ) (t : I) :
    c (U.torusLoop i a b t) = U'.torusLoop j (C * a + D * b) (A * b + B * a) t := by
  apply Subtype.ext
  rw [h (U.torusLoop i a b t) (b * (2 * Real.pi * t)) (a * (2 * Real.pi * t)) 0
    (by simp [Tube.torusLoop])]
  show U' j (_, _) = U' j (_, _)
  congr 2
  · push_cast
    ring
  · congr 1
    push_cast
    ring

/-- The value on the image of a torus loop. -/
theorem toAdd_monoidHom_map_torusLoop
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} {U : Tube L} {U' : Tube L'}
    (hU' : U'.PreservesOrientation (Manifold.sphereOrientation 3))
    (c : L.complement ≃ₜ L'.complement) {x : L.complement}
    (ψ' : FundamentalGroup L'.complement (c x) →* Multiplicative (Fin 2 → ℤ))
    (hψ' : ∀ i g, L'.IsMeridian i g → ψ' g = Multiplicative.ofAdd (Pi.single i 1))
    {i j : Fin 2} (δ : Path (U.basePoint i) x) (ε : Path (U'.basePoint j) (c x)) {a b a' b' : ℤ}
    (h : ∀ t, c (U.torusLoop i a b t) = U'.torusLoop j a' b' t) :
    (ψ' (FundamentalGroup.map (c : C(L.complement, L'.complement)) x
        (fundamentalGroupMulEquivOfPath δ
          (fromPath (Path.Homotopic.Quotient.mk (U.torusLoop i a b)))))).toAdd =
      a' • Pi.single j 1 +
        b' • (ψ' (fundamentalGroupMulEquivOfPath ε (U'.parallelClass j))).toAdd := by
  obtain ⟨δ', hδ'⟩ := exists_map_transport_eq (c : C(L.complement, L'.complement))
    (U.torusLoop i a b) (U'.torusLoop j a' b') h δ
  rw [hδ', monoidHom_transport_eq ψ' δ' ε, toAdd_monoidHom_torusLoop ψ' hψ' hU']

/-- The linear map with given values on the basis of `ℤ²`. -/
def basisLift (v : Fin 2 → Fin 2 → ℤ) : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) where
  toFun u := u 0 • v 0 + u 1 • v 1
  map_zero' := by simp
  map_add' u u' := by simp only [Pi.add_apply, add_smul]; abel

/-- The value of `basisLift` on the basis. -/
theorem basisLift_single (v : Fin 2 → Fin 2 → ℤ) (i : Fin 2) :
    basisLift v (Pi.single i 1) = v i := by
  fin_cases i <;> simp [basisLift]

/-- The coordinate `0` of the parallel at `0` of a tube cut out of a zero-framed one vanishes. -/
theorem toAdd_monoidHom_parallelClass_zero
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} {U : Tube L}
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3)) {x : L.complement}
    (ψ : FundamentalGroup L.complement x →* Multiplicative (Fin 2 → ℤ))
    (hψ : ∀ i g, L.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1))
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : L.component 0 = K)
    (T : Tube K) (hT : T.IsZeroFramed) {ρ : ℝ} (hρ : 0 < ρ)
    (hUT : ∀ x, U 0 x = T 0 (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) ρ x.2))
    (δ : Path (U.basePoint 0) x) :
    (ψ (fundamentalGroupMulEquivOfPath δ (U.parallelClass 0))).toAdd 0 = 0 := by
  subst hK
  obtain ⟨a, ha, ha'⟩ := exists_univBall_one hρ
  exact toAdd_monoidHom_parallelClass_self ψ hψ hU 0 T hT ha
    (fun t => by rw [hUT, ha']) _

/-- **The torsion identity of separated cores**, at their linking number. -/
theorem exists_torsion_identity_linkingNumber {p : ℕ} (hp : p ≠ 0) {q r s r' s' : ℤ}
    (hrs : s * p - r = 1) {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube K) (hT : T.IsZeroFramed)
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (U : Tube L) (U' : Tube L')
    (hK : L.component 0 = K) (hA : L'.component 0 = SphereTube.greatCircle)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hU' : U'.PreservesOrientation (Manifold.sphereOrientation 3))
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hUT : ∀ x, U 0 x = T 0 (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) ρ x.2))
    (hUA : ∀ x, U' 0 x =
      SphereTube.tube 0 0 (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) ρ' x.2))
    (c : L.complement ≃ₜ L'.complement)
    (h₁ : ∀ (y : L.complement) (a b u : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          U 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      (c y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = U' 1 ((p : ℝ) * a - b,
        Complex.exp ((u : ℂ) + (((s : ℝ) * b - (r : ℝ) * a : ℝ) : ℂ) * Complex.I)))
    (h₂ : ∀ (y : L.complement) (a b u : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          U 1 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      (c y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = U' 0 (-(q : ℝ) * b + (s' : ℝ) * a,
        Complex.exp ((u : ℂ) + (((p : ℝ) * b + (r' : ℝ) * a : ℝ) : ℂ) * Complex.I)))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    ∃ (η : ℤˣ) (j : ZMod p), (p : ℤ) ∣ q * L'.sphereLinkingNumber 0 1 ^ 2 + 1 ∧
      mapDomain (Int.cast : ℤ → ZMod p) Δ *
          (single (L'.sphereLinkingNumber 0 1 : ZMod p) 1 - 1) *
          (single ((q * L'.sphereLinkingNumber 0 1 : ℤ) : ZMod p) 1 - 1) =
        (η : ℤ) • (single j 1 * (single 1 1 - 1) ^ 2) := by
  have := L.pathConnectedSpace_complement_sphere
  have := L'.pathConnectedSpace_complement_sphere
  set x := U.basePoint 0 with hx
  obtain ⟨ψ, -, hψk, hψm⟩ := L.exists_monoidHom_meridian x
  obtain ⟨ψ', -, -, hψ'⟩ := L'.exists_monoidHom_meridian (c x)
  let δ : ∀ i, Path (U.basePoint i) x := fun i => PathConnectedSpace.somePath _ _
  let ε : ∀ i, Path (U'.basePoint i) (c x) := fun i => PathConnectedSpace.somePath _ _
  set l := L'.sphereLinkingNumber 0 1 with hl
  set w₀ := (ψ' (fundamentalGroupMulEquivOfPath (ε 0) (U'.parallelClass 0))).toAdd with hw₀
  set w₁ := (ψ' (fundamentalGroupMulEquivOfPath (ε 1) (U'.parallelClass 1))).toAdd with hw₁
  have hw₀1 : w₀ 1 = l := toAdd_monoidHom_parallelClass_of_ne ψ' hψ' hU' zero_ne_one _
  have hw₁0 : w₁ 0 = l := by
    rw [hw₁, toAdd_monoidHom_parallelClass_of_ne ψ' hψ' hU' one_ne_zero, hl,
      L'.sphereLinkingNumber_symm]
  have hw₀0 : w₀ 0 = 0 := toAdd_monoidHom_parallelClass_zero hU' ψ' hψ' hA (SphereTube.tube 0)
    ((SphereTube.tube_isZeroFramed_iff 0).2 rfl) hρ' hUA _
  -- the images of three loops
  have g₁ := map_torusLoop_of_glue U U' c (A := (p : ℤ)) (B := -1) (C := s) (D := -r)
    fun y a b u hy => by
      rw [h₁ y a b u hy]
      congr 2
      · push_cast
        ring
      · congr 1
        push_cast
        ring
  have g₂ := map_torusLoop_of_glue U U' c (A := s') (B := -q) (C := (p : ℤ)) (D := r')
    fun y a b u hy => by
      rw [h₂ y a b u hy]
      congr 2
      push_cast
      ring
  set v : Fin 2 → Fin 2 → ℤ := ![![-l, s - w₁ 1], ![(p : ℤ), -(q * l)]] with hvdef
  have hv : ∀ i, (ψ' (FundamentalGroup.map (c : C(L.complement, L'.complement)) x
      (fundamentalGroupMulEquivOfPath (δ i) (U.meridianClass i)))).toAdd = v i := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine (toAdd_monoidHom_map_torusLoop hU' c ψ' hψ' (δ 0) (ε 1) (g₁ 1 0)).trans ?_
      rw [← hw₁, hvdef]
      funext k
      fin_cases k <;> simp [hw₁0]
      ring
    · refine (toAdd_monoidHom_map_torusLoop hU' c ψ' hψ' (δ 1) (ε 0) (g₂ 1 0)).trans ?_
      rw [← hw₀, hvdef]
      funext k
      fin_cases k <;> simp [hw₀0, hw₀1]
  -- the parallel of `K`: the linking number of `(K, c)` and the determinant
  have hφ := exists_monoidHom_meridian_comp c x hψk hψm ψ' (basisLift v)
    (fun i => ⟨_, ⟨U, hU, δ i, rfl⟩, (hv i).trans (basisLift_single v i).symm⟩)
    (fundamentalGroupMulEquivOfPath (δ 0) (U.parallelClass 0))
  have himg := toAdd_monoidHom_map_torusLoop hU' c ψ' hψ' (δ 0) (ε 1) (g₁ 0 1)
  rw [← hw₁] at himg
  set z := (ψ (fundamentalGroupMulEquivOfPath (δ 0) (U.parallelClass 0))).toAdd with hz
  have hz1 : z 1 = L.sphereLinkingNumber 0 1 :=
    toAdd_monoidHom_parallelClass_of_ne ψ hψm hU zero_ne_one _
  have hz0 : z 0 = 0 := toAdd_monoidHom_parallelClass_zero hU ψ hψm hK T hT hρ hUT _
  have hzv := himg.symm.trans hφ
  have e₀ := congrFun hzv 0
  have e₁ := congrFun hzv 1
  simp [basisLift, hvdef, hz0, hw₁0] at e₀ e₁
  have hll : L.sphereLinkingNumber 0 1 = l := by
    rw [← hz1]
    exact mul_right_cancel₀ (b := (p : ℤ)) (by exact_mod_cast hp) (by linarith)
  rw [hz1, hll] at e₁
  have hdet : (p : ℤ) * (s - w₁ 1) = q * l ^ 2 + 1 := by linear_combination hrs - e₁
  subst hK
  obtain ⟨η, j, hj⟩ := exists_torsion_identity_of_homeomorph hdet L L' hA hll hl.symm c x
    (fun ψ'' hψ'' i => ⟨_, ⟨U, hU, δ i, rfl⟩, by
      have hm := hψ''
      rw [show ψ'' = ψ' from ?_]
      · exact (hv i).trans (by fin_cases i <;> rfl)
      · exact (monoidHom_ext_isMeridian _ _
          (fun k => fundamentalGroupMulEquivOfPath (ε k) (U'.meridianClass k))
          (fun k => ⟨U', hU', ε k, rfl⟩) fun k => by
            rw [hm k _ ⟨U', hU', ε k, rfl⟩, hψ' k _ ⟨U', hU', ε k, rfl⟩])⟩) hΔ
  exact ⟨η, j, ⟨s - w₁ 1, hdet.symm⟩, hj⟩

/-- **The torsion identity of separated cores.** -/
theorem exists_torsion_identity_of_separated {p : ℕ} (hp : p ≠ 0) {q r s r' s' : ℤ}
    (hrs : s * p - r = 1) {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube K) (hT : T.IsZeroFramed)
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (U : Tube L) (U' : Tube L')
    (hK : L.component 0 = K) (hA : L'.component 0 = SphereTube.greatCircle)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hU' : U'.PreservesOrientation (Manifold.sphereOrientation 3))
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hUT : ∀ x, U 0 x = T 0 (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) ρ x.2))
    (hUA : ∀ x, U' 0 x =
      SphereTube.tube 0 0 (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) ρ' x.2))
    (c : L.complement ≃ₜ L'.complement)
    (h₁ : ∀ (y : L.complement) (a b u : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          U 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      (c y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = U' 1 ((p : ℝ) * a - b,
        Complex.exp ((u : ℂ) + (((s : ℝ) * b - (r : ℝ) * a : ℝ) : ℂ) * Complex.I)))
    (h₂ : ∀ (y : L.complement) (a b u : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          U 1 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      (c y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = U' 0 (-(q : ℝ) * b + (s' : ℝ) * a,
        Complex.exp ((u : ℂ) + (((p : ℝ) * b + (r' : ℝ) * a : ℝ) : ℂ) * Complex.I)))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    ∃ (k : ℤ) (η : ℤˣ) (j : ZMod p), (p : ℤ) ∣ q * k ^ 2 + 1 ∧
      mapDomain (Int.cast : ℤ → ZMod p) Δ * (single (k : ZMod p) 1 - 1) *
          (single ((q * k : ℤ) : ZMod p) 1 - 1) =
        (η : ℤ) • (single j 1 * (single 1 1 - 1) ^ 2) :=
  ⟨_, exists_torsion_identity_linkingNumber hp hrs T hT L L' U U' hK hA hU hU' hρ hρ' hUT hUA c
    h₁ h₂ hΔ⟩

end FarFloer.LensSpace
