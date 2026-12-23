import Canon.AlgebraicGeometry.EtaleCohomology.LAdic

universe u

open CategoryTheory Limits Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {ℓ : ℕ}

namespace EllAdicSystem

/-- A morphism of `ℓ`-adic systems `(Fₙ) → (Gₙ)`: sheaf maps commuting with the transitions.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, Tags 03UM, 03UT and 03PY.
Catalogue: nt-def-vanishing-cycle-3. -/
structure Hom (S T : X.EllAdicSystem ℓ) where
  /-- The map `Fₙ → Gₙ`. -/
  app : ∀ n, S.obj n ⟶ T.obj n
  comm : ∀ n, S.π n ≫ app n = app (n + 1) ≫ T.π n

/-- The `ℤ_ℓ`-linear map `lim_n Hⁱ(X, Fₙ) → lim_n Hⁱ(X, Gₙ)` induced by a morphism of systems.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, Tags 03UM, 03UT and 03PY.
Catalogue: nt-def-vanishing-cycle-3. -/
def Hom.cohomologyMap [Fact ℓ.Prime] {S T : X.EllAdicSystem ℓ} (φ : S.Hom T) (i : ℕ) :
    S.cohomology i ⟶ T.cohomology i :=
  have hc (U : X.EllAdicSystem ℓ) (k : ℕ) (c : ℤ_[ℓ]) (y : (X.etaleCohomology i).obj (U.obj k)) :
      (letI := U.levelModule i k; c • y) = (PadicInt.toZModPow (p := ℓ) (k + 1) c).val • y := by
    let _ := AddCommGroup.zmodModule (U.pow_succ_nsmul_etaleCohomology i k)
    change (PadicInt.toZModPow (k + 1) c) • y = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (k + 1) c)]
    exact Nat.cast_smul_eq_nsmul _ _ _
  limMap <| NatTrans.ofOpSequence (fun n =>
    letI := S.levelModule i n
    letI := T.levelModule i n
    ModuleCat.ofHom
      { toFun := (X.etaleCohomology i).map (φ.app n)
        map_add' := map_add _
        map_smul' := fun c y => by rw [RingHom.id_apply, hc, hc, map_nsmul] }) fun n => by
    have h : (X.etaleCohomology i).map (S.π n) ≫ (X.etaleCohomology i).map (φ.app n) =
        (X.etaleCohomology i).map (φ.app (n + 1)) ≫ (X.etaleCohomology i).map (T.π n) := by
      rw [← Functor.map_comp, ← Functor.map_comp, φ.comm]
    simp only [EllAdicSystem.cohomologyDiagram, Functor.ofOpSequence_map_homOfLE_succ]
    ext y
    exact ConcreteCategory.congr_hom h y

/-- The `ℚ_ℓ`-linear map `Hⁱ(X, F ⊗ ℚ_ℓ) → Hⁱ(X, G ⊗ ℚ_ℓ)`, `ℚ_ℓ ⊗_{ℤ_ℓ}` of `cohomologyMap`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, Tags 03UM, 03UT and 03PY.
Catalogue: nt-def-vanishing-cycle-3. -/
def Hom.rationalCohomologyMap [Fact ℓ.Prime] {S T : X.EllAdicSystem ℓ} (φ : S.Hom T) (i : ℕ) :
    S.rationalCohomology i →ₗ[ℚ_[ℓ]] T.rationalCohomology i :=
  (φ.cohomologyMap i).hom.baseChange ℚ_[ℓ]

/-- The direct image `(ν_* Fₙ)ₙ` on `X_et` of an `ℓ`-adic system on `Y_et`, along `ν : Y ⟶ X`:
`ν_*F` is the sheafification of `U ↦ F(U ×_X Y)`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, Tags 03UM, 03UT and 03PY.
Catalogue: nt-def-vanishing-cycle-3. -/
def directImage (S : Y.EllAdicSystem ℓ) (ν : Y ⟶ X) : X.EllAdicSystem ℓ where
  obj n := (presheafToSheaf _ AddCommGrpCat.{u}).obj (ν.etaleBaseChange.op ⋙ (S.obj n).obj)
  π n := (presheafToSheaf _ AddCommGrpCat.{u}).map
    (Functor.whiskerLeft ν.etaleBaseChange.op (S.π n).hom)
  nsmul_id n := by
    have h := congrArg (sheafToPresheaf _ AddCommGrpCat.{u}).map (S.nsmul_id n)
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
    have h' : ℓ ^ n • 𝟙 (ν.etaleBaseChange.op ⋙ (S.obj n).obj) = 0 :=
      NatTrans.ext (funext fun U => by
        have h₁ := NatTrans.congr_app h (ν.etaleBaseChange.op.obj U)
        simp only [NatTrans.app_nsmul, NatTrans.id_app, NatTrans.app_zero] at h₁ ⊢
        exact h₁)
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h', Functor.map_zero]

end EllAdicSystem

/-- The unit `ℤ/ℓⁿ → ν_*(ℤ/ℓⁿ)` on `X_et` for `ν : Y ⟶ X`: a constant section goes to the constant
section over `U ×_X Y`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, Tag 03PV.
Catalogue: nt-def-vanishing-cycle-3. -/
def Hom.constantEllAdicUnit (ν : Y ⟶ X) (ℓ : ℕ) :
    (X.constantEllAdicSystem ℓ).Hom ((Y.constantEllAdicSystem ℓ).directImage ν) where
  app n := (presheafToSheaf _ AddCommGrpCat.{u}).map
    (Functor.whiskerLeft ν.etaleBaseChange.op (toSheafify Y.smallEtaleTopology
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n)))))) :
      (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n)))) ⟶ _)
  comm n := by
    simp only [constantEllAdicSystem, EllAdicSystem.directImage, constantSheaf, Functor.comp_map,
      ← Functor.map_comp]
    congr 1
    refine NatTrans.ext (funext fun U => ?_)
    exact NatTrans.congr_app (toSheafify_naturality _ ((Functor.const _).map _))
      (ν.etaleBaseChange.op.obj U)

/-- The restriction `ν^* : Hⁱ(X, ℚ_ℓ) → Hⁱ(X, ν_*ℚ_ℓ)` (`≅ Hⁱ(Y, ℚ_ℓ)` for `ν` finite).
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, Tag 03PV.
Catalogue: nt-def-vanishing-cycle-3. -/
def Hom.ellAdicRestriction (ν : Y ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    (X.constantEllAdicSystem ℓ).rationalCohomology i →ₗ[ℚ_[ℓ]]
      ((Y.constantEllAdicSystem ℓ).directImage ν).rationalCohomology i :=
  (ν.constantEllAdicUnit ℓ).rationalCohomologyMap i

/-- The group of vanishing cycles `E_s = ker(H¹(X_s, ℚ_ℓ) → H¹(X̃_s, ℚ_ℓ))` of a curve `X_s` with
one node, `ν : X̃_s → X_s` its normalisation (hypotheses of statements).
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, Tag 03PV.
Catalogue: nt-def-vanishing-cycle-3. -/
def Hom.vanishingCycleGroup (ν : Y ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime] :
    Submodule ℚ_[ℓ] ((X.constantEllAdicSystem ℓ).rationalCohomology 1) :=
  LinearMap.ker (ν.ellAdicRestriction ℓ 1)

/-- The vanishing cycle `δ_s ∈ E_s`: the element corresponding to `1` under `e : E_s ≃ ℚ_ℓ`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, Tag 03PV.
Catalogue: nt-def-vanishing-cycle-3. -/
def Hom.vanishingCycle (ν : Y ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime]
    (e : ν.vanishingCycleGroup ℓ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    (X.constantEllAdicSystem ℓ).rationalCohomology 1 :=
  (e.symm 1 : ν.vanishingCycleGroup ℓ)

variable {k : Type u} [Field k]

/-- An `n`-jet of a `k`-scheme `X` (structure map `f`): a `k`-morphism `Spec k[ε]/(εⁿ) → X`.
Original citation: Poonen (2017), Rational points on varieties, p. 82-83.
See more: Ein and Mustață, Jet schemes and singularities, arXiv:math/0612862, §1-2.
Catalogue: nt-def-jet. -/
def Jet (f : X ⟶ Spec (.of k)) (n : ℕ) : Type u :=
  {g : Spec (.of (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ n})) ⟶ X //
    g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k _))}

/-- The deviation `e(t) = q + 1 - #X_t(F_q)` at `t ∈ B(F_q)`, `π : X → B` (`B = ℙ¹` in the usual setting)
over `k = F_q` (structure map `f`), `X_t(F_q) = {x ∈ X(F_q) | π ∘ x = t}`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 197.
See more: Stacks Project, chapter Brauer Groups; Mustaţă, Zeta functions in algebraic geometry.
Catalogue: nt-def-deviation-e-t-for-an-elliptic-fibration. -/
def Hom.pointCountDeviation [Finite k] {B : Scheme.{u}} (π : X ⟶ B) (f : X ⟶ Spec (.of k))
    (t : Spec (.of k) ⟶ B) : ℤ :=
  Nat.card k + 1 - Nat.card {x : Spec (.of k) ⟶ X // x ≫ f = 𝟙 _ ∧ x ≫ π = t}

end AlgebraicGeometry.Scheme
