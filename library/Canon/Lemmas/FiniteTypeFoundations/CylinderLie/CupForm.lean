/-
The intersection form of the standard surface as a cup product form.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.RimCircle
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.HomologyCylinder.IntersectionCoordinates

/-!
# The intersection form on `H_ℚ` from cup products

The intersection form on `H₁(F_g; ℚ)` is given in the library by its values on the meridians and
the parallels.  For a surface with one boundary circle there is also the form defined by cup
products of relative classes evaluated on the fundamental class.  Here the two are compared: the
rim of `F_g`, run clockwise seen from above, is the product of the commutators of the based loops,
so that the matrix of their coordinates in a basis adapted to the boundary is symplectic.

## Main result

* `FiniteTypeFoundations.CylinderLie.isIntersectionForm_iff_cup`.
-/

open AlgebraicTopology Set Surface TopManifold
open scoped TensorProduct unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

namespace SurfaceBoundary

open HandleTwist Windings

section Central

variable {P : Type*} [Group P] {f h : P →* Multiplicative ℤ} {z : P → ℤ}
  (hz : ∀ x y, z (x * y) = z x + z y + Multiplicative.toAdd (f y) * Multiplicative.toAdd (h x))

include hz

/-- A function whose defect of additivity is the product of two homomorphisms vanishes at one. -/
theorem central_one : z 1 = 0 := by
  have := hz 1 1
  rw [mul_one, map_one, toAdd_one, zero_mul] at this
  linarith

/-- The value of such a function on a commutator. -/
theorem central_commutator (a b : P) : z (a * b * a⁻¹ * b⁻¹) =
    Multiplicative.toAdd (f b) * Multiplicative.toAdd (h a) -
      Multiplicative.toAdd (f a) * Multiplicative.toAdd (h b) := by
  have hinv : ∀ x, z x⁻¹ =
      -z x + Multiplicative.toAdd (f x) * Multiplicative.toAdd (h x) := fun x => by
    have := hz x x⁻¹
    rw [mul_inv_cancel, central_one hz, map_inv, toAdd_inv] at this
    linarith
  rw [hz, hz, hz, hinv, hinv]
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
  ring

end Central

/-- The element of the fundamental group given by a loop. -/
abbrev loopElement {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

/-- The elements of the based loops `αᵢ`, `βᵢ`. -/
def handleElement (j : Fin g ⊕ Fin g) :
    FundamentalGroup (standardSurface g) (surfaceBasepoint g) :=
  j.elim (fun i => loopElement (alphaLoop i)) fun i => loopElement (betaLoop i)

/-- The classes of the meridians and the parallels. -/
def handleClass (j : Fin g ⊕ Fin g) : firstHomology (standardSurface g) :=
  j.elim (fun i => meridianClass i) fun i => parallelClass i

/-- The commutator loop of a handle as a commutator in the fundamental group. -/
theorem loopElement_commLoop (i : Fin g) : loopElement (commLoop i) =
    (handleElement (Sum.inr i))⁻¹ * (handleElement (Sum.inl i))⁻¹ *
      ((handleElement (Sum.inr i))⁻¹)⁻¹ * ((handleElement (Sum.inl i))⁻¹)⁻¹ := by
  have trans : ∀ p q : Path (surfaceBasepoint g) (surfaceBasepoint g),
      loopElement (p.trans q) = loopElement q * loopElement p := fun _ _ => rfl
  have symm : ∀ p : Path (surfaceBasepoint g) (surfaceBasepoint g),
      loopElement p.symm = (loopElement p)⁻¹ := fun _ => rfl
  rw [inv_inv, inv_inv, commLoop, trans, trans, trans, symm, symm, mul_assoc, mul_assoc]
  rfl

/-- The value on the rim run clockwise of a function whose defect of additivity is the product of
two homomorphisms. -/
theorem central_rimLoop {f h : FundamentalGroup (standardSurface g) (surfaceBasepoint g) →*
      Multiplicative ℤ} {z : FundamentalGroup (standardSurface g) (surfaceBasepoint g) → ℤ}
    (hz : ∀ x y, z (x * y) = z x + z y + Multiplicative.toAdd (f y) * Multiplicative.toAdd (h x)) :
    z (loopElement (rimLoop g)) = symplecticSum
      (fun j => Multiplicative.toAdd (f (handleElement j)))
      fun j => Multiplicative.toAdd (h (handleElement j)) := by
  have key : ∀ (L : List (Fin g)) (q : Path.Homotopic.Quotient (surfaceBasepoint g)
      (surfaceBasepoint g)), z (FundamentalGroup.fromPath (L.foldl
        (fun p i => p.trans (Path.Homotopic.Quotient.mk (commLoop i))) q)) =
      z (FundamentalGroup.fromPath q) + (L.map fun i =>
        (Multiplicative.toAdd (f (handleElement (Sum.inl i))) *
            Multiplicative.toAdd (h (handleElement (Sum.inr i))) -
          Multiplicative.toAdd (f (handleElement (Sum.inr i))) *
            Multiplicative.toAdd (h (handleElement (Sum.inl i))))).sum := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      intro q
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      have : FundamentalGroup.fromPath (q.trans (Path.Homotopic.Quotient.mk (commLoop i))) =
          loopElement (commLoop i) * FundamentalGroup.fromPath q := rfl
      rw [this, hz, loopElement_commLoop, central_commutator hz]
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
      ring
  have h1 : z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl (surfaceBasepoint g))) = 0 :=
    central_one hz
  rw [loopElement, mk_rimLoop, key, h1, zero_add, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

/-- The based loops have the classes of the meridians and the parallels. -/
theorem loopClass_handleElement (j : Fin g ⊕ Fin g) :
    Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (ULift.moduleEquiv (R := ℤ) (M := ℤ))
      (surfaceBasepoint g) (Additive.ofMul (handleElement j)) = handleClass j := by
  refine sub_eq_zero.1 (eq_zero_of_windings (fun i => ?_) fun i => ?_)
  · refine (map_sub (winding (angleMap i)) _ _).trans (sub_eq_zero.2 ?_)
    rcases j with j | j
    · exact (core_alphaLoop i j).trans (core_meridianClass i j).symm
    · exact (core_betaLoop i j).trans (core_parallelClass i j).symm
  · refine (map_sub (winding (alongMap i)) _ _).trans (sub_eq_zero.2 ?_)
    rcases j with j | j
    · exact (along_alphaLoop i j).trans (along_meridianClass i j).symm
    · exact (along_betaLoop i j).trans (along_parallelClass i j).symm

/-- In a free basis in which the rim run anticlockwise is the surface relator, the coordinates of
the based loops have the standard symplectic products. -/
theorem symplecticSum_handleElement
    (ε : FundamentalGroup (standardSurface g) (surfaceBasepoint g) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hε : ε (loopElement (rimLoop g).symm) = surfaceRelator g) (i j : Fin g ⊕ Fin g) :
    symplecticSum (coordinates ε (handleElement i)) (coordinates ε (handleElement j)) =
      symplecticSum (Pi.single i 1) (Pi.single j 1) := by
  refine symplecticSum_eq_of_rows (a := fun j => coordinates ε (handleElement j))
    (fun x y => ?_) i j
  obtain ⟨z, hz, hpow, hval⟩ := exists_central_surfaceRelator ε (Pi.single x 1) (Pi.single y 1) hε
  have h := hpow (-1)
  have hinv : (loopElement (rimLoop g).symm)⁻¹ = loopElement (rimLoop g) :=
    inv_inv (loopElement (rimLoop g))
  rw [hval, zpow_neg_one, hinv, central_rimLoop hz, neg_one_mul, neg_neg] at h
  exact h.symm

/-- An embedded boundary circle is the surface relator in a free basis. -/
theorem exists_mulEquiv_circleLoop {A : Type} [TopologicalSpace A] (hA : IsOfType A g 1 0)
    {γ : C(Circle, A)} (hγ : Function.Injective γ) (hrange : range γ = boundary 2 A) {x : A}
    (hx : γ 1 = x) : ∃ ε : FundamentalGroup A x ≃* FreeGroup (Fin g ⊕ Fin g),
      ε (loopElement ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm)) =
        surfaceRelator g := by
  subst hx
  refine hA.exists_mulEquiv_circleClass γ hγ fun z => ?_
  have h : γ z ∈ boundary 2 A := hrange ▸ mem_range_self z
  rwa [hA.topManifold_boundary_eq_setOf_not_isPlanarAt] at h

/-- For the orientation of `F_g` whose boundary is the rim run anticlockwise, the cup product form
has the standard values on the meridians and the parallels. -/
theorem exists_isIntersectionForm {w : singularChain (standardSurface g) 2}
    (hw : singularChainBoundary (standardSurface g) 2 w =
      Finsupp.single (Hurewicz.pathSimplex (rimLoop g).symm) 1)
    (hz : ∃ μ, IsRelativeFundamentalClass μ
      (relChainClass (manifoldBoundary 2 (standardSurface g)) 2 w))
    {p : standardSurface g} (hp : p ∈ manifoldBoundary 2 (standardSurface g)) :
    ∃ Q, (OneBoundary.mk (standardSurface g) (isOfType_standardSurface g) _ hz p
        hp).IsIntersectionForm Q ∧
      ∀ i j, Q (handleClass i) (handleClass j) = symplecticSum (Pi.single i 1) (Pi.single j 1) := by
  obtain ⟨γ, hγ, hrange, hrim⟩ := exists_rimCircle g
  have hx : γ 1 = surfaceBasepoint g := by simpa using hrim 0
  have hb : surfaceBasepoint g ∈ boundary 2 (standardSurface g) := hrange ▸ ⟨1, hx⟩
  have hloop : (FundamentalGroup.circleLoop γ).cast hx.symm hx.symm = (rimLoop g).symm :=
    Path.ext (funext hrim)
  obtain ⟨ε, hε⟩ := exists_mulEquiv_circleLoop (isOfType_standardSurface g) hγ hrange hx
  have hsimp : Hurewicz.pathSimplex (rimLoop g).symm =
      Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ) :=
    (congrArg Hurewicz.pathSimplex hloop).symm
  obtain ⟨Q, hQ, hval⟩ := OneBoundary.exists_isIntersectionForm_coordinates
    (OneBoundary.mk (standardSurface g) (isOfType_standardSurface g) _ hz _ hb) hγ hrange hx ε hε
    (hsimp ▸ hw) rfl
  refine ⟨Q, hQ, fun i j => ?_⟩
  rw [← loopClass_handleElement, ← loopClass_handleElement]
  exact (hval _ _).trans (symplecticSum_handleElement ε (hloop ▸ hε) i j)

end SurfaceBoundary

namespace CylinderLie

open SurfaceBoundary

/-- Additive maps on the homology of `F_g` are compared on the meridians and the parallels. -/
theorem addMonoidHom_apply_eq {W : Type*} [AddCommGroup W]
    {F G : firstHomology (standardSurface g) →+ W}
    (h : ∀ j, F (handleClass j) = G (handleClass j)) (x : firstHomology (standardSurface g)) :
    F x = G x := by
  have hm : ∀ i, F (meridianClass i) = G (meridianClass i) := fun i => h (Sum.inl i)
  have hp : ∀ i, F (parallelClass i) = G (parallelClass i) := fun i => h (Sum.inr i)
  rw [Windings.sum_windings_smul x]
  simp only [map_sub, map_sum, map_zsmul, hm, hp]

/-- A form on `H_ℚ` is the intersection form if it has the standard values on the meridians and
the parallels. -/
theorem isIntersectionForm_iff_handleClass
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) :
    IsIntersectionForm ω ↔ ∀ i j, ω ((1 : ℚ) ⊗ₜ[ℤ] handleClass i) ((1 : ℚ) ⊗ₜ[ℤ] handleClass j) =
      symplecticSum (Pi.single i 1) (Pi.single j 1) := by
  have key : ∀ ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ, IsIntersectionForm ω →
      ∀ i j, ω ((1 : ℚ) ⊗ₜ[ℤ] handleClass i) ((1 : ℚ) ⊗ₜ[ℤ] handleClass j) =
        symplecticSum (Pi.single i 1) (Pi.single j 1) := by
    rintro ω h (i | i) (j | j)
    · rw [(OneBoundary.symplecticSum_single_apply i j).2.2.1, Int.cast_zero]
      exact (h.2 i j).1
    · rw [(OneBoundary.symplecticSum_single_apply i j).1]
      exact (h.2 i j).2.2.trans (by split_ifs <;> simp)
    · rw [(OneBoundary.symplecticSum_single_apply j i).2.1]
      refine ((show LinearMap.IsAlt ω from h.1).neg _ _).symm.trans ?_
      exact (congrArg Neg.neg (h.2 j i).2.2).trans (by split_ifs <;> simp)
    · rw [(OneBoundary.symplecticSum_single_apply i j).2.2.2, Int.cast_zero]
      exact (h.2 i j).2.1
  refine ⟨key ω, fun h => ?_⟩
  have hs := key _ (isIntersectionForm_standardForm g)
  have : ω = standardForm g := hom_ext_rationalClasses
    (fun i => hom_ext_rationalClasses
      (fun j => (h (Sum.inl i) (Sum.inl j)).trans (hs _ _).symm)
      fun j => (h (Sum.inl i) (Sum.inr j)).trans (hs _ _).symm)
    fun i => hom_ext_rationalClasses
      (fun j => (h (Sum.inr i) (Sum.inl j)).trans (hs _ _).symm)
      fun j => (h (Sum.inr i) (Sum.inr j)).trans (hs _ _).symm
  exact this ▸ isIntersectionForm_standardForm g

/-- **The form of the definition is the cup product form.**  Let `w` be a chain of `F_g` whose
boundary is the rim run anticlockwise seen from above, which exists (`exists_rimChain`), and let
`F_g` have the orientation whose fundamental class is that of `w`.  Then `ω` is the intersection
form on `H_ℚ` if and only if its values on integral classes are those of the form `Q` of `F_g`
defined by cup products of dual classes. -/
theorem isIntersectionForm_iff_cup {w : singularChain (standardSurface g) 2}
    (hw : singularChainBoundary (standardSurface g) 2 w =
      Finsupp.single (Hurewicz.pathSimplex (rimLoop g).symm) 1)
    (hz : ∃ μ, IsRelativeFundamentalClass μ
      (relChainClass (manifoldBoundary 2 (standardSurface g)) 2 w))
    {p : standardSurface g} (hp : p ∈ manifoldBoundary 2 (standardSurface g))
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) :
    IsIntersectionForm ω ↔ ∃ Q, (OneBoundary.mk (standardSurface g) (isOfType_standardSurface g) _
        hz p hp).IsIntersectionForm Q ∧
      ∀ x y : firstHomology (standardSurface g), ω ((1 : ℚ) ⊗ₜ[ℤ] x) ((1 : ℚ) ⊗ₜ[ℤ] y) = Q x y := by
  obtain ⟨Q, hQ, hval⟩ := exists_isIntersectionForm hw hz hp
  rw [isIntersectionForm_iff_handleClass]
  constructor
  · intro h
    have left : ∀ i y, ω ((1 : ℚ) ⊗ₜ[ℤ] handleClass i) ((1 : ℚ) ⊗ₜ[ℤ] y) = Q (handleClass i) y :=
      fun i => addMonoidHom_apply_eq
        (F := AddMonoidHom.mk' (fun y => ω ((1 : ℚ) ⊗ₜ[ℤ] handleClass i) ((1 : ℚ) ⊗ₜ[ℤ] y))
          fun a b => (congrArg _ (TensorProduct.tmul_add _ _ _)).trans (map_add _ _ _))
        (G := (Int.castAddHom ℚ).comp (Q (handleClass i)).toAddMonoidHom)
        fun j => (h i j).trans (congrArg Int.cast (hval i j).symm)
    refine ⟨Q, hQ, fun x y => ?_⟩
    exact addMonoidHom_apply_eq
      (F := AddMonoidHom.mk' (fun x => ω ((1 : ℚ) ⊗ₜ[ℤ] x) ((1 : ℚ) ⊗ₜ[ℤ] y)) fun a b =>
        (congrArg (ω · _) (TensorProduct.tmul_add _ _ _)).trans (LinearMap.map_add₂ _ _ _ _))
      (G := (Int.castAddHom ℚ).comp (Q.flip y).toAddMonoidHom) (fun i => left i y) x
  · rintro ⟨Q', hQ', h⟩ i j
    rw [h, hQ.eq hQ', hval]

end CylinderLie

end FiniteTypeFoundations

end
