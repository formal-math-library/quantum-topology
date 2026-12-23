/-
The base of a tower and the steps that kill a colour.
-/
import Canon.FiniteGauge.Holonomy
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutPasting
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Meridians
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The base of a tower and the steps that kill a colour

A 2-handle takes to zero the vector of a surface cut in three parts whose colour has no cell into
the cut.  Over a universal bundle a loop that is not contracted has a holonomy other than one, so
a colour with a meridian that is not contracted is of this kind at the slab of that meridian:
this is what the reversed tower asks of the colours that do not extend.  At the foot of a tower
every vector is a multiple of a non-zero one, as the value of the sphere is a line.

## Main results

* `FusionFieldTheory.Handles.comp_step_eq_zero`: **a step that kills a cut surface.**
* `FusionFieldTheory.Handles.exists_eq_smul_of_iso`: the foot of a tower.
* `FusionFieldTheory.Handles.exists_loop_holonomy_eq`,
  `FusionFieldTheory.Handles.holonomy_ne_one_of_not_homotopic`: the loops of a classifying base.
* `FusionFieldTheory.Handles.exists_zeroClause`: **the colours that do not extend are killed.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat FiniteGauge Manifold3
open Surface.StandardModel (carrier radius)
open scoped CategoryTheory.Bicategory Topology.Homotopy

universe w v u

noncomputable section

namespace FusionFieldTheory.Handles

section Algebra

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {o Q Q₂ : FinBimodCat k C D}
  {p : o ⟶ Q₂} {q : Q₂ ⟶ o} {b₁ b₂ : Q₂ ⟶ o} {N : (Q ⟶ Q) ⥤ (Q₂ ⟶ Q₂)} {b b' : Q ⟶ o}
  (Λ : ∀ d : Q ⟶ Q, (b ⟶ d ≫ b') →+ (b₁ ⟶ N.obj d ≫ b₂))
  (hΛ : ∀ {d d' : Q ⟶ Q} (γ : b ⟶ d ≫ b') (h : d ⟶ d'),
    Λ d' (γ ≫ h ▷ b') = Λ d γ ≫ N.map h ▷ b₂)

include hΛ in
/-- **A step that kills a cut surface.** If the middle part of a cut surface comes from a cell at
a circle and no non-zero cell goes to the cut of the circle, the step of a 2-handle at the middle
part takes the vector of the surface to zero. -/
theorem comp_step_eq_zero {d : Q ⟶ Q} (h : 𝟙 Q ⟶ d) (hzero : ∀ f : b ⟶ d ≫ b', f = 0)
    {S S' : o ⟶ o} (e : S ≅ p ≫ N.obj (𝟙 Q) ≫ q) (e' : S' ≅ p ≫ N.obj d ≫ q) (u : S ⟶ S')
    (hu : u ≫ e'.hom = e.hom ≫ p ◁ N.map h ▷ q) {gp : 𝟙 o ⟶ p ≫ b₁} {gq : b₂ ⟶ q}
    (γ : b ⟶ 𝟙 Q ≫ b') {v : 𝟙 o ⟶ S} (hv : v ≫ e.hom = slabVector gp gq (Λ (𝟙 Q) γ)) :
    v ≫ u = 0 := by
  refine (cancel_mono e'.hom).1 ?_
  rw [Category.assoc, comp_step _ e e' u hu hv, ← hΛ, hzero (γ ≫ _), map_zero, Limits.zero_comp]
  simpa using slabVector_smul_sum gp gq (0 : k) fun _ : Fin 1 => (0 : b₁ ⟶ N.obj d ≫ b₂)

end Algebra

/-- **The foot of a tower.** If the endomorphisms of the unit are scalars, every vector of an
object isomorphic to it is a multiple of any non-zero one. -/
theorem exists_eq_smul_of_iso {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {one S : C} (hend : ∀ f : one ⟶ one, ∃ c : k, f = c • 𝟙 one) (i : S ≅ one)
    {v₀ : one ⟶ S} (hv₀ : v₀ ≠ 0) (v : one ⟶ S) : ∃ c : k, v = c • v₀ := by
  obtain ⟨a, ha⟩ := hend (v₀ ≫ i.hom)
  obtain ⟨b, hb⟩ := hend (v ≫ i.hom)
  have ha' : v₀ = a • i.inv := by
    rw [← Category.id_comp i.inv, ← Linear.smul_comp, ← ha, Category.assoc, i.hom_inv_id,
      Category.comp_id]
  have ha₀ : a ≠ 0 := fun h => hv₀ (by rw [ha', h, zero_smul])
  refine ⟨b / a, ?_⟩
  rw [ha', smul_smul, div_mul_cancel₀ b ha₀, ← Category.id_comp i.inv, ← Linear.smul_comp, ← hb,
    Category.assoc, i.hom_inv_id, Category.comp_id]

section Topology

/-- A non-empty space with trivial homotopy groups is simply connected. -/
theorem simplyConnectedSpace_of_subsingleton_pi {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    (h : ∀ (m : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi m Y y)) : SimplyConnectedSpace Y := by
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨⟨inferInstance, fun y y' => ?_⟩, fun y γ => ?_⟩
  · have := h 0 y
    have : Subsingleton (ZerothHomotopy Y) :=
      (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := y)).symm.subsingleton
    exact Quotient.exact (Subsingleton.elim (α := ZerothHomotopy Y)
      (Quotient.mk (pathSetoid Y) y) (Quotient.mk (pathSetoid Y) y'))
  · have := h 1 y
    have : Subsingleton (FundamentalGroup Y y) :=
      (homotopyGroupEquivFundamentalGroupOfUnique (x := y) (Fin 1)).symm.subsingleton
    exact Quotient.exact (Subsingleton.elim
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y))))

variable {G : Type} [Group G] {B : Type} [TopologicalSpace B] (E : PrincipalBundleB G B)
  [Nonempty E.TotalSpace]
  (hE : ∀ (m : ℕ) (w : E.TotalSpace), Subsingleton (HomotopyGroup.Pi m E.TotalSpace w))

include hE in
/-- Every element of the group is the holonomy of a loop of a classifying base, the unit that of
the constant one. -/
theorem exists_loop_holonomy_eq {b : B} (e : E.proj ⁻¹' {b}) :
    ∃ ℓ : G → Path b b, ℓ 1 = Path.refl b ∧ ∀ u, E.holonomy e
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ u))) = u := by
  have := simplyConnectedSpace_of_subsingleton_pi hE
  have key : ∀ u : G, ∃ p : Path b b,
      E.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = u := fun u => by
    obtain ⟨γ, hγ⟩ := E.isQuotientCoveringMap.fundamentalGroupToMulOpposite_surjective e
      (MulOpposite.op (MulOpposite.op u))
    induction γ using Quotient.inductionOn with
    | _ p => exact ⟨p, (MulEquiv.opOp G).symm_apply_eq.2 hγ⟩
  choose ℓ hℓ using key
  classical
  refine ⟨Function.update ℓ 1 (Path.refl b), Function.update_self .., fun u => ?_⟩
  by_cases hu : u = 1
  · subst hu
    rw [Function.update_self]
    exact map_one (E.holonomy e)
  · rw [Function.update_of_ne hu]
    exact hℓ u

include hE in
/-- A loop of a classifying base that is not contracted has a holonomy other than one. -/
theorem holonomy_ne_one_of_not_homotopic {b : B} (e : E.proj ⁻¹' {b}) {p : Path b b}
    (hp : ¬p.Homotopic (Path.refl b)) :
    E.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) ≠ 1 := fun h => hp <| by
  have := simplyConnectedSpace_of_subsingleton_pi hE
  refine Quotient.exact (E.isQuotientCoveringMap.fundamentalGroupToMulOpposite_injective e
    (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl b)))
    ((MulEquiv.opOp G).symm.injective (h.trans (map_one (E.holonomy e)).symm)))

include hE in
/-- **The colours that do not extend are killed.** If a covector factors at every meridian through
a step that kills the colours with holonomy other than one there, then it factors through a step
that kills any colour with a meridian that is not contracted: the hypothesis `hzero` of
`FusionFieldTheory.exists_handleVectors`. -/
theorem exists_zeroClause {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {one S : C} {g : ℕ} (out : S ⟶ one) (r : Fin g → ℝ)
    (hr : ∀ i, |r i| ≤ radius g) (bStd : BundleClass G (carrier g) → (one ⟶ S))
    {X : Fin g → C} (w : ∀ i, S ⟶ X i) (p : ∀ i, X i ⟶ one)
    (hfac : ∀ i, ∃ c : k, out = c • (w i ≫ p i))
    (hkill : ∀ (f : C(carrier g, B)) i e,
      E.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((meridian i (hr i)).map f.continuous))) ≠ 1 →
      bStd (classPullback f (Quotient.mk _ E)) ≫ w i = 0)
    (f : C(carrier g, B)) (i : Fin g)
    (hi : ¬((meridian i (hr i)).map f.continuous).Homotopic (Path.refl _)) :
    ∃ (c : k) (X : C) (w' : S ⟶ X) (p' : X ⟶ one),
      out = c • (w' ≫ p') ∧ bStd (classPullback f (Quotient.mk _ E)) ≫ w' = 0 := by
  obtain ⟨c, hc⟩ := hfac i
  obtain ⟨e⟩ := E.nonempty_fiber _
  exact ⟨c, X i, w i, p i, hc, hkill f i e (holonomy_ne_one_of_not_homotopic E hE e hi)⟩

end Topology

end FusionFieldTheory.Handles
