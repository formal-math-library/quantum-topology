/-
Points of the character stack whose torsors are trivial.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Translation
import Canon.Other.Proofs.CharacterVariety.CharacterStack

/-!
# The points with trivial torsors

A homomorphism from a group to the points of an affine group scheme gives a point of the
character stack of a path connected space with that fundamental group, with trivial torsor; a
conjugation gives a morphism.

## Main definitions

* `Stack.pointsStack`: the prestack of homomorphisms and conjugations, over the algebras;
* `Stack.trivialObj`, `Stack.trivialMap`: its functor to the character stack.
-/

open AffineGroup CategoryTheory
open scoped TensorProduct

universe u v

noncomputable section

namespace FactorizationHomology.Bridge.Stack

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The prestack of homomorphisms of `Γ` into the points of the group and their conjugations. -/
abbrev pointsStack (Γ : Type u) [Group Γ] : BasedCategory.{u, u + 1} (CommAlgCat.{u} k) where
  obj := Canon.CharacterStackPoint (points k H) Γ
  p :=
    { obj := fun q => q.ring
      map := fun {q q'} (f : Canon.CharacterStackPoint.Hom q q') => f.ringHom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

variable {k H}

section Translation

open Torsor

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The universal point of the group on the trivial torsor. -/
abbrev univPoint (R : Type u) [CommRing R] [Algebra k R] :
    Points k H (R ⊗[k] H) :=
  universalPoint k H R

/-- The coaction of the trivial torsor on the universal point. -/
theorem map_coact_univPoint :
    Points.map (Torsor.trivialCoact k H R) (univPoint R) =
      Points.map Algebra.TensorProduct.includeLeft (univPoint R) *
        Points.of (Algebra.TensorProduct.includeRight :
          H →ₐ[k] (R ⊗[k] H) ⊗[k] H) :=
  map_trivialCoact_universalPoint

/-- The coaction of the trivial torsor on a point from the base. -/
theorem map_coact_str (a : Points k H R) :
    Points.map (Torsor.trivialCoact k H R) (Points.map (Torsor.trivialStr k H R) a) =
      Points.map Algebra.TensorProduct.includeLeft
        (Points.map (Torsor.trivialStr k H R) a) :=
  map_trivialCoact_map_trivialStr a

/-- Maps out of the functions on a trivial torsor are equal if they agree on the base and on the
universal point. -/
theorem trivial_ext {T : Type u} [CommRing T] [Algebra k T]
    {φ ψ : (R ⊗[k] H) →ₐ[k] T}
    (h₁ : φ.comp (Torsor.trivialStr k H R) = ψ.comp (Torsor.trivialStr k H R))
    (h₂ : Points.map φ (univPoint R) = Points.map ψ (univPoint R)) : φ = ψ :=
  algHom_ext_trivial h₁ h₂

/-- The image of the universal point under a translated point of the trivial torsor. -/
theorem map_act_univPoint {C : Type u} [CommRing C] [Algebra k C]
    (p : (R ⊗[k] H) →ₐ[k] C) (g : Points k H C) :
    Points.map ((Torsor.trivial k H R).act p g) (univPoint R) =
      Points.map p (univPoint R) * g := by
  show Points.map ((Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _).comp
    (Torsor.trivialCoact k H R)) _ = _
  rw [Points.map_comp, map_coact_univPoint, map_mul, ← Points.map_comp,
    Algebra.TensorProduct.lift_comp_includeLeft]
  congr 1
  exact Points.ext fun x => by simp

variable {S : Type u} [CommRing S] [Algebra k S]

/-- The map of trivial torsors over `f` that translates by the inverse of `g`. -/
def torsorMap (f : R →ₐ[k] S) (g : Points k H S) :
    (R ⊗[k] H) →ₐ[k] (S ⊗[k] H) :=
  Algebra.TensorProduct.lift ((Torsor.trivialStr k H S).comp f)
    (Points.map (Torsor.trivialStr k H S) g⁻¹ * univPoint S).hom fun _ _ => Commute.all _ _

theorem torsorMap_comp_str (f : R →ₐ[k] S) (g : Points k H S) :
    (torsorMap f g).comp (Torsor.trivialStr k H R) = (Torsor.trivialStr k H S).comp f :=
  AlgHom.ext fun r => by simp [torsorMap, Torsor.trivialStr_apply]

theorem map_torsorMap_univPoint (f : R →ₐ[k] S) (g : Points k H S) :
    Points.map (torsorMap f g) (univPoint R) =
      Points.map (Torsor.trivialStr k H S) g⁻¹ * univPoint S :=
  Points.ext fun x => by simp [torsorMap, universalPoint]

theorem isHom_torsorMap (f : R →ₐ[k] S) (g : Points k H S) :
    Torsor.IsHom f (Torsor.trivial k H R) (Torsor.trivial k H S) (torsorMap f g) := by
  refine ⟨fun r => AlgHom.congr_fun (torsorMap_comp_str f g) r, fun b => ?_⟩
  refine AlgHom.congr_fun (φ₁ := (Torsor.trivialCoact k H S).comp (torsorMap f g))
    (φ₂ := (Algebra.TensorProduct.map (torsorMap f g) (AlgHom.id k H)).comp
      (Torsor.trivialCoact k H R)) ?_ b
  refine trivial_ext ?_ ?_
  · refine AlgHom.ext fun r => ?_
    have e := AlgHom.congr_fun (torsorMap_comp_str f g) r
    simp only [AlgHom.comp_apply] at e
    simp [e, trivialCoact_trivialStr]
  · rw [Points.map_comp, map_torsorMap_univPoint, map_mul, map_coact_univPoint, map_coact_str,
      Points.map_comp, map_coact_univPoint, map_mul, ← mul_assoc, ← map_mul,
      ← map_torsorMap_univPoint f g]
    congr 1
    exact Points.ext fun x => by simp

theorem torsorMap_id : torsorMap (AlgHom.id k R) (1 : Points k H R) = AlgHom.id k _ :=
  trivial_ext (torsorMap_comp_str _ _) (by
    rw [map_torsorMap_univPoint, inv_one, map_one, one_mul, Points.map_id])

theorem torsorMap_comp {T : Type u} [CommRing T] [Algebra k T] (f : R →ₐ[k] S)
    (g : Points k H S) (f' : S →ₐ[k] T) (g' : Points k H T) :
    (torsorMap f' g').comp (torsorMap f g) = torsorMap (f'.comp f) (g' * Points.map f' g) := by
  refine trivial_ext ?_ ?_
  · rw [AlgHom.comp_assoc, torsorMap_comp_str, ← AlgHom.comp_assoc, torsorMap_comp_str,
      torsorMap_comp_str, AlgHom.comp_assoc]
  · rw [Points.map_comp, map_torsorMap_univPoint, map_torsorMap_univPoint, map_mul,
      map_torsorMap_univPoint, ← Points.map_comp, torsorMap_comp_str, Points.map_comp,
      mul_inv_rev, map_mul, map_inv, map_inv, map_inv, mul_assoc]

/-- A conjugate of a point from the base by the universal point is equivariant. -/
theorem map_coact_conj (a : Points k H R) :
    Points.map (Torsor.trivialCoact k H R)
        ((univPoint R)⁻¹ * Points.map (Torsor.trivialStr k H R) a * univPoint R) =
      (Points.of (Algebra.TensorProduct.includeRight :
          H →ₐ[k] (R ⊗[k] H) ⊗[k] H))⁻¹ *
        Points.map Algebra.TensorProduct.includeLeft
          ((univPoint R)⁻¹ * Points.map (Torsor.trivialStr k H R) a * univPoint R) *
        Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] (R ⊗[k] H) ⊗[k] H) := by
  rw [map_mul, map_mul, map_inv, map_coact_univPoint, map_coact_str, map_mul, map_mul, map_inv,
    mul_inv_rev]
  group

/-- The effect of a map of trivial torsors on a conjugate of a point from the base. -/
theorem map_torsorMap_conj (f : R →ₐ[k] S) (g : Points k H S) (a : Points k H R) :
    Points.map (torsorMap f g)
        ((univPoint R)⁻¹ * Points.map (Torsor.trivialStr k H R) a * univPoint R) =
      (univPoint S)⁻¹ * Points.map (Torsor.trivialStr k H S) (g * Points.map f a * g⁻¹) *
        univPoint S := by
  rw [map_mul, map_mul, map_inv, map_torsorMap_univPoint, ← Points.map_comp, torsorMap_comp_str,
    Points.map_comp, map_mul, map_mul, map_inv]
  group

end Translation

variable {Γ : Type u} [Group Γ] {X : Type v} [TopologicalSpace X]
  (e : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out ≃* Γ)

/-- The equivariant map of the trivial torsor given by a homomorphism. -/
def trivialRep (q : Canon.CharacterStackPoint (points k H) Γ) (c : ZerothHomotopy X) :
    FundamentalGroup X c.out →* Points k H (q.ring ⊗[k] H) :=
  (MulAut.conj (univPoint (H := H) q.ring)⁻¹).toMonoidHom.comp
    ((Points.map (Torsor.trivialStr k H q.ring)).comp (q.hom.comp (e c).toMonoidHom))

theorem trivialRep_apply (q : Canon.CharacterStackPoint (points k H) Γ) (c : ZerothHomotopy X)
    (γ : FundamentalGroup X c.out) :
    trivialRep e q c γ = (univPoint (H := H) q.ring)⁻¹ *
      Points.map (Torsor.trivialStr k H q.ring) (q.hom (e c γ)) * univPoint (H := H) q.ring :=
  (MulAut.conj_apply _ _).trans (by rw [inv_inv]; rfl)

/-- The point of the character stack with trivial torsor given by a homomorphism. -/
def trivialObj (q : Canon.CharacterStackPoint (points k H) Γ) : (CharacterStack k H X).obj :=
  ⟨q.ring, fun c => ⟨⟨Torsor.trivial k H q.ring, trivialRep e q c⟩, fun γ => by
    show Points.map (Torsor.trivialCoact k H q.ring) (trivialRep e q c γ) =
      _ * Points.map _ (trivialRep e q c γ) * _
    rw [trivialRep_apply]
    exact map_coact_conj (q.hom (e c γ))⟩⟩

/-- The morphism of points with trivial torsors given by a conjugation. -/
def trivialMap {q q' : Canon.CharacterStackPoint (points k H) Γ} (j : q ⟶ q') :
    trivialObj e q ⟶ trivialObj e q' :=
  ⟨(j.ringHom, fun _ => torsorMap j.ringHom.hom j.conj), fun c =>
    ⟨isHom_torsorMap _ _, fun γ => by
      show Points.map (torsorMap j.ringHom.hom j.conj) (trivialRep e q c γ) =
        trivialRep e q' c γ
      rw [trivialRep_apply, trivialRep_apply]
      exact (map_torsorMap_conj j.ringHom.hom j.conj (q.hom (e c γ))).trans
        (congrArg (fun a => _ * Points.map _ a * _) (j.conj_hom (e c γ)))⟩⟩

theorem trivialMap_id (q : Canon.CharacterStackPoint (points k H) Γ) :
    trivialMap e (𝟙 q) = 𝟙 (trivialObj e q) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => torsorMap_id))

theorem trivialMap_comp {q q' q'' : Canon.CharacterStackPoint (points k H) Γ} (j : q ⟶ q')
    (j' : q' ⟶ q'') : trivialMap e (j ≫ j') = trivialMap e j ≫ trivialMap e j' :=
  Subtype.ext (Prod.ext rfl (funext fun _ =>
    (torsorMap_comp j.ringHom.hom j.conj j'.ringHom.hom j'.conj).symm))

end FactorizationHomology.Bridge.Stack
