import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.FreeRing
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.Geometry.Manifold.Bordism.Group
import Canon.AlgebraicTopology.Bordism.Unoriented


open Manifold Set Topology CategoryTheory Opposite Bundle TopPair
open scoped ContDiff

universe u

namespace SingularManifold

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

inductive UnorientedRingRel :
    FreeRing (Σ n, {s : SingularManifold.{u} PUnit.{1} ∞ (𝓡 n) // T2Space s.M}) →
    FreeRing (Σ n, {s : SingularManifold.{u} PUnit.{1} ∞ (𝓡 n) // T2Space s.M}) → Prop
  | cobordant {n : ℕ} (s t) : Nonempty (Bordism s.1 t.1) →
      UnorientedRingRel (.of ⟨n, s⟩) (.of ⟨n, t⟩)
  | sum {n : ℕ} (r s t) : r.1 = s.1.sum t.1 →
      UnorientedRingRel (.of ⟨n, r⟩) (.of ⟨n, s⟩ + .of ⟨n, t⟩)
  | prod {m n : ℕ} (s t p) :
      Nonempty (Diffeomorph ((𝓡 m).prod (𝓡 n)) (𝓡 (m + n)) (s.1.M × t.1.M) p.1.M ∞) →
      UnorientedRingRel (.of ⟨m + n, p⟩) (.of ⟨m, s⟩ * .of ⟨n, t⟩)
  | unit (p) : Nonempty (Unique p.1.M) → UnorientedRingRel (.of ⟨0, p⟩) 1

end SingularManifold

abbrev UnorientedCobordismGroup (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  UnorientedBordismGroup.{u} X (𝓡 n)

abbrev UnorientedCobordismRing : Type (u + 1) := RingQuot SingularManifold.UnorientedRingRel.{u}

noncomputable def UnorientedCobordismRing.mk {n : ℕ} (s : SingularManifold.{u} PUnit.{1} ∞ (𝓡 n))
    [T2Space s.M] : UnorientedCobordismRing.{u} :=
  RingQuot.mkRingHom SingularManifold.UnorientedRingRel (FreeRing.of ⟨n, ⟨s, inferInstance⟩⟩)

noncomputable def UnorientedCobordismGroup.toRing (n : ℕ) :
    UnorientedCobordismGroup.{u} PUnit.{1} n →+ UnorientedCobordismRing.{u} :=
  QuotientAddGroup.lift _
    ((RingQuot.mkRingHom SingularManifold.UnorientedRingRel).toAddMonoidHom.comp
      (FreeAbelianGroup.lift fun s => FreeRing.of ⟨n, s⟩)) <| (AddSubgroup.closure_le _).2 <| by
      rintro _ (⟨s, t, h, rfl⟩ | ⟨r, s, t, h, rfl⟩) <;>
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, AddMonoidHom.coe_comp,
          Function.comp_apply, FreeAbelianGroup.lift_apply_of, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe]
      · rw [RingQuot.mkRingHom_rel (SingularManifold.UnorientedRingRel.cobordant s t h), sub_self]
      · rw [RingQuot.mkRingHom_rel (SingularManifold.UnorientedRingRel.sum r s t h), map_add]
        abel

namespace Manifold

variable {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))} {n r : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

noncomputable def normalStiefelWhitneyNumber (B : StableBO) (x : (incl.op ⋙ T.A n).obj (op B.space))
    (ev : (incl.op ⋙ T.A n).obj (op (TopCat.of M)) →+ (TopCat.relativeSingularHomologyFunctor
      (ZMod 2) n).obj (TopCat.pair (TopCat.of M) univᶜ) →+ ZMod 2)
    (z : (TopCat.relativeSingularHomologyFunctor (ZMod 2) n).obj (TopCat.pair (TopCat.of M) univᶜ))
    (ι : M → EuclideanSpace ℝ (Fin (n + r)))
    [FiberBundle (EuclideanSpace ℝ (Fin r)) (EuclideanNormalBundle (𝓡 n) (n + r) ι)]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) (EuclideanNormalBundle (𝓡 n) (n + r) ι)]
    (g : BundleMap ℝ (EuclideanSpace ℝ (Fin r)) (EuclideanNormalBundle (𝓡 n) (n + r) ι)
      (EuclideanSpace ℝ (Fin r)) (Grassmannian.Tautological ℝ RealInfinity r))
    (hg : Continuous g.baseMap) : ZMod 2 :=
  ev (characteristicClass (incl.op ⋙ T.A n)
    (((incl.op ⋙ T.A n).map (TopCat.ofHom (B.incl r)).op).hom x) g hg) z

end Manifold

noncomputable def UnorientedCobordismGroup.normalStiefelWhitneyNumber
    {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))} {n : ℕ} (B : StableBO)
    (ev : ∀ M : TopCat.{0}, (incl.op ⋙ T.A n).obj (op M) →+
      (TopCat.relativeSingularHomologyFunctor (ZMod 2) n).obj (TopCat.pair M univᶜ) →+ ZMod 2)
    (x : (incl.op ⋙ T.A n).obj (op B.space)) (a : UnorientedCobordismGroup.{0} PUnit.{1} n) :
    ZMod 2 :=
  open Classical in
  if h : ∃! ε : ZMod 2, ∀ (s : {s : SingularManifold.{0} PUnit.{1} ∞ (𝓡 n) // T2Space s.M})
      (r : ℕ) (ι : s.1.M → EuclideanSpace ℝ (Fin (n + r)))
      [FiberBundle (EuclideanSpace ℝ (Fin r)) (EuclideanNormalBundle (𝓡 n) (n + r) ι)]
      [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) (EuclideanNormalBundle (𝓡 n) (n + r) ι)] (g)
      (hg) (z), QuotientAddGroup.mk (FreeAbelianGroup.of s) = a →
      IsSmoothImmersion (𝓡 n) (𝓡 (n + r)) ι ∧ IsEmbedding ι →
      TopCat.IsFundamentalClassAt (ZMod 2) (TopCat.of s.1.M) n univ z →
      Manifold.normalStiefelWhitneyNumber B x (ev _) z ι g hg = ε
  then h.exists.choose else 0
