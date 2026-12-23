/-
Tests for the reduced phase space of Chern–Simons theory.
-/
import Canon.Geometry.Manifold.ChernSimons.ReducedPhaseSpace
import Canon.Geometry.Manifold.ChernSimons.FlatRestriction
import Canon.Geometry.Manifold.ChernSimons.Functional
import Canon.Skein.CharacterVariety.Representation
import Canon.Lemmas.FundamentalGroup.FlatTorusHolonomy
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.TorusHomKlein
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Lemmas.Topology.GroupoidTransport
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Tests for the reduced phase space

* Every point is the class of a homomorphism, and two homomorphisms give the same point
  exactly when they are conjugate by an element of the gauge group; for a commutative gauge
  group the homomorphisms themselves are the points.
* The links with `Skein.HomConjQuotient` and `ChernSimons.PhaseSpace`, which are the same
  quotient as a set, and with `ChernSimons.FlatModuli`, the parallel transports up to gauge
  transformations, on a path-connected space.
* The topology: a function of the point that is a continuous function of finitely many
  holonomies is continuous; when the gauge group is a compact Hausdorff topological group the
  phase space is compact; when the points of the gauge group are closed, the class of the
  trivial homomorphism is a closed point; along a path the phase spaces at two base points are
  homeomorphic.
* Closed surfaces: on the sphere the phase space is a point; on the torus with gauge group
  `U(1)` it is the torus `U(1) × U(1)`, through the holonomies along the two coordinate loops;
  on the torus with the symmetric group on three letters as gauge group, different
  homomorphisms give the same point; on the torus with the symmetric group on six letters as
  gauge group, two homomorphisms whose values along each loop are conjugate give different
  points; on the torus with the real line as gauge group the phase space is not compact.
* A surface whose fundamental group is not commutative, the plane without two points: with the
  symmetric group on three letters as gauge group there are points all of whose homomorphisms
  have holonomies along the two loops that do not commute, and two homomorphisms with the same
  holonomy along one loop and conjugate holonomies along the other can give different points.
-/

namespace ChernSimons.ReducedPhaseSpace.Sanity

open Manifold CategoryTheory

universe u v

section General

variable {S : Type u} [TopologicalSpace S] {x₀ : S} {G : Type v} [Group G] [TopologicalSpace G]

/-- Every point of the phase space is the class of a homomorphism from the fundamental group
to the gauge group. -/
theorem mk_surjective :
    Function.Surjective (mk : (FundamentalGroup S x₀ →* G) → ReducedPhaseSpace S x₀ G) :=
  Quot.mk_surjective

/-- **Gauge equivalence.** Two homomorphisms give the same point of the phase space exactly
when one is the conjugate of the other by an element of the gauge group. -/
theorem mk_eq_mk_iff (ρ σ : FundamentalGroup S x₀ →* G) :
    mk ρ = mk σ ↔ ∃ g : G, ∀ γ, σ γ = g * ρ γ * g⁻¹ := by
  have he : Equivalence fun ρ σ : FundamentalGroup S x₀ →* G =>
      ∃ g : G, ∀ γ, σ γ = g * ρ γ * g⁻¹ :=
    ⟨fun _ => ⟨1, fun _ => by rw [one_mul, inv_one, mul_one]⟩,
      fun ⟨g, h⟩ => ⟨g⁻¹, fun γ => by rw [h γ]; group⟩,
      fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, fun γ => by rw [h' γ, h γ]; group⟩⟩
  exact Quot.eq.trans he.eqvGen_iff

/-- Conjugating a homomorphism by an element of the gauge group does not change its point. -/
theorem mk_conj_comp (g : G) (ρ : FundamentalGroup S x₀ →* G) :
    mk ((MulAut.conj g).toMonoidHom.comp ρ) = mk ρ :=
  ((mk_eq_mk_iff ρ _).2 ⟨g, fun _ => rfl⟩).symm

/-- The class of the trivial homomorphism, the trivial flat connection, contains no other
homomorphism. -/
theorem mk_eq_mk_one_iff (ρ : FundamentalGroup S x₀ →* G) :
    mk ρ = mk (1 : FundamentalGroup S x₀ →* G) ↔ ρ = 1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (mk_eq_mk_iff ρ 1).1 h
    refine MonoidHom.ext fun γ => ?_
    have h1 : g * ρ γ * g⁻¹ = 1 := (hg γ).symm
    rw [MonoidHom.one_apply]
    calc ρ γ = g⁻¹ * (g * ρ γ * g⁻¹) * g := by group
      _ = 1 := by rw [h1]; group
  · rintro rfl
    rfl

/-- On a simply connected space, where every flat connection is trivial, the phase space is a
point. -/
theorem eq_mk_one_of_simplyConnectedSpace [SimplyConnectedSpace S]
    (c : ReducedPhaseSpace S x₀ G) : c = mk 1 := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  refine congrArg mk (MonoidHom.ext fun γ => ?_)
  rw [Subsingleton.elim γ 1, map_one, MonoidHom.one_apply]

/-- The phase space is, as a set, the quotient `Skein.HomConjQuotient` of the homomorphisms from
the fundamental group by conjugation. -/
theorem exists_equiv_homConjQuotient :
    ∃ e : ReducedPhaseSpace S x₀ G ≃ Skein.HomConjQuotient (FundamentalGroup S x₀) G,
      ∀ ρ : FundamentalGroup S x₀ →* G, e (mk ρ) = Quotient.mk _ ρ :=
  ⟨{ toFun := Quot.lift (fun ρ => Quotient.mk _ ρ) fun _ _ h => Quotient.sound h
     invFun := Quotient.lift mk fun ρ σ h => (mk_eq_mk_iff ρ σ).2 h
     left_inv := fun c => by
       obtain ⟨ρ, rfl⟩ := mk_surjective c
       rfl
     right_inv := fun c => by
       obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective c
       rfl }, fun _ => rfl⟩

/-- On a path-connected space the phase space is, as a set, the moduli space
`ChernSimons.FlatModuli` of the flat connections given by their parallel transport along all
paths up to gauge transformations, which needs no base point: a transport goes to its values on
the loops at `x₀`. -/
theorem exists_equiv_flatModuli [PathConnectedSpace S] :
    ∃ e : FlatModuli S G ≃ ReducedPhaseSpace S x₀ G,
      ∀ ρ : FundamentalGroupoid S ⥤ SingleObj G,
        e (FlatModuli.mk ρ) = mk (GroupoidTransport.endHom ρ (⟨x₀⟩ : FundamentalGroupoid S)) := by
  let f : FlatModuli S G → ReducedPhaseSpace S x₀ G :=
    Quotient.lift (fun ρ => mk (GroupoidTransport.endHom ρ (⟨x₀⟩ : FundamentalGroupoid S)))
      fun ρ σ ⟨c, hc⟩ => (mk_eq_mk_iff _ _).2 ⟨c x₀, fun a => hc ⟨x₀⟩ ⟨x₀⟩ a⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro c d h
      obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective c
      obtain ⟨σ, rfl⟩ := Quotient.mk_surjective d
      obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 h
      obtain ⟨k, hk⟩ := GroupoidTransport.exists_gauge_of_conj (⟨x₀⟩ : FundamentalGroupoid S)
        (FundamentalGroupoid.nonempty_hom x₀) ρ σ g hg
      exact Quotient.sound ⟨fun m => k ⟨m⟩, fun y z γ => hk y z γ⟩
    · intro c
      obtain ⟨φ, rfl⟩ := mk_surjective c
      obtain ⟨ρ, hρ⟩ := GroupoidTransport.exists_endHom_eq (⟨x₀⟩ : FundamentalGroupoid S)
        (FundamentalGroupoid.nonempty_hom x₀) φ
      exact ⟨FlatModuli.mk ρ, congrArg mk hρ⟩
  exact ⟨Equiv.ofBijective f hbij, fun _ => rfl⟩

end General

section Commutative

variable {S : Type u} [TopologicalSpace S] {x₀ : S} {G : Type v} [CommGroup G]
  [TopologicalSpace G]

/-- For a commutative gauge group conjugation is trivial, and different homomorphisms give
different points. -/
theorem mk_injective_of_commGroup :
    Function.Injective (mk : (FundamentalGroup S x₀ →* G) → ReducedPhaseSpace S x₀ G) := by
  intro ρ σ h
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff ρ σ).1 h
  exact MonoidHom.ext fun γ => by rw [hg γ, mul_comm, inv_mul_cancel_left]

end Commutative

section Topology

variable {S : Type u} [TopologicalSpace S] {x₀ : S} {G : Type v} [Group G] [TopologicalSpace G]

/-- A function on the phase space whose value at the class of a homomorphism is a continuous
function of its holonomies along finitely many loops is continuous. -/
theorem continuous_of_holonomies {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (γ : Fin n → FundamentalGroup S x₀) (F : (Fin n → G) → Y) (hF : Continuous F)
    (f : ReducedPhaseSpace S x₀ G → Y) (hf : ∀ ρ, f (mk ρ) = F fun i => ρ (γ i)) :
    Continuous f := by
  let t : TopologicalSpace (FundamentalGroup S x₀ →* G) :=
    TopologicalSpace.induced (fun ρ γ => ρ γ) Pi.topologicalSpace
  have hc : Continuous fun (ρ : FundamentalGroup S x₀ →* G) (δ : FundamentalGroup S x₀) => ρ δ :=
    continuous_induced_dom
  refine continuous_coinduced_dom.2 ?_
  have h : f ∘ mk = (F ∘ fun (φ : FundamentalGroup S x₀ → G) i => φ (γ i)) ∘
      fun (ρ : FundamentalGroup S x₀ →* G) (δ : FundamentalGroup S x₀) => ρ δ :=
    funext hf
  change Continuous (f ∘ mk)
  rw [h]
  exact (hF.comp (continuous_pi fun i => continuous_apply (γ i))).comp hc

/-- **When the gauge group is compact, the phase space is compact**: for a compact Hausdorff
topological group the homomorphisms are a closed subset of a product of copies of the group. -/
theorem compactSpace [IsTopologicalGroup G] [T2Space G] [CompactSpace G] :
    CompactSpace (ReducedPhaseSpace S x₀ G) := by
  let c : (FundamentalGroup S x₀ →* G) → FundamentalGroup S x₀ → G := fun ρ γ => ρ γ
  let t : TopologicalSpace (FundamentalGroup S x₀ →* G) :=
    TopologicalSpace.induced c Pi.topologicalSpace
  have hrange : Set.range c = ⋂ (a : FundamentalGroup S x₀) (b : FundamentalGroup S x₀),
      {φ | φ (a * b) = φ a * φ b} := by
    ext φ
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ρ, rfl⟩ a b
      exact map_mul ρ a b
    · intro h
      exact ⟨MonoidHom.mk' φ h, rfl⟩
  have hclosed : IsClosed (Set.range c) := by
    rw [hrange]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b))
  have hcomp : IsCompact (Set.univ : Set (FundamentalGroup S x₀ →* G)) := by
    rw [(Topology.IsInducing.induced c).isCompact_iff, Set.image_univ]
    exact hclosed.isCompact
  have hmk : Continuous (mk : (FundamentalGroup S x₀ →* G) → ReducedPhaseSpace S x₀ G) :=
    continuous_coinduced_rng
  refine ⟨?_⟩
  have h := hcomp.image hmk
  rwa [Set.image_univ, mk_surjective.range_eq] at h

/-- **The trivial connection is a closed point.** When the points of the gauge group are closed,
the class of the trivial homomorphism is a closed point of the phase space: no other homomorphism
lies in it, and the trivial one is cut out by the closed conditions `ρ γ = 1`, one for each
loop. -/
theorem isClosed_singleton_mk_one [T1Space G] :
    IsClosed ({mk (1 : FundamentalGroup S x₀ →* G)} : Set (ReducedPhaseSpace S x₀ G)) := by
  let t : TopologicalSpace (FundamentalGroup S x₀ →* G) :=
    TopologicalSpace.induced (fun ρ γ => ρ γ) Pi.topologicalSpace
  have hc : Continuous fun (ρ : FundamentalGroup S x₀ →* G) (δ : FundamentalGroup S x₀) => ρ δ :=
    continuous_induced_dom
  have h : (mk : (FundamentalGroup S x₀ →* G) → ReducedPhaseSpace S x₀ G) ⁻¹' {mk 1} =
      (fun (ρ : FundamentalGroup S x₀ →* G) (δ : FundamentalGroup S x₀) => ρ δ) ⁻¹'
        {fun _ => 1} := by
    ext ρ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mk_eq_mk_one_iff]
    exact ⟨fun h => by rw [h]; rfl, fun h => MonoidHom.ext fun γ => congrFun h γ⟩
  refine isClosed_coinduced.2 ?_
  change IsClosed ((mk : (FundamentalGroup S x₀ →* G) → ReducedPhaseSpace S x₀ G) ⁻¹' {mk 1})
  rw [h]
  exact isClosed_singleton.preimage hc

/-- **The base point does not matter.** A path from `x` to `y` identifies the phase spaces at
the two base points, as topological spaces: a homomorphism is carried along the isomorphism of
the fundamental groups given by the path. -/
theorem exists_homeomorph_of_path {x y : S} (p : Path x y) :
    ∃ e : ReducedPhaseSpace S x G ≃ₜ ReducedPhaseSpace S y G,
      ∀ ρ : FundamentalGroup S x →* G, e (mk ρ) =
        mk (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom) := by
  let F : ∀ {a b : S}, (FundamentalGroup S a ≃* FundamentalGroup S b) →
      ReducedPhaseSpace S a G → ReducedPhaseSpace S b G := fun ε =>
    Quot.lift (fun ρ => mk (ρ.comp ε.symm.toMonoidHom))
      fun ρ σ ⟨g, h⟩ => (mk_eq_mk_iff _ _).2 ⟨g, fun γ => h (ε.symm γ)⟩
  have hF : ∀ {a b : S} (ε : FundamentalGroup S a ≃* FundamentalGroup S b), Continuous (F ε) := by
    intro a b ε
    let ta : TopologicalSpace (FundamentalGroup S a →* G) :=
      TopologicalSpace.induced (fun ρ γ => ρ γ) Pi.topologicalSpace
    let tb : TopologicalSpace (FundamentalGroup S b →* G) :=
      TopologicalSpace.induced (fun ρ γ => ρ γ) Pi.topologicalSpace
    have hc : Continuous fun (ρ : FundamentalGroup S a →* G) (δ : FundamentalGroup S a) => ρ δ :=
      continuous_induced_dom
    have h1 : Continuous fun ρ : FundamentalGroup S a →* G => ρ.comp ε.symm.toMonoidHom :=
      continuous_induced_rng.2
        ((continuous_pi fun γ => continuous_apply (ε.symm γ)).comp hc)
    have h2 : Continuous (mk : (FundamentalGroup S b →* G) → ReducedPhaseSpace S b G) :=
      continuous_coinduced_rng
    exact continuous_coinduced_dom.2 (h2.comp h1)
  have hinv : ∀ {a b : S} (ε : FundamentalGroup S a ≃* FundamentalGroup S b)
      (c : ReducedPhaseSpace S a G), F ε.symm (F ε c) = c := by
    intro a b ε c
    obtain ⟨ρ, rfl⟩ := mk_surjective c
    refine congrArg mk (MonoidHom.ext fun γ => ?_)
    exact congrArg ρ (ε.symm_apply_apply γ)
  let ε := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  exact ⟨{ toFun := F ε
           invFun := F ε.symm
           left_inv := hinv ε
           right_inv := hinv ε.symm
           continuous_toFun := hF ε
           continuous_invFun := hF ε.symm }, fun _ => rfl⟩

end Topology

section Surfaces

/-- **The sphere.** On the sphere every flat connection is trivial, and the phase space has at
most one point, whatever the gauge group. -/
theorem subsingleton_sphere {G : Type v} [Group G] [TopologicalSpace G]
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Subsingleton (ReducedPhaseSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x G) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact ⟨fun c c' => (eq_mk_one_of_simplyConnectedSpace c).trans
    (eq_mk_one_of_simplyConnectedSpace c').symm⟩

/-- **The torus with gauge group `U(1)`.** There are two loops `a` and `b` on the torus such
that the holonomies along them identify the phase space with the torus `U(1) × U(1)`, as
topological spaces. -/
theorem exists_homeomorph_torus :
    ∃ (a b : FundamentalGroup (FlatTorus 2) 0)
      (e : ReducedPhaseSpace (FlatTorus 2) 0 Circle ≃ₜ Circle × Circle),
      ∀ ρ : FundamentalGroup (FlatTorus 2) 0 →* Circle, e (mk ρ) = (ρ a, ρ b) := by
  let f : ReducedPhaseSpace (FlatTorus 2) (0 : FlatTorus 2) Circle → Circle × Circle :=
    Quot.lift (fun ρ => (ρ (FlatTorus.coordClass 0), ρ (FlatTorus.coordClass 1))) (by
      rintro ρ σ ⟨g, h⟩
      simp only [h, mul_comm g, mul_inv_cancel_right])
  have hf : ∀ ρ : FundamentalGroup (FlatTorus 2) 0 →* Circle,
      f (mk ρ) = (ρ (FlatTorus.coordClass 0), ρ (FlatTorus.coordClass 1)) := fun _ => rfl
  have hbij : Function.Bijective f := by
    constructor
    · intro c c' h
      obtain ⟨ρ, rfl⟩ := mk_surjective c
      obtain ⟨σ, rfl⟩ := mk_surjective c'
      rw [hf, hf, Prod.mk.injEq] at h
      exact congrArg mk (FlatTorus.monoidHom_ext_coordClass h.1 h.2)
    · rintro ⟨z, w⟩
      exact ⟨mk (FlatTorus.pairHom z w (mul_comm z w)), by
        rw [hf, FlatTorus.pairHom_coordClass_zero, FlatTorus.pairHom_coordClass_one]⟩
  have hcont : Continuous f :=
    continuous_of_holonomies ![FlatTorus.coordClass 0, FlatTorus.coordClass 1]
      (fun v => (v 0, v 1)) ((continuous_apply 0).prodMk (continuous_apply 1)) f fun ρ => rfl
  have := compactSpace (S := FlatTorus 2) (x₀ := 0) (G := Circle)
  exact ⟨_, _, hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), fun ρ => rfl⟩

/-- **The torus with the symmetric group on three letters as gauge group**, in any topology.
Two different homomorphisms give the same point of the phase space: the quotient by conjugation
is not trivial. -/
theorem exists_ne_and_mk_eq [TopologicalSpace (Equiv.Perm (Fin 3))] :
    ∃ ρ σ : FundamentalGroup (FlatTorus 2) 0 →* Equiv.Perm (Fin 3), ρ ≠ σ ∧ mk ρ = mk σ := by
  let ρ : FundamentalGroup (FlatTorus 2) 0 →* Equiv.Perm (Fin 3) :=
    FlatTorus.pairHom (Equiv.swap (0 : Fin 3) 1) 1 (by rw [mul_one, one_mul])
  refine ⟨ρ, (MulAut.conj (Equiv.swap (1 : Fin 3) 2)).toMonoidHom.comp ρ, fun h => ?_,
    (mk_conj_comp _ ρ).symm⟩
  have h1 := DFunLike.congr_fun h (FlatTorus.coordClass 0)
  have h2 : ρ (FlatTorus.coordClass 0) = Equiv.swap (0 : Fin 3) 1 :=
    FlatTorus.pairHom_coordClass_zero _ _ _
  rw [MonoidHom.comp_apply, h2] at h1
  revert h1
  decide

/-- **One element of the gauge group for all loops.** On the torus with the symmetric group on
six letters as gauge group, in any topology, there are two homomorphisms whose values along each
loop are conjugate and which give different points of the phase space: the two values on the
second coordinate loop are products of two disjoint transpositions, and no single permutation
carries the one pair of holonomies to the other. -/
theorem exists_forall_conj_and_mk_ne [TopologicalSpace (Equiv.Perm (Fin 6))] :
    ∃ ρ σ : FundamentalGroup (FlatTorus 2) 0 →* Equiv.Perm (Fin 6),
      (∀ γ, ∃ g, σ γ = g * ρ γ * g⁻¹) ∧ mk ρ ≠ mk σ := by
  refine ⟨FlatTorus.pairHom _ _ Equiv.Perm.commute_kleinA_kleinB.eq,
    FlatTorus.pairHom _ _ Equiv.Perm.commute_kleinA_kleinB'.eq,
    fun γ => Equiv.Perm.exists_kleinA_zpow_mul_kleinB'_zpow_eq_conj _ _, fun h => ?_⟩
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 h
  have h0 := hg (FlatTorus.coordClass 0)
  have h1 := hg (FlatTorus.coordClass 1)
  rw [FlatTorus.pairHom_coordClass_zero, FlatTorus.pairHom_coordClass_zero] at h0
  rw [FlatTorus.pairHom_coordClass_one, FlatTorus.pairHom_coordClass_one] at h1
  exact Equiv.Perm.not_exists_kleinA_kleinB'_eq_conj ⟨g, h0, h1⟩

/-- **A surface whose fundamental group is not commutative.** On the plane without two points,
with the symmetric group on three letters as gauge group, in any topology, there is a point of
the phase space such that for every homomorphism in its class the holonomy along the loop around
`0` and the holonomy along the loop around `1` do not commute. -/
theorem exists_forall_not_commute_pants [TopologicalSpace (Equiv.Perm (Fin 3))] :
    ∃ x : ReducedPhaseSpace ↥Surface.PointPush.twicePuncturedPlane Surface.PointPush.pantsBase
        (Equiv.Perm (Fin 3)),
      ∀ ρ : FundamentalGroup ↥Surface.PointPush.twicePuncturedPlane Surface.PointPush.pantsBase →*
          Equiv.Perm (Fin 3), mk ρ = x →
        ¬ Commute
          (ρ (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk Surface.PointPush.pantsLoopZero)))
          (ρ (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk Surface.PointPush.pantsLoopOne))) := by
  obtain ⟨ρ₀, ha, hb⟩ := Surface.PointPush.exists_monoidHom_pantsLoop
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  refine ⟨mk ρ₀, fun ρ h hc => ?_⟩
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff ρ ρ₀).1 h
  have h1 := (Commute.conj_iff g).2 hc
  rw [← hg, ← hg, ha, hb] at h1
  exact absurd h1.eq (by decide)

/-- On the plane without two points, with the symmetric group on three letters as gauge group,
in any topology, two homomorphisms with the same holonomy along the loop around `0` and
conjugate holonomies along the loop around `1` can give different points of the phase space. -/
theorem exists_conj_and_mk_ne_pants [TopologicalSpace (Equiv.Perm (Fin 3))] :
    ∃ ρ σ : FundamentalGroup ↥Surface.PointPush.twicePuncturedPlane Surface.PointPush.pantsBase →*
        Equiv.Perm (Fin 3),
      ρ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk Surface.PointPush.pantsLoopZero)) =
        σ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk Surface.PointPush.pantsLoopZero)) ∧
      (∃ g, σ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk Surface.PointPush.pantsLoopOne)) =
        g * ρ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk Surface.PointPush.pantsLoopOne)) * g⁻¹) ∧
      mk ρ ≠ mk σ := by
  obtain ⟨ρ, ha, hb⟩ := Surface.PointPush.exists_monoidHom_pantsLoop
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  obtain ⟨σ, ha', hb'⟩ := Surface.PointPush.exists_monoidHom_pantsLoop
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1)
  refine ⟨ρ, σ, ha.trans ha'.symm, ⟨Equiv.swap (0 : Fin 3) 2, ?_⟩, fun h => ?_⟩
  · rw [hb, hb']
    decide
  · obtain ⟨g, hg⟩ := (mk_eq_mk_iff ρ σ).1 h
    have h0 := hg (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk Surface.PointPush.pantsLoopZero))
    have h1 := hg (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk Surface.PointPush.pantsLoopOne))
    rw [ha, ha'] at h0
    rw [hb, hb'] at h1
    have h2 : Equiv.swap (0 : Fin 3) 1 = Equiv.swap (1 : Fin 3) 2 := by
      have h3 : g * Equiv.swap (1 : Fin 3) 2 * g⁻¹ = g * Equiv.swap (0 : Fin 3) 1 * g⁻¹ :=
        h1.symm.trans h0
      exact (mul_left_cancel (mul_right_cancel h3)).symm
    exact absurd h2 (by decide)

/-- **A gauge group that is not compact.** On the torus with the real line as gauge group the
phase space is not compact: the holonomy along a loop maps it onto the real line. -/
theorem not_compactSpace_torus_real :
    ¬ CompactSpace (ReducedPhaseSpace (FlatTorus 2) 0 (Multiplicative ℝ)) := by
  intro hc
  let f : ReducedPhaseSpace (FlatTorus 2) (0 : FlatTorus 2) (Multiplicative ℝ) →
      Multiplicative ℝ :=
    Quot.lift (fun ρ => ρ (FlatTorus.coordClass 0)) (by
      rintro ρ σ ⟨g, h⟩
      simp only [h, mul_comm g, mul_inv_cancel_right])
  have hcont : Continuous f :=
    continuous_of_holonomies ![FlatTorus.coordClass 0] (fun v => v 0) (continuous_apply 0) f
      fun ρ => rfl
  have hsurj : Function.Surjective f := fun r =>
    ⟨mk (FlatTorus.pairHom r 1 (by rw [mul_one, one_mul])),
      FlatTorus.pairHom_coordClass_zero _ _ _⟩
  have h1 : IsCompact (Set.univ : Set (Multiplicative ℝ)) := by
    have h := isCompact_univ.image hcont
    rwa [Set.image_univ, hsurj.range_eq] at h
  have h2 : IsCompact (Set.univ : Set ℝ) := by
    have h := h1.image continuous_toAdd
    rwa [Set.image_univ, Multiplicative.toAdd.surjective.range_eq] at h
  exact noncompact_univ ℝ h2

end Surfaces

end ChernSimons.ReducedPhaseSpace.Sanity
