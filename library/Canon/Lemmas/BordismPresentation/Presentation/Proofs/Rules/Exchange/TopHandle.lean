/-
Handles of index one on feet which are only topologically embedded.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BeltNaturality
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.IsotopyFamily

/-!
# Handles on topological feet

A decomposition of a handle of index one makes sense for feet which are two disjoint topologically
embedded closed discs, and then an isotopy of the incoming surface moves the feet without changing
the solid cylinder, by spreading it along the cylinder.  Handles whose feet correspond under a
homeomorphism of the incoming surfaces are homeomorphic over it, and if the latter is isotopic to
an orientation-preserving diffeomorphism, their classes differ by diffeomorphisms of the ends.

## Main definitions

* `BordismPresentation.Handle.FeetParts W F e h`: a decomposition on the feet `F`.

## Main results

* `FeetParts.move`, `FeetParts.reparam`: changes of the decomposition.
* `FeetParts.exists_homeomorph`: handles with corresponding feet.
* `exists_comm_of_homeomorph`: from a homeomorphism to the classes.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open Manifold (halfLineMk)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation

section Families

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inverses of a continuous family of homeomorphisms of a compact space form one. -/
theorem continuous_family_symm [CompactSpace X] [T2Space X] [T2Space Y] {P : I → X ≃ₜ Y}
    (hP : Continuous fun p : I × X => P p.1 p.2) :
    Continuous fun p : I × Y => (P p.1).symm p.2 :=
  continuous_snd.comp (Continuous.homeoOfEquivCompactToT2
    (f := ⟨fun p => (p.1, P p.1 p.2), fun p => (p.1, (P p.1).symm p.2),
      fun p => by simp, fun p => by simp⟩) (continuous_fst.prodMk hP)).symm.continuous

end Families

namespace Handle

variable {L L' M M' : ClosedOrientedManifold 2}

/-- The data of a handle of index one on feet which are two disjoint embedded closed discs. -/
structure FeetParts (W : BordismB L M)
    (F : Bool → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L.carrier)
    (e : L.carrier × I → W.carrier)
    (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier) : Prop where
  /-- The feet are continuous. -/
  continuous_feet : ∀ i, Continuous (F i)
  /-- The feet are embedded and disjoint. -/
  injective_feet : Injective (uncurry F)
  /-- The cylinder. -/
  isEndCylinder : IsEndCylinder W e
  /-- The solid cylinder is continuous. -/
  continuous : Continuous h
  /-- The solid cylinder is embedded. -/
  injective : Injective h
  /-- The two pieces cover. -/
  union : range e ∪ range h = univ
  /-- The first end. -/
  apply_zero : ∀ z, h (0, z) = e (F false z, 1)
  /-- The second end. -/
  apply_one : ∀ z, h (1, z) = e (F true z, 1)
  /-- The pieces meet in the ends alone. -/
  meet : ∀ q, h q ∈ range e → q.1 = 0 ∨ q.1 = 1

variable {W : BordismB L M} {W' : BordismB L' M'}
  {F : Bool → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L.carrier}
  {F' : Bool → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L'.carrier}
  {e : L.carrier × I → W.carrier} {e' : L'.carrier × I → W'.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  {h' : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W'.carrier}

/-- The decomposition on the feet of smooth planes. -/
theorem IsHandlePieces.feetParts {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    (P : IsHandlePieces W d e h) : FeetParts W (fun i z => d i z) e h where
  continuous_feet i := (P.disc.isLocalDiffeomorph i).contMDiff.continuous.comp
    continuous_subtype_val
  injective_feet p q hpq := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1
      (P.disc.injective (a₁ := (p.1, (p.2 : EuclideanSpace ℝ (Fin 2))))
        (a₂ := (q.1, (q.2 : EuclideanSpace ℝ (Fin 2)))) hpq)
    exact Prod.ext h₁ (Subtype.ext h₂)
  isEndCylinder := P.cylinder
  continuous := P.continuous
  injective := P.injective
  union := P.cover
  apply_zero := P.apply_end false
  apply_one := P.apply_end true
  meet := P.meet

/-- A handle given by its two pieces is a handle of index one. -/
theorem IsHandlePieces.isOneHandle {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    (P : IsHandlePieces W d e h) : IsOneHandle W d :=
  ⟨P.disc, e, h, P.cylinder, P.continuous, P.injective, P.cover, P.apply_end false,
    P.apply_end true, P.meet⟩

namespace FeetParts

/-- An isotopy of the incoming surface, spread along the cylinder, moves the feet. -/
theorem move (A : FeetParts W F e h) {H : I → L.carrier ≃ₜ L.carrier}
    (hH : Continuous fun p : I × L.carrier => H p.1 p.2) (hH0 : H 0 = Homeomorph.refl L.carrier) :
    FeetParts W (fun i z => H 1 (F i z)) (fun p => e ((H p.2).symm p.1, p.2)) h := by
  have hr : range (fun p : L.carrier × I => e ((H p.2).symm p.1, p.2)) = range e := by
    refine subset_antisymm (range_subset_iff.2 fun p => mem_range_self _) ?_
    rintro _ ⟨⟨x, t⟩, rfl⟩
    exact ⟨(H t x, t), by simp⟩
  exact
    { continuous_feet := fun i => (H 1).continuous.comp (A.continuous_feet i)
      injective_feet := fun p q hpq => A.injective_feet ((H 1).injective hpq)
      isEndCylinder :=
        ⟨A.isEndCylinder.continuous.comp (((continuous_family_symm hH).comp
          (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd),
        fun p q hpq => by
          obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (A.isEndCylinder.injective hpq)
          simp only at h₁ h₂
          rw [h₂] at h₁
          exact Prod.ext ((H q.2).symm.injective h₁) h₂,
        fun x => by
          show e ((H 0).symm x, 0) = _
          rw [hH0]
          exact A.isEndCylinder.apply_zero x⟩
      continuous := A.continuous
      injective := A.injective
      union := by rw [hr]; exact A.union
      apply_zero := fun z => by simp [A.apply_zero z]
      apply_one := fun z => by simp [A.apply_one z]
      meet := fun q hq => A.meet q (hr ▸ hq) }

/-- The parameters of the two feet may be changed, alike. -/
theorem reparam (A : FeetParts W F e h)
    (φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    FeetParts W (fun i z => F i (φ z)) e (fun q => h (q.1, φ q.2)) where
  continuous_feet i := (A.continuous_feet i).comp φ.continuous
  injective_feet p q hpq := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (A.injective_feet (a₁ := (p.1, φ p.2))
      (a₂ := (q.1, φ q.2)) hpq)
    exact Prod.ext h₁ (φ.injective h₂)
  isEndCylinder := A.isEndCylinder
  continuous := A.continuous.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd))
  injective p q hpq := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (A.injective hpq)
    exact Prod.ext h₁ (φ.injective h₂)
  union := by
    rw [show (fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => h (q.1, φ q.2)) =
      h ∘ Prod.map id φ from rfl, (surjective_id.prodMap φ.surjective).range_comp]
    exact A.union
  apply_zero z := A.apply_zero (φ z)
  apply_one z := A.apply_one (φ z)
  meet q hq := A.meet (q.1, φ q.2) hq

/-- Every component of a handle meets the incoming end. -/
theorem exists_inEnd_mem_connectedComponent (A : FeetParts W F e h) (w : W.carrier) :
    ∃ x, W.inEnd x ∈ connectedComponent w := by
  rcases (A.union.symm ▸ mem_univ w : w ∈ range e ∪ range h) with ⟨p, rfl⟩ | ⟨⟨t, z⟩, rfl⟩
  · exact ⟨p.1, A.isEndCylinder.inEnd_mem_connectedComponent p⟩
  · refine ⟨F false z, ?_⟩
    have h' : h (0, z) ∈ connectedComponent (h (t, z)) :=
      (isPreconnected_range (A.continuous.comp (continuous_id.prodMk continuous_const) :
        Continuous fun s : I => h (s, z))).subset_connectedComponent ⟨t, rfl⟩ ⟨0, rfl⟩
    rw [connectedComponent_eq h', A.apply_zero]
    exact A.isEndCylinder.inEnd_mem_connectedComponent (F false z, 1)

/-- Handles whose feet correspond under a homeomorphism of the incoming surfaces are homeomorphic
over it, piece by piece. -/
theorem exists_homeomorph (A : FeetParts W F e h) (A' : FeetParts W' F' e' h')
    (θ : L.carrier ≃ₜ L'.carrier) (hθ : ∀ i z, F' i z = θ (F i z)) :
    ∃ Θ : W.carrier ≃ₜ W'.carrier, (∀ x, Θ (W.inEnd x) = W'.inEnd (θ x)) ∧
      (∀ p, Θ (e p) = e' (θ p.1, p.2)) ∧ ∀ q, Θ (h q) = h' q := by
  obtain ⟨Θ, hΘ, hΘh⟩ := exists_homeomorph_of_pieces (c := e) (h := h)
    (c' := fun p : L.carrier × I => e' (θ p.1, p.2)) A.isEndCylinder.continuous A.continuous
    (A'.isEndCylinder.continuous.comp ((θ.continuous.comp continuous_fst).prodMk continuous_snd))
    A'.continuous A.isEndCylinder.injective A.injective
    (A'.isEndCylinder.injective.comp (θ.injective.prodMap injective_id)) A'.injective A.union
    (by
      rw [← A'.union]
      congr 1
      exact (θ.surjective.prodMap surjective_id).range_comp e')
    fun p q => by
      obtain ⟨t, z⟩ := q
      constructor <;> intro heq
      · rcases A.meet _ ⟨p, heq⟩ with rfl | rfl
        · rw [A.apply_zero] at heq
          rw [A.isEndCylinder.injective heq, A'.apply_zero, hθ]
        · rw [A.apply_one] at heq
          rw [A.isEndCylinder.injective heq, A'.apply_one, hθ]
      · rcases A'.meet _ ⟨(θ p.1, p.2), heq⟩ with rfl | rfl
        · rw [A'.apply_zero, hθ] at heq
          rw [(θ.injective.prodMap injective_id) (A'.isEndCylinder.injective heq :
            Prod.map θ id p = Prod.map θ id (F false z, (1 : I))), A.apply_zero]
        · rw [A'.apply_one, hθ] at heq
          rw [(θ.injective.prodMap injective_id) (A'.isEndCylinder.injective heq :
            Prod.map θ id p = Prod.map θ id (F true z, (1 : I))), A.apply_one]
  refine ⟨Θ, fun x => ?_, hΘ, hΘh⟩
  rw [← A.isEndCylinder.apply_zero, hΘ]
  exact A'.isEndCylinder.apply_zero (θ x)

end FeetParts

/-- **From a homeomorphism to the classes.**  Let a homeomorphism of bordisms, all whose components
meet the incoming end, be `θ` on the incoming ends, with `θ` isotopic to an orientation-preserving
diffeomorphism `f`.  On the outgoing ends it is a homeomorphism every diffeomorphism isotopic to
which preserves orientation and makes, with `f`, the classes commute. -/
theorem exists_comm_of_homeomorph (Θ : W.carrier ≃ₜ W'.carrier) {θ : L.carrier ≃ₜ L'.carrier}
    (hin : ∀ x, Θ (W.inEnd x) = W'.inEnd (θ x))
    (hconn : ∀ w : W.carrier, ∃ x, W.inEnd x ∈ connectedComponent w)
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} (hf : L.orientation.Preserves L'.orientation f)
    (hθf : Canon.AreIsotopic θ f.toHomeomorph) :
    ∃ θ' : M.carrier ≃ₜ M'.carrier, (∀ y, Θ (W.outEnd y) = W'.outEnd (θ' y)) ∧
      ∀ g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier, Canon.AreIsotopic θ' g.toHomeomorph →
        ∃ hg : M.orientation.Preserves M'.orientation g,
          CategoryStruct.comp (X := L) (Y := M) (Z := M') (Hom.mk W) (Hom.ofDiffeo g hg) =
            CategoryStruct.comp (X := L) (Y := L') (Z := M') (Hom.ofDiffeo f hf) (Hom.mk W') := by
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := exists_family_of_areIsotopic hθf
  let P : I → L.carrier ≃ₜ L.carrier := fun t => (Q (σ t)).trans f.toHomeomorph.symm
  have hP : Continuous fun p : I × L.carrier => P p.1 p.2 :=
    f.toHomeomorph.symm.continuous.comp
      (hQ.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
  have hP0 : ∀ x, P 0 x = x := fun x => by
    simp [P, hQ1]
  have hP1 : ∀ x, f (P 1 x) = θ x := fun x => by
    simp [P, hQ0]
  let W'' : BordismB L M' := W'.relabelIn f hf
  let R : I × L.carrier ≃ₜ I × L.carrier :=
    (Continuous.homeoOfEquivCompactToT2 (f := (Equiv.refl I).prodShear fun t => (P t).toEquiv)
      (continuous_fst.prodMk hP)).symm
  obtain ⟨G, hG, hGfix⟩ := exists_homeomorph_of_end_isotopy W''.isOpenEmbedding_inCollar R
    (fun p => rfl) (fun x => Prod.ext rfl ((P 0).symm_apply_eq.2 (hP0 x).symm)) one_pos
  let ψ : W.carrier ≃ₜ W''.carrier := Θ.trans G
  have hψ : ∀ x, ψ (W.inEnd x) = W''.inEnd x := fun x => by
    show G (Θ (W.inEnd x)) = _
    rw [hin, show W'.inEnd (θ x) = W''.inEnd (P 1 x) from congrArg W'.inEnd (hP1 x).symm]
    exact (hG _).trans (congrArg (fun z => W''.inCollar (halfLineMk 0, z))
      ((P 1).symm_apply_apply x))
  obtain ⟨θo, hθo⟩ := exists_outEnd_homeomorph (W := W) (W' := W'') ψ hψ
  refine ⟨θo, fun y => ?_, fun g hg => ?_⟩
  · -- the correction fixes what is off the incoming collar
    have hout : W'.outEnd (θo y) ∉ range W''.inCollar :=
      disjoint_right.1 W''.disjoint_range ⟨(halfLineMk 0, θo y), rfl⟩
    have h' : G (Θ (W.outEnd y)) = W'.outEnd (θo y) := (hθo y).symm
    have hfix : G (W'.outEnd (θo y)) = W'.outEnd (θo y) :=
      hGfix _ fun p hp => absurd ⟨p, hp⟩ hout
    exact G.injective (h'.trans hfix.symm)
  · obtain ⟨Φ, ψ₁, ε, hε, -, hi, ho⟩ := exists_diffeomorph_of_homeomorph_of_isotopic ψ hψ hθo hg
      isClosed_empty fun w hw => hw.elim
    obtain ⟨hb, heq⟩ := mk_eq_comp_ofDiffeo hε (fun p hp => (hi p hp).1) (fun p hp => (ho p hp).1)
      fun w => preservesAt_of_inEnd_mem_connectedComponent hε (fun p hp => (hi p hp).1)
        (hconn w).choose_spec
    exact ⟨hb, heq.symm.trans (Hom.ofDiffeo_comp_mk W' f hf).symm⟩

end Handle

end BordismPresentation
