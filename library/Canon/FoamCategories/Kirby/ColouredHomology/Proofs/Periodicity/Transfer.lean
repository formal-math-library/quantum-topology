/-
Isomorphisms of cabled homologies from transfers between marked copies.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Cabled
import Canon.Lemmas.Lasagna.CabledHomology.Homogeneous

/-!
# Transfers

A transfer between the cables of two classes, each with a marked copy, keeps the kept relators
and the images of the dots.  Since the cabled homology is the image of the dot on the marked copy
modulo the kept relators, a pair of inverse transfers gives an isomorphism of cabled homologies,
which moves the pieces by the bidegree of the transfers.

## Main definitions and results

* `Lasagna.IsTransfer`: a transfer that moves the bidegree by `Δ`.
* `Lasagna.nonempty_gradedPiece_equiv_of_transfer`: the isomorphism of the pieces.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{0} F 2} {T : Knot.Tube L}
  (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) {i i' : Fin m} {s s' : Bool}
  {α β : Fin m → ℤ} (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1))

/-- The classes of the cabled homology of bidegree `p`, in the sum over the cables. -/
def sumPiece (A : Theory.{0} F 2) (T : Knot.Tube L) (α : Fin m → ℤ) (p : ℤ × ℤ) :
    Submodule F (CableSum A T α) :=
  Submodule.span F {y | ∃ (k : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
    cableDegree 2 (k, d) = p ∧ y = lev k (DirectSum.of (fun d => A.space (cable T k.1) d) d v)}

omit [CharZero F] in
/-- The pieces of the sum give those of the cabled homology. -/
theorem map_sumPiece (α : Fin m → ℤ) (p : ℤ × ℤ) :
    (sumPiece A T α p).map cabledMk = CabledHomology.gradedPiece A T α p := by
  rw [sumPiece, Submodule.map_span]
  refine congrArg (Submodule.span F) (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨⟨k, hk⟩, d, v, hp, rfl⟩, rfl⟩
    exact ⟨k, hk, d, v, hp, by rw [lev_of]; rfl⟩
  · rintro ⟨k, hk, d, v, hp, rfl⟩
    exact ⟨_, ⟨⟨k, hk⟩, d, v, hp, rfl⟩, by rw [lev_of]; rfl⟩

/-- **A transfer** from the first world to the second, moving the bidegree by `Δ`. -/
structure IsTransfer (i i' : Fin m) (s s' : Bool) (Δ : ℤ × ℤ)
    (g : CableSum A T α →ₗ[F] CableSum A T β) : Prop where
  /-- It keeps the kept relators. -/
  kept : keptRelators hfac i s x ≤ LinearMap.ker (keptMk hfac i' s' x ∘ₗ g)
  /-- It keeps the images of the dots. -/
  range_dot : ∀ y, g (dotEnd i s x y) ∈ LinearMap.range (dotEnd (A := A) (T := T) i' s' x)
  /-- It moves the bidegree by `Δ`. -/
  degree : ∀ p, (sumPiece A T α p).map g ≤ sumPiece A T β (p + Δ)

omit [CharZero F] in
/-- `Ω` keeps the bidegree. -/
theorem markEnd_sumPiece (p : ℤ × ℤ) :
    (sumPiece A T α p).map (markEnd hfac i s x) ≤ sumPiece A T α p := by
  rw [sumPiece, Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨k, d, v, hp, rfl⟩, rfl⟩
  have h : 1 ≤ sideCount s (k.raise i).1 i := one_le_sideCount_addPair_self k.1 i s
  obtain ⟨w, hw⟩ := Theory.bornMap_of i x d v
  obtain ⟨w', hw'⟩ := Theory.bornMap_of (k := addPair k.1 i) i x (d + (0, 2)) w
  rw [markEnd, LinearMap.comp_apply, raiseEnd_lev, hw, dottedTurnEnd_lev hfac x h, hw',
    Theory.permMap_of hfac]
  refine Submodule.subset_span ⟨(k.raise i).raise i, _, _, ?_, rfl⟩
  rw [← hp]
  simp [cableDegree, addPair, Finset.sum_add_distrib, Pi.single_apply]
  refine Prod.ext ?_ ?_ <;> simp
  ring

variable (hA : A.IsKhRTwo) (hsad : HasSaddleRelation A T x)

include hA hsad in
/-- **A transfer gives a map of cabled homologies** that moves the pieces by its bidegree. -/
theorem exists_map_of_transfer (hx : A.IsDot x) {Δ : ℤ × ℤ}
    {g : CableSum A T α →ₗ[F] CableSum A T β} (hg : IsTransfer hfac x i i' s s' Δ g) :
    ∃ Φ : CabledHomology A T α →ₗ[F] CabledHomology A T β,
      (∀ p, (CabledHomology.gradedPiece A T α p).map Φ ≤
        CabledHomology.gradedPiece A T β (p + Δ)) ∧
      ∀ y, Φ (cabledMk y) = cabledMk (g (markEnd hfac i s x y)) := by
  refine ⟨Submodule.liftQ _ (cabledMk ∘ₗ g ∘ₗ markEnd hfac i s x) fun y hy => ?_, fun p => ?_,
    fun y => rfl⟩
  · have h₁ := (Submodule.Quotient.mk_eq_zero _).1 (span_le_comap_markEnd hfac i s hA hsad hx hy)
    have h₂ := (Submodule.Quotient.mk_eq_zero _).1 (hg.kept h₁)
    exact (Submodule.Quotient.mk_eq_zero _).2 (keptRelators_le_span hfac i' s' hx h₂)
  · rw [← map_sumPiece]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [← map_sumPiece]
    exact ⟨_, hg.degree p ⟨_, markEnd_sumPiece hfac x p ⟨y, hy, rfl⟩, rfl⟩, rfl⟩

include hA hsad in
/-- Transfers that are inverse on the images of the dots give inverse maps. -/
theorem map_map_of_transfer (hx : A.IsDot x) {Δ Δ' : ℤ × ℤ}
    {g : CableSum A T α →ₗ[F] CableSum A T β} (hg : IsTransfer hfac x i i' s s' Δ g)
    {g' : CableSum A T β →ₗ[F] CableSum A T α} (hg' : IsTransfer hfac x i' i s' s Δ' g')
    (hinv : ∀ y, g' (g (dotEnd i s x y)) = dotEnd i s x y) (y : CableSum A T α) :
    cabledMk (g' (markEnd hfac i' s' x (g (markEnd hfac i s x y)))) = cabledMk y := by
  obtain ⟨z, hz⟩ := markEnd_mem_range hfac i s x y
  obtain ⟨z', hz'⟩ := hg.range_dot z
  have hfix := keptMk_markEnd_dotEnd hfac i' s' x hsad
    (fun k a => A.strandDot_strandDot hA.hasUnlinkValues a x x) z'
  rw [hz', hz] at hfix
  have h₂ := (Submodule.Quotient.mk_eq_zero _).1 (hg'.kept ((Submodule.Quotient.eq _).1 hfix))
  have h₃ := keptRelators_le_span hfac i s hx h₂
  rw [map_sub] at h₃
  have h₄ : cabledMk (g' (markEnd hfac i' s' x (g (markEnd hfac i s x y)))) =
      cabledMk (g' (g (markEnd hfac i s x y))) := (Submodule.Quotient.eq _).2 h₃
  rw [h₄, ← hz, hinv, hz]
  exact mkQ_markEnd hfac i s hx y

include hA hsad in
/-- **Inverse transfers give isomorphic cabled homologies**, piece by piece. -/
theorem nonempty_gradedPiece_equiv_of_transfer (hx : A.IsDot x) {Δ : ℤ × ℤ}
    {g : CableSum A T α →ₗ[F] CableSum A T β} (hg : IsTransfer hfac x i i' s s' Δ g)
    {g' : CableSum A T β →ₗ[F] CableSum A T α} (hg' : IsTransfer hfac x i' i s' s (-Δ) g')
    (h₁ : ∀ y, g' (g (dotEnd i s x y)) = dotEnd i s x y)
    (h₂ : ∀ y, g (g' (dotEnd i' s' x y)) = dotEnd i' s' x y) (p : ℤ × ℤ) :
    Nonempty (↥(CabledHomology.gradedPiece A T α p) ≃ₗ[F]
      ↥(CabledHomology.gradedPiece A T β (p + Δ))) := by
  obtain ⟨Φ, hΦ, hΦy⟩ := exists_map_of_transfer hfac x hA hsad hx hg
  obtain ⟨Ψ, hΨ, hΨy⟩ := exists_map_of_transfer hfac x hA hsad hx hg'
  have e₁ : ∀ c, Ψ (Φ c) = c := fun c => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (Submodule.span F (cabledRelators A T α)) c
    exact (congrArg Ψ (hΦy y)).trans ((hΨy _).trans
      (map_map_of_transfer hfac x hA hsad hx hg hg' h₁ y))
  have e₂ : ∀ c, Φ (Ψ c) = c := fun c => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (Submodule.span F (cabledRelators A T β)) c
    exact (congrArg Φ (hΨy y)).trans ((hΦy _).trans
      (map_map_of_transfer hfac x hA hsad hx hg' hg h₂ y))
  refine ⟨{ toLinearMap := (Φ.comp (Submodule.subtype _)).codRestrict _ fun c => hΦ p ⟨_, c.2, rfl⟩
            invFun := fun c => ⟨Ψ c.1, by simpa using hΨ (p + Δ) ⟨_, c.2, rfl⟩⟩
            left_inv := fun c => Subtype.ext (e₁ c.1)
            right_inv := fun c => Subtype.ext (e₂ c.1) }⟩

end Lasagna

end
