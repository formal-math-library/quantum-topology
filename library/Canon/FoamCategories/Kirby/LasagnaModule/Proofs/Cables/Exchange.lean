/-
The action of permutations of like parallels on alternating cables.
-/
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CupTargets

/-!
# Permutations of parallels

The alternately directed parallels of a cable go to the cable with half of them in each direction.
A permutation of the parallels that keeps components and directions acts through the targets, the
same for every one; it composes, carries the maps of births to those at the new places and the
dots to those on the parallels it takes them to.

## Main definitions and results

* `FoamCat.KirbyColour.halves`, `FoamCat.KirbyColour.sortTarget`: the cable and the target.
* `FoamCat.KirbyColour.parallelPerm`: the action.
* `FoamCat.KirbyColour.parallelPerm_comp_birth`: it passes births.
* `FoamCat.KirbyColour.dot_comp_parallelPerm`: it carries dots.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna (copyRadius Strand cable)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j j' : ℕ} {k : (Fin n → ℕ) × (Fin n → ℕ)}

/-- The numbers of parallels of even and of odd number. -/
def halves (m : Fin n → ℕ) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun l => (m l + 1) / 2, fun l => m l / 2)

/-- A further pair adds one of each. -/
theorem halves_addPair (m : Fin n → ℕ) (i : Fin n) :
    halves (addPair m i) = Lasagna.addPair (halves m) i := by
  have h : ∀ l, addPair m i l = m l + if l = i then 2 else 0 := fun l => by
    simp [addPair, Pi.single_apply]
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;>
    simp only [halves, Lasagna.addPair, h, Pi.add_apply, Pi.single_apply] <;> split_ifs <;> omega

/-- The parallels of even number to the strands directed like the component, the others to those
directed against it, in their order. -/
def sortTarget (m : Fin n → ℕ) : Parallel m ≃ Strand (halves m) where
  toFun a := ⟨a.1, if h : (a.2 : ℕ) % 2 = 0
    then .inl ⟨a.2 / 2, show (a.2 : ℕ) / 2 < (m a.1 + 1) / 2 by omega⟩
    else .inr ⟨a.2 / 2, show (a.2 : ℕ) / 2 < m a.1 / 2 by omega⟩⟩
  invFun b := ⟨b.1, Sum.elim
    (fun x : Fin ((m b.1 + 1) / 2) => ⟨2 * x, by omega⟩)
    (fun x : Fin (m b.1 / 2) => ⟨2 * x + 1, by omega⟩) b.2⟩
  left_inv := by
    rintro ⟨l, x⟩
    refine parallel_ext rfl ?_
    dsimp only
    split_ifs with h
    · exact show 2 * ((x : ℕ) / 2) = x by omega
    · exact show 2 * ((x : ℕ) / 2) + 1 = x by omega
  right_inv := by
    rintro ⟨l, x | x⟩ <;> refine Sigma.ext rfl (heq_of_eq ?_) <;> dsimp only [Sum.elim_inl,
      Sum.elim_inr] <;> split_ifs with h
    · exact congrArg Sum.inl (Fin.ext (show 2 * (x : ℕ) / 2 = x by omega))
    · exact absurd (show (2 * (x : ℕ)) % 2 = 0 by omega) h
    · exact absurd h (show ¬ (2 * (x : ℕ) + 1) % 2 = 0 by omega)
    · refine congrArg Sum.inr (Fin.ext ?_)
      show (2 * (x : ℕ) + 1) / 2 = x
      omega

/-- It is a target. -/
theorem isTarget_sortTarget (m : Fin n → ℕ) : IsTarget (sortTarget m) := by
  intro a
  by_cases h : (a.2 : ℕ) % 2 = 0
  · refine ⟨rfl, ?_⟩
    simp only [sortTarget, Equiv.coe_fn_mk, Strand.direction, dif_pos h, Sum.elim_inl]
    exact (Even.neg_one_pow (Nat.even_iff.2 h)).symm
  · refine ⟨rfl, ?_⟩
    simp only [sortTarget, Equiv.coe_fn_mk, Strand.direction, dif_neg h, Sum.elim_inr]
    exact (Odd.neg_one_pow (Nat.odd_iff.2 (by omega))).symm

/-- A permutation of the parallels that keeps components and directions. -/
def IsParallelPerm (π : Equiv.Perm (Parallel m)) : Prop :=
  ∀ a, (π a).1 = a.1 ∧ parallelSign (π a).2 = parallelSign a.2

/-- Such a permutation before a target gives a target. -/
theorem IsParallelPerm.trans_target {π : Equiv.Perm (Parallel m)} (hπ : IsParallelPerm π)
    {g : Parallel m ≃ Strand k} (hg : IsTarget g) : IsTarget (π.trans g) := fun a =>
  ⟨(hg (π a)).1.trans (hπ a).1, (hg (π a)).2.trans (hπ a).2⟩

/-- Two such permutations compose. -/
theorem IsParallelPerm.mul {π ρ : Equiv.Perm (Parallel m)} (hπ : IsParallelPerm π)
    (hρ : IsParallelPerm ρ) : IsParallelPerm (π * ρ) := fun a =>
  ⟨(hπ (ρ a)).1.trans (hρ a).1, (hπ (ρ a)).2.trans (hρ a).2⟩

/-- The identity is one. -/
theorem isParallelPerm_one : IsParallelPerm (1 : Equiv.Perm (Parallel m)) := fun _ => ⟨rfl, rfl⟩

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {R : Type} [Field R] {A : Lasagna.Theory.{0} R 2}
  (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)

variable (T) in
/-- **The action of a permutation of like parallels.** -/
def parallelPerm {π : Equiv.Perm (Parallel m)} (hπ : IsParallelPerm π) :
    (⨁ d, A.space (framedCable T m) d) ≃ₗ[R] ⨁ d, A.space (framedCable T m) d :=
  (targetMap T hfac (hπ.trans_target (isTarget_sortTarget m))).trans
    (targetMap T hfac (isTarget_sortTarget m)).symm

/-- **It is the same through every target.** -/
theorem targetMap_parallelPerm {π : Equiv.Perm (Parallel m)} (hπ : IsParallelPerm π)
    (hk : k = halves m) {g : Parallel m ≃ Strand k} (hg : IsTarget g)
    (v : ⨁ d, A.space (framedCable T m) d) :
    targetMap T hfac hg (parallelPerm T hfac hπ v) =
      targetMap T hfac (hπ.trans_target hg) v := by
  subst hk
  set g₀ := sortTarget m
  obtain ⟨τ, hτ⟩ := Strand.exists_cablePerm (g₀.symm.trans g) fun a => by
    have h₀ := isTarget_sortTarget m (g₀.symm a)
    rw [g₀.apply_symm_apply] at h₀
    exact ⟨(hg _).1.trans h₀.1.symm, (hg _).2.trans h₀.2.symm⟩
  have h₁ : ∀ a, τ.onStrands (g₀ a) = g a := fun a => by simp [hτ]
  have e₁ := LinearMap.congr_fun (targetMap_trans hfac (isTarget_sortTarget m) hg τ h₁)
    (parallelPerm T hfac hπ v)
  have e₂ := LinearMap.congr_fun (targetMap_trans hfac
    (hπ.trans_target (isTarget_sortTarget m)) (hπ.trans_target hg) τ fun a => h₁ (π a)) v
  simp only [LinearEquiv.coe_coe, LinearMap.comp_apply] at e₁ e₂
  rw [e₁, e₂]
  simp [parallelPerm]

/-- **The action composes.** -/
theorem parallelPerm_mul {π ρ : Equiv.Perm (Parallel m)} (hπ : IsParallelPerm π)
    (hρ : IsParallelPerm ρ) (v : ⨁ d, A.space (framedCable T m) d) :
    parallelPerm T hfac (hπ.mul hρ) v = parallelPerm T hfac hπ (parallelPerm T hfac hρ v) := by
  refine (targetMap T hfac (isTarget_sortTarget m)).injective ?_
  rw [targetMap_parallelPerm hfac _ rfl, targetMap_parallelPerm hfac _ rfl,
    targetMap_parallelPerm hfac _ rfl]
  rfl

/-- The identity acts by the identity. -/
theorem parallelPerm_one (v : ⨁ d, A.space (framedCable T m) d) :
    parallelPerm T hfac (isParallelPerm_one (m := m)) v = v :=
  (targetMap T hfac (isTarget_sortTarget m)).injective (targetMap_parallelPerm hfac _ rfl _ v)

/-- **It passes births**, when it takes the one pair to the other and the old parallels like a
permutation of them. -/
theorem parallelPerm_comp_birth (hF : A.IgnoresSweptFields T.toSphere)
    (hU : HasUniqueGeneratorShells A T) (hj : j ≤ m i) (hj' : j' ≤ m i)
    {π : Equiv.Perm (Parallel (addPair m i))} (hπ : IsParallelPerm π)
    {π' : Equiv.Perm (Parallel m)} (hπ' : IsParallelPerm π')
    (h : ∀ c, π (pairEquiv hj c) = pairEquiv hj' (Sum.map π' id c))
    {S S' : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    {E E' : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i))}
    (hS : IsPairBirth T m i j S) (hE : E.IsShellOver S)
    (hS' : IsPairBirth T m i j' S') (hE' : E'.IsShellOver S')
    (v : ⨁ d, A.space (framedCable T m) d) :
    parallelPerm T hfac hπ (A.totalMap E v) = A.totalMap E' (parallelPerm T hfac hπ' v) := by
  set f := sortTarget m
  have hf : IsTarget f := isTarget_sortTarget m
  let g := (pairEquiv hj').symm.trans (pairTarget f i)
  have hg : IsExtendedTarget hj' f g := fun c => by simp [g]
  have hπg : IsExtendedTarget hj (π'.trans f) (π.trans g) := fun c => by
    rw [Equiv.trans_apply, h, hg]
    rcases c with a | b <;> rfl
  refine (targetMap T hfac (hg.isTarget hf)).injective ?_
  rw [targetMap_parallelPerm hfac hπ (halves_addPair m i).symm (hg.isTarget hf)]
  have e₁ := LinearMap.congr_fun
    (targetMap_comp_birth hfac hF hU (hπ'.trans_target hf) hπg hS hE) v
  have e₂ := LinearMap.congr_fun
    (targetMap_comp_birth hfac hF hU hf hg hS' hE') (parallelPerm T hfac hπ' v)
  simp only [LinearEquiv.coe_coe, LinearMap.comp_apply] at e₁ e₂
  rw [e₂, targetMap_parallelPerm hfac hπ' rfl hf, ← e₁]

/-- **It carries dots** to the parallels it takes them to, for maps that are the dots of the
strands at every target. -/
theorem dot_comp_parallelPerm {p : ℤ × ℤ} (x : A.space Lasagna.roundUnknot p)
    (D : Parallel m →
      (⨁ d, A.space (framedCable T m) d) →ₗ[R] ⨁ d, A.space (framedCable T m) d)
    (hD : ∀ {g : Parallel m ≃ Strand (halves m)} (hg : IsTarget g) a v,
      targetMap T hfac hg (D a v) = A.strandDot T.toSphere (g a) x (targetMap T hfac hg v))
    {π : Equiv.Perm (Parallel m)} (hπ : IsParallelPerm π) (a : Parallel m)
    (v : ⨁ d, A.space (framedCable T m) d) :
    D (π a) (parallelPerm T hfac hπ v) = parallelPerm T hfac hπ (D a v) := by
  refine (targetMap T hfac (isTarget_sortTarget m)).injective ?_
  rw [targetMap_parallelPerm hfac hπ rfl, hD, hD, targetMap_parallelPerm hfac hπ rfl]
  rfl

end FoamCat.KirbyColour

end
