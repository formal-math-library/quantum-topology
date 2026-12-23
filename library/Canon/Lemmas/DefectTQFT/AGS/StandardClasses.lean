import Canon.Lemmas.DefectTQFT.AGS.SeparatingTwist
import Canon.Lemmas.DefectTQFT.AGS.StabilizerGenerators
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.Surface.FiniteOrderSimple.BoundaryFree
import Canon.Lemmas.Surface.FiniteOrderSimple.RelatorSum
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Standard forms from adapted generators

If `2 g` elements generate the free group on the loops of the standard graph and the product of
their commutators is the word around the cilium, they are the images of the handles under a
product of handle twists, as a surjective endomorphism of the free group is an automorphism. So an
element that is, up to inversion, one factor of such a product of two blocks is the image of the
loop around the first handles, and one that is the first entry of a commutator is the image of the
loop of the first handle.

## Main results

* `DefectTQFT.AGS.exists_twistGroup_of_generators`
* `DefectTQFT.AGS.exists_standard_of_separating`
* `DefectTQFT.AGS.exists_standard_of_nonseparating`
-/

open Surface Function
open scoped commutatorElement

namespace DefectTQFT.AGS

variable {g : ℕ}

/-- The commutator basis of the standard graph: the loops `a i` and `(b i)⁻¹`. -/
def commutatorBasis (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin (2 * g)) :=
  FreeGroup.lift (Sum.elim (fun i => handleA i) fun i => (handleB i)⁻¹)

theorem commutatorBasis_surfaceRelator (g : ℕ) :
    commutatorBasis g (surfaceRelator g) = boundaryWord g := by
  simp only [surfaceRelator, boundaryWord_eq_prod, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp [commutatorBasis]

/-- A generating family of `2 g` elements is the image of the commutator basis under an
automorphism. -/
theorem exists_mulAut_of_generators
    (V : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin (2 * g))) (hV : Surjective V) :
    ∃ σ : MulAut (FreeGroup (Fin (2 * g))), ∀ v, σ (commutatorBasis g v) = V v := by
  let f : FreeGroup (Fin (2 * g)) →* FreeGroup (Fin (2 * g)) :=
    handleHom fun i => (V (.of (.inl i)), (V (.of (.inr i)))⁻¹)
  have hf : ∀ v, f (commutatorBasis g v) = V v := DFunLike.congr_fun (show
      f.comp (commutatorBasis g) = V from FreeGroup.ext_hom _ _ fun x => by
    obtain i | i := x
    · simp [f, commutatorBasis, (handleHom_apply _ i).1]
    · simp [f, commutatorBasis, (handleHom_apply _ i).2])
  have hsurj : Surjective f := fun z => by
    obtain ⟨v, rfl⟩ := hV z
    exact ⟨_, hf v⟩
  exact ⟨MulEquiv.ofBijective f ⟨FreeGroup.injective_of_surjective_endomorphism hsurj, hsurj⟩, hf⟩

/-- Generators with the relation of the standard graph come from a product of handle twists. -/
theorem exists_twistGroup_of_generators
    (V : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin (2 * g))) (hV : Surjective V)
    (hR : V (surfaceRelator g) = boundaryWord g) :
    ∃ σ ∈ twistGroup g, ∀ v, σ (commutatorBasis g v) = V v := by
  obtain ⟨σ, hσ⟩ := exists_mulAut_of_generators V hV
  refine ⟨σ, twistGroup_eq g σ ?_, hσ⟩
  rw [← commutatorBasis_surfaceRelator, hσ, hR, commutatorBasis_surfaceRelator]

section blocks

variable {G : Type*} [Group G] {m k : ℕ} (X : FreeGroup (Fin m ⊕ Fin m) →* G)
  (Y : FreeGroup (Fin k ⊕ Fin k) →* G)

/-- Two blocks of generators as one. -/
def joinBlocks : FreeGroup (Fin (m + k) ⊕ Fin (m + k)) →* G :=
  FreeGroup.lift (Sum.elim
    (Fin.addCases (fun i => X (.of (.inl i))) fun i => Y (.of (.inl i)))
    (Fin.addCases (fun i => X (.of (.inr i))) fun i => Y (.of (.inr i))))

theorem joinBlocks_left (u : FreeGroup (Fin m ⊕ Fin m)) :
    joinBlocks X Y (FreeGroup.map (Sum.map (Fin.castAdd k) (Fin.castAdd k)) u) = X u :=
  DFunLike.congr_fun (show (joinBlocks X Y).comp _ = X from
    FreeGroup.ext_hom _ _ fun x => by obtain i | i := x <;> simp [joinBlocks]) u

theorem joinBlocks_right (u : FreeGroup (Fin k ⊕ Fin k)) :
    joinBlocks X Y (FreeGroup.map (Sum.map (Fin.natAdd m) (Fin.natAdd m)) u) = Y u :=
  DFunLike.congr_fun (show (joinBlocks X Y).comp _ = Y from
    FreeGroup.ext_hom _ _ fun x => by obtain i | i := x <;> simp [joinBlocks]) u

theorem joinBlocks_surfaceRelator :
    joinBlocks X Y (surfaceRelator (m + k)) = X (surfaceRelator m) * Y (surfaceRelator k) := by
  rw [FiniteOrderSimple.surfaceRelator_add, map_mul, joinBlocks_left, joinBlocks_right]

theorem surjective_joinBlocks (h : X.range ⊔ Y.range = ⊤) : Surjective (joinBlocks X Y) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← h]
  exact sup_le (by rintro _ ⟨u, rfl⟩; exact ⟨_, joinBlocks_left X Y u⟩)
    (by rintro _ ⟨u, rfl⟩; exact ⟨_, joinBlocks_right X Y u⟩)

/-- A block whose relator goes to `x` or `x⁻¹` can be made to send it to `x`. -/
theorem exists_block_eq {x : G} (hx : X (surfaceRelator m) = x ∨ X (surfaceRelator m) = x⁻¹) :
    ∃ X' : FreeGroup (Fin m ⊕ Fin m) →* G,
      X'.range = X.range ∧ X' (surfaceRelator m) = x := by
  rcases hx with h | h
  · exact ⟨X, rfl, h⟩
  · obtain ⟨e, he⟩ := FiniteOrderSimple.exists_mulEquiv_map_surfaceRelator_inv m
    refine ⟨X.comp e.toMonoidHom, ?_, by simp [he, h]⟩
    rw [MonoidHom.range_comp, (MonoidHom.range_eq_top (f := e.toMonoidHom)).2 e.surjective,
      ← MonoidHom.range_eq_map]

/-- A block conjugated by an element of a subgroup gives the same join. -/
theorem range_conj_sup (K : Subgroup G) {c : G} (hc : c ∈ K) :
    ((MulAut.conj c).toMonoidHom.comp Y).range ⊔ K = Y.range ⊔ K := by
  have key : ∀ (Z : FreeGroup (Fin k ⊕ Fin k) →* G) (d : G), d ∈ K →
      ((MulAut.conj d).toMonoidHom.comp Z).range ≤ Z.range ⊔ K := by
    rintro Z d hd _ ⟨u, rfl⟩
    exact mul_mem (mul_mem (Subgroup.mem_sup_right hd) (Subgroup.mem_sup_left ⟨u, rfl⟩))
      (inv_mem (Subgroup.mem_sup_right hd))
  refine le_antisymm (sup_le (key Y c hc) le_sup_right) (sup_le ?_ le_sup_right)
  have h := key ((MulAut.conj c).toMonoidHom.comp Y) c⁻¹ (inv_mem hc)
  rwa [show (MulAut.conj c⁻¹).toMonoidHom.comp ((MulAut.conj c).toMonoidHom.comp Y) = Y from
    MonoidHom.ext fun u => by simp [mul_assoc]] at h

end blocks

theorem commutatorBasis_left {m k : ℕ} (v : FreeGroup (Fin m ⊕ Fin m)) :
    commutatorBasis (m + k) (FreeGroup.map (Sum.map (Fin.castAdd k) (Fin.castAdd k)) v) =
      handleInclusion (Nat.le_add_right m k) (commutatorBasis m v) :=
  DFunLike.congr_fun (show (commutatorBasis (m + k)).comp _ =
      (handleInclusion (Nat.le_add_right m k)).comp (commutatorBasis m) from
        FreeGroup.ext_hom _ _ fun x => by
    obtain i | i := x
    · simp [commutatorBasis, (handleInclusion_handle (Nat.le_add_right m k) i).1]; rfl
    · simp [commutatorBasis, (handleInclusion_handle (Nat.le_add_right m k) i).2]; rfl) v

/-- An element that is one of two blocks is the image of the loop around the first handles. -/
theorem exists_standard_of_separating {m k : ℕ} (hmk : m + k = g)
    (X : FreeGroup (Fin m ⊕ Fin m) →* FreeGroup (Fin (2 * g)))
    (Y : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin (2 * g)))
    (hgen : X.range ⊔ Y.range = ⊤) {w x y : FreeGroup (Fin (2 * g))}
    (hw : w = x ∨ w = x⁻¹) (hx : X (surfaceRelator m) = x ∨ X (surfaceRelator m) = x⁻¹)
    (hy : Y (surfaceRelator k) = y ∨ Y (surfaceRelator k) = y⁻¹)
    (hR : boundaryWord g = x * y ∨ boundaryWord g = y * x ∨
      (boundaryWord g)⁻¹ = x * y ∨ (boundaryWord g)⁻¹ = y * x) :
    ∃ σ ∈ twistGroup g, ∃ (m' : ℕ) (h : m' ≤ g),
      w = σ (initialBoundary h) ∨ w = (σ (initialBoundary h))⁻¹ := by
  subst hmk
  -- both signs at choice, the block of `x` first
  obtain ⟨x', hx', y', hy', hR'⟩ : ∃ x', (x' = x ∨ x' = x⁻¹) ∧ ∃ y',
      (y' = y ∨ y' = y⁻¹) ∧ (boundaryWord (m + k) = x' * y' ∨ boundaryWord (m + k) = y' * x') := by
    rcases hR with h | h | h | h
    · exact ⟨x, .inl rfl, y, .inl rfl, .inl h⟩
    · exact ⟨x, .inl rfl, y, .inl rfl, .inr h⟩
    · exact ⟨x⁻¹, .inr rfl, y⁻¹, .inr rfl, .inr (by rw [← mul_inv_rev, ← h, inv_inv])⟩
    · exact ⟨x⁻¹, .inr rfl, y⁻¹, .inr rfl, .inl (by rw [← mul_inv_rev, ← h, inv_inv])⟩
  obtain ⟨X', hX'r, hX'⟩ := exists_block_eq X (x := x')
    (by rcases hx' with rfl | rfl <;> simpa [or_comm] using hx)
  obtain ⟨Y', hY'r, hY'⟩ := exists_block_eq Y (x := y')
    (by rcases hy' with rfl | rfl <;> simpa [or_comm] using hy)
  obtain ⟨Y'', hgen'', hR''⟩ : ∃ Y'' : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin (2 * (m + k))),
      X'.range ⊔ Y''.range = ⊤ ∧ boundaryWord (m + k) = x' * Y'' (surfaceRelator k) := by
    rcases hR' with h | h
    · exact ⟨Y', by rw [hX'r, hY'r, hgen], by rw [hY', h]⟩
    · refine ⟨(MulAut.conj x'⁻¹).toMonoidHom.comp Y', ?_, by simp [hY', h, mul_assoc]⟩
      rw [sup_comm, range_conj_sup Y' X'.range (inv_mem ⟨_, hX'⟩), sup_comm, hX'r, hY'r, hgen]
  obtain ⟨σ, hσ, hσV⟩ := exists_twistGroup_of_generators _ (surjective_joinBlocks X' Y'' hgen'')
    (by rw [joinBlocks_surfaceRelator, hX', hR''])
  refine ⟨σ, hσ, m, Nat.le_add_right m k, ?_⟩
  have h : σ (initialBoundary (Nat.le_add_right m k)) = x' := by
    rw [initialBoundary, ← commutatorBasis_surfaceRelator, ← commutatorBasis_left, hσV,
      joinBlocks_left, hX']
  rw [h]
  rcases hx' with rfl | rfl <;> simpa [or_comm] using hw

/-- An element that is the first entry of a commutator beside a block is the image of the loop of
the first handle. -/
theorem exists_standard_of_nonseparating {k : ℕ} (hk : k + 1 = g)
    (Y : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin (2 * g)))
    {w x x' z t : FreeGroup (Fin (2 * g))} (hgen : Y.range ⊔ Subgroup.closure {x, t} = ⊤)
    (hw : w = x ∨ w = x⁻¹) (hz : Y (surfaceRelator k) = z ∨ Y (surfaceRelator k) = z⁻¹)
    (hx' : x' = x ∨ x' = x⁻¹)
    (hR : boundaryWord g = z * (x * t * x' * t⁻¹) ∨
      (boundaryWord g)⁻¹ = z * (x * t * x' * t⁻¹)) :
    ∃ σ ∈ twistGroup g, ∃ i : Fin g, (i : ℕ) = 0 ∧
      (w = σ (handleA i) ∨ w = (σ (handleA i))⁻¹) := by
  obtain rfl : g = 1 + k := by omega
  obtain ⟨Y₀, hY₀r, hY₀⟩ := exists_block_eq Y hz
  rw [← hY₀r] at hgen
  subst hY₀
  let P : ∀ u v : FreeGroup (Fin (2 * (1 + k))),
      FreeGroup (Fin 1 ⊕ Fin 1) →* FreeGroup (Fin (2 * (1 + k))) := fun u v =>
    FreeGroup.lift (Sum.elim (fun _ => u) fun _ => v)
  have hPr : ∀ u v, (P u v).range = Subgroup.closure {u, v} := fun u v => by
    rw [FreeGroup.range_lift_eq_closure, Set.Sum.elim_range, Set.range_const, Set.range_const,
      Set.union_singleton, Set.pair_comm]
  have hPrel : ∀ u v, P u v (surfaceRelator 1) = ⁅u, v⁆ := fun u v => by
    simp [P, surfaceRelator, commutatorElement_def]
  -- the exponent of `x` in the commutator
  obtain rfl : x' = x⁻¹ := by
    refine hx'.resolve_left fun e => ?_
    rw [e] at hR
    have hsurj : Surjective (joinBlocks (P x t) Y₀) :=
      surjective_joinBlocks _ _ (by rw [hPr, sup_comm, hgen])
    obtain ⟨E, hE⟩ := exists_mulAut_of_generators _ hsurj
    let d : FreeGroup (Fin (2 * (1 + k))) →* Multiplicative ℤ :=
      FreeGroup.lift fun i => if (i : ℕ) = 0 then Multiplicative.ofAdd 1 else 1
    let D : FreeGroup (Fin (2 * (1 + k))) →* Multiplicative ℤ := d.comp E.symm.toMonoidHom
    have hone : ∀ (n : ℕ) (φ : FreeGroup (Fin n ⊕ Fin n) →* Multiplicative ℤ),
        φ (surfaceRelator n) = 1 := fun n φ => by
      rw [surfaceRelator, map_list_prod, List.map_ofFn]
      refine List.prod_eq_one fun u hu => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
      simp
    have hz1 : D (Y₀ (surfaceRelator k)) = 1 := hone k (D.comp Y₀)
    have hR1 : D (boundaryWord (1 + k)) = 1 := by
      rw [← commutatorBasis_surfaceRelator]
      exact hone _ (D.comp (commutatorBasis _))
    have hx1 : D x = Multiplicative.ofAdd 1 := by
      have h1 := hE (FreeGroup.map (Sum.map (Fin.castAdd k) (Fin.castAdd k))
        (FreeGroup.of (Sum.inl 0)))
      rw [joinBlocks_left] at h1
      have h2 : E.symm x = handleA (Fin.castAdd k 0) := by
        rw [MulEquiv.symm_apply_eq]
        simpa [P, commutatorBasis] using h1.symm
      simp [D, h2, d]
    rcases hR with h | h <;>
    · have h1 := congrArg D h
      simp only [map_mul, map_inv, hR1, hz1, hx1, one_mul, inv_one] at h1
      rw [mul_comm (Multiplicative.ofAdd (1 : ℤ)) (D t), mul_assoc (D t), mul_comm (D t),
        mul_inv_cancel_right, ← ofAdd_add] at h1
      simpa using congrArg Multiplicative.toAdd h1
  rw [← commutatorElement_def] at hR
  -- the handle of `x` first
  suffices key : ∀ (Y' : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin (2 * (1 + k))))
      (u v : FreeGroup (Fin (2 * (1 + k)))), (w = u ∨ w = u⁻¹) →
      Y'.range ⊔ Subgroup.closure {u, v} = ⊤ →
      boundaryWord (1 + k) = ⁅u, v⁆ * Y' (surfaceRelator k) →
      ∃ σ ∈ twistGroup (1 + k), ∃ i : Fin (1 + k), (i : ℕ) = 0 ∧
        (w = σ (handleA i) ∨ w = (σ (handleA i))⁻¹) by
    have hm : ⁅x, t⁆ ∈ Subgroup.closure ({x, t} : Set (FreeGroup (Fin (2 * (1 + k))))) := by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) (inv_mem (Subgroup.subset_closure (by simp))))
        (inv_mem (Subgroup.subset_closure (by simp)))
    rcases hR with h | h
    · refine key ((MulAut.conj ⁅x, t⁆⁻¹).toMonoidHom.comp Y₀) x t hw ?_ ?_
      · rw [range_conj_sup Y₀ _ (inv_mem hm), hgen]
      · rw [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
        group
    · obtain ⟨Y₁, hY₁r, hY₁⟩ := exists_block_eq Y₀ (x := (Y₀ (surfaceRelator k))⁻¹)
        (.inr (inv_inv _).symm)
      refine key Y₁ x⁻¹ (x * t) (by rw [inv_inv]; exact hw.symm) ?_ ?_
      · have hcl : Subgroup.closure ({x⁻¹, x * t} : Set (FreeGroup (Fin (2 * (1 + k))))) =
            Subgroup.closure {x, t} := by
          refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
          · rintro _ (rfl | rfl)
            · exact inv_mem (Subgroup.subset_closure (by simp))
            · exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
          · have hx₁ : x ∈ Subgroup.closure ({x⁻¹, x * t} : Set _) := by
              simpa using inv_mem (Subgroup.subset_closure (Set.mem_insert x⁻¹ {x * t}))
            rintro u (hu | hu) <;> rw [hu]
            · exact hx₁
            · simpa using mul_mem (inv_mem hx₁)
                (Subgroup.subset_closure (Set.mem_insert_of_mem x⁻¹ (Set.mem_singleton (x * t))))
        rw [hcl, hY₁r, hgen]
      · rw [hY₁, ← inv_inv (boundaryWord (1 + k)), h]
        simp only [commutatorElement_def]
        group
  intro Y' u v hwu hg hR'
  obtain ⟨σ, hσ, hσV⟩ := exists_twistGroup_of_generators _
    (surjective_joinBlocks (P u v) Y' (by rw [hPr, sup_comm, hg]))
    (by rw [joinBlocks_surfaceRelator, hPrel, hR'])
  refine ⟨σ, hσ, Fin.castAdd k 0, rfl, ?_⟩
  have h : σ (handleA (Fin.castAdd k 0)) = u := by
    have h1 := hσV (FreeGroup.map (Sum.map (Fin.castAdd k) (Fin.castAdd k))
      (FreeGroup.of (Sum.inl 0)))
    rw [joinBlocks_left] at h1
    simpa [P, commutatorBasis] using h1
  rwa [h]

end DefectTQFT.AGS
