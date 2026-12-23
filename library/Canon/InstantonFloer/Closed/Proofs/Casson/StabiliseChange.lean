/-
Changes of generators carried through stabilisations of word families.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Generators

/-!
# Changes of generators under stabilisation

An automorphism of a free group extends along an injection of the generators. A change of the
surface generators fixing the surface word, matched by a change of the handlebody generators,
gives such a pair after one more stabilisation, and the rotation of the pairs becomes a change
fixing the surface word after a conjugation.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_extendEquiv`
* `FarTopology.InstantonClosed.Casson.exists_rotationEquiv`
* `FarTopology.InstantonClosed.Casson.lift_stabiliseLeft_change`, `lift_stabiliseRight_change`
-/

noncomputable section

open Function Canon Canon.CassonHeegaard
open Canon.SurfaceWord (orientableWord)
open scoped commutatorElement

namespace FarTopology.InstantonClosed.Casson

variable {g : ℕ}

/-- An automorphism of a free group extends along an injection of the generators by fixing the
others. -/
theorem exists_extendEquiv {α β : Type*} {f : α → β} (hf : Injective f)
    (s : FreeGroup α ≃* FreeGroup α) :
    ∃ t : FreeGroup β ≃* FreeGroup β, (∀ x, t (FreeGroup.map f x) = FreeGroup.map f (s x)) ∧
      ∀ b, (∀ a, f a ≠ b) → t (FreeGroup.of b) = FreeGroup.of b := by
  classical
  let E : (FreeGroup α ≃* FreeGroup α) → FreeGroup β →* FreeGroup β := fun r =>
    FreeGroup.lift (extend f (fun a => FreeGroup.map f (r (FreeGroup.of a))) FreeGroup.of)
  have hold : ∀ r x, E r (FreeGroup.map f x) = FreeGroup.map f (r x) := fun r =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((E r).comp (FreeGroup.map f))
      ((FreeGroup.map f).comp r.toMonoidHom) fun a => by simp [E, hf.extend_apply])
  have hnew : ∀ r b, (∀ a, f a ≠ b) → E r (FreeGroup.of b) = FreeGroup.of b := fun r b hb => by
    simp [E, extend_apply' _ _ b fun ⟨a, ha⟩ => hb a ha]
  have hinv : ∀ r, (E r.symm).comp (E r) = MonoidHom.id (FreeGroup β) := fun r => by
    refine FreeGroup.ext_hom _ _ fun b => ?_
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [← FreeGroup.map.of (f := f), MonoidHom.comp_apply, hold, hold, r.symm_apply_apply]
      rfl
    · have hb' : ∀ a, f a ≠ b := fun a ha => hb ⟨a, ha⟩
      rw [MonoidHom.comp_apply, hnew r b hb', hnew r.symm b hb']
      rfl
  exact ⟨MonoidHom.toMulEquiv (E s) (E s.symm) (hinv s) (by simpa using hinv s.symm),
    hold s, hnew s⟩

/-- An extension of an automorphism fixing the surface word fixes that of the next genus. -/
theorem apply_orientableWord_succ {s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)}
    {t : FreeGroup (Fin (g + 1) × Fin 2) ≃* FreeGroup (Fin (g + 1) × Fin 2)}
    (ht : ∀ x, t (FreeGroup.map (Prod.map Fin.castSucc id) x) =
      FreeGroup.map (Prod.map Fin.castSucc id) (s x))
    (ht' : ∀ k : Fin 2, t (FreeGroup.of (Fin.last g, k)) = FreeGroup.of (Fin.last g, k))
    (hs : s (orientableWord g) = orientableWord g) :
    t (orientableWord (g + 1)) = orientableWord (g + 1) := by
  have h := ht (orientableWord g)
  rw [hs] at h
  rw [orientableWord_succ_last, map_mul, map_commutatorElement, ht', ht']
  exact congrArg (· * _) h

/-- The rotation of the pairs, conjugated by the first commutator, fixes the surface word. -/
theorem exists_rotationEquiv (g : ℕ) :
    ∃ (t : FreeGroup (Fin (g + 1) × Fin 2) ≃* FreeGroup (Fin (g + 1) × Fin 2))
      (C : FreeGroup (Fin (g + 1) × Fin 2)),
      t (orientableWord (g + 1)) = orientableWord (g + 1) ∧
      ∀ j, t (FreeGroup.of j) =
        C * FreeGroup.of (Prod.map (finRotate (g + 1)) id j) * C⁻¹ := by
  let C : FreeGroup (Fin (g + 1) × Fin 2) :=
    ⁅FreeGroup.of ((0 : Fin (g + 1)), (0 : Fin 2)), FreeGroup.of (0, 1)⁆
  let r := FreeGroup.freeGroupCongr ((finRotate (g + 1)).prodCongr (Equiv.refl (Fin 2)))
  refine ⟨r.trans (MulAut.conj C), C, ?_, fun j => by
    simp only [MulEquiv.trans_apply, MulAut.conj_apply, r]; rfl⟩
  have h : r (orientableWord (g + 1)) = C⁻¹ * orientableWord (g + 1) * C :=
    SurfaceWord.map_finRotate_orientableWord g
  rw [MulEquiv.trans_apply, h, MulAut.conj_apply]
  group

/-- A lift composed with the conjugated rotation is the rotated lift conjugated. -/
theorem lift_rotationEquiv {G : Type*} [Group G]
    {t : FreeGroup (Fin (g + 1) × Fin 2) ≃* FreeGroup (Fin (g + 1) × Fin 2)}
    {C : FreeGroup (Fin (g + 1) × Fin 2)}
    (ht : ∀ j, t (FreeGroup.of j) =
      C * FreeGroup.of (Prod.map (finRotate (g + 1)) id j) * C⁻¹)
    (w : Fin (g + 1) × Fin 2 → G) (x : FreeGroup (Fin (g + 1) × Fin 2)) :
    FreeGroup.lift w (t x) = FreeGroup.lift w C *
      FreeGroup.lift (w ∘ Prod.map (finRotate (g + 1)) id) x * (FreeGroup.lift w C)⁻¹ :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift w).comp t.toMonoidHom)
    ((MulAut.conj (FreeGroup.lift w C)).toMonoidHom.comp
      (FreeGroup.lift (w ∘ Prod.map (finRotate (g + 1)) id))) fun j => by simp [ht]) x

variable {w v : Fin g × Fin 2 → FreeGroup (Fin g)}
  {s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)}
  {t : FreeGroup (Fin (g + 1) × Fin 2) ≃* FreeGroup (Fin (g + 1) × Fin 2)}
  {κ : FreeGroup (Fin g) ≃* FreeGroup (Fin g)}

/-- A matched change of words of the first handlebody stays matched after a stabilisation. -/
theorem lift_stabiliseLeft_change
    (ht : ∀ x, t (FreeGroup.map (Prod.map Fin.castSucc id) x) =
      FreeGroup.map (Prod.map Fin.castSucc id) (s x))
    (ht' : ∀ k : Fin 2, t (FreeGroup.of (Fin.last g, k)) = FreeGroup.of (Fin.last g, k))
    (h : ∀ j, FreeGroup.lift w (s (FreeGroup.of j)) = κ (v j)) :
    ∃ κ' : FreeGroup (Fin (g + 1)) ≃* FreeGroup (Fin (g + 1)), ∀ j,
      FreeGroup.lift (stabiliseLeft w) (t (FreeGroup.of j)) = κ' (stabiliseLeft v j) := by
  obtain ⟨κ', hκ, hκ'⟩ := exists_extendEquiv (Fin.castSucc_injective g) κ
  have hlast := hκ' (Fin.last g) fun a => (Fin.castSucc_lt_last a).ne
  refine ⟨κ', fun ⟨i, k⟩ => ?_⟩
  cases i using Fin.lastCases with
  | last => fin_cases k <;> simp [ht', stabiliseLeft, hlast]
  | cast i =>
    rw [show FreeGroup.of (i.castSucc, k) = FreeGroup.map (Prod.map Fin.castSucc id)
      (FreeGroup.of (i, k)) from rfl, ht, stabiliseLeft, Fin.lastCases_castSucc, hκ, ← h]
    refine DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift (stabiliseLeft w)).comp
      (FreeGroup.map (Prod.map Fin.castSucc id)))
      ((FreeGroup.map Fin.castSucc).comp (FreeGroup.lift w)) fun j => ?_) _
    simp [stabiliseLeft]

/-- A matched change of words of the second handlebody stays matched after a stabilisation. -/
theorem lift_stabiliseRight_change
    (ht : ∀ x, t (FreeGroup.map (Prod.map Fin.castSucc id) x) =
      FreeGroup.map (Prod.map Fin.castSucc id) (s x))
    (ht' : ∀ k : Fin 2, t (FreeGroup.of (Fin.last g, k)) = FreeGroup.of (Fin.last g, k))
    (h : ∀ j, FreeGroup.lift w (s (FreeGroup.of j)) = κ (v j)) :
    ∃ κ' : FreeGroup (Fin (g + 1)) ≃* FreeGroup (Fin (g + 1)), ∀ j,
      FreeGroup.lift (stabiliseRight w) (t (FreeGroup.of j)) = κ' (stabiliseRight v j) := by
  obtain ⟨κ', hκ, hκ'⟩ := exists_extendEquiv (Fin.castSucc_injective g) κ
  have hlast := hκ' (Fin.last g) fun a => (Fin.castSucc_lt_last a).ne
  refine ⟨κ', fun ⟨i, k⟩ => ?_⟩
  cases i using Fin.lastCases with
  | last => fin_cases k <;> simp [ht', stabiliseRight, hlast]
  | cast i =>
    rw [show FreeGroup.of (i.castSucc, k) = FreeGroup.map (Prod.map Fin.castSucc id)
      (FreeGroup.of (i, k)) from rfl, ht, stabiliseRight, Fin.lastCases_castSucc, hκ, ← h]
    refine DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift (stabiliseRight w)).comp
      (FreeGroup.map (Prod.map Fin.castSucc id)))
      ((FreeGroup.map Fin.castSucc).comp (FreeGroup.lift w)) fun j => ?_) _
    simp [stabiliseRight]

end FarTopology.InstantonClosed.Casson
