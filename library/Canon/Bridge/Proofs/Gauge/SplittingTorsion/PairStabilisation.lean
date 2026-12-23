/-
The torsion of a pair of representations and stabilised words.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.FoxRenaming
import Canon.Lemmas.Gauge.SplittingTorsion.PairInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Generators

/-!
# The torsion of stabilised words

After a stabilisation the complex of two representations is the sum of the old one and of an
isomorphism between the cochains of the two new surface generators and of the two new free
generators, so the torsion is the old one.

* `Gauge.SplittingTorsion.pairTorsion_stabilise`.
-/

open Matrix
open scoped commutatorElement
open Canon.CassonHeegaard (stabiliseLeft stabiliseRight)
open Canon.SurfaceWord (orientableWord)

noncomputable section

namespace Gauge.SplittingTorsion

variable {g : ℕ} {n : Type} [Fintype n] [DecidableEq n]

/-- The cochains of degree one after a stabilisation: the old ones and the two new generators. -/
def oneCellsSum : ((Fin g × n) ⊕ (Fin g × n)) ⊕ (n ⊕ n) →
    (Fin (g + 1) × n) ⊕ (Fin (g + 1) × n) :=
  Sum.elim (Sum.map (Prod.map Fin.castSucc id) (Prod.map Fin.castSucc id))
    (Sum.map (Prod.mk (Fin.last g)) (Prod.mk (Fin.last g)))

/-- The cochains of degree two after a stabilisation: the old ones and the two new pairs. -/
def twoCellsSum : ((Fin g × Fin 2) × n) ⊕ (n ⊕ n) → (Fin (g + 1) × Fin 2) × n :=
  Sum.elim (Prod.map (Prod.map Fin.castSucc id) id)
    (Sum.elim (Prod.mk (Fin.last g, 0)) (Prod.mk (Fin.last g, 1)))

omit [Fintype n] [DecidableEq n] in
theorem bijective_oneCellsSum : Function.Bijective (oneCellsSum (g := g) (n := n)) := by
  refine ⟨?_, ?_⟩
  · rintro ((⟨i, a⟩ | ⟨i, a⟩) | (a | a)) ((⟨j, b⟩ | ⟨j, b⟩) | (b | b)) h <;>
      simp_all [oneCellsSum, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  · rintro (⟨i, a⟩ | ⟨i, a⟩) <;> induction i using Fin.lastCases with
      | last => first | exact ⟨.inr (.inl a), rfl⟩ | exact ⟨.inr (.inr a), rfl⟩
      | cast i => first | exact ⟨.inl (.inl (i, a)), rfl⟩ | exact ⟨.inl (.inr (i, a)), rfl⟩

omit [Fintype n] [DecidableEq n] in
theorem bijective_twoCellsSum : Function.Bijective (twoCellsSum (g := g) (n := n)) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨⟨i, e⟩, a⟩ | (a | a)) (⟨⟨j, f⟩, b⟩ | (b | b)) h <;>
      simp_all [twoCellsSum, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  · rintro ⟨⟨i, e⟩, a⟩
    induction i using Fin.lastCases with
    | last =>
      fin_cases e
      exacts [⟨.inr (.inl a), rfl⟩, ⟨.inr (.inr a), rfl⟩]
    | cast i => exact ⟨.inl ((i, e), a), rfl⟩

/-- The commutator of two generators with trivial values has no derivatives. -/
theorem fox_commutator_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : FreeGroup ι →* Matrix n n ℝ) {a b : ι} (ha : ρ (.of a) = 1) (hb : ρ (.of b) = 1) :
    fox ρ ⁅FreeGroup.of a, FreeGroup.of b⁆ = 0 := by
  have hi : ∀ {c : ι}, ρ (.of c) = 1 → ρ (FreeGroup.of c)⁻¹ = 1 := fun {c} hc => by
    rw [← Matrix.mul_one (ρ (FreeGroup.of c)⁻¹), ← hc, ← _root_.map_mul, inv_mul_cancel,
      _root_.map_one, hc]
  simp only [commutatorElement_def, fox_mul, fox_inv, _root_.map_mul, ha, hb, hi ha, hi hb,
    Matrix.one_mul]
  abel

/-- **Stabilised words** have the torsion of the words, for representations that extend the old
ones and are trivial on the new generators. -/
theorem pairTorsion_stabilise {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
    {u v : FreeGroup (Fin g) →* Matrix n n ℝ} {u' v' : FreeGroup (Fin (g + 1)) →* Matrix n n ℝ}
    (hRU : FreeGroup.lift wU (orientableWord g) = 1)
    (hRV : FreeGroup.lift wV (orientableWord g) = 1)
    (hagree : u.comp (FreeGroup.lift wU) = v.comp (FreeGroup.lift wV))
    (hu : u'.comp (FreeGroup.map Fin.castSucc) = u) (hv : v'.comp (FreeGroup.map Fin.castSucc) = v)
    (hul : u' (FreeGroup.of (Fin.last g)) = 1) (hvl : v' (FreeGroup.of (Fin.last g)) = 1) :
    pairTorsion (orientableWord (g + 1)) (stabiliseLeft wU) (stabiliseRight wV) u' v' =
      pairTorsion (orientableWord g) wU wV u v := by
  obtain ⟨h₁, h₂⟩ := pairTorsion_complex hRU hRV hagree
  set pair : Fin g × Fin 2 → Fin (g + 1) × Fin 2 := Prod.map Fin.castSucc id with hpair
  have hmap : ∀ w : Fin g × Fin 2 → FreeGroup (Fin g),
      (FreeGroup.lift (stabiliseLeft w)).comp (FreeGroup.map pair) =
          (FreeGroup.map Fin.castSucc).comp (FreeGroup.lift w) ∧
        (FreeGroup.lift (stabiliseRight w)).comp (FreeGroup.map pair) =
          (FreeGroup.map Fin.castSucc).comp (FreeGroup.lift w) := fun w =>
    ⟨FreeGroup.ext_hom _ _ fun j => by simp [pair, stabiliseLeft],
      FreeGroup.ext_hom _ _ fun j => by simp [pair, stabiliseRight]⟩
  have hR : orientableWord (g + 1) = FreeGroup.map pair (orientableWord g) *
      ⁅FreeGroup.of (Fin.last g, (0 : Fin 2)), FreeGroup.of (Fin.last g, 1)⁆ :=
    Canon.CassonHeegaard.orientableWord_succ_last g
  have hagree' : u'.comp (FreeGroup.lift (stabiliseLeft wU)) =
      v'.comp (FreeGroup.lift (stabiliseRight wV)) := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    obtain ⟨i, e⟩ := j
    induction i using Fin.lastCases with
    | last => fin_cases e <;> simp [stabiliseLeft, stabiliseRight, hul, hvl]
    | cast i =>
      have := DFunLike.congr_fun hagree (FreeGroup.of (i, e))
      simpa [stabiliseLeft, stabiliseRight, ← hu, ← hv] using this
  have hRU' : FreeGroup.lift (stabiliseLeft wU) (orientableWord (g + 1)) = 1 := by
    rw [hR, _root_.map_mul, ← MonoidHom.comp_apply _ (FreeGroup.map pair), (hmap wU).1,
      MonoidHom.comp_apply, hRU, _root_.map_one, _root_.one_mul]
    simp [stabiliseLeft]
  have hRV' : FreeGroup.lift (stabiliseRight wV) (orientableWord (g + 1)) = 1 := by
    rw [hR, _root_.map_mul, ← MonoidHom.comp_apply _ (FreeGroup.map pair), (hmap wV).2,
      MonoidHom.comp_apply, hRV, _root_.map_one, _root_.one_mul]
    simp [stabiliseRight]
  obtain ⟨h₁', h₂'⟩ := pairTorsion_complex hRU' hRV' hagree'
  set σ := u'.comp (FreeGroup.lift (stabiliseLeft wU)) with hσ
  have hσs : σ.comp (FreeGroup.map pair) = u.comp (FreeGroup.lift wU) := by
    rw [hσ, MonoidHom.comp_assoc, (hmap wU).1, ← MonoidHom.comp_assoc, hu]
  have hσl : ∀ e : Fin 2, σ (FreeGroup.of (Fin.last g, e)) = 1 := fun e => by
    fin_cases e <;> simp [hσ, stabiliseLeft, hul]
  have hfoxR : fox σ (orientableWord (g + 1)) = fox σ (FreeGroup.map pair (orientableWord g)) := by
    rw [hR, fox_mul, fox_commutator_eq_zero σ (hσl 0) (hσl 1), Matrix.mul_zero, add_zero]
  let Y := Equiv.ofBijective _ (bijective_oneCellsSum (g := g) (n := n))
  let X := Equiv.ofBijective _ (bijective_twoCellsSum (g := g) (n := n))
  rw [pairTorsion, ← fourTermTorsion_submatrix (Equiv.refl n) Y X (Equiv.refl n) h₁' h₂']
  set e : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 0 0 (-1) with he
  have hcs : ∀ i : Fin g, Fin.last g ≠ i.castSucc := fun i => (Fin.castSucc_ne_last i).symm
  have hinj : Function.Injective (Fin.castSucc : Fin g → Fin (g + 1)) := Fin.castSucc_injective g
  have hd₀ : (fromRows (foxColumn u') (foxColumn v')).submatrix Y (Equiv.refl n) =
      fromRows (fromRows (foxColumn u) (foxColumn v)) 0 := by
    ext ((⟨i, a⟩ | ⟨i, a⟩) | (a | a)) b <;>
      simp [Y, oneCellsSum, foxColumn, ← hu, ← hv, hul, hvl]
  have hd₁ : (fromCols (foxJacobian u' (stabiliseLeft wU))
      (-foxJacobian v' (stabiliseRight wV))).submatrix X Y =
      fromBlocks (fromCols (foxJacobian u wU) (-foxJacobian v wV)) 0 0 e := by
    ext (⟨⟨i, k⟩, a⟩ | (a | a)) ((⟨j, b⟩ | ⟨j, b⟩) | (b | b)) <;>
      simp [X, Y, he, twoCellsSum, oneCellsSum, foxJacobian, stabiliseLeft, stabiliseRight,
        fox_map_apply_of_injective hu hinj, fox_map_apply_of_injective hv hinj,
        fox_map_apply_eq_zero hu Fin.castSucc_ne_last,
        fox_map_apply_eq_zero hv Fin.castSucc_ne_last, Matrix.one_apply, eq_comm]
  have hp : Function.Injective pair := hinj.prodMap Function.injective_id
  have hd₂ : (fox σ (orientableWord (g + 1))).submatrix (Equiv.refl n) X =
      fromCols (fox (u.comp (FreeGroup.lift wU)) (orientableWord g)) 0 := by
    rw [hfoxR]
    ext a (⟨j, b⟩ | (b | b))
    · exact fox_map_apply_of_injective hσs hp _ a j b
    · exact fox_map_apply_eq_zero hσs (fun i h => hcs i.1 (congrArg Prod.fst h).symm) _ a b
    · exact fox_map_apply_eq_zero hσs (fun i h => hcs i.1 (congrArg Prod.fst h).symm) _ a b
  rw [hd₀, hd₁, hd₂]
  refine (fourTermTorsion_cancel_one (e := e) ?_ ?_ ?_).symm.trans ?_
  · rw [he, det_fromBlocks_zero₂₁, det_one, det_neg, det_one, mul_one, _root_.one_mul, ← pow_mul,
      mul_comm, pow_mul, neg_one_sq, one_pow]
  · rw [fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      add_zero, h₁, fromRows_zero]
  · rw [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      add_zero, h₂, fromCols_zero]
  · rw [Matrix.zero_mul, Matrix.zero_mul, sub_zero, pairTorsion]

end Gauge.SplittingTorsion
