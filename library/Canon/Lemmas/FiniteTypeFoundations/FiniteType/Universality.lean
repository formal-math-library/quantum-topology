/-
Universality of the LMO invariant from the decomposition of surgeries and the map of diagrams.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YFiltration
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorAssembly
import Canon.FiniteTypeFoundations.Cobordism.Category

/-!
# Universality of the LMO invariant

When the surgeries along `k` disjoint Y-graphs of a member of a Y-equivalence class are read as
composites of one cobordism with `k` juxtaposed copies of a pair of cobordisms whose values agree
in internal degree zero, the values carry the Y-filtration to the filtration by internal degree.
With a map of diagrams onto every graded quotient which the values undo, they give the universal
invariant of finite type.

## Main definitions

* `FiniteTypeFoundations.idTensorPair`, `idTensorPairValue`: the juxtaposed pairs and values.
* `FiniteTypeFoundations.SurgeriesFactor`: surgeries along disjoint Y-graphs are such composites.

## Main results

* `FiniteTypeFoundations.zMap_mem_iFilter`: values carry the Y-filtration to the i-filtration.
* `FiniteTypeFoundations.isDegreeLE_iff_of_inputs`: universality.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord

variable {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- `id ⊗ X₁ ⊗ ⋯ ⊗ X_k`, the `j`-th factor `Y` for `j ∈ p` and `E` otherwise. -/
def idTensorPair (E Y : LagrangianClass 3 0) (f : ℕ) :
    ∀ k, Finset (Fin k) → LagrangianClass (f + 3 * k) f
  | 0, _ => LagrangianClass.mk (Cobordism.identity f) (Cobordism.isLagrangian_identity f)
  | k + 1, p => LagrangianClass.tensor
      (idTensorPair E Y f k (Finset.univ.filter fun i => i.castSucc ∈ p))
      (if Fin.last k ∈ p then Y else E)

/-- The values of the juxtaposed pairs. -/
def idTensorPairValue (zE zY : TsA ℚ 3 0) (f : ℕ) :
    ∀ k, Finset (Fin k) → TsA ℚ (f + 3 * k) f
  | 0, _ => TsA.id ℚ f
  | k + 1, p => TsA.tensor
      (idTensorPairValue zE zY f k (Finset.univ.filter fun i => i.castSucc ∈ p))
      (if Fin.last k ∈ p then zY else zE)

/-- The word of three letters at the top of a pair. -/
abbrev tripleWord : NonAssocWord Unit :=
  NonAssocWord.of () * NonAssocWord.of () * NonAssocWord.of ()

/-- The top word of the juxtaposed pairs over the word `v`. -/
def pairsWord (v : NonAssocWord Unit) : ℕ → NonAssocWord Unit
  | 0 => v
  | k + 1 => pairsWord v k * tripleWord

theorem length_pairsWord {v : NonAssocWord Unit} (hv : v.length = f) :
    ∀ k, (pairsWord v k).length = f + 3 * k
  | 0 => hv
  | k + 1 => by
    rw [pairsWord, NonAssocWord.length_mul, length_pairsWord hv k,
      show tripleWord.length = 3 from rfl]
    ring

/-- Surgeries along `k` disjoint Y-graphs are composites with `k` juxtaposed pairs. -/
def SurgeriesFactor (E Y : LagrangianClass 3 0) : Prop :=
  ∀ {g f : ℕ} (M₀ : LagrangianClass g f) (k : ℕ), ∀ x ∈ surgeryBrackets M₀ k,
    ∃ (R : LagrangianClass g (f + 3 * k)) (W : Finset (Fin k) → yGraphClass M₀),
      (∀ p, (W p).1 = LagrangianClass.comp R (idTensorPair E Y f k p)) ∧
      x = ∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1

/-- The juxtaposed pairs have the juxtaposed values. -/
theorem isLMOValue_idTensorPair {v : NonAssocWord Unit} {E Y : LagrangianClass 3 0}
    {zE zY : TsA ℚ 3 0}
    (hid : IsLMOValue Φ v v (CobordismClass.mk (Cobordism.identity f)) (TsA.id ℚ f))
    (hE : IsLMOValue Φ tripleWord 1 E.1 zE) (hY : IsLMOValue Φ tripleWord 1 Y.1 zY) :
    ∀ (k : ℕ) (p : Finset (Fin k)), IsLMOValue Φ (pairsWord v k) v
      (idTensorPair E Y f k p).1 (idTensorPairValue zE zY f k p) := by
  intro k
  induction k with
  | zero => exact fun _ => hid
  | succ k ih =>
    intro p
    have hlast : IsLMOValue Φ tripleWord 1 (if Fin.last k ∈ p then Y else E).1
        (if Fin.last k ∈ p then zY else zE) := by
      split_ifs
      · exact hY
      · exact hE
    have h := (ih (Finset.univ.filter fun i => i.castSucc ∈ p)).tensor_class hlast
    rw [mul_one] at h
    exact h

/-- The juxtaposition is additive in the second factor. -/
theorem TsA.tensor_sub {g' f' : ℕ} (x : TsA ℚ g f) (y y' : TsA ℚ g' f') :
    TsA.tensor x (y - y') = TsA.tensor x y - TsA.tensor x y' :=
  Subtype.ext (by simp [TsA.tensor, mul_sub])

/-- The juxtaposition is linear in the first factor. -/
theorem TsA.sum_smul_tensor {g' f' : ℕ} {ι : Type} (s : Finset ι) (c : ι → ℚ)
    (x : ι → TsA ℚ g f) (y : TsA ℚ g' f') :
    TsA.tensor (∑ i ∈ s, c i • x i) y = ∑ i ∈ s, c i • TsA.tensor (x i) y :=
  Subtype.ext (by
    simp [TsA.tensor, Finset.sum_mul, map_sum])

/-- The composition is linear in the first factor. -/
theorem TsA.sum_smul_comp {h : ℕ} {ι : Type} (s : Finset ι) (c : ι → ℚ)
    (x : ι → TsA ℚ g f) (y : TsA ℚ h g) :
    TsA.comp (∑ i ∈ s, c i • x i) y = ∑ i ∈ s, c i • TsA.comp (x i) y :=
  Subtype.ext (by
    simp [TsA.comp, map_sum, LinearMap.sum_apply])

/-- The alternating sum of one more pair is the juxtaposition with the difference. -/
theorem alternatingSum_succ (zE zY : TsA ℚ 3 0) (f k : ℕ) :
    (∑ p : Finset (Fin (k + 1)), ((-1 : ℚ) ^ p.card) • idTensorPairValue zE zY f (k + 1) p) =
      TsA.tensor (∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • idTensorPairValue zE zY f k p)
        (zE - zY) := by
  rw [sum_finset_fin_succ, TsA.sum_smul_tensor]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hl : Fin.last k ∉ q.map Fin.castSuccEmb := by simp
  have hq : (Finset.univ.filter fun i : Fin k => i.castSucc ∈ q.map Fin.castSuccEmb) = q := by
    ext i; simp
  have hq' : (Finset.univ.filter fun i : Fin k =>
      i.castSucc ∈ insert (Fin.last k) (q.map Fin.castSuccEmb)) = q := by
    ext i; simp
  simp only [idTensorPairValue, hq, hq', if_neg hl, if_pos (Finset.mem_insert_self _ _),
    Finset.card_insert_of_notMem hl, Finset.card_map, TsA.tensor_sub]
  rw [pow_succ, mul_neg_one]
  refine Subtype.ext ?_
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower]
  module

/-- **The alternating sum of the juxtaposed values has i-filter `k`.** -/
theorem alternatingSum_mem_iFilter {zE zY : TsA ℚ 3 0}
    (h : zE.1 - zY.1 ∈ JacobiSeries.iFilter ℚ _ 1) (f : ℕ) : ∀ k : ℕ,
    (∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • idTensorPairValue zE zY f k p).1 ∈
      JacobiSeries.iFilter ℚ _ k := by
  intro k
  induction k with
  | zero => simp [JacobiSeries.iFilter]
  | succ k ih =>
    rw [alternatingSum_succ]
    exact TsA.iFilter_tensor ih (y := zE - zY) (b := 1) h

section

variable {M₀ : LagrangianClass g f} {w v : NonAssocWord Unit}
  (hw : w.length = g) (hv : v.length = f)
  (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
    ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
  (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
    ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
      IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
  (hid : ∀ {g : ℕ} {w : NonAssocWord Unit}, w.length = g →
    IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g))
  (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
    w.length = g → x.length = h → v.length = f →
    ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
      IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
      IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y))

include hw hv hex huniq hid hcomp

/-- **The values carry the Y-filtration to the i-filtration.** -/
theorem zMap_mem_iFilter {E Y : LagrangianClass 3 0} (hfac : SurgeriesFactor E Y)
    (hpair : ∀ zE zY : TsA ℚ 3 0, IsLMOValue Φ tripleWord 1 E.1 zE →
      IsLMOValue Φ tripleWord 1 Y.1 zY → zE.1 - zY.1 ∈ JacobiSeries.iFilter ℚ _ 1)
    {z : yGraphClass M₀ → TsA ℚ g f} (hz : ∀ c, IsLMOValue Φ w v c.1.1 (z c)) :
    ∀ k, ∀ x ∈ yFiltration M₀ k, zMap z x ∈ JacobiSeries.iFilter ℚ _ k := by
  intro k
  rcases k with _ | n
  · simp [JacobiSeries.iFilter]
  intro x hx
  refine Submodule.mem_comap.mp ((Submodule.span_le (p := (JacobiSeries.iFilter ℚ _ (n + 1)).comap
    (zMap z))).mpr (fun y hy => Submodule.mem_comap.mpr ?_) hx)
  obtain ⟨R, W, hW, rfl⟩ := hfac M₀ (n + 1) y hy
  obtain ⟨zE, hE⟩ := hex (w := tripleWord) (v := 1) rfl rfl E
  obtain ⟨zY, hY⟩ := hex (w := tripleWord) (v := 1) rfl rfl Y
  obtain ⟨zR, hR⟩ := hex hw (length_pairsWord hv (n + 1)) R
  have hval : ∀ p, z (W p) = TsA.comp (idTensorPairValue zE zY f (n + 1) p) zR := fun p =>
    huniq hw hv (W p).1 _ _ (hz (W p)) (by
      rw [hW p]
      exact hcomp hw (length_pairsWord hv (n + 1)) hv _ _ _ _ hR
        (isLMOValue_idTensorPair (hid hv) hE hY (n + 1) p))
  have e : zMap z (∑ p, ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1) =
      (TsA.comp (∑ p, ((-1 : ℚ) ^ p.card) • idTensorPairValue zE zY f (n + 1) p) zR).1 := by
    rw [TsA.sum_smul_comp]
    simp [zMap, map_sum, hval]
  rw [e]
  have := TsA.iFilter_comp (a := n + 1) (b := 0)
    (alternatingSum_mem_iFilter (hpair zE zY hE hY) f (n + 1))
    (y := zR) (by simp [JacobiSeries.iFilter])
  simpa using this

/-- **Universality of the LMO invariant** from the factorisation of surgeries, the agreement of
the pair in internal degree zero and a map of diagrams onto every graded quotient. -/
theorem isDegreeLE_iff_of_inputs {E Y : LagrangianClass 3 0} (hfac : SurgeriesFactor E Y)
    (hpair : ∀ zE zY : TsA ℚ 3 0, IsLMOValue Φ tripleWord 1 E.1 zE →
      IsLMOValue Φ tripleWord 1 Y.1 zY → zE.1 - zY.1 ∈ JacobiSeries.iFilter ℚ _ 1)
    (hmap : ∀ z : yGraphClass M₀ → TsA ℚ g f, (∀ c, IsLMOValue Φ w v c.1.1 (z c)) → ∀ k,
      ∃ (A : Matrix (Fin g ⊕ Fin f) (Fin g ⊕ Fin f) ℚ)
        (S : strutless g f k →ₗ[ℚ] (yGraphClass M₀ →₀ ℚ)),
        yFiltration M₀ k ≤ LinearMap.range S ⊔ yFiltration M₀ (k + 1) ∧
        ∀ d, zMap z (S d) - JacobiSeries.expStruts ℚ A * d.1 ∈
          JacobiSeries.iFilter ℚ _ (k + 1)) :
    (∀ c : yGraphClass M₀, ∃! z : topSubstantial ℚ g f, IsLMOValue Φ w v c.1.1 z) ∧
    ∀ (n : ℕ) (u : yGraphClass M₀ → ℚ),
      IsDegreeLE (yGraphClass M₀) n u ↔
        ∃ φ : topSubstantial ℚ g f →ₗ[ℚ] ℚ,
          (∀ x : topSubstantial ℚ g f,
            x.1 ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin f) (n + 1) → φ x = 0) ∧
          ∀ (c : yGraphClass M₀) (z : topSubstantial ℚ g f),
            IsLMOValue Φ w v c.1.1 z → u c = φ z := by
  choose z hz using fun c : yGraphClass M₀ => hex hw hv c.1
  refine ⟨fun c => ⟨z c, hz c, fun z' hz' => huniq hw hv c.1 z' (z c) hz' (hz c)⟩, fun n u => ?_⟩
  have h1 := zMap_mem_iFilter hw hv hex huniq hid hcomp hfac hpair hz
  have h2 : ∀ k, ∀ x ∈ yFiltration M₀ k, zMap z x ∈ JacobiSeries.iFilter ℚ _ (k + 1) →
      x ∈ yFiltration M₀ (k + 1) := fun k => by
    obtain ⟨A, S, hS, hval⟩ := hmap z hz k
    exact mem_yFiltration_succ z A h1 k S hS hval
  rw [universality_of_filtered z h1 h2 n u]
  constructor
  · rintro ⟨φ, hφ, hu⟩
    exact ⟨φ, hφ, fun c z' hz' => by rw [huniq hw hv c.1 z' (z c) hz' (hz c), hu c]⟩
  · rintro ⟨φ, hφ, hu⟩
    exact ⟨φ, hφ, fun c => hu c _ (hz c)⟩

end

end FiniteTypeFoundations

end
