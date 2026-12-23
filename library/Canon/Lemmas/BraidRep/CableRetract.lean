import Canon.Lemmas.BraidRep.CablePlace

/-!
# Tensor powers of a retract of a tensor power

Let `Z` be a retract of `V^{⊗m}` in a braided monoidal category, with inclusion `i` and
projection `p`. Then `Z^{⊗n}` is a retract of `V^{⊗(m n)}`, `n` cables of `m` strands:

* `BraidRep.cableIncl i n`, `BraidRep.cableProj p n`: the inclusion and the projection.
* `gen_hom_comp_cableIncl`: the inclusion carries the braiding of the factors `k`, `k + 1` of
  `Z^{⊗(n+1)}` to the crossing of the cables `k`, `k + 1`, the composite of the `m²` braidings
  of single strands listed by `Braid.cableWord m k`.
* `cableIncl_comp_placeNat_eq_zero`, `comp_cableProj_comp_cableIncl_eq_self`: the cable
  criterion. In a preadditive category, when `Z` is the part of `V^{⊗m}` killed by a morphism
  `f` placed on adjacent strands (the inclusion is killed by it and the complementary
  idempotent `𝟙 - p ≫ i` is a sum of morphisms that begin with `f` placed on two adjacent
  strands), the inclusion of `Z^{⊗n}` is killed by `f` placed inside each cable, and a morphism
  to `V^{⊗(m n)}` that is killed by `f` placed inside each cable factors through `Z^{⊗n}`.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Retract

variable {V Z : C} {m : ℕ}

/-- The morphism `Z^{⊗n} ⟶ V^{⊗(m n)}` induced by a morphism `i : Z ⟶ V^{⊗m}`. -/
def cableIncl (i : Z ⟶ tensorPow V m) (n : ℕ) : tensorPow Z n ⟶ tensorPow V (m * n) :=
  tensorPowMap i n ≫ (cableIso V m n).hom

/-- The morphism `V^{⊗(m n)} ⟶ Z^{⊗n}` induced by a morphism `p : V^{⊗m} ⟶ Z`. -/
def cableProj (p : tensorPow V m ⟶ Z) (n : ℕ) : tensorPow V (m * n) ⟶ tensorPow Z n :=
  (cableIso V m n).inv ≫ tensorPowMap p n

/-- For a retract `Z` of `V^{⊗m}`, the power `Z^{⊗n}` is a retract of `V^{⊗(m n)}`. -/
theorem cableIncl_comp_cableProj {i : Z ⟶ tensorPow V m} {p : tensorPow V m ⟶ Z}
    (h : i ≫ p = 𝟙 Z) (n : ℕ) : cableIncl i n ≫ cableProj p n = 𝟙 _ := by
  unfold cableIncl cableProj
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← tensorPowMap_comp, h, tensorPowMap_id]

/-- The idempotent of `V^{⊗(m n)}` cut out by `Z^{⊗n}` is the `n`-th power of the idempotent
`p ≫ i` of `V^{⊗m}`, up to rebracketing. -/
theorem cableProj_comp_cableIncl (i : Z ⟶ tensorPow V m) (p : tensorPow V m ⟶ Z) (n : ℕ) :
    cableProj p n ≫ cableIncl i n =
      (cableIso V m n).inv ≫ tensorPowMap (p ≫ i) n ≫ (cableIso V m n).hom := by
  unfold cableIncl cableProj
  rw [Category.assoc, tensorPowMap_comp, Category.assoc]

variable [BraidedCategory C]

/-- The inclusion `Z^{⊗(n+1)} ⟶ V^{⊗(m (n+1))}` carries the braiding of the factors `k`,
`k + 1` to the crossing of the cables `k`, `k + 1`: the composite of the braidings of single
strands listed by `Braid.cableWord m k`. The crossing of two cables is given as a
hypothesis, in the form in which it is proved for `cableIso`. -/
theorem gen_hom_comp_cableIncl (i : Z ⟶ tensorPow V m) (n : ℕ) (k : Fin n)
    (hcable : (cableIso V m (n + 1)).inv ≫ (gen (tensorPow V m) n k).hom ≫
      (cableIso V m (n + 1)).hom = genWord V (m * (n + 1)) (Braid.cableWord m k)) :
    (gen Z n k).hom ≫ cableIncl i (n + 1) =
      cableIncl i (n + 1) ≫ genWord V (m * (n + 1)) (Braid.cableWord m k) := by
  unfold cableIncl
  rw [← hcable, ← Category.assoc, tensorPowMap_gen, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc]

end Retract

section Killed

variable [Preadditive C] [MonoidalPreadditive C]

/-- A morphism of `X` killed on the left by `i` is killed, on every factor of a tensor power,
by the power of `i`. -/
theorem tensorPowMap_comp_onFactor_eq_zero {Z X : C} (i : Z ⟶ X) (T : X ⟶ X) (h : i ≫ T = 0) :
    ∀ n c : ℕ, c < n → tensorPowMap i n ≫ onFactor X T n c = 0
  | 0, _, hc => absurd hc (by omega)
  | n + 1, 0, _ => by
    change (i ⊗ₘ tensorPowMap i n) ≫ T ▷ tensorPow X n = 0
    rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, h,
      MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
  | n + 1, c + 1, hc => by
    change (i ⊗ₘ tensorPowMap i n) ≫ X ◁ onFactor X T n c = 0
    rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      tensorPowMap_comp_onFactor_eq_zero i T h n c (by omega),
      MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

/-- One step of the telescoping argument: a morphism to `Y ⊗ (X ⊗ W)` that is killed by every
`T j` on the factor `X` and is fixed by `t` on the factor `W` is fixed by `P ⊗ t`, when
`P + ∑ j, T j ≫ x j = 𝟙`. -/
theorem comp_whiskerLeft_tensorHom_eq_self {X W Y A : C} {ι : Type*} (s : Finset ι)
    (T x : ι → (X ⟶ X)) (P : X ⟶ X) (hP : P + ∑ j ∈ s, T j ≫ x j = 𝟙 X) (t : W ⟶ W)
    (g : A ⟶ Y ⊗ (X ⊗ W)) (h0 : ∀ j ∈ s, g ≫ Y ◁ T j ▷ W = 0)
    (hB : (g ≫ (α_ Y X W).inv) ≫ (Y ⊗ X) ◁ t = g ≫ (α_ Y X W).inv) :
    g ≫ Y ◁ (P ⊗ₘ t) = g := by
  have hsum : Y ◁ P ▷ W + ∑ j ∈ s, Y ◁ T j ▷ W ≫ Y ◁ x j ▷ W = 𝟙 _ := by
    have h1 := congrArg (fun t => Y ◁ t ▷ W) hP
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      sum_whiskerRight, whiskerLeft_sum, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id] at h1
    exact h1
  have hA : g ≫ Y ◁ P ▷ W = g := by
    have h2 := congrArg (fun t => g ≫ t) hsum
    simp only [Preadditive.comp_add, Preadditive.comp_sum, Category.comp_id] at h2
    rw [Finset.sum_eq_zero, add_zero] at h2
    · exact h2
    · intro j hj
      rw [← Category.assoc, h0 j hj, Limits.zero_comp]
  have hB' : g ≫ Y ◁ X ◁ t = g := by
    rw [Category.assoc, tensor_whiskerLeft, Iso.inv_hom_id_assoc, ← Category.assoc] at hB
    exact (cancel_mono (α_ Y X W).inv).mp hB
  rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hA, hB']

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Moving a bracket: a morphism to `Y ⊗ (X ⊗ W)` killed by `o` on the factor `W` is still
killed by it after rebracketing to `(Y ⊗ X) ⊗ W`. -/
theorem associator_inv_comp_whiskerLeft_eq_zero [Limits.HasZeroMorphisms C] {X W Y A : C}
    (g : A ⟶ Y ⊗ (X ⊗ W)) (o : W ⟶ W) (h : g ≫ Y ◁ X ◁ o = 0) :
    (g ≫ (α_ Y X W).inv) ≫ (Y ⊗ X) ◁ o = 0 := by
  rw [Category.assoc, tensor_whiskerLeft, Iso.inv_hom_id_assoc, ← Category.assoc, h,
    Limits.zero_comp]

/-- Telescoping: if `P + ∑ j, T j ≫ x j = 𝟙` and a morphism to `Y ⊗ X^{⊗n}` is killed by every
`T j` on every factor of the power, then it is fixed by the power of `P`. -/
theorem comp_whiskerLeft_tensorPowMap_eq_self {X : C} {ι : Type*} (s : Finset ι)
    (T x : ι → (X ⟶ X)) (P : X ⟶ X) (hP : P + ∑ j ∈ s, T j ≫ x j = 𝟙 X) :
    ∀ (n : ℕ) (Y A : C) (g : A ⟶ Y ⊗ tensorPow X n),
      (∀ c, c < n → ∀ j ∈ s, g ≫ Y ◁ onFactor X (T j) n c = 0) →
        g ≫ Y ◁ tensorPowMap P n = g
  | 0, Y, _, g, _ =>
    (congrArg (fun t => g ≫ t) (MonoidalCategory.whiskerLeft_id Y (𝟙_ C))).trans
      (Category.comp_id g)
  | n + 1, Y, A, g, hg =>
    comp_whiskerLeft_tensorHom_eq_self s T x P hP (tensorPowMap P n) g
      (fun j hj => hg 0 (Nat.succ_pos n) j hj)
      (comp_whiskerLeft_tensorPowMap_eq_self s T x P hP n (Y ⊗ X) A
        (g ≫ (α_ Y X (tensorPow X n)).inv) fun c hc j hj =>
          associator_inv_comp_whiskerLeft_eq_zero g _ (hg (c + 1) (by omega) j hj))

/-- If `P + ∑ j, T j ≫ x j = 𝟙` and a morphism to `X^{⊗n}` is killed by every `T j` on every
factor of the power, then it is fixed by the power of `P`. -/
theorem comp_tensorPowMap_eq_self {X : C} {ι : Type*} (s : Finset ι) (T x : ι → (X ⟶ X))
    (P : X ⟶ X) (hP : P + ∑ j ∈ s, T j ≫ x j = 𝟙 X) (n : ℕ) {A : C} (g : A ⟶ tensorPow X n)
    (hg : ∀ c, c < n → ∀ j ∈ s, g ≫ onFactor X (T j) n c = 0) : g ≫ tensorPowMap P n = g := by
  have h := comp_whiskerLeft_tensorPowMap_eq_self s T x P hP n (𝟙_ C) A
    (g ≫ (λ_ (tensorPow X n)).inv) (fun c hc j hj => by
      rw [Category.assoc, id_whiskerLeft, Iso.inv_hom_id_assoc, ← Category.assoc, hg c hc j hj,
        Limits.zero_comp])
  rw [Category.assoc, id_whiskerLeft, Iso.inv_hom_id_assoc, ← Category.assoc] at h
  exact (cancel_mono (λ_ (tensorPow X n)).inv).mp h

end Killed

section Range

variable [Preadditive C] [MonoidalPreadditive C] {V Z : C} {m : ℕ} (f : V ⊗ V ⟶ V ⊗ V)

/-- If the inclusion `i : Z ⟶ V^{⊗m}` is killed by `f` placed on any two adjacent strands,
the inclusion of `Z^{⊗n}` is killed by `f` placed on any two adjacent strands of one cable. -/
theorem cableIncl_comp_placeNat_eq_zero (i : Z ⟶ tensorPow V m)
    (h1 : ∀ j, j + 1 < m → i ≫ placeNat V f m j = 0) (n : ℕ) {c j : ℕ} (hc : c < n)
    (hj : j + 1 < m) : cableIncl i n ≫ placeNat V f (m * n) (m * c + j) = 0 := by
  unfold cableIncl
  rw [← cableIso_conj_onFactor_placeNat V f m hj n c hc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, tensorPowMap_comp_onFactor_eq_zero i _ (h1 j hj) n c hc, Limits.zero_comp]

/-- If the idempotent complementary to `p ≫ i` is a sum of morphisms that begin with `f`
placed on two adjacent strands, then a morphism to `V^{⊗(m n)}` that is killed by `f` placed
on any two adjacent strands of one cable is fixed by the idempotent of `Z^{⊗n}`. -/
theorem comp_cableProj_comp_cableIncl_eq_self (i : Z ⟶ tensorPow V m) (p : tensorPow V m ⟶ Z)
    (x : ℕ → (tensorPow V m ⟶ tensorPow V m))
    (h2 : p ≫ i + ∑ j ∈ Finset.range (m - 1), placeNat V f m j ≫ x j = 𝟙 _) (n : ℕ) {A : C}
    (g : A ⟶ tensorPow V (m * n))
    (hg : ∀ c, c < n → ∀ j, j + 1 < m → g ≫ placeNat V f (m * n) (m * c + j) = 0) :
    g ≫ cableProj p n ≫ cableIncl i n = g := by
  rw [cableProj_comp_cableIncl]
  have h := comp_tensorPowMap_eq_self (Finset.range (m - 1)) (fun j => placeNat V f m j) x
    (p ≫ i) h2 n (g ≫ (cableIso V m n).inv) (fun c hc j hj => by
      have hj' : j + 1 < m := by
        have := Finset.mem_range.mp hj
        omega
      have h3 := hg c hc j hj'
      rw [← cableIso_conj_onFactor_placeNat V f m hj' n c hc, ← Category.assoc,
        ← Category.assoc] at h3
      rw [← cancel_mono (cableIso V m n).hom, Limits.zero_comp]
      exact h3)
  rw [← Category.assoc, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Range

end BraidRep
