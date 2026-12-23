/-
Mirrors of single surgeries and their commutation, from the calculus of frame forms.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YEquivalence
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Congruence
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurgeryCylinder

/-!
# The calculus of frame forms

A product of two forms of degrees `i` and `j` is, modulo degree `i + j`, the form of the braids
side by side on the leaves of both; the form of a product of braids on the same leaves is that of
the two side by side on two copies; the order of the two families does not matter.  So a form has
an inverse modulo the next degree, and forms commute modulo the sum of their degrees.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_isForm_of_isYkSurgery`: a single surgery on the
  product is a form modulo the next degree, given that leaves may be made frames.
* `FiniteTypeFoundations.CylinderLie.exists_isFrameForm`: every deep braid has its forms.
* `FiniteTypeFoundations.CylinderLie.exists_mirror_of_forms`.
* `FiniteTypeFoundations.CylinderLie.swap_of_forms`.
-/

open Braid

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g : ℕ}

/-- A finer degree gives the coarser one. -/
theorem yEquivalent_of_le
    (hsucc : ∀ (k : ℕ+) {x y : Cylinder g},
      YEquivalent ((k : ℕ) + 1) x y → YEquivalent k x y)
    {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) {x y : Cylinder g} (h : YEquivalent l x y) :
    YEquivalent k x y := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l hl ih => exact ih (hsucc ⟨l, by omega⟩ h)

/-- **A single surgery on the product is a form modulo the next degree**, when modulo that it is
a slot cap on leaves that give the product with trivial caps, such leaves are a tangle, and a
tangle of leaves decomposes into a frame. -/
theorem exists_isForm_of_isYkSurgery
    (hleg : ∀ (k : ℕ+) {M D : Cobordism g g}, Quot.mk _ M = (1 : Cylinder g).1 →
      M.IsYkSurgery k D → ∃ (m : ℕ) (R : LagrangianClass g (g + m))
        (X X₁ : LagrangianClass m 0) (c : ↥(PureBraidGroup m)),
        c ∈ pureLCS m k ∧ IsSlotCap ↑c X ∧ IsSlotCap 1 X₁ ∧
        withCap R X₁ = idClass g ∧ YkEquivalent ((k : ℕ) + 1) (Quot.mk _ D) (withCap R X).1)
    (hdig : ∀ {m : ℕ} {R : LagrangianClass g (g + m)} {X₁ : LagrangianClass m 0},
      IsSlotCap 1 X₁ → withCap R X₁ = idClass g →
      ∃ S : FramedTangleB (g + (g + m)) 0, IsPresentedClass S R.1)
    (hdecomp : ∀ {m : ℕ} {R : LagrangianClass g (g + m)} {X₁ : LagrangianClass m 0}
      (S : FramedTangleB (g + (g + m)) 0), IsPresentedClass S R.1 → IsSlotCap 1 X₁ →
      withCap R X₁ = idClass g →
      ∃ (n : ℕ) (col : Fin n → LeafSite g n) (ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)),
        IsFramePlaces col ∧ ∀ (k : ℕ+) (c : ↥(PureBraidGroup m)) (X : LagrangianClass m 0)
          (Rf : LagrangianClass g (g + n)) (X' : LagrangianClass n 0),
          c ∈ pureLCS m k → IsSlotCap ↑c X → IsFrame col Rf → IsSlotCap ↑(ψ c) X' →
          YkEquivalent ((k : ℕ) + 1) (withCap R X).1 (withCap Rf X').1)
    (hframes : ∀ {m : ℕ} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∃ R : LagrangianClass g (g + m), IsFrame col R)
    (hcaps : ∀ {m : ℕ} (c : ↥(PureBraidGroup m)), c ∈ pureLCS m 1 →
      ∃ X : LagrangianClass m 0, IsSlotCap ↑c X)
    (k : ℕ+) {u : Cylinder g} {M D : Cobordism g g} (hM : Quot.mk _ M = (1 : Cylinder g).1)
    (hD : Quot.mk _ D = u.1) (h : M.IsYkSurgery k D) :
    ∃ u₀ : Cylinder g, IsForm k u₀ ∧ YEquivalent ((k : ℕ) + 1) u u₀ := by
  obtain ⟨m, R, X, X₁, c, hc, hX, hX₁, hR, hu⟩ := hleg k hM h
  obtain ⟨S, hS⟩ := hdig hX₁ hR
  obtain ⟨n, col, ψ, hcol, hψ⟩ := hdecomp S hS hX₁ hR
  obtain ⟨Rf, hRf⟩ := hframes col hcol
  obtain ⟨X', hX'⟩ := hcaps (ψ c) (Subgroup.lowerCentralSeries_antitone _ k.pos
    (Subgroup.map_mem_lowerCentralSeries ψ le_top hc))
  have hu' : YkEquivalent ((k : ℕ) + 1) u.1 (withCap Rf X').1 :=
    Relation.EqvGen.trans _ _ _ (hD ▸ hu) (hψ k c X Rf X' hc hX hRf hX')
  obtain ⟨A, hA, hAc⟩ := u.2
  obtain ⟨N, hN⟩ := Quot.exists_rep (withCap Rf X').1
  have hAN : YkEquivalent ((k : ℕ) + 1) (Quot.mk _ A) (Quot.mk _ N) := by rwa [hA, hN]
  exact ⟨.mk N (hAN.isHomologyCylinder hAc), ⟨n, col, ψ c,
    Subgroup.map_mem_lowerCentralSeries ψ le_top hc, Rf, X', hRf, hX', hN⟩,
    show YkEquivalent _ u.1 (Quot.mk _ N) by rwa [hN]⟩

/-- **Every deep braid has its forms**, when caps of deep braids are equivalent to the trivial
ones and a frame with trivial caps is the product. -/
theorem exists_isFrameForm
    (hframes : ∀ {m : ℕ} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∃ R : LagrangianClass g (g + m), IsFrame col R)
    (hcaps : ∀ {m : ℕ} (c : ↥(PureBraidGroup m)), c ∈ pureLCS m 1 →
      ∃ X : LagrangianClass m 0, IsSlotCap ↑c X)
    (hdeep : ∀ (k : ℕ+) {m : ℕ} {c : ↥(PureBraidGroup m)} {X X₁ : LagrangianClass m 0},
      c ∈ pureLCS m k → IsSlotCap ↑c X → IsSlotCap 1 X₁ →
      YkEquivalent k (LagrangianClass.tensor (idClass g) X).1
        (LagrangianClass.tensor (idClass g) X₁).1)
    (hkill : ∀ {m : ℕ} {col : Fin m → LeafSite g m} {R : LagrangianClass g (g + m)}
      {X₁ : LagrangianClass m 0}, IsFrame col R → IsSlotCap 1 X₁ → withCap R X₁ = idClass g)
    (k : ℕ+) {m : ℕ} (col : Fin m → LeafSite g m) (c : ↥(PureBraidGroup m))
    (hcol : IsFramePlaces col) (hc : c ∈ pureLCS m k) :
    ∃ u : Cylinder g, IsFrameForm col ↑c u := by
  obtain ⟨R, hR⟩ := hframes col hcol
  obtain ⟨X, hX⟩ := hcaps c (Subgroup.lowerCentralSeries_antitone _ k.pos hc)
  obtain ⟨X₁, hX₁⟩ := hcaps (1 : ↥(PureBraidGroup m)) (one_mem _)
  have h := (hdeep k hc hX hX₁).comp_left R.1
  obtain ⟨N, hN⟩ := Quot.exists_rep (withCap R X).1
  obtain ⟨M, hM, hMc⟩ := (1 : Cylinder g).2
  have h1 : CobordismClass.comp R.1 (LagrangianClass.tensor (idClass g) X₁).1 = Quot.mk _ M :=
    (congrArg Subtype.val (hkill hR hX₁)).trans hM.symm
  have h2 : YkEquivalent k (Quot.mk _ M) (Quot.mk _ N) := by
    rw [hN, ← h1]
    exact Relation.EqvGen.symm _ _ h
  exact ⟨.mk N (h2.isHomologyCylinder hMc), R, X, hR, hX, hN⟩

/-- The form of the trivial braid is the product. -/
theorem eq_one_of_isFrameForm
    (hkill : ∀ {m : ℕ} {col : Fin m → LeafSite g m} {R : LagrangianClass g (g + m)}
      {X₁ : LagrangianClass m 0}, IsFrame col R → IsSlotCap 1 X₁ → withCap R X₁ = idClass g)
    {m : ℕ} (col : Fin m → LeafSite g m) {u : Cylinder g}
    (hu : IsFrameForm col (1 : BraidGroup m) u) : u = 1 := by
  obtain ⟨R, X, hR, hX, hu⟩ := hu
  exact Subtype.ext (hu.trans (congrArg Subtype.val (hkill hR hX)))

/-- **The inverse of a form modulo the next degree** is the form of the inverse braid. -/
theorem exists_mirror_of_forms
    (hsucc : ∀ (k : ℕ+) {x y : Cylinder g},
      YEquivalent ((k : ℕ) + 1) x y → YEquivalent k x y)
    (hexists : ∀ (k : ℕ+) {m : ℕ} (col : Fin m → LeafSite g m) (c : ↥(PureBraidGroup m)),
      IsFramePlaces col → c ∈ pureLCS m k → ∃ u : Cylinder g, IsFrameForm col c u)
    (hone : ∀ {m : ℕ} (col : Fin m → LeafSite g m) {u : Cylinder g},
      IsFrameForm col (1 : BraidGroup m) u → u = 1)
    (hframe : ∀ (i j : ℕ+) {m n : ℕ} {col : Fin m → LeafSite g m} {col' : Fin n → LeafSite g n}
      {c : ↥(PureBraidGroup m)} {d : ↥(PureBraidGroup n)} {u v : Cylinder g},
      c ∈ pureLCS m i → d ∈ pureLCS n j → IsFrameForm col c u → IsFrameForm col' d v →
      ∃ w : Cylinder g, IsFrameForm (besideSites col col') (besideBraid c d) w ∧
        YEquivalent ((i : ℕ) + j) (u * v) w)
    (hsplit : ∀ (k : ℕ+) {m : ℕ} {col : Fin m → LeafSite g m}
      {c d : ↥(PureBraidGroup m)} {u w : Cylinder g},
      c ∈ pureLCS m k → d ∈ pureLCS m k → IsFrameForm col ↑(c * d) u →
      IsFrameForm (besideSites col col) (besideBraid c d) w → YEquivalent ((k : ℕ) + 1) u w)
    (k : ℕ+) {u : Cylinder g} (hu : IsForm k u) :
    ∃ u' : Cylinder g, YEquivalent ((k : ℕ) + 1) (u * u') 1 ∧
      YEquivalent ((k : ℕ) + 1) (u' * u) 1 := by
  obtain ⟨m, col, c, hc, hu⟩ := hu
  have hcol : IsFramePlaces col := by
    obtain ⟨R, X, hR, -⟩ := id hu
    exact hR.1
  obtain ⟨u', hu'⟩ := hexists k col c⁻¹ hcol (inv_mem hc)
  -- the product of two forms on the same leaves with inverse braids is the product
  have key : ∀ {a b : ↥(PureBraidGroup m)} {x y : Cylinder g}, a ∈ pureLCS m k →
      b ∈ pureLCS m k → a * b = 1 → IsFrameForm col a x → IsFrameForm col b y →
      YEquivalent ((k : ℕ) + 1) (x * y) 1 := fun {a b x y} ha hb hab hx hy => by
    obtain ⟨z, hz⟩ := hexists k col (a * b) hcol (mul_mem ha hb)
    obtain ⟨w, hw, hxy⟩ := hframe k k ha hb hx hy
    have hzw := hsplit k ha hb hz hw
    have hz1 : z = 1 := hone col (by rwa [hab] at hz)
    have hxy' := yEquivalent_of_le hsucc (by omega)
      (by have := k.pos; omega : (k : ℕ) + 1 ≤ k + k) hxy
    rw [← hz1]
    exact Relation.EqvGen.trans _ _ _ hxy' (Relation.EqvGen.symm _ _ hzw)
  exact ⟨u', key hc (inv_mem hc) (mul_inv_cancel c) hu hu',
    key (inv_mem hc) hc (inv_mul_cancel c) hu' hu⟩

/-- **Forms commute modulo the sum of their degrees.** -/
theorem swap_of_forms
    (hframe : ∀ (i j : ℕ+) {m n : ℕ} {col : Fin m → LeafSite g m} {col' : Fin n → LeafSite g n}
      {c : ↥(PureBraidGroup m)} {d : ↥(PureBraidGroup n)} {u v : Cylinder g},
      c ∈ pureLCS m i → d ∈ pureLCS n j → IsFrameForm col c u → IsFrameForm col' d v →
      ∃ w : Cylinder g, IsFrameForm (besideSites col col') (besideBraid c d) w ∧
        YEquivalent ((i : ℕ) + j) (u * v) w)
    (hperm : ∀ (i j : ℕ+) {m n : ℕ} {col : Fin m → LeafSite g m} {col' : Fin n → LeafSite g n}
      {c : ↥(PureBraidGroup m)} {d : ↥(PureBraidGroup n)} {w w' : Cylinder g},
      c ∈ pureLCS m i → d ∈ pureLCS n j →
      IsFrameForm (besideSites col col') (besideBraid c d) w →
      IsFrameForm (besideSites col' col) (besideBraid d c) w' →
      YEquivalent ((i : ℕ) + j) w w')
    (i j : ℕ+) {u v : Cylinder g} (hu : IsForm i u) (hv : IsForm j v) :
    YEquivalent ((i : ℕ) + j) (u * v) (v * u) := by
  obtain ⟨m, col, c, hc, hu⟩ := hu
  obtain ⟨n, col', d, hd, hv⟩ := hv
  obtain ⟨w, hw, huv⟩ := hframe i j hc hd hu hv
  obtain ⟨w', hw', hvu⟩ := hframe j i hd hc hv hu
  rw [Nat.add_comm] at hvu
  exact Relation.EqvGen.trans _ _ _ huv
    (Relation.EqvGen.trans _ _ _ (hperm i j hc hd hw hw') (Relation.EqvGen.symm _ _ hvu))

end FiniteTypeFoundations.CylinderLie

end
