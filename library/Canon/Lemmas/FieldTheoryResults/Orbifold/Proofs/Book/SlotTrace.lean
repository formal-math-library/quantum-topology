/-
Traces of operators natural in the objects at the slots of a closed braid.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CycleTrace
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The trace of a closed braid with beads, natural in the colours

Let `F` take families of objects at the slots to objects and let `R` be natural from the family
exchanged by a permutation to the family, as a braid word with insertions natural in the colours
is.  With one bead at a base slot of each component, the trace of beads and `R` is cyclic in the
bead of each component.

## Main definitions

* `FieldTheoryResults.Orbifold.slotTrace`: the trace, a function of an object and a bead for each component.

## Main results

* `FieldTheoryResults.Orbifold.slotTrace_update_comm`: cyclicity at a component.
-/

open CategoryTheory Limits

universe v u v' u'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {𝒞 : Type u} [Category.{v} 𝒞] {E : Type u'} [Category.{v'} E] {V : Type*} {n m : ℕ}
  (π : Equiv.Perm (Fin n)) (F : (Fin n → 𝒞) ⥤ E)
  (R : ∀ W : Fin n → 𝒞, F.obj (fun s => W (π s)) ⟶ F.obj W)
  (tr : ∀ X : E, (X ⟶ X) → V) (comp : Fin n → Fin m) (base : Fin m → Fin n)
  (hπ : ∀ s, comp (π s) = comp s)

/-- The beads of a family at the base slots and identities at the others, into the exchanged
family. -/
def slotBeads (p : Fin m → Σ A : 𝒞, A ⟶ A) :
    (fun s => (p (comp s)).1) ⟶ fun s => (p (comp (π s))).1 := fun s =>
  (if base (comp s) = s then (p (comp s)).2 else 𝟙 _) ≫
    eqToHom (congrArg (fun j => (p j).1) (hπ s).symm)

/-- **The trace of the beads and the operator**, with the object of a component at all its slots
and its bead at its base slot. -/
def slotTrace (p : Fin m → Σ A : 𝒞, A ⟶ A) : V :=
  tr _ (F.map (slotBeads π comp base hπ p) ≫ R fun s => (p (comp s)).1)

variable [HasZeroMorphisms 𝒞]
  (hR : ∀ {W W' : Fin n → 𝒞} (g : W ⟶ W'),
    R W ≫ F.map g = F.map (X := fun s => W (π s)) (Y := fun s => W' (π s)) (fun s => g (π s)) ≫
      R W')
  (htr : ∀ {X Y : E} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hbase : ∀ j, comp (base j) = j) (hcycle : ∀ s, π.SameCycle (base (comp s)) s)

/-- The trace on one object at all slots. -/
private def powerTrace (Z : 𝒞) (x : Fin n → End Z) : V :=
  tr _ (F.map (X := fun _ => Z) (Y := fun _ => Z) x ≫ R fun _ => Z)

omit [HasZeroMorphisms 𝒞] in
include hR htr in
private theorem powerTrace_mul (Z : 𝒞) (a b : Fin n → End Z) :
    powerTrace π F R tr Z (a * b) = powerTrace π F R tr Z (b * a ∘ ⇑π.symm) := by
  have key : ∀ g h : Fin n → End Z,
      powerTrace π F R tr Z (g * h) = powerTrace π F R tr Z (h ∘ ⇑π * g) := fun g h => by
    change tr _ (F.map (X := fun _ => Z) (Y := fun _ => Z) (fun s => h s ≫ g s) ≫
        R fun _ => Z) =
      tr _ (F.map (X := fun _ => Z) (Y := fun _ => Z) (fun s => g s ≫ h (π s)) ≫ R fun _ => Z)
    erw [F.map_comp (X := fun _ => Z) (Y := fun _ => Z) (Z := fun _ => Z) h g,
      F.map_comp (X := fun _ => Z) (Y := fun _ => Z) (Z := fun _ => Z) g fun s => h (π s)]
    rw [Category.assoc, htr, Category.assoc]
    erw [hR (W := fun _ => Z) (W' := fun _ => Z) h]
    rw [Category.assoc]
  rw [key b (a ∘ ⇑π.symm), Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

omit [HasZeroMorphisms 𝒞] in
include hR htr in
/-- The trace is that of the retracts on one object. -/
private theorem slotTrace_eq_powerTrace (p : Fin m → Σ A : 𝒞, A ⟶ A) {Z : 𝒞}
    (ι : ∀ j, (p j).1 ⟶ Z) (ρ : ∀ j, Z ⟶ (p j).1) (h : ∀ j, ι j ≫ ρ j = 𝟙 _) :
    slotTrace π F R tr comp base hπ p = powerTrace π F R tr Z fun s =>
      ρ (comp s) ≫ (if base (comp s) = s then (p (comp s)).2 else 𝟙 _) ≫ ι (comp s) := by
  let W : Fin n → 𝒞 := fun s => (p (comp s)).1
  let g : (fun _ : Fin n => Z) ⟶ W := fun s => ρ (comp s)
  let e : W ⟶ fun _ => Z := fun s =>
    (if base (comp s) = s then (p (comp s)).2 else 𝟙 _) ≫ ι (comp s)
  have hc : ∀ {i j : Fin m} (r : i = j),
      ι i ≫ ρ j = eqToHom (congrArg (fun l => (p l).1) r) := by
    rintro i _ rfl
    exact h i
  have hk : e ≫ (fun s => g (π s)) = slotBeads π comp base hπ p := by
    funext s
    change (_ ≫ ι (comp s)) ≫ ρ (comp (π s)) = _
    rw [Category.assoc, hc (hπ s).symm]
    rfl
  change _ = tr _ (F.map (g ≫ e) ≫ R fun _ => Z)
  rw [F.map_comp, Category.assoc, htr, Category.assoc, hR g, ← Category.assoc]
  erw [← F.map_comp, hk]
  rfl

variable [HasFiniteBiproducts 𝒞]

/-- The objects of the components and two more. -/
private def coverObj (p : Fin m → Σ A : 𝒞, A ⟶ A) (A B : 𝒞) : Fin m ⊕ Fin 2 → 𝒞 :=
  Sum.elim (fun j => (p j).1) ![A, B]

/-- The beads of the components other than `c`, on the sum of the objects. -/
private def otherBeads (p : Fin m → Σ A : 𝒞, A ⟶ A) (c : Fin m) (A B : 𝒞) :
    Fin n → End (⨁ coverObj p A B) := fun s => if comp s = c then 1 else
  biproduct.π (coverObj p A B) (.inl (comp s)) ≫
    (if base (comp s) = s then (p (comp s)).2 else 𝟙 _) ≫
      biproduct.ι (coverObj p A B) (.inl (comp s))

include hR htr hbase hcycle in
/-- With an object changed at one component the trace is that on the sum of all objects, with
the bead alone at the base slot. -/
private theorem slotTrace_update_eq (p : Fin m → Σ A : 𝒞, A ⟶ A) (c : Fin m) (A B : 𝒞) (l : Fin 2)
    (f : coverObj p A B (.inr l) ⟶ coverObj p A B (.inr l)) :
    slotTrace π F R tr comp base hπ (Function.update p c ⟨coverObj p A B (.inr l), f⟩) =
      powerTrace π F R tr (⨁ coverObj p A B) (Pi.mulSingle (base c)
        (biproduct.π (coverObj p A B) (.inr l) ≫ f ≫
          biproduct.ι (coverObj p A B) (.inr l) : End _) *
          otherBeads comp base p c A B) := by
  classical
  let O := coverObj p A B
  let Z : 𝒞 := ⨁ O
  have hΨ := powerTrace_mul π F R tr hR htr Z
  let b := base c
  let Y := otherBeads comp base p c A B
  have hb : comp b = c := hbase c
  have hiter : ∀ i, comp ((⇑π)^[i] b) = c := fun i => by
    induction i with
    | zero => exact hb
    | succ i ih => rw [Function.iterate_succ_apply', hπ, ih]
  have hY : ∀ (a : End Z) i, Commute a (Y ((⇑π)^[i] b)) := fun a i => by
    simp only [Y, otherBeads, hiter, if_true]
    exact Commute.one_right a
  let q := Function.update p c (⟨O (.inr l), f⟩ : Σ X : 𝒞, X ⟶ X)
  let idem : End Z := biproduct.π O (.inr l) ≫ biproduct.ι O (.inr l)
  let bead : End Z := biproduct.π O (.inr l) ≫ f ≫ biproduct.ι O (.inr l)
  have hii : idem * idem = idem := by simp [idem, End.mul_def]
  have h₁ : idem * bead = bead := by simp [idem, bead, End.mul_def]
  have h₂ : bead * idem = bead := by simp [idem, bead, End.mul_def]
  have emb : ∀ j (P : Σ X : 𝒞, X ⟶ X), q j = P → ∃ (i : P.1 ⟶ Z) (r : Z ⟶ P.1), i ≫ r = 𝟙 _ ∧
      ∀ x : Prop, [Decidable x] → r ≫ (if x then P.2 else 𝟙 _) ≫ i =
        if j = c then (if x then bead else idem) else
          biproduct.π O (.inl j) ≫ (if x then (p j).2 else 𝟙 _) ≫ biproduct.ι O (.inl j) := by
    intro j P hP
    by_cases hj : j = c
    · obtain rfl : P = ⟨O (.inr l), f⟩ :=
        hP.symm.trans (by rw [hj]; exact Function.update_self c _ p)
      refine ⟨biproduct.ι O (.inr l), biproduct.π O (.inr l), biproduct.ι_π_self O _,
        fun x _ => ?_⟩
      rw [if_pos hj]
      split
      · rfl
      · exact congrArg _ (Category.id_comp _)
    · obtain rfl : P = p j := hP.symm.trans (Function.update_of_ne hj _ p)
      refine ⟨biproduct.ι O (.inl j), biproduct.π O (.inl j), biproduct.ι_π_self O _,
        fun x _ => ?_⟩
      rw [if_neg hj]
      rfl
  choose i r hir hx using fun j => emb j (q j) rfl
  have hx' : (fun s => r (comp s) ≫ (if base (comp s) = s then (q (comp s)).2 else 𝟙 _) ≫
      i (comp s) : Fin n → End Z) =
      (fun s => if ∃ t ≤ orderOf π, (⇑π)^[t] b = s then idem else 1) *
        (Pi.mulSingle b bead * Y) := by
    funext s
    have e := hx (comp s) (base (comp s) = s)
    rw [e]
    by_cases hs : comp s = c
    · have hmem : ∃ t ≤ orderOf π, (⇑π)^[t] b = s := by
        obtain ⟨t, ht, hts⟩ := Equiv.Perm.SameCycle.exists_pow_eq' (hcycle s)
        exact ⟨t, ht.le, by simpa only [Equiv.Perm.coe_pow, b, hs] using hts⟩
      simp only [Pi.mul_apply, if_pos hmem, Y, otherBeads, hs, if_true, mul_one, Pi.mulSingle_apply]
      by_cases hbs : b = s
      · rw [if_pos hbs, if_pos hbs.symm, h₁]
      · rw [if_neg hbs, if_neg (Ne.symm hbs), mul_one]
    · have hne : ∀ t, (⇑π)^[t] b ≠ s := fun t h => hs (h ▸ hiter t)
      simp only [Pi.mul_apply, if_neg hs, Y, otherBeads]
      rw [if_neg fun ⟨t, _, h⟩ => hne t h,
        Pi.mulSingle_eq_of_ne (fun h => hne 0 (h.symm : b = s)), one_mul, one_mul]
  rw [slotTrace_eq_powerTrace π F R tr comp base hπ hR htr q i r hir, hx']
  refine ((twistedTrace_spread (σ := π.symm) hΨ b idem hii (Pi.mulSingle b bead * Y)
    (fun t => ?_) (orderOf π)).symm).trans ?_
  · simp only [Pi.mul_apply, Pi.mulSingle_apply, Equiv.symm_symm]
    refine Commute.mul_right ?_ (hY idem t)
    split
    · exact h₁.trans h₂.symm
    · exact Commute.one_right _
  · rw [← mul_assoc, ← Pi.mulSingle_mul, h₁]

include hR htr hbase hcycle in
/-- **Cyclicity at a component.** -/
theorem slotTrace_update_comm (p : Fin m → Σ A : 𝒞, A ⟶ A) (c : Fin m) (A B : 𝒞) (u : A ⟶ B)
    (v : B ⟶ A) :
    slotTrace π F R tr comp base hπ (Function.update p c ⟨A, u ≫ v⟩) =
      slotTrace π F R tr comp base hπ (Function.update p c ⟨B, v ≫ u⟩) := by
  classical
  let O := coverObj p A B
  let Z : 𝒞 := ⨁ O
  have hΨ := powerTrace_mul π F R tr hR htr Z
  let b := base c
  let Y := otherBeads comp base p c A B
  have hb : comp b = c := hbase c
  have hiter : ∀ i, comp ((⇑π)^[i] b) = c := fun i => by
    induction i with
    | zero => exact hb
    | succ i ih => rw [Function.iterate_succ_apply', hπ, ih]
  have hY : ∀ (a : End Z) i, Commute a (Y ((⇑π)^[i] b)) := fun a i => by
    simp only [Y, otherBeads, hiter, if_true]
    exact Commute.one_right a
  let u' : O (.inr 0) ⟶ O (.inr 1) := u
  let v' : O (.inr 1) ⟶ O (.inr 0) := v
  let uh : End Z := biproduct.π O (.inr 0) ≫ u' ≫ biproduct.ι O (.inr 1)
  let vh : End Z := biproduct.π O (.inr 1) ≫ v' ≫ biproduct.ι O (.inr 0)
  have e₁ : (biproduct.π O (.inr 0) ≫ (u' ≫ v') ≫ biproduct.ι O (.inr 0) : End Z) = vh * uh := by
    simp [uh, vh, End.mul_def]
  have e₂ : (biproduct.π O (.inr 1) ≫ (v' ≫ u') ≫ biproduct.ι O (.inr 1) : End Z) = uh * vh := by
    simp [uh, vh, End.mul_def]
  have hper : 0 < Function.minimalPeriod (⇑π) b :=
    Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts b)
  have main := slotTrace_update_eq π F R tr comp base hπ hR htr hbase hcycle p c A B
  refine (main 0 (u' ≫ v')).trans (Eq.trans ?_ (main 1 (v' ≫ u')).symm)
  rw [e₁, e₂]
  exact twistedTrace_mulSingle_comm (σ := π.symm) hΨ b hper
    (by simpa only [Equiv.symm_symm] using Function.iterate_minimalPeriod)
    (fun i h₀ h₁ => by
      simp only [Equiv.symm_symm]
      exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod h₀.ne' h₁)
    vh uh Y (by simpa only [Equiv.symm_symm] using hY vh)

omit [HasZeroMorphisms 𝒞] [HasFiniteBiproducts 𝒞] in
/-- A bead beside an identity is put in its place. -/
private theorem powerTrace_single (Z : 𝒞) (b : Fin n) (Y : Fin n → End Z) (hY : Y b = 1)
    (a : End Z) :
    powerTrace π F R tr Z (Pi.mulSingle b a * Y) =
      powerTrace π F R tr Z (Function.update Y b a) := by
  congr 1
  funext s
  by_cases h : s = b
  · subst h; simp [hY]
  · simp [h]

variable [Preadditive E] [AddCommGroup V]

include hR htr hbase hcycle in
/-- **Additivity at a component**, when the bead maps and the trace are additive. -/
theorem slotTrace_update_add [Preadditive 𝒞]
    (hF : ∀ (Z : 𝒞) (g : Fin n → End Z) (s : Fin n) (a b : End Z),
      F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s (a + b)) =
        F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s a) +
          F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s b))
    (htadd : ∀ (X : E) (a b : X ⟶ X), tr X (a + b) = tr X a + tr X b)
    (p : Fin m → Σ A : 𝒞, A ⟶ A) (c : Fin m) (A : 𝒞) (a b : A ⟶ A) :
    slotTrace π F R tr comp base hπ (Function.update p c ⟨A, a + b⟩) =
      slotTrace π F R tr comp base hπ (Function.update p c ⟨A, a⟩) +
        slotTrace π F R tr comp base hπ (Function.update p c ⟨A, b⟩) := by
  have main := slotTrace_update_eq π F R tr comp base hπ hR htr hbase hcycle p c A A 0
  have hY : otherBeads comp base p c A A (base c) = 1 := if_pos (hbase c)
  let O := coverObj p A A
  let a' : O (.inr 0) ⟶ O (.inr 0) := a
  let b' : O (.inr 0) ⟶ O (.inr 0) := b
  refine (main (a' + b')).trans (Eq.trans ?_ (congrArg₂ (· + ·) (main a') (main b')).symm)
  rw [powerTrace_single π F R tr _ _ _ hY, powerTrace_single π F R tr _ _ _ hY,
    powerTrace_single π F R tr _ _ _ hY]
  simp only [powerTrace, Preadditive.comp_add, Preadditive.add_comp]
  rw [hF, Preadditive.add_comp, htadd]

include hR htr hbase hcycle in
/-- **Homogeneity at a component**, when the bead maps and the trace are homogeneous. -/
theorem slotTrace_update_smul {k : Type*} [Field k] [Preadditive 𝒞] [Linear k 𝒞] [Linear k E]
    [Module k V]
    (hF : ∀ (Z : 𝒞) (g : Fin n → End Z) (s : Fin n) (x : k) (a : End Z),
      F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s (x • a)) =
        x • F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s a))
    (htsmul : ∀ (X : E) (x : k) (a : X ⟶ X), tr X (x • a) = x • tr X a)
    (p : Fin m → Σ A : 𝒞, A ⟶ A) (c : Fin m) (A : 𝒞) (x : k) (a : A ⟶ A) :
    slotTrace π F R tr comp base hπ (Function.update p c ⟨A, x • a⟩) =
      x • slotTrace π F R tr comp base hπ (Function.update p c ⟨A, a⟩) := by
  have main := slotTrace_update_eq π F R tr comp base hπ hR htr hbase hcycle p c A A 0
  have hY : otherBeads comp base p c A A (base c) = 1 := if_pos (hbase c)
  let O := coverObj p A A
  let a' : O (.inr 0) ⟶ O (.inr 0) := a
  refine (main (x • a')).trans (Eq.trans ?_ (congrArg (x • ·) (main a')).symm)
  rw [powerTrace_single π F R tr _ _ _ hY, powerTrace_single π F R tr _ _ _ hY]
  simp only [powerTrace, Linear.comp_smul, Linear.smul_comp]
  rw [hF, Linear.smul_comp, htsmul]

end FieldTheoryResults.Orbifold

end
