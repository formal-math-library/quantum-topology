/-
Gradings under the operations on families and their equivalences.
-/
import Canon.Lemmas.Dowlin.Family.Equivalence
import Canon.Lemmas.Dowlin.Family.Grading
import Canon.Lemmas.Dowlin.Family.Push
import Canon.Lemmas.Dowlin.Family.Retract
import Canon.Lemmas.Dowlin.Family.Triangular
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Gradings under operations

Each operation on families carries a grading of the family to a grading of the result.  An
equivalence is graded by gradings of its two sides if its maps preserve them; the operations on
equivalences and composition keep this property, and at the constant terms a graded equivalence
is a map of degree zero.

## Main declarations

* `Dowlin.IsTotalDegree.rename`.
* `Dowlin.Family.coneGrading`, `Dowlin.Family.IsGraded.cone`, and the same for the other
  operations on families.
* `Dowlin.Family.Equivalence.IsGraded`, preserved by the operations on equivalences.
* `Dowlin.Family.Equivalence.IsGraded.isShift_map`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

variable {K : Type*} [CommRing K] {σ : Type*} {m : ℕ}

namespace IsTotalDegree

variable {d : ℤ}

/-- The degree of a constant is that of its polynomial, whatever the number of blocks. -/
theorem C_iff {r : MvPolynomial σ K} :
    IsTotalDegree d (C r : MvPolynomial (Fin m) (MvPolynomial σ K)) ↔
      ∀ b, coeff b r ≠ 0 → (b.degree : ℤ) = d := by
  classical
  refine ⟨fun h b hb => ?_, fun h a b hb => ?_⟩
  · simpa using h 0 b (by rwa [coeff_C, if_pos rfl])
  · rw [coeff_C] at hb
    split_ifs at hb with ha
    · simp [← ha, h b hb]
    · exact absurd (coeff_zero b) hb

variable {P : MvPolynomial (Fin m) (MvPolynomial σ K)}

/-- Renaming the variables of the blocks keeps the degree. -/
theorem rename {m' : ℕ} {e : Fin m → Fin m'} (he : Injective e) (hP : IsTotalDegree d P) :
    IsTotalDegree d (MvPolynomial.rename e P) := by
  intro a b h
  obtain ⟨a', rfl, ha'⟩ := coeff_rename_ne_zero e P a fun h0 => h (by rw [h0, coeff_zero])
  rw [coeff_rename_mapDomain e he] at h
  rw [Finsupp.degree_mapDomain]
  exact hP a' b h

/-- An entry of the identity matrix has degree zero on the diagonal. -/
theorem one_apply {ι : Type*} [DecidableEq ι] (h : ι → ℤ) (x y : ι) :
    IsTotalDegree (h y - h x)
      ((1 : Matrix ι ι (MvPolynomial (Fin m) (MvPolynomial σ K))) x y) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [one_apply_eq, sub_self]
    exact IsTotalDegree.one
  · rw [one_apply_ne hxy]
    exact IsTotalDegree.zero

end IsTotalDegree

namespace Family

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {F : Family (MvPolynomial σ K) m ι} {g : (Fin m → Bool) → ι → ℤ} {κ : MvPolynomial σ K}

namespace IsGraded

/-- The negative of a graded family is graded. -/
theorem negFamily (hF : F.IsGraded g) : F.negFamily.IsGraded g :=
  ⟨fun c x y => (hF.mat c x y).neg, hF.gauge, hF.slope⟩

/-- A change of signs of the basis by elements of degree zero keeps the grading. -/
theorem twist (hF : F.IsGraded g) {u : ι → MvPolynomial σ K} (hu : ∀ x, u x * u x = 1)
    (hu' : ∀ x, IsTotalDegree 0 (C (u x) : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    (F.twist u hu).IsGraded g where
  mat c x y := by
    simp only [Family.twist, diagonal_mul, mul_diagonal]
    exact (((hu' x).mul (hF.mat c x y)).mul (hu' y)).of_eq (by ring)
  gauge := hF.gauge
  slope := hF.slope

/-- A family read along an injection of its blocks is graded by the grading read along it. -/
theorem push {k : ℕ} {F : Family (MvPolynomial σ K) k ι} {g : (Fin k → Bool) → ι → ℤ}
    {e : Fin k → Fin m} {he : Injective e} (hF : F.IsGraded g) :
    (F.push e he).IsGraded fun c => g (c ∘ e) where
  mat c x y := (hF.mat (c ∘ e) x y).rename he
  gauge c i x := by
    simp only [Family.push]
    by_cases hi : ∃ t, e t = i
    · obtain ⟨t, rfl⟩ := hi
      rw [update_comp_eq_of_injective c he t, update_comp_eq_of_injective c he t, he.extend_apply,
        IsTotalDegree.C_iff]
      exact IsTotalDegree.C_iff.1 (hF.gauge (c ∘ e) t x)
    · rw [extend_apply' _ _ _ hi, update_comp_eq_of_forall_ne c _ fun t ht => hi ⟨t, ht⟩,
        update_comp_eq_of_forall_ne c _ fun t ht => hi ⟨t, ht⟩, sub_self, map_one]
      exact IsTotalDegree.one
  slope i b := by
    simp only [Family.push]
    by_cases hi : ∃ t, e t = i
    · obtain ⟨t, rfl⟩ := hi
      rw [he.extend_apply, IsTotalDegree.C_iff]
      exact IsTotalDegree.C_iff.1 (hF.slope t b)
    · rw [extend_apply' _ _ _ hi, Pi.zero_apply, Pi.zero_apply, map_zero]
      exact IsTotalDegree.zero

/-- The slopes after evaluation at a block have degree one. -/
theorem update_slope (hF : F.IsGraded g) (j i : Fin m) (b : Bool) :
    IsTotalDegree 1
      (C (update F.slope j 0 i b) : MvPolynomial (Fin m) (MvPolynomial σ K)) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [update_self, Pi.zero_apply, map_zero]
    exact IsTotalDegree.zero
  · rw [update_of_ne hij]
    exact hF.slope i b

/-- The intertwiners after evaluation at the choice `b` of a block. -/
theorem update_gauge (hF : F.IsGraded g) (j i : Fin m) (b : Bool) (c : Fin m → Bool) (x : ι) :
    IsTotalDegree (g (update (update c i true) j b) x - g (update (update c i false) j b) x)
      (C ((if i = j then fun _ => 1 else F.gauge i) x) :
        MvPolynomial (Fin m) (MvPolynomial σ K)) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [update_idem, update_idem, sub_self, if_pos rfl, map_one]
    exact IsTotalDegree.one
  · rw [if_neg hij, update_comm hij, update_comm hij]
    exact hF.gauge (update c j b) i x

/-- The value at a choice of a block is graded. -/
theorem evalAt (hF : F.IsGraded g)
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) (j : Fin m) (b : Bool) :
    (F.evalAt κ j b).IsGraded fun c => g (update c j b) where
  mat c x y := hF.evalMat hκ j c b x y
  gauge c i x := hF.update_gauge j i b c x
  slope i b' := hF.update_slope j i b'

end IsGraded

/-- The grading of the cone at the block `j`. -/
def coneGrading (g : (Fin m → Bool) → ι → ℤ) (j : Fin m) (c : Fin m → Bool) : ι ⊕ ι → ℤ :=
  Sum.elim (fun x => g (update c j false) x + 1) fun x => g (update c j true) x

namespace IsGraded

/-- The cone at a block is graded. -/
theorem cone (hF : F.IsGraded g)
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) (j : Fin m) :
    (F.cone κ j).IsGraded (coneGrading g j) where
  mat c p q := by
    rcases p with x | x <;> rcases q with y | y <;>
      simp only [Family.cone, coneGrading, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply,
        Matrix.zero_apply]
    · exact (hF.evalMat hκ j c false x y).neg.of_eq (by ring)
    · exact (hF.edgeMap hκ j c x y).of_eq (by ring)
    · exact IsTotalDegree.zero
    · exact hF.evalMat hκ j c true x y
  gauge c i p := by
    rcases p with x | x <;> simp only [Family.cone, coneGrading, Sum.elim_inl, Sum.elim_inr]
    · exact (hF.update_gauge j i false c x).of_eq (by ring)
    · exact hF.update_gauge j i true c x
  slope i b := hF.update_slope j i b

/-- The extension by a pair of scalars of degrees `a` and `2 - a` is graded. -/
theorem pair (hF : F.IsGraded g) {f f' : MvPolynomial σ K} {a : ℤ}
    (hf : IsTotalDegree a (C f : MvPolynomial (Fin m) (MvPolynomial σ K)))
    (hf' : IsTotalDegree (2 - a) (C f' : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    (F.pair f f').IsGraded fun c => Sum.elim (g c) fun x => g c x + a - 1 where
  mat c p q := by
    rcases p with x | x <;> rcases q with y | y <;>
      simp only [Family.pair, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
    · exact hF.mat c x y
    · exact (hf.mul (IsTotalDegree.one_apply (g c) x y)).of_eq (by ring)
    · exact (hf'.mul (IsTotalDegree.one_apply (g c) x y)).of_eq (by ring)
    · exact (hF.mat c x y).neg.of_eq (by ring)
  gauge c i p := by
    rcases p with x | x <;> simp only [Family.pair, Sum.elim_inl, Sum.elim_inr]
    · exact hF.gauge c i x
    · exact (hF.gauge c i x).of_eq (by ring)
  slope := hF.slope

variable {Φ : (Fin m → Bool) → Matrix ι' ι (MvPolynomial (Fin m) (MvPolynomial σ K))}
  {π : (Fin m → Bool) → Matrix ι ι' (MvPolynomial (Fin m) (MvPolynomial σ K))}
  {u : Fin m → ι' → MvPolynomial σ K} {g' : (Fin m → Bool) → ι' → ℤ}
  {h : IsRetraction F Φ π u}

/-- A retract along maps that keep the gradings is graded. -/
theorem retract (hF : F.IsGraded g)
    (hΦ : ∀ c x y, IsTotalDegree (g c y - g' c x) (Φ c x y))
    (hπ : ∀ c x y, IsTotalDegree (g' c y - g c x) (π c x y))
    (hu : ∀ c i x, IsTotalDegree (g' (update c i true) x - g' (update c i false) x)
      (C (u i x) : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    (F.retract h).IsGraded g' where
  mat c x y := by
    simp only [Family.retract, Matrix.mul_apply, Finset.sum_mul]
    exact IsTotalDegree.sum fun z _ => IsTotalDegree.sum fun w _ =>
      (((hΦ c x w).mul (hF.mat c w z)).mul (hπ c z y)).of_eq (by ring)
  gauge := hu
  slope := hF.slope

end IsGraded

namespace Equivalence

variable {G : Family (MvPolynomial σ K) m ι'} {E : Equivalence F G}
  {g' : (Fin m → Bool) → ι' → ℤ}

/-- An equivalence is graded by `g`, `g'`: both sides are graded and the maps keep the degrees. -/
structure IsGraded (E : Equivalence F G) (g : (Fin m → Bool) → ι → ℤ)
    (g' : (Fin m → Bool) → ι' → ℤ) : Prop where
  source : F.IsGraded g
  target : G.IsGraded g'
  map : ∀ c x y, IsTotalDegree (g' c y - g c x) (E.map c x y)

namespace IsGraded

/-- The grading of the cone of a graded equivalence. -/
theorem coneFamily (h : E.IsGraded g g') :
    E.coneFamily.IsGraded fun c => Sum.elim (g c) fun y => g' c y - 1 where
  mat c p q := by
    rcases p with x | x <;> rcases q with y | y <;>
      simp only [Equivalence.coneFamily, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply,
        Matrix.zero_apply]
    · exact h.source.mat c x y
    · exact (h.map c x y).of_eq (by ring)
    · exact IsTotalDegree.zero
    · exact (h.target.mat c x y).neg.of_eq (by ring)
  gauge c i p := by
    rcases p with x | x <;> simp only [Equivalence.coneFamily, Sum.elim_inl, Sum.elim_inr]
    · exact h.source.gauge c i x
    · exact (h.target.gauge c i x).of_eq (by ring)
  slope := h.source.slope

/-- The equivalence of a graded contractible cone is graded. -/
theorem ofFamily {L : Family (MvPolynomial σ K) m (ι ⊕ ι')} {hL : L.IsContractible}
    {hω : G.omega = F.omega} {hs : G.slope = F.slope}
    {h₁₁ : ∀ c, (L.mat c).toBlocks₁₁ = F.mat c} {h₂₁ : ∀ c, (L.mat c).toBlocks₂₁ = 0}
    {h₂₂ : ∀ c, (L.mat c).toBlocks₂₂ = -G.mat c}
    {hg : ∀ i, L.gauge i = Sum.elim (F.gauge i) (G.gauge i)}
    {l : (Fin m → Bool) → ι ⊕ ι' → ℤ} (hLl : L.IsGraded l) (hF : F.IsGraded g)
    (hG : G.IsGraded g') (hl : ∀ c x, l c (Sum.inl x) = g c x)
    (hl' : ∀ c y, l c (Sum.inr y) = g' c y - 1) :
    (Equivalence.ofFamily L hL hω hs h₁₁ h₂₁ h₂₂ hg).IsGraded g g' :=
  ⟨hF, hG, fun c x y => (hLl.mat c (Sum.inl x) (Sum.inr y)).of_eq (by rw [hl, hl']; ring)⟩

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- The signs of the doubled cone have degree zero. -/
theorem isTotalDegree_targetSign (x : (ι ⊕ ι) ⊕ (ι' ⊕ ι')) :
    IsTotalDegree 0
      (C (targetSign x : MvPolynomial σ K) : MvPolynomial (Fin m) (MvPolynomial σ K)) := by
  rcases x with x | x | x <;> simp only [targetSign, Sum.elim_inl, Sum.elim_inr, map_neg, map_one]
  exacts [IsTotalDegree.one, IsTotalDegree.one, IsTotalDegree.one.neg]

/-- Evaluation at a choice keeps an equivalence graded. -/
theorem evalAt (h : E.IsGraded g g')
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) (j : Fin m) (b : Bool) :
    (E.evalAt κ j b).IsGraded (fun c => g (update c j b)) fun c => g' (update c j b) :=
  ofFamily (h.coneFamily.evalAt hκ j b) (h.source.evalAt hκ j b) (h.target.evalAt hκ j b)
    (fun _ _ => rfl) fun _ _ => rfl

/-- The cone at a block keeps an equivalence graded. -/
theorem cone (h : E.IsGraded g g')
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) (j : Fin m) :
    (E.cone κ j).IsGraded (coneGrading g j) (coneGrading g' j) :=
  ofFamily (((h.coneFamily.cone hκ j).reindex _).twist targetSign_mul_self isTotalDegree_targetSign)
    (h.source.cone hκ j) (h.target.cone hκ j)
    (fun c x => by rcases x with x | x <;> simp [coneGrading])
    fun c y => by rcases y with y | y <;> simp [coneGrading]

/-- Extension by a pair keeps an equivalence graded. -/
theorem pair (h : E.IsGraded g g') {f f' : MvPolynomial σ K} {a : ℤ}
    (hf : IsTotalDegree a (C f : MvPolynomial (Fin m) (MvPolynomial σ K)))
    (hf' : IsTotalDegree (2 - a) (C f' : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    (E.pair f f').IsGraded (fun c => Sum.elim (g c) fun x => g c x + a - 1)
      fun c => Sum.elim (g' c) fun x => g' c x + a - 1 :=
  ofFamily (((h.coneFamily.pair hf hf').reindex _).twist targetSign_mul_self
      isTotalDegree_targetSign) (h.source.pair hf hf') (h.target.pair hf hf')
    (fun c x => by rcases x with x | x <;> simp)
    fun c y => by rcases y with y | y <;> simp; ring

/-- Negation keeps an equivalence graded. -/
theorem negFamily (h : E.IsGraded g g') : E.negFamily.IsGraded g g' :=
  ofFamily (h.coneFamily.negFamily.twist _ fun x => by
      rcases x with x | x <;> simp only [Sum.elim_inl, Sum.elim_inr, map_neg, map_one]
      exacts [IsTotalDegree.one, IsTotalDegree.one.neg])
    h.source.negFamily h.target.negFamily (fun _ _ => rfl) fun _ _ => rfl

/-- A change of signs of the bases keeps an equivalence graded. -/
theorem twist (h : E.IsGraded g g') {u : ι → MvPolynomial σ K} (hu : ∀ x, u x * u x = 1)
    {u' : ι' → MvPolynomial σ K} (hu' : ∀ x, u' x * u' x = 1)
    (hd : ∀ x, IsTotalDegree 0 (C (u x) : MvPolynomial (Fin m) (MvPolynomial σ K)))
    (hd' : ∀ x, IsTotalDegree 0 (C (u' x) : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    (E.twist u hu u' hu').IsGraded g g' :=
  ofFamily (h.coneFamily.twist _ fun x => by rcases x with x | x <;> simp [hd, hd'])
    (h.source.twist hu hd) (h.target.twist hu' hd') (fun _ _ => rfl) fun _ _ => rfl

/-- The composite of graded equivalences is graded. -/
theorem trans (h : E.IsGraded g g') {ι'' : Type} [Fintype ι''] [DecidableEq ι'']
    {H : Family (MvPolynomial σ K) m ι''} {E' : Equivalence G H}
    {g'' : (Fin m → Bool) → ι'' → ℤ} (h' : E'.IsGraded g' g'') : (E.trans E').IsGraded g g'' :=
  ⟨h.source, h'.target, fun c x y => by
    simp only [Equivalence.trans, Matrix.mul_apply]
    exact IsTotalDegree.sum fun z _ => ((h.map c x z).mul (h'.map c z y)).of_eq (by ring)⟩

/-- The equivalence of a retract along maps that keep the gradings is graded. -/
theorem retractEquivalence
    {Φ : (Fin m → Bool) → Matrix ι' ι (MvPolynomial (Fin m) (MvPolynomial σ K))}
    {π : (Fin m → Bool) → Matrix ι ι' (MvPolynomial (Fin m) (MvPolynomial σ K))}
    {u : Fin m → ι' → MvPolynomial σ K} {h : IsRetraction F Φ π u} (hF : F.IsGraded g)
    (hΦ : ∀ c x y, IsTotalDegree (g c y - g' c x) (Φ c x y))
    (hπ : ∀ c x y, IsTotalDegree (g' c y - g c x) (π c x y))
    (hu : ∀ c i x, IsTotalDegree (g' (update c i true) x - g' (update c i false) x)
      (C (u i x) : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    (F.retractEquivalence h).IsGraded g' g :=
  ⟨hF.retract hΦ hπ hu, hF, hΦ⟩

/-- At the constant terms a graded equivalence is a map of degree zero. -/
theorem isShift_map [Fintype σ] (h : E.IsGraded g g') (c : Fin m → Bool) :
    IsShift (g c) (g' c) 0 ((E.map c).map constantCoeff) := by
  intro x y e he
  have hd := h.map c x y 0 e (by simpa [constantCoeff_eq] using he)
  rw [map_zero, Finsupp.degree_eq_sum] at hd
  push_cast at hd
  omega

end IsGraded

/-- The map of the homotopy equivalence at the constant terms. -/
theorem toMap_homotopyEquivalence {R : Type*} [CommRing R] {ι ι' : Type} [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {F : Family R m ι} {G : Family R m ι'}
    (E : Equivalence F G) (c : Fin m → Bool) :
    (E.homotopyEquivalence c).toMap = ((E.map c).map constantCoeff).vecMulLinear := by
  unfold homotopyEquivalence homotopyEquivalenceOfContractible
  dsimp only
  generalize_proofs
  casesm* _ ∧ _
  rfl

end Equivalence

/-- Renaming the index type is a graded equivalence. -/
theorem isGraded_equivalenceReindex (hF : F.IsGraded g) (e : ι ≃ ι') :
    (F.equivalenceReindex e).IsGraded g fun c y => g c (e.symm y) :=
  ⟨hF, hF.reindex e, fun c x y => IsTotalDegree.one_apply (g c) x (e.symm y)⟩

end Family

end Dowlin
