/-
The tensor product of the two-term complexes of several crossings and its summands.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CrossingTensor.TwoTerms
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor products of two-term complexes

A functor on the choices of one of two terms for each of `n` crossings is a multilinear operation
at `n` complexes with two terms each.  The value of the operation at these complexes is their
tensor product: the total complex of the complex of the first crossing, whose two terms are the
tensor products of the others.  It is the direct sum of the values at the choices, and its
differential is the sum of the steps of the single crossings, each negated once for every later
crossing whose term has an odd height.

## Main definitions

* `ClarkMorrisonWalker.CrossingTensor.tensor`: the tensor product.

## Main results

* `ClarkMorrisonWalker.CrossingTensor.exists_isSummands`: its summands and its differential.
* `ClarkMorrisonWalker.CrossingTensor.nonempty_iso`: they determine it.
-/

open CategoryTheory Limits ComplexShape HomologicalComplex

universe v u

noncomputable section

namespace ClarkMorrisonWalker.CrossingTensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The choices for all crossings, made of one for the first and those for the others. -/
def choices (n : ℕ) (b : Bool) : (Fin n → Bool) ⥤ (Fin (n + 1) → Bool) where
  obj s := Fin.cons b s
  map f := Fin.cases (𝟙 b) f
  map_id _ := funext fun _ => Subsingleton.elim _ _
  map_comp _ _ := funext fun _ => Subsingleton.elim _ _

/-- The step of the first crossing. -/
def step (n : ℕ) : choices n false ⟶ choices n true where
  app s := Fin.cases (homOfLE (Bool.false_le _)) fun i => 𝟙 (s i)
  naturality _ _ _ := funext fun _ => Subsingleton.elim _ _

variable (C) in
/-- The values at the two terms of the first crossing, with the step between them. -/
def firstArrow (n : ℕ) : ((Fin (n + 1) → Bool) ⥤ C) ⥤ Arrow ((Fin n → Bool) ⥤ C) where
  obj P := Arrow.mk (Functor.whiskerRight (step n) P)
  map α := Arrow.homMk (Functor.whiskerLeft _ α) (Functor.whiskerLeft _ α)

/-- The **tensor product** of complexes with two terms, in the heights `k c` and `k c + 1`, under an
operation of `n` variables.  The differential of a factor is negated once for each later factor in
odd height. -/
def tensor : ∀ {n : ℕ} (_ : Fin n → ℤ), ((Fin n → Bool) ⥤ C) ⥤ CochainComplex C ℤ
  | 0, _ => (evaluation _ C).obj Fin.elim0 ⋙ HomologicalComplex.single C (up ℤ) 0
  | n + 1, k => firstArrow C n ⋙ (tensor (Fin.tail k)).mapArrow ⋙ pair (k 0)

/-- The height of a choice: the sum of the heights of its terms. -/
def height {n : ℕ} (k : Fin n → ℤ) (s : Fin n → Bool) : ℤ := ∑ c, (k c + if s c then 1 else 0)

/-- The sum of the heights of the terms at later crossings. -/
def later {n : ℕ} (k : Fin n → ℤ) (s : Fin n → Bool) (c : Fin n) : ℤ :=
  ∑ x with c < x, (k x + if s x then 1 else 0)

/-- The step of one crossing. -/
def edge {n : ℕ} (s : Fin n → Bool) (c : Fin n) : s ⟶ Function.update s c true := fun i =>
  homOfLE (by by_cases h : i = c <;> simp [h, Bool.le_true])

/-- A step raises the height by one. -/
theorem height_update {n : ℕ} (k : Fin n → ℤ) {s : Fin n → Bool} {c : Fin n} (h : s c = false) :
    height k (Function.update s c true) = height k s + 1 := by
  rw [height, height, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · simp [h]
  · intro b _ hb
    simp [hb]
  · simp

/-- The height of a choice in terms of the first crossing and the others. -/
theorem height_cons {n : ℕ} (k : Fin (n + 1) → ℤ) (s : Fin (n + 1) → Bool) :
    height k s = height (Fin.tail k) (Fin.tail s) + (k 0 + if s 0 then 1 else 0) := by
  rw [height, Fin.sum_univ_succ, add_comm]
  rfl

/-- All other crossings are later than the first one. -/
theorem later_cons_zero {n : ℕ} (k : Fin (n + 1) → ℤ) (b : Bool) (s : Fin n → Bool) :
    later k (Fin.cons b s) 0 = height (Fin.tail k) s := by
  rw [later, Finset.sum_filter, Fin.sum_univ_succ]
  simp [height, Fin.tail]

/-- The first crossing is not later than any other. -/
theorem later_cons_succ {n : ℕ} (k : Fin (n + 1) → ℤ) (b : Bool) (s : Fin n → Bool) (c : Fin n) :
    later k (Fin.cons b s) c.succ = later (Fin.tail k) s c := by
  rw [later, later, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.tail]

variable (C) in
/-- Maps from the values at the choices to the tensor product. -/
abbrev Terms {n : ℕ} (k : Fin n → ℤ) : Type _ :=
  ∀ (P : (Fin n → Bool) ⥤ C) (s : Fin n → Bool) (r : ℤ), height k s = r →
    (P.obj s ⟶ ((tensor k).obj P).X r)

/-- The tensor product is naturally the direct sum of the values at the choices, and its
differential is the signed sum of the steps. -/
structure IsSummands {n : ℕ} {k : Fin n → ℤ} (ι : Terms C k) : Prop where
  map : ∀ {P Q} (α : P ⟶ Q) s r h, ι P s r h ≫ ((tensor k).map α).f r = α.app s ≫ ι Q s r h
  existsUnique : ∀ P r {A : C} (a : ∀ s, height k s = r → (P.obj s ⟶ A)),
    ∃! φ, ∀ s h, ι P s r h ≫ φ = a s h
  d : ∀ P s r h, ι P s r h ≫ ((tensor k).obj P).d r (r + 1) = ∑ c, if h' : s c = false then
    (later k s c).negOnePow • P.map (edge s c) ≫
      ι P (Function.update s c true) (r + 1) (by rw [height_update k h', h]) else 0

section zero

/-- The value of an operation without variables as a complex in the degree `0`. -/
def point (P : (Fin 0 → Bool) ⥤ C) (s : Fin 0 → Bool) {r : ℤ} (h : r = 0) :
    P.obj s ⟶ ((HomologicalComplex.single C (up ℤ) 0).obj (P.obj Fin.elim0)).X r :=
  P.map (eqToHom (Subsingleton.elim s Fin.elim0)) ≫ (singleObjXIsoOfEq (up ℤ) 0 _ r h).inv

/-- The value is natural. -/
theorem point_map {P Q : (Fin 0 → Bool) ⥤ C} (α : P ⟶ Q) (s : Fin 0 → Bool) {r : ℤ} (h : r = 0) :
    point P s h ≫ ((HomologicalComplex.single C (up ℤ) 0).map (α.app Fin.elim0)).f r =
      α.app s ≫ point Q s h := by
  subst h
  rw [point, point, single_map_f_self, ← NatTrans.naturality_assoc, Category.assoc]
  exact congrArg _ (Iso.inv_hom_id_assoc _ _)

/-- The complex has no other term. -/
theorem existsUnique_point (P : (Fin 0 → Bool) ⥤ C) (r : ℤ) {A : C}
    (a : ∀ s : Fin 0 → Bool, r = 0 → (P.obj s ⟶ A)) :
    ∃! φ : ((HomologicalComplex.single C (up ℤ) 0).obj (P.obj Fin.elim0)).X r ⟶ A,
      ∀ s h, point P s h ≫ φ = a s h := by
  by_cases h : r = 0
  · subst h
    refine ⟨(singleObjXSelf (up ℤ) 0 _).hom ≫ a Fin.elim0 rfl, fun s h => ?_, fun φ hφ => ?_⟩
    · obtain rfl := Subsingleton.elim s Fin.elim0
      rw [point, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
      exact Iso.inv_hom_id_assoc _ _
    · refine (Iso.inv_comp_eq _).1 (Eq.trans ?_ (hφ Fin.elim0 rfl))
      rw [point, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
  · exact ⟨0, fun s hs => (h hs).elim, fun φ _ => (isZero_single_obj_X _ _ _ r h).eq_of_src _ _⟩

end zero

section succ

variable {n : ℕ} {k : Fin (n + 1) → ℤ}

/-- The summands of the tensor products of the later crossings, in the total complex of the two. -/
def rowTerm (ι : Terms C (Fin.tail k)) (P : (Fin (n + 1) → Bool) ⥤ C) (s : Fin n → Bool) (r : ℤ) :
    ∀ b : Bool, height (Fin.tail k) s + (k 0 + if b then 1 else 0) = r →
      ((choices n b ⋙ P).obj s ⟶ ((tensor k).obj P).X r)
  | false, h => ι (choices n false ⋙ P) s _ rfl ≫
      inl ((tensor (Fin.tail k)).mapArrow.obj ((firstArrow C n).obj P)) (k 0) (by simpa using h)
  | true, h => ι (choices n true ⋙ P) s _ rfl ≫
      inr ((tensor (Fin.tail k)).mapArrow.obj ((firstArrow C n).obj P)) (k 0) h

/-- A choice is made of those for the first crossing and for the others. -/
def toCons (s : Fin (n + 1) → Bool) : s ⟶ (choices n (s 0)).obj (Fin.tail s) :=
  eqToHom (Fin.cons_self_tail s).symm

/-- The summand of a choice for all crossings. -/
def summand (ι : Terms C (Fin.tail k)) : Terms C k := fun P s r h =>
  P.map (toCons s) ≫ rowTerm ι P (Fin.tail s) r (s 0) ((height_cons k s).symm.trans h)

variable {ι : Terms C (Fin.tail k)}

/-- The summands at the first term of the first crossing, in any degree. -/
theorem rowTerm_false (P : (Fin (n + 1) → Bool) ⥤ C) {s : Fin n → Bool} {j r : ℤ}
    (hj : height (Fin.tail k) s = j) (h : j + k 0 = r) :
    ι (choices n false ⋙ P) s j hj ≫
      inl ((tensor (Fin.tail k)).mapArrow.obj ((firstArrow C n).obj P)) (k 0) h =
        rowTerm ι P s r false (by simpa [hj] using h) := by
  subst hj
  rfl

/-- The summands at the second term of the first crossing, in any degree. -/
theorem rowTerm_true (P : (Fin (n + 1) → Bool) ⥤ C) {s : Fin n → Bool} {j r : ℤ}
    (hj : height (Fin.tail k) s = j) (h : j + (k 0 + 1) = r) :
    ι (choices n true ⋙ P) s j hj ≫
      inr ((tensor (Fin.tail k)).mapArrow.obj ((firstArrow C n).obj P)) (k 0) h =
        rowTerm ι P s r true (by simpa [hj] using h) := by
  subst hj
  rfl

/-- A map to a choice before its summand. -/
theorem map_summand (P : (Fin (n + 1) → Bool) ⥤ C) {s t : Fin (n + 1) → Bool} {t' : Fin n → Bool}
    {r : ℤ} {b : Bool} (ht : t = Fin.cons b t') (f : s ⟶ t) (g : s ⟶ (choices n b).obj t')
    (h : height k t = r) (h') :
    P.map f ≫ summand ι P t r h = P.map g ≫ rowTerm ι P t' r b h' := by
  subst ht
  rw [summand, ← Category.assoc, ← P.map_comp]
  exact congrArg (P.map · ≫ _) (funext fun _ => Subsingleton.elim _ _)

/-- The summand of a choice made of two parts. -/
theorem summand_cons (P : (Fin (n + 1) → Bool) ⥤ C) (s : Fin n → Bool) {r : ℤ} (b : Bool)
    (h : height k (Fin.cons b s) = r) :
    summand ι P (Fin.cons b s) r h =
      rowTerm ι P s r b ((height_cons k (Fin.cons b s)).symm.trans h) := by
  have e := map_summand (ι := ι) P rfl (𝟙 (Fin.cons b s)) (𝟙 _) h
    ((height_cons k (Fin.cons b s)).symm.trans h)
  rw [P.map_id, Category.id_comp] at e
  exact e.trans ((congrArg (· ≫ _) (P.map_id _)).trans (Category.id_comp _))

/-- A sum over the steps of a choice made of two parts. -/
theorem sum_cons {M : Type*} [AddCommMonoid M] (b : Bool) (s : Fin n → Bool)
    (f : ∀ c : Fin (n + 1), (Fin.cons b s : Fin (n + 1) → Bool) c = false → M) :
    (∑ c, if h : (Fin.cons b s : Fin (n + 1) → Bool) c = false then f c h else 0) =
      (if h : b = false then f 0 h else 0) + ∑ c, if h : s c = false then f c.succ h else 0 :=
  Fin.sum_univ_succ _

variable (hι : IsSummands ι)

include hι

/-- The summands are natural. -/
theorem rowTerm_map {P Q : (Fin (n + 1) → Bool) ⥤ C} (α : P ⟶ Q) (s : Fin n → Bool) (r : ℤ) :
    ∀ (b : Bool) h, rowTerm ι P s r b h ≫ ((tensor k).map α).f r =
      α.app ((choices n b).obj s) ≫ rowTerm ι Q s r b h
  | false, h => by
    refine (Category.assoc _ _ _).trans ((congrArg _ (inl_map (k 0)
      ((tensor (Fin.tail k)).mapArrow.map ((firstArrow C n).map α)) _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hι.map
      (Functor.whiskerLeft (choices n false) α) s _ rfl)).trans (Category.assoc _ _ _))
  | true, h => by
    refine (Category.assoc _ _ _).trans ((congrArg _ (inr_map (k 0)
      ((tensor (Fin.tail k)).mapArrow.map ((firstArrow C n).map α)) _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hι.map
      (Functor.whiskerLeft (choices n true) α) s _ rfl)).trans (Category.assoc _ _ _))

/-- The tensor product is the direct sum of the summands of both terms of the first crossing. -/
theorem existsUnique_rowTerm (P : (Fin (n + 1) → Bool) ⥤ C) (r : ℤ) {A : C}
    (a : ∀ b s, height (Fin.tail k) s + (k 0 + if b then 1 else 0) = r →
      (P.obj ((choices n b).obj s) ⟶ A)) : ∃! φ, ∀ b s h, rowTerm ι P s r b h ≫ φ = a b s h := by
  choose φ hφ hφ' using fun j (h : j + k 0 = r) => hι.existsUnique (choices n false ⋙ P) j
    fun s hs => a false s (by simpa [hs] using h)
  choose ψ hψ hψ' using fun j (h : j + (k 0 + 1) = r) => hι.existsUnique (choices n true ⋙ P) j
    fun s hs => a true s (by simpa [hs] using h)
  refine (existsUnique_desc ((tensor (Fin.tail k)).mapArrow.obj ((firstArrow C n).obj P)) (k 0)
    φ ψ).imp fun χ hχ => ⟨?_, fun χ' hχ' => hχ.2 χ' ⟨fun j h => hφ' j h _ fun s hs => ?_,
      fun j h => hψ' j h _ fun s hs => ?_⟩⟩
  · rintro (_ | _) s h
    · exact (Category.assoc _ _ _).trans ((congrArg _ (hχ.1.1 _ _)).trans (hφ _ _ s rfl))
    · exact (Category.assoc _ _ _).trans ((congrArg _ (hχ.1.2 _ _)).trans (hψ _ _ s rfl))
  · subst hs
    exact (Category.assoc _ _ _).symm.trans (hχ' false s _)
  · subst hs
    exact (Category.assoc _ _ _).symm.trans (hχ' true s _)

/-- The differential at the second term of the first crossing. -/
theorem rowTerm_true_d (P : (Fin (n + 1) → Bool) ⥤ C) (s : Fin n → Bool) {r : ℤ} (h) :
    rowTerm ι P s r true h ≫ ((tensor k).obj P).d r (r + 1) =
      ∑ c, if h' : s c = false then (later (Fin.tail k) s c).negOnePow •
        P.map ((choices n true).map (edge s c)) ≫ rowTerm ι P (Function.update s c true) (r + 1)
          true (by rw [height_update _ h', ← h, add_right_comm]) else 0 := by
  refine (Category.assoc _ _ _).trans ((congrArg _ (inr_d _ (k 0) h
    ((add_right_comm _ _ _).trans (congrArg (· + 1) h)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hι.d _ s _ rfl)).trans ?_)
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun c _ => ?_)
  by_cases h' : s c = false
  · rw [dif_pos h', dif_pos h']
    exact (Linear.units_smul_comp _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (rowTerm_true P _ _))))
  · rw [dif_neg h', dif_neg h']
    exact zero_comp

/-- The differential at the first term of the first crossing. -/
theorem rowTerm_false_d (P : (Fin (n + 1) → Bool) ⥤ C) (s : Fin n → Bool) {r : ℤ} (h) (h') :
    rowTerm ι P s r false h ≫ ((tensor k).obj P).d r (r + 1) =
      (height (Fin.tail k) s).negOnePow • P.map ((step n).app s) ≫ rowTerm ι P s (r + 1) true h' +
        ∑ c, if h' : s c = false then (later (Fin.tail k) s c).negOnePow •
          P.map ((choices n false).map (edge s c)) ≫ rowTerm ι P (Function.update s c true) (r + 1)
            false (by rw [height_update _ h', ← h, add_right_comm]) else 0 := by
  have e : height (Fin.tail k) s + k 0 = r := by simpa using h
  refine (Category.assoc _ _ _).trans ((congrArg _ (inl_d _ (k 0) e
    ((add_right_comm _ _ _).trans (congrArg (· + 1) e)) h')).trans ?_)
  refine (Preadditive.comp_add _ _ _ _ _ _).trans ((add_comm _ _).trans (congrArg₂ _ ?_ ?_))
  · refine (Linear.comp_units_smul _ _ _).trans (congrArg _ ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hι.map
      (Functor.whiskerRight (step n) P) s _ rfl)).trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hι.d _ s _ rfl)).trans ?_)
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun c _ => ?_)
  by_cases h' : s c = false
  · rw [dif_pos h', dif_pos h']
    exact (Linear.units_smul_comp _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (rowTerm_false P _ _))))
  · rw [dif_neg h', dif_neg h']
    exact zero_comp

/-- The differential at the summand of a choice for all crossings. -/
theorem summand_d (P : (Fin (n + 1) → Bool) ⥤ C) (b : Bool) (s : Fin n → Bool) (r : ℤ)
    (h : height k (Fin.cons b s) = r) :
    summand ι P (Fin.cons b s) r h ≫ ((tensor k).obj P).d r (r + 1) = ∑ c,
      if h' : (Fin.cons b s : Fin (n + 1) → Bool) c = false then
        (later k (Fin.cons b s) c).negOnePow • P.map (edge (Fin.cons b s) c) ≫
          summand ι P (Function.update (Fin.cons b s) c true) (r + 1)
            (by rw [height_update k h', h]) else 0 := by
  have e (c : Fin n) (g : Fin.cons b s ⟶ (choices n b).obj (Function.update s c true)) (h₄ h₅) :
      (later k (Fin.cons b s) c.succ).negOnePow • P.map (edge (Fin.cons b s) c.succ) ≫
        summand ι P (Function.update (Fin.cons b s) c.succ true) (r + 1) h₄ =
      (later (Fin.tail k) s c).negOnePow • P.map g ≫
        rowTerm ι P (Function.update s c true) (r + 1) b h₅ := by
    rw [later_cons_succ, map_summand P (Fin.cons_update _ _ _ _).symm _ g _ h₅]
  refine (congrArg (· ≫ _) (summand_cons P s b h)).trans (Eq.trans ?_ (sum_cons b s _).symm)
  rcases b with _ | _
  · have h₄ : height (Fin.tail k) s + (k 0 + if true then 1 else 0) = r + 1 := by
      rw [← h, height_cons]
      simp [add_assoc]
    have e₀ (h₅) : (later k (Fin.cons false s) 0).negOnePow • P.map (edge (Fin.cons false s) 0) ≫
        summand ι P (Function.update (Fin.cons false s) 0 true) (r + 1) h₅ =
          (height (Fin.tail k) s).negOnePow • P.map ((step n).app s) ≫
            rowTerm ι P s (r + 1) true h₄ := by
      rw [later_cons_zero]
      exact congrArg _ (map_summand P (Fin.update_cons_zero _ _ _) _ ((step n).app s) _ h₄)
    rw [dif_pos rfl]
    refine (rowTerm_false_d hι P s _ h₄).trans (congrArg₂ (· + ·) (e₀ _).symm
      (Finset.sum_congr rfl fun c _ => ?_))
    by_cases h' : s c = false
    · rw [dif_pos h', dif_pos h']
      exact (e c _ _ _).symm
    · rw [dif_neg h', dif_neg h']
      rfl
  · rw [dif_neg Bool.noConfusion, zero_add]
    refine (rowTerm_true_d hι P s _).trans (Finset.sum_congr rfl fun c _ => ?_)
    by_cases h' : s c = false
    · rw [dif_pos h', dif_pos h']
      exact (e c _ _ _).symm
    · rw [dif_neg h', dif_neg h']
      rfl

end succ

variable (C) in
/-- **The tensor product is the direct sum of the values at the choices**, and its differential is
the sum of the steps of the single crossings, each negated once for every later crossing whose term
has an odd height. -/
theorem exists_isSummands : ∀ {n : ℕ} (k : Fin n → ℤ), ∃ ι : Terms C k, IsSummands ι
  | 0, k => by
    refine ⟨fun P s r h => point P s h.symm, fun α s r h => point_map α s h.symm,
      fun P r A a => ?_, fun P s r h => ?_⟩
    · exact (existsUnique_point P r fun s h => a s h.symm).imp fun φ hφ =>
        ⟨fun s h => hφ.1 s h.symm, fun ψ hψ => hφ.2 ψ fun s h => hψ s h.symm⟩
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact (congrArg _ (single_obj_d _ _ _ _ _)).trans comp_zero
  | n + 1, k => by
    obtain ⟨ι, hι⟩ := exists_isSummands (Fin.tail k)
    refine ⟨summand ι, fun α s r h => ?_, fun P r A a => ?_, fun P s r h => ?_⟩
    · rw [summand, summand, ← NatTrans.naturality_assoc, Category.assoc]
      exact congrArg _ (rowTerm_map hι α _ _ _ _)
    · refine (existsUnique_rowTerm hι P r fun b s h => a (Fin.cons b s)
        ((height_cons k _).trans h)).imp fun φ hφ => ⟨fun s h => ?_, fun ψ hψ => hφ.2 ψ
          fun b s h => ?_⟩
      · obtain ⟨b, s, rfl⟩ : ∃ b s', s = Fin.cons b s' := ⟨_, _, (Fin.cons_self_tail s).symm⟩
        exact (congrArg (· ≫ φ) (summand_cons P s b h)).trans (hφ.1 b s _)
      · exact (congrArg (· ≫ ψ) (summand_cons P s b _)).symm.trans (hψ _ _)
    · obtain ⟨b, s, rfl⟩ : ∃ b s', s = Fin.cons b s' := ⟨_, _, (Fin.cons_self_tail s).symm⟩
      exact summand_d hι P b s r h

/-- A complex with the summands and the differential of the tensor product is isomorphic to it. -/
theorem nonempty_iso {n : ℕ} (k : Fin n → ℤ) (P : (Fin n → Bool) ⥤ C) (K : CochainComplex C ℤ)
    (κ : ∀ s r, height k s = r → (P.obj s ⟶ K.X r))
    (h₁ : ∀ r (A : C) (a : ∀ s, height k s = r → (P.obj s ⟶ A)), ∃! φ, ∀ s h, κ s r h ≫ φ = a s h)
    (h₂ : ∀ s r h, κ s r h ≫ K.d r (r + 1) = ∑ c, if h' : s c = false then
      (later k s c).negOnePow • P.map (edge s c) ≫
        κ (Function.update s c true) (r + 1) (by rw [height_update k h', h]) else 0) :
    Nonempty (K ≅ (tensor k).obj P) := by
  obtain ⟨ι, hι⟩ := exists_isSummands C k
  choose f hf _ using fun r => h₁ r _ fun s h => ι P s r h
  choose g hg _ using fun r => hι.existsUnique P r fun s h => κ s r h
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun r => ⟨f r, g r, ?_, ?_⟩) ?_⟩
  · refine (h₁ r _ fun s h => κ s r h).unique (fun s h => ?_) fun s h => Category.comp_id _
    rw [← Category.assoc, hf, hg]
  · refine (hι.existsUnique P r fun s h => ι P s r h).unique (fun s h => ?_)
      fun s h => Category.comp_id _
    rw [← Category.assoc, hg, hf]
  · rintro r _ rfl
    refine (h₁ r _ fun s h => ι P s r h ≫ ((tensor k).obj P).d r (r + 1)).unique (fun s h => ?_)
      fun s h => ?_
    · rw [← Category.assoc]
      exact congrArg (· ≫ _) (hf r s h)
    · rw [← Category.assoc, h₂, hι.d, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h' : s c = false
      · rw [dif_pos h', dif_pos h', Linear.units_smul_comp, Category.assoc]
        exact congrArg (_ • P.map _ ≫ ·) (hf _ _ _)
      · rw [dif_neg h', dif_neg h', zero_comp]

end ClarkMorrisonWalker.CrossingTensor
