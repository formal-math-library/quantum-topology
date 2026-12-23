import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Simplicial objects from faces and degeneracies

The simplex category is presented by its cofaces and codegeneracies, subject to the simplicial
identities: the functor `SimplexCategoryGenRel.toSimplexCategory` from the category with these
generators and relations is full and faithful. So a functor out of `SimplexCategoryGenRel`
descends to the simplex category, and a simplicial object can be given by its objects of
simplices, its faces and its degeneracies, once these satisfy the simplicial identities.

* `SimplexCategoryGenRel.toSimplexCategory_map_injective`,
  `SimplexCategoryGenRel.toSimplexCategory_map_surjective`: the comparison functor is faithful
  and full.
* `SimplexCategoryGenRel.existsUnique_toSimplexCategory_map_eq`: over every morphism of the
  simplex category there is exactly one morphism of `SimplexCategoryGenRel`.
* `SimplexCategoryGenRel.descend`: the functor on `SimplexCategory` induced by a functor on
  `SimplexCategoryGenRel`.
* `CategoryTheory.SimplicialObject.ofFaceDegeneracy`: the simplicial object with given objects,
  faces and degeneracies; `ofFaceDegeneracy_δ`, `ofFaceDegeneracy_σ` give its faces and
  degeneracies back.
* `CategoryTheory.SimplicialObject.exists_iso_of_δ_σ`: a simplicial object is determined, up to
  a unique isomorphism with prescribed components, by its objects, faces and degeneracies.
-/

universe v u

open CategoryTheory

namespace SimplexCategoryGenRel

/-! ### Normal forms of composites of codegeneracies -/

/-- Two admissible lists of the same length whose standard composites of codegeneracies have the
same image in the simplex category are equal. -/
theorem standardσ_injective {m b : ℕ} {L L' : List ℕ} (hL : IsAdmissible m L)
    (hL' : IsAdmissible m L') (h : L.length = b) (h' : L'.length = b)
    (e : toSimplexCategory.map (standardσ L (m₁ := m + b) (m₂ := m) (by omega)) =
      toSimplexCategory.map (standardσ L' (m₁ := m + b) (m₂ := m) (by omega))) : L = L' := by
  have ev : ∀ j, j < m + b + 1 → simplicialEvalσ L j = simplicialEvalσ L' j := fun j hj => by
    rw [← simplicialEvalσ_of_isAdmissible L (m + b) m hL (by omega) j hj,
      ← simplicialEvalσ_of_isAdmissible L' (m + b) m hL' (by omega) j hj, e]
  refine hL.sortedLT.eq_of_mem_iff hL'.sortedLT fun j => ?_
  rw [mem_isAdmissible_iff L hL, mem_isAdmissible_iff L' hL', h, h']
  constructor
  · rintro ⟨hj, hv⟩
    exact ⟨hj, (ev j (by omega)).symm.trans (hv.trans (ev (j + 1) (by omega)))⟩
  · rintro ⟨hj, hv⟩
    exact ⟨hj, (ev j (by omega)).trans (hv.trans (ev (j + 1) (by omega)).symm)⟩

/-! ### Normal forms of composites of cofaces -/

/-- The composite `δ a₁ ≫ δ a₂ ≫ ⋯` of the cofaces listed in `L`, from `mk m₁` to `mk m₂`; an
entry that is out of range is read modulo the number of cofaces. -/
def standardδ (L : List ℕ) {m₁ m₂ : ℕ} (h : m₁ + L.length = m₂) : mk m₁ ⟶ mk m₂ :=
  match L with
  | .nil => eqToHom (by simp at h; rw [h])
  | .cons a t => δ (Fin.ofNat (m₁ + 2) a) ≫ standardδ t (m₁ := m₁ + 1) (by simp at h; omega)

/-- The map of natural numbers that the composite of the cofaces listed in `L` induces: each
entry `a`, in turn, shifts the numbers `≥ a` up by one. -/
def evalδ (L : List ℕ) (j : ℕ) : ℕ :=
  L.foldl (fun k a => if a ≤ k then k + 1 else k) j

/-- `evalδ` of a list with first entry `a` shifts by `a` first. -/
theorem evalδ_cons (a : ℕ) (L : List ℕ) (j : ℕ) :
    evalδ (a :: L) j = evalδ L (if a ≤ j then j + 1 else j) := rfl

/-- The monotone map underlying a standard composite of cofaces is `evalδ`, provided the entries
of the list are in range. -/
theorem toSimplexCategory_map_standardδ_apply (L : List ℕ) : ∀ {m₁ m₂ : ℕ}
    (h : m₁ + L.length = m₂) (_ : ∀ i (hi : i < L.length), L[i] < m₁ + i + 2) (j : ℕ)
    (hj : j < m₁ + 1),
    ((toSimplexCategory.map (standardδ L h)).toOrderHom ⟨j, hj⟩ : ℕ) = evalδ L j := by
  induction L with
  | nil =>
    intro m₁ m₂ h _ j hj
    simp at h; subst h
    rfl
  | cons a t ih =>
    intro m₁ m₂ h hL j hj
    have ha : a < m₁ + 2 := hL 0 (by simp)
    rw [standardδ, Functor.map_comp, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
      Function.comp_apply, evalδ_cons]
    have key : ((toSimplexCategory.map (δ (Fin.ofNat (m₁ + 2) a))).toOrderHom ⟨j, hj⟩ : ℕ) =
        if a ≤ j then j + 1 else j := by
      rw [toSimplexCategory_map_δ]
      change ((Fin.ofNat (m₁ + 2) a).succAbove ⟨j, hj⟩ : ℕ) = _
      have ha' : a % (m₁ + 1 + 1) = a := Nat.mod_eq_of_lt ha
      rw [Fin.succAbove]
      split_ifs with h1 h2 h2
      · have h1' : j < a := by
          have := Fin.lt_def.mp h1; simpa [Fin.val_castSucc, Fin.val_ofNat, ha'] using this
        omega
      · rfl
      · simp
      · have h1' : ¬ j < a := by
          have := mt Fin.lt_def.mpr h1; simpa [Fin.val_castSucc, Fin.val_ofNat, ha'] using this
        omega
    have hb : (if a ≤ j then j + 1 else j) < m₁ + 1 + 1 := by split_ifs <;> omega
    have := ih (m₁ := m₁ + 1) (m₂ := m₂) (by simp at h; omega)
      (fun i hi => by
        have h2 : t[i] < m₁ + (i + 1) + 2 := hL (i + 1) (by simp; omega)
        omega) _ hb
    have e : (toSimplexCategory.map (δ (Fin.ofNat (m₁ + 2) a))).toOrderHom ⟨j, hj⟩ =
        ⟨_, hb⟩ := Fin.ext key
    rw [e]
    exact this

/-- `evalδ L` fixes the numbers below all entries of `L`. -/
theorem evalδ_of_lt (L : List ℕ) (k : ℕ) (hk : ∀ b ∈ L, k < b) : evalδ L k = k := by
  induction L with
  | nil => rfl
  | cons b t ih =>
    rw [evalδ_cons, if_neg (by have := hk b (by simp); omega)]
    exact ih fun c hc => hk c (by simp [hc])

/-- `evalδ L` is strictly increasing. -/
theorem evalδ_strictMono (L : List ℕ) : StrictMono (evalδ L) := by
  induction L with
  | nil => exact strictMono_id
  | cons b t ih =>
    intro x y hxy
    rw [evalδ_cons, evalδ_cons]
    apply ih
    split_ifs <;> omega

/-- The entries of a strictly increasing list `L` are exactly the numbers that `evalδ L` omits. -/
theorem mem_iff_forall_evalδ_ne (L : List ℕ) (hL : L.Pairwise (· < ·)) (x : ℕ) :
    x ∈ L ↔ ∀ j, evalδ L j ≠ x := by
  induction L generalizing x with
  | nil => simp only [List.not_mem_nil, false_iff, not_forall, not_not]; exact ⟨x, rfl⟩
  | cons a t ih =>
    have hat : ∀ b ∈ t, a < b := (List.pairwise_cons.1 hL).1
    have ht := (List.pairwise_cons.1 hL).2
    simp only [List.mem_cons, evalδ_cons]
    constructor
    · rintro (rfl | hx) j
      · split_ifs with h
        · intro e
          have := (evalδ_strictMono t) (show x < j + 1 by omega)
          rw [e, evalδ_of_lt t x hat] at this
          omega
        · intro e
          have h1 := (evalδ_strictMono t) (show j < x by omega)
          rw [e, evalδ_of_lt t x hat] at h1
          omega
      · exact (ih ht x).1 hx _
    · intro hx
      by_contra hne
      push Not at hne
      obtain ⟨j, hj⟩ := not_forall_not.1 (mt (ih ht x).2 hne.2)
      by_cases hja : j < a
      · exact hx j (by rw [if_neg (by omega)]; exact hj)
      · by_cases hja' : j = a
        · subst hja'
          exact hne.1 (by rw [← hj, evalδ_of_lt t j hat])
        · exact hx (j - 1) (by rw [if_pos (by omega), Nat.sub_add_cancel (by omega)]; exact hj)

/-- Above the range of the source, `evalδ L` adds the length of `L`. -/
theorem evalδ_of_le (L : List ℕ) : ∀ (m₁ : ℕ), (∀ i (hi : i < L.length), L[i] < m₁ + i + 2) →
    ∀ j, m₁ + 1 ≤ j → evalδ L j = j + L.length := by
  induction L with
  | nil => intro _ _ j _; rfl
  | cons a t ih =>
    intro m₁ hL j hj
    have ha : a < m₁ + 2 := hL 0 (by simp)
    rw [evalδ_cons, if_pos (by omega), ih (m₁ + 1) (fun i hi => by
      have h2 : t[i] < m₁ + (i + 1) + 2 := hL (i + 1) (by simp; omega)
      omega) (j + 1) (by omega)]
    simp; omega

/-- Two strictly increasing lists in range, of the same length, whose standard composites of
cofaces have the same image in the simplex category are equal. -/
theorem standardδ_injective {m₁ b : ℕ} {L L' : List ℕ} (hL : L.Pairwise (· < ·))
    (hL' : L'.Pairwise (· < ·)) (h : L.length = b) (h' : L'.length = b)
    (rL : ∀ i (hi : i < L.length), L[i] < m₁ + i + 2)
    (rL' : ∀ i (hi : i < L'.length), L'[i] < m₁ + i + 2)
    (e : toSimplexCategory.map (standardδ L (m₁ := m₁) (m₂ := m₁ + b) (by omega)) =
      toSimplexCategory.map (standardδ L' (m₁ := m₁) (m₂ := m₁ + b) (by omega))) : L = L' := by
  have ev : ∀ j, evalδ L j = evalδ L' j := fun j => by
    by_cases hj : j < m₁ + 1
    · rw [← toSimplexCategory_map_standardδ_apply L (m₂ := m₁ + b) (by omega) rL j hj,
        ← toSimplexCategory_map_standardδ_apply L' (m₂ := m₁ + b) (by omega) rL' j hj, e]
    · rw [evalδ_of_le L m₁ rL j (by omega), evalδ_of_le L' m₁ rL' j (by omega), h, h']
  refine hL.eq_of_mem_iff hL' fun x => ?_
  rw [mem_iff_forall_evalδ_ne L hL, mem_iff_forall_evalδ_ne L' hL']
  simp only [ev]

/-- The entries of `L` are in range for a composite of cofaces starting at `mk m`: the `i`-th
entry is less than `m + i + 2`. -/
def InRangeδ (m : ℕ) (L : List ℕ) : Prop :=
  match L with
  | [] => True
  | a :: t => a < m + 2 ∧ InRangeδ (m + 1) t

/-- The bound on the `i`-th entry of a list that is in range. -/
theorem InRangeδ.getElem_lt (L : List ℕ) : ∀ (m : ℕ), InRangeδ m L →
    ∀ i (hi : i < L.length), L[i] < m + i + 2 := by
  induction L with
  | nil => intro m _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons a t ih =>
    intro m h i hi
    obtain ⟨ha, ht⟩ := h
    cases i with
    | zero => simpa using ha
    | succ i =>
      have := ih (m + 1) ht i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      omega

/-- `Fin.ofNat` of a number in range is that number. -/
theorem ofNat_eq_mk (m a : ℕ) (ha : a < m + 2) : (Fin.ofNat (m + 2) a : Fin (m + 2)) = ⟨a, ha⟩ :=
  Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt ha])

/-- The standard composite of cofaces depends only on the list. -/
theorem standardδ_congr {L L' : List ℕ} (e : L = L') {m₁ m₂ : ℕ} (h : m₁ + L.length = m₂) :
    standardδ L h = standardδ L' (e ▸ h) := by
  subst e
  rfl

/-- An entry of `simplicialInsert i L` is at least `i` or is an entry of `L`. -/
theorem le_or_mem_of_mem_simplicialInsert (L : List ℕ) : ∀ (i x : ℕ),
    x ∈ simplicialInsert i L → i ≤ x ∨ x ∈ L := by
  induction L with
  | nil =>
    intro i x hx
    simp only [simplicialInsert, List.mem_singleton] at hx
    exact Or.inl hx.ge
  | cons a t ih =>
    intro i x hx
    simp only [simplicialInsert] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.1 hx with rfl | hx'
      · exact Or.inl le_rfl
      · exact Or.inr hx'
    · rcases List.mem_cons.1 hx with rfl | hx'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih (i + 1) x hx' with h1 | h1
        · exact Or.inl (by omega)
        · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- Simplicial insertion keeps a list strictly increasing. -/
theorem pairwise_simplicialInsert (L : List ℕ) : ∀ i, L.Pairwise (· < ·) →
    (simplicialInsert i L).Pairwise (· < ·) := by
  induction L with
  | nil => intro i _; simp [simplicialInsert]
  | cons a t ih =>
    intro i hL
    have hat := (List.pairwise_cons.1 hL).1
    have ht := (List.pairwise_cons.1 hL).2
    simp only [simplicialInsert]
    split_ifs with h
    · refine List.pairwise_cons.2 ⟨fun x hx => ?_, hL⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact h
      · exact lt_trans h (hat x hx')
    · refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih (i + 1) ht⟩
      rcases le_or_mem_of_mem_simplicialInsert t (i + 1) x hx with h1 | h1
      · omega
      · exact hat x h1

/-- Simplicial insertion of an index in range keeps a list in range, one level down. -/
theorem inRangeδ_simplicialInsert (L : List ℕ) : ∀ m i, i < m + 2 → InRangeδ (m + 1) L →
    InRangeδ m (simplicialInsert i L) := by
  induction L with
  | nil => intro m i hi _; exact ⟨hi, trivial⟩
  | cons a t ih =>
    intro m i hi hL
    obtain ⟨ha, ht⟩ := hL
    simp only [simplicialInsert]
    split_ifs with h
    · exact ⟨hi, ha, ht⟩
    · exact ⟨by omega, ih (m + 1) (i + 1) (by omega) ht⟩

/-- Composing a coface with a standard composite of cofaces gives the standard composite of the
list with the index simplicially inserted. -/
theorem δ_comp_standardδ (L : List ℕ) : ∀ (m m₂ i : ℕ) (hi : i < m + 2)
    (h : m + 1 + L.length = m₂),
    δ (⟨i, hi⟩ : Fin (m + 2)) ≫ standardδ L (m₁ := m + 1) h =
      standardδ (simplicialInsert i L) (m₁ := m) (m₂ := m₂)
        (by rw [simplicialInsert_length]; omega) := by
  induction L with
  | nil =>
    intro m m₂ i hi h
    exact (congrArg (fun j => δ j ≫ standardδ [] (m₁ := m + 1) h) (ofNat_eq_mk m i hi)).symm
  | cons a t ih =>
    intro m m₂ i hi h
    have h' : m + 2 + t.length = m₂ := by simp at h; omega
    by_cases hia : i < a
    · have e : simplicialInsert i (a :: t) = i :: a :: t := by simp [simplicialInsert, hia]
      rw [standardδ_congr e]
      exact (congrArg (fun j => δ j ≫ standardδ (a :: t) (m₁ := m + 1) h)
        (ofNat_eq_mk m i hi)).symm
    · have e : simplicialInsert i (a :: t) = a :: simplicialInsert (i + 1) t := by
        simp [simplicialInsert, hia]
      rw [standardδ_congr e]
      have h1 : standardδ (a :: t) (m₁ := m + 1) h =
          δ (⟨a, by omega⟩ : Fin (m + 3)) ≫ standardδ t (m₁ := m + 2) h' :=
        congrArg (fun j => δ j ≫ standardδ t (m₁ := m + 2) h') (ofNat_eq_mk (m + 1) a (by omega))
      have h2 : standardδ (a :: simplicialInsert (i + 1) t) (m₁ := m) (m₂ := m₂) (e ▸ (by
            rw [simplicialInsert_length]; omega)) =
          δ (⟨a, by omega⟩ : Fin (m + 2)) ≫ standardδ (simplicialInsert (i + 1) t) (m₁ := m + 1)
            (by rw [simplicialInsert_length]; omega) :=
        congrArg (fun j => δ j ≫ standardδ (simplicialInsert (i + 1) t) (m₁ := m + 1)
          (by rw [simplicialInsert_length]; omega)) (ofNat_eq_mk m a (by omega))
      have h3 := ih (m + 1) m₂ (i + 1) (by omega) h'
      have h4 : δ (⟨i, hi⟩ : Fin (m + 2)) ≫ δ (⟨a, by omega⟩ : Fin (m + 3)) =
          δ (⟨a, by omega⟩ : Fin (m + 2)) ≫ δ (⟨i + 1, by omega⟩ : Fin (m + 3)) :=
        (δ_comp_δ_nat a i (by omega) hi (by omega)).symm
      refine h1 ▸ ?_
      refine Eq.trans ?_ h2.symm
      refine Eq.trans ?_ (congrArg (fun w => δ (⟨a, by omega⟩ : Fin (m + 2)) ≫ w) h3)
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (fun w => w ≫ standardδ t (m₁ := m + 2) h') h4)).trans (Category.assoc _ _ _)

/-- Every composite of cofaces is the standard composite of a strictly increasing list in
range. -/
theorem exists_normal_form_P_δ {x y : SimplexCategoryGenRel} (f : x ⟶ y) (hf : P_δ f) :
    ∃ (L : List ℕ) (h : x.len + L.length = y.len),
      L.Pairwise (· < ·) ∧ InRangeδ x.len L ∧ f = standardδ L h := by
  have hf' : faces.multiplicativeClosure' f := by
    rw [← MorphismProperty.multiplicativeClosure_eq_multiplicativeClosure']
    exact hf
  clear hf
  induction hf' with
  | of f hf =>
    obtain ⟨i⟩ := hf
    refine ⟨[i.val], rfl, List.pairwise_singleton _ _, ⟨i.isLt, trivial⟩, ?_⟩
    exact ((Category.comp_id _).symm.trans
      (congrArg (fun j => δ j ≫ 𝟙 _) (ofNat_eq_mk _ i.val i.isLt).symm))
  | id x => exact ⟨[], rfl, List.Pairwise.nil, trivial, rfl⟩
  | of_comp f g hf hg ih =>
    obtain ⟨i⟩ := hf
    obtain ⟨L, h, hp, hr, rfl⟩ := ih
    refine ⟨simplicialInsert i.val L, ?_, pairwise_simplicialInsert L _ hp,
      inRangeδ_simplicialInsert L _ _ i.isLt hr, ?_⟩
    · have h0 : ∀ k, (SimplexCategoryGenRel.mk k).len = k := fun _ => rfl
      rw [simplicialInsert_length]
      simp only [h0] at h ⊢
      omega
    · exact δ_comp_standardδ L _ _ i.val i.isLt h

/-! ### The comparison functor is full and faithful -/

/-- In the simplex category, a factorisation of a morphism as an epimorphism followed by a
monomorphism through a fixed object is unique. -/
theorem _root_.SimplexCategory.epi_comp_mono_unique {A B C : SimplexCategory} {e e' : A ⟶ B}
    {i i' : B ⟶ C} [Epi e] [Epi e'] [Mono i] [Mono i'] (h : e ≫ i = e' ≫ i') :
    e = e' ∧ i = i' := by
  have := strongEpi_of_epi e
  have sq : CommSq e' e i' i := ⟨h.symm⟩
  have hd1 : e ≫ sq.lift = e' := sq.fac_left
  have hd2 : sq.lift ≫ i' = i := sq.fac_right
  have : Mono sq.lift := mono_of_mono_fac hd2
  have hid := SimplexCategory.eq_id_of_mono sq.lift
  rw [hid] at hd1 hd2
  exact ⟨by simpa using hd1, by simpa using hd2.symm⟩

/-- Every morphism of `SimplexCategoryGenRel` is a standard composite of codegeneracies followed
by a standard composite of cofaces, the first mapped to an epimorphism and the second to a
monomorphism of the simplex category. -/
theorem exists_normal_form {a c : ℕ} (f : mk a ⟶ mk c) :
    ∃ (m : ℕ) (Ls Ld : List ℕ) (hσ : m + Ls.length = a) (hδ : m + Ld.length = c),
      IsAdmissible m Ls ∧ Ld.Pairwise (· < ·) ∧ InRangeδ m Ld ∧
      Epi (toSimplexCategory.map (standardσ Ls hσ)) ∧
      Mono (toSimplexCategory.map (standardδ Ld hδ)) ∧
      f = standardσ Ls hσ ≫ standardδ Ld hδ := by
  obtain ⟨z, e, i, he, hi, rfl⟩ := exists_P_σ_P_δ_factorization f
  have hE : Epi (toSimplexCategory.map e) := by
    have := isSplitEpi_toSimplexCategory_map_of_P_σ he
    infer_instance
  have hM : Mono (toSimplexCategory.map i) := by
    have := isSplitMono_toSimplexCategory_map_of_P_δ hi
    infer_instance
  obtain ⟨Ls, m, b, h₁, h₂, h, hLs, rfl⟩ := exists_normal_form_P_σ e he
  subst h₁
  obtain rfl : a = m + b := congrArg SimplexCategoryGenRel.len h₂
  obtain ⟨Ld, hδ, hp, hr, rfl⟩ := exists_normal_form_P_δ i hi
  exact ⟨m, Ls, Ld, by omega, hδ, hLs, hp, hr, hE, hM, rfl⟩

/-- The comparison functor to the simplex category is faithful: two morphisms of
`SimplexCategoryGenRel` with the same underlying monotone map are equal. -/
theorem toSimplexCategory_map_injective {a c : ℕ} (f g : mk a ⟶ mk c)
    (h : toSimplexCategory.map f = toSimplexCategory.map g) : f = g := by
  obtain ⟨m, Ls, Ld, hσ, hδ, hLs, hp, hr, hE, hM, rfl⟩ := exists_normal_form f
  obtain ⟨m', Ls', Ld', hσ', hδ', hLs', hp', hr', hE', hM', rfl⟩ := exists_normal_form g
  rw [Functor.map_comp, Functor.map_comp] at h
  obtain rfl : m = m' := by
    have h1 := SimplexCategory.image_eq (e := toSimplexCategory.map (standardσ Ls hσ))
      (i := toSimplexCategory.map (standardδ Ld hδ)) rfl
    have h2 := SimplexCategory.image_eq (e := toSimplexCategory.map (standardσ Ls' hσ'))
      (i := toSimplexCategory.map (standardδ Ld' hδ')) h.symm
    exact congrArg SimplexCategory.len (h1.symm.trans h2)
  obtain ⟨e1, e2⟩ := SimplexCategory.epi_comp_mono_unique h
  subst hσ
  subst hδ
  have hl : Ls'.length = Ls.length := by omega
  have hd : Ld'.length = Ld.length := by omega
  obtain rfl := standardσ_injective hLs hLs' rfl hl e1
  obtain rfl := standardδ_injective hp hp' rfl hd (hr.getElem_lt _ _) (hr'.getElem_lt _ _) e2
  rfl

/-- The comparison functor to the simplex category is full: every monotone map is a composite
of cofaces and codegeneracies. -/
theorem toSimplexCategory_map_surjective {x y : SimplexCategory} (f : x ⟶ y) :
    ∃ g : mk x.len ⟶ mk y.len, toSimplexCategory.map g = f := by
  let W : MorphismProperty SimplexCategory := fun x y f =>
    ∃ g : mk x.len ⟶ mk y.len, toSimplexCategory.map g = f
  have hW : W.IsMultiplicative :=
    { id_mem := fun x => ⟨𝟙 _, toSimplexCategory.map_id _⟩
      comp_mem := fun f g hf hg => by
        obtain ⟨f', rfl⟩ := hf
        obtain ⟨g', rfl⟩ := hg
        exact ⟨f' ≫ g', toSimplexCategory.map_comp _ _⟩ }
  have h := SimplexCategory.morphismProperty_eq_top W (fun i => ⟨δ i, rfl⟩) (fun i => ⟨σ i, rfl⟩)
  have : W f := by rw [h]; trivial
  exact this

/-! ### Descent along the comparison functor -/

/-- Over every morphism of the simplex category there is exactly one morphism of
`SimplexCategoryGenRel`. -/
theorem existsUnique_toSimplexCategory_map_eq {x y : SimplexCategory} (f : x ⟶ y) :
    ∃! g : mk x.len ⟶ mk y.len, toSimplexCategory.map g = f := by
  obtain ⟨g, hg⟩ := toSimplexCategory_map_surjective f
  exact ⟨g, hg, fun g' hg' => toSimplexCategory_map_injective _ _ (hg'.trans hg.symm)⟩

/-- The morphism of `SimplexCategoryGenRel` over a given morphism of the simplex category. -/
noncomputable def liftHom {x y : SimplexCategory} (f : x ⟶ y) : mk x.len ⟶ mk y.len :=
  Classical.choose (existsUnique_toSimplexCategory_map_eq f)

/-- `liftHom f` lies over `f`. -/
theorem toSimplexCategory_map_liftHom {x y : SimplexCategory} (f : x ⟶ y) :
    toSimplexCategory.map (liftHom f) = f :=
  (Classical.choose_spec (existsUnique_toSimplexCategory_map_eq f)).1

/-- `liftHom f` is the only morphism over `f`. -/
theorem liftHom_eq {x y : SimplexCategory} (f : x ⟶ y) (g : mk x.len ⟶ mk y.len)
    (h : toSimplexCategory.map g = f) : liftHom f = g :=
  ((Classical.choose_spec (existsUnique_toSimplexCategory_map_eq f)).2 g h).symm

variable {D : Type*} [Category D] (Φ : SimplexCategoryGenRel ⥤ D)

/-- The functor on the simplex category induced by a functor on `SimplexCategoryGenRel`: it
sends `⦋n⦌` to `Φ.obj (mk n)` and a morphism to the image under `Φ` of the morphism over it. -/
noncomputable def descend : SimplexCategory ⥤ D where
  obj x := Φ.obj (mk x.len)
  map f := Φ.map (liftHom f)
  map_id x := by
    rw [liftHom_eq (𝟙 x) (𝟙 _) (toSimplexCategory.map_id _)]
    exact Φ.map_id _
  map_comp f g := by
    rw [liftHom_eq (f ≫ g) (liftHom f ≫ liftHom g)
      (by rw [Functor.map_comp, toSimplexCategory_map_liftHom, toSimplexCategory_map_liftHom]; rfl)]
    exact Φ.map_comp _ _

/-- The induced functor sends a coface to the image of the generating coface. -/
theorem descend_map_δ {n : ℕ} (i : Fin (n + 2)) :
    (descend Φ).map (SimplexCategory.δ i) = Φ.map (δ i) :=
  congrArg Φ.map (liftHom_eq (SimplexCategory.δ i) (δ i) rfl)

/-- The induced functor sends a codegeneracy to the image of the generating codegeneracy. -/
theorem descend_map_σ {n : ℕ} (i : Fin (n + 1)) :
    (descend Φ).map (SimplexCategory.σ i) = Φ.map (σ i) :=
  congrArg Φ.map (liftHom_eq (SimplexCategory.σ i) (σ i) rfl)

/-- The induced functor sends the image of a morphism `g` to `Φ.map g`. -/
theorem descend_map_toSimplexCategory_map {a c : ℕ} (g : mk a ⟶ mk c) :
    (descend Φ).map (toSimplexCategory.map g) = Φ.map g :=
  congrArg Φ.map (liftHom_eq (toSimplexCategory.map g) g rfl)

end SimplexCategoryGenRel

namespace CategoryTheory.SimplicialObject

open Opposite Simplicial

variable {C : Type u} [Category.{v} C]

section OfFaceDegeneracy

variable (X : ℕ → C) (d : ∀ n : ℕ, Fin (n + 2) → (X (n + 1) ⟶ X n))
  (s : ∀ n : ℕ, Fin (n + 1) → (X n ⟶ X (n + 1)))
  (d_comp_d : ∀ (n : ℕ) (i j : Fin (n + 2)), i ≤ j →
    d (n + 1) j.succ ≫ d n i = d (n + 1) i.castSucc ≫ d n j)
  (s_comp_d_of_le : ∀ (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)), i ≤ j.castSucc →
    s (n + 1) j.succ ≫ d (n + 1) i.castSucc = d n i ≫ s n j)
  (s_comp_d_self : ∀ (n : ℕ) (i : Fin (n + 1)), s n i ≫ d n i.castSucc = 𝟙 (X n))
  (s_comp_d_succ : ∀ (n : ℕ) (i : Fin (n + 1)), s n i ≫ d n i.succ = 𝟙 (X n))
  (s_comp_d_of_gt : ∀ (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)), j.castSucc < i →
    s (n + 1) j.castSucc ≫ d (n + 1) i.succ = d n i ≫ s n j)
  (s_comp_s : ∀ (n : ℕ) (i j : Fin (n + 1)), i ≤ j →
    s n j ≫ s (n + 1) i.castSucc = s n i ≫ s (n + 1) j.succ)

/-- The contravariant functor on `SimplexCategoryGenRel` that sends `mk n` to `X n`, the `i`-th
coface to `d n i` and the `i`-th codegeneracy to `s n i`, for maps `d` and `s` that satisfy the
simplicial identities. -/
def genRelOfFaceDegeneracy : SimplexCategoryGenRel ⥤ Cᵒᵖ :=
  CategoryTheory.Quotient.lift _
    (Paths.lift
      { obj n := op (X (FreeSimplexQuiver.len n))
        map f := match f with
          | FreeSimplexQuiver.Hom.δ i => (d _ i).op
          | FreeSimplexQuiver.Hom.σ i => (s _ i).op })
    (fun _ _ _ _ h ↦ match h with
      | .δ_comp_δ H => by
        erw [Functor.map_comp, Functor.map_comp,
          Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (d_comp_d _ _ _ H)
      | .δ_comp_σ_of_le H => by
        erw [Functor.map_comp, Functor.map_comp,
          Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (s_comp_d_of_le _ _ _ H)
      | .δ_comp_σ_self => by
        erw [Functor.map_comp, Functor.map_id, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (s_comp_d_self _ _)
      | .δ_comp_σ_succ => by
        erw [Functor.map_comp, Functor.map_id, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (s_comp_d_succ _ _)
      | .δ_comp_σ_of_gt H => by
        erw [Functor.map_comp, Functor.map_comp,
          Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (s_comp_d_of_gt _ _ _ H)
      | .σ_comp_σ H => by
        erw [Functor.map_comp, Functor.map_comp,
          Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath]
        exact Quiver.Hom.unop_inj (s_comp_s _ _ _ H))

/-- `genRelOfFaceDegeneracy` sends the `i`-th generating coface to `d n i`. -/
theorem genRelOfFaceDegeneracy_map_δ {n : ℕ} (i : Fin (n + 2)) :
    (genRelOfFaceDegeneracy X d s d_comp_d s_comp_d_of_le s_comp_d_self s_comp_d_succ
      s_comp_d_of_gt s_comp_s).map (SimplexCategoryGenRel.δ i) = (d n i).op :=
  Category.id_comp _

/-- `genRelOfFaceDegeneracy` sends the `i`-th generating codegeneracy to `s n i`. -/
theorem genRelOfFaceDegeneracy_map_σ {n : ℕ} (i : Fin (n + 1)) :
    (genRelOfFaceDegeneracy X d s d_comp_d s_comp_d_of_le s_comp_d_self s_comp_d_succ
      s_comp_d_of_gt s_comp_s).map (SimplexCategoryGenRel.σ i) = (s n i).op :=
  Category.id_comp _

/-- The simplicial object with `X n` as its object of `n`-simplices, the maps
`d n i : X (n + 1) ⟶ X n`, for `i : Fin (n + 2)`, as its faces and the maps
`s n i : X n ⟶ X (n + 1)`, for `i : Fin (n + 1)`, as its degeneracies, for maps that satisfy the
simplicial identities. A simplicial operator acts by the composite of faces and degeneracies
into which it factors; the simplicial identities make this independent of the factorisation. -/
noncomputable def ofFaceDegeneracy : SimplicialObject C :=
  (SimplexCategoryGenRel.descend (genRelOfFaceDegeneracy X d s d_comp_d s_comp_d_of_le
    s_comp_d_self s_comp_d_succ s_comp_d_of_gt s_comp_s)).leftOp

/-- The faces of `ofFaceDegeneracy` are the given maps `d`. -/
theorem ofFaceDegeneracy_δ {n : ℕ} (i : Fin (n + 2)) :
    (ofFaceDegeneracy X d s d_comp_d s_comp_d_of_le s_comp_d_self s_comp_d_succ s_comp_d_of_gt
      s_comp_s).δ i = d n i :=
  congrArg Quiver.Hom.unop ((SimplexCategoryGenRel.descend_map_δ _ i).trans
    (genRelOfFaceDegeneracy_map_δ X d s d_comp_d s_comp_d_of_le s_comp_d_self s_comp_d_succ
      s_comp_d_of_gt s_comp_s i))

/-- The degeneracies of `ofFaceDegeneracy` are the given maps `s`. -/
theorem ofFaceDegeneracy_σ {n : ℕ} (i : Fin (n + 1)) :
    (ofFaceDegeneracy X d s d_comp_d s_comp_d_of_le s_comp_d_self s_comp_d_succ s_comp_d_of_gt
      s_comp_s).σ i = s n i :=
  congrArg Quiver.Hom.unop ((SimplexCategoryGenRel.descend_map_σ _ i).trans
    (genRelOfFaceDegeneracy_map_σ X d s d_comp_d s_comp_d_of_le s_comp_d_self s_comp_d_succ
      s_comp_d_of_gt s_comp_s i))

end OfFaceDegeneracy

/-- Maps between the objects of simplices of two simplicial objects that commute with all faces
and all degeneracies commute with every simplicial operator. -/
theorem map_comp_eq_of_δ_σ {S T : SimplicialObject C} (c : ∀ n : ℕ, S _⦋n⦌ ⟶ T _⦋n⦌)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)), S.δ i ≫ c n = c (n + 1) ≫ T.δ i)
    (hσ : ∀ (n : ℕ) (i : Fin (n + 1)), S.σ i ≫ c (n + 1) = c n ≫ T.σ i)
    {x y : SimplexCategory} (f : x ⟶ y) :
    S.map f.op ≫ c x.len = c y.len ≫ T.map f.op := by
  let W : MorphismProperty SimplexCategory := fun x y f =>
    S.map f.op ≫ c x.len = c y.len ≫ T.map f.op
  have hW : W.IsMultiplicative :=
    { id_mem := fun x => by
        change S.map (𝟙 (op x)) ≫ _ = _ ≫ T.map (𝟙 (op x))
        rw [S.map_id, T.map_id, Category.id_comp, Category.comp_id]
      comp_mem := fun {x y z} f g hf hg => by
        change S.map (g.op ≫ f.op) ≫ _ = _ ≫ T.map (g.op ≫ f.op)
        have hf' : S.map f.op ≫ c x.len = c y.len ≫ T.map f.op := hf
        have hg' : S.map g.op ≫ c y.len = c z.len ≫ T.map g.op := hg
        rw [S.map_comp, T.map_comp, Category.assoc, hf', ← Category.assoc, hg', Category.assoc] }
  have htop : W = ⊤ := SimplexCategory.morphismProperty_eq_top W (fun {n} i => hδ n i)
    (fun {n} i => hσ n i)
  have h : W f := by rw [htop]; trivial
  exact h

/-- Isomorphisms between the objects of simplices of two simplicial objects that commute with
all faces and all degeneracies are the components of an isomorphism of simplicial objects. -/
theorem exists_iso_of_δ_σ {S T : SimplicialObject C} (c : ∀ n : ℕ, S _⦋n⦌ ≅ T _⦋n⦌)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)), S.δ i ≫ (c n).hom = (c (n + 1)).hom ≫ T.δ i)
    (hσ : ∀ (n : ℕ) (i : Fin (n + 1)), S.σ i ≫ (c (n + 1)).hom = (c n).hom ≫ T.σ i) :
    ∃ e : S ≅ T, ∀ n : ℕ, e.app (op ⦋n⦌) = c n :=
  ⟨NatIso.ofComponents (fun k => c k.unop.len)
    (fun θ => map_comp_eq_of_δ_σ (fun n => (c n).hom) hδ hσ θ.unop), fun _ => rfl⟩

end CategoryTheory.SimplicialObject
