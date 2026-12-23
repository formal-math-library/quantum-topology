import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Canon.Lemmas.Bicategory.GradedWords.Monoidal
import Canon.Lemmas.SemisimpleAbelian.Schur

/-!
# The category of words of graded finite sets is finite semisimple

The line of degree `g` is the word of the one letter `{(g, 0)}`.  Every word is the direct sum
of the lines of its multi-indices, every non-zero morphism between lines is an isomorphism, and
the category has finite direct sums when `G` is countable.  So the lines are, up to
isomorphism, the simple objects, the category of words is semisimple for a countable group `G`
and finite semisimple for a finite group `G`.

## Main definitions and results

* `GradedWords.line g`: the line of degree `g`.
* `GradedWords.incl`, `GradedWords.proj`: the inclusion of the line of a multi-index of a word
  and the projection onto it.
* `GradedWords.simple_line`: the lines are simple.
* `GradedWords.exists_line_iso_of_simple`: every simple word is isomorphic to a line.
* `GradedWords.instIsSemisimpleCategoryWord`, `GradedWords.instIsFiniteSemisimpleCategoryWord`:
  the category of words is semisimple, and finite semisimple over a finite group.
-/

universe u v

open CategoryTheory Limits

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The line of degree `g`: the word of the one letter `{(g, 0)}`. -/
def line (g : G) : Word G k :=
  Word.of [{(g, 0)}]

omit [AddCommGroup G] [Field k] in
/-- The line of degree `g` has the one multi-index `[(g, 0)]`. -/
theorem mem_Ix_line {g : G} {b : List (G × ℕ)} :
    b ∈ Ix (line g : Word G k).letters ↔ b = [(g, 0)] := by
  change b ∈ Ix [{(g, 0)}] ↔ _
  rw [mem_Ix_cons]
  simp

omit [AddCommGroup G] [Field k] in
/-- A sum over the multi-indices of the line of degree `g` is the value at `[(g, 0)]`. -/
theorem sum_Ix_line {M : Type*} [AddCommMonoid M] (g : G) (F : List (G × ℕ) → M) :
    ∑ b ∈ Ix (line g : Word G k).letters, F b = F [(g, 0)] := by
  change ∑ b ∈ Ix [{(g, 0)}], F b = _
  rw [sum_Ix_singleton, Finset.sum_singleton]

/-- The inclusion of the line of the multi-index `x` of the word `X`. -/
def incl (X : Word G k) (x : List (G × ℕ)) : line (deg x) ⟶ X where
  toFun b y := if b = [(deg x, 0)] ∧ y = x ∧ x ∈ Ix X.letters then 1 else 0
  supp b y h := by
    have h' : b = [(deg x, 0)] ∧ y = x ∧ x ∈ Ix X.letters := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨rfl, rfl, hx⟩ := h'
    exact ⟨mem_Ix_line.2 rfl, hx, by simp⟩

/-- The projection of the word `X` onto the line of its multi-index `x`. -/
def proj (X : Word G k) (x : List (G × ℕ)) : X ⟶ line (deg x) where
  toFun y b := if b = [(deg x, 0)] ∧ y = x ∧ x ∈ Ix X.letters then 1 else 0
  supp y b h := by
    have h' : b = [(deg x, 0)] ∧ y = x ∧ x ∈ Ix X.letters := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨rfl, rfl, hx⟩ := h'
    exact ⟨hx, mem_Ix_line.2 rfl, by simp⟩

/-- The matrix of the inclusion of the line of the multi-index `x` has the entry `1` at
`[(deg x, 0)]` and `x`, when `x` is a multi-index of the word, and `0` elsewhere. -/
theorem incl_toFun (X : Word G k) (x b y : List (G × ℕ)) :
    (incl X x).toFun b y = if b = [(deg x, 0)] ∧ y = x ∧ x ∈ Ix X.letters then 1 else 0 :=
  rfl

/-- The matrix of the projection onto the line of the multi-index `x` has the entry `1` at `x` and
`[(deg x, 0)]`, when `x` is a multi-index of the word, and `0` elsewhere. -/
theorem proj_toFun (X : Word G k) (x y b : List (G × ℕ)) :
    (proj X x).toFun y b = if b = [(deg x, 0)] ∧ y = x ∧ x ∈ Ix X.letters then 1 else 0 :=
  rfl

/-- The identity of a word is the sum of the projections onto the lines of its multi-indices
followed by their inclusions. -/
theorem sum_proj_comp_incl (X : Word G k) :
    ∑ x ∈ Ix X.letters, proj X x ≫ incl X x = 𝟙 X := by
  apply hom_ext_valid
  intro y hy y' _
  rw [sum_toFun, Finset.sum_eq_single y]
  · rw [comp_toFun, sum_Ix_line, proj_toFun, incl_toFun, id_toFun]
    by_cases h : y = y'
    · subst h
      simp [hy]
    · simp [hy, h, Ne.symm h]
  · intro x _ hxy
    rw [comp_toFun, sum_Ix_line, proj_toFun]
    simp [Ne.symm hxy]
  · intro h
    exact absurd hy h

/-- The inclusion of the line of a multi-index of a word followed by the projection onto it is the
identity of the line. -/
theorem incl_comp_proj_self (X : Word G k) {x : List (G × ℕ)} (hx : x ∈ Ix X.letters) :
    incl X x ≫ proj X x = 𝟙 (line (deg x)) := by
  apply hom_ext_valid
  intro b hb b' hb'
  rw [mem_Ix_line] at hb hb'
  subst hb hb'
  rw [comp_toFun, Finset.sum_eq_single x]
  · simp [incl_toFun, proj_toFun, hx, mem_Ix_line]
  · intro y _ hy
    simp [incl_toFun, hy]
  · intro h
    exact absurd hx h

/-- The inclusion of the line of a multi-index followed by the projection onto the line of another
multi-index is zero. -/
theorem incl_comp_proj_of_ne (X : Word G k) {x x' : List (G × ℕ)} (h : x ≠ x') :
    incl X x ≫ proj X x' = 0 := by
  apply hom_ext
  funext b b'
  rw [comp_toFun, zero_toFun]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [incl_toFun, proj_toFun]
  by_cases hy : y = x
  · subst hy
    simp [h]
  · simp [hy]

/-- A word is a *line* when it is the line of some degree. -/
def IsLine (X : Word G k) : Prop :=
  ∃ g : G, X = line g

/-- A non-zero morphism between lines is an isomorphism. -/
theorem isIso_of_isLine {S T : Word G k} (hS : IsLine S) (hT : IsLine T) (t : S ⟶ T)
    (ht : t ≠ 0) : IsIso t := by
  obtain ⟨g, rfl⟩ := hS
  obtain ⟨h, rfl⟩ := hT
  have hc : t.toFun [(g, 0)] [(h, 0)] ≠ 0 := by
    intro hc
    apply ht
    apply hom_ext_valid
    intro b hb b' hb'
    rw [mem_Ix_line] at hb hb'
    rw [hb, hb', hc, zero_toFun]
  have hgh : g = h := by simpa using (t.supp _ _ hc).2.2
  subst hgh
  have ht' : t = t.toFun [(g, 0)] [(g, 0)] • 𝟙 (line g) := by
    apply hom_ext_valid
    intro b hb b' hb'
    rw [mem_Ix_line] at hb hb'
    subst hb hb'
    simp [mem_Ix_line]
  refine ⟨(t.toFun [(g, 0)] [(g, 0)])⁻¹ • 𝟙 (line g), ?_, ?_⟩
  · rw [ht', Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, smul_toFun,
      id_toFun, if_pos ⟨rfl, mem_Ix_line.2 rfl⟩, mul_one, mul_inv_cancel₀ hc, one_smul]
  · rw [ht', Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, smul_toFun,
      id_toFun, if_pos ⟨rfl, mem_Ix_line.2 rfl⟩, mul_one, inv_mul_cancel₀ hc, one_smul]

/-- Every word is covered by the lines of its multi-indices. -/
theorem exists_cover (X : Word G k) :
    ∃ (n : ℕ) (S : Fin n → Word G k) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, IsLine (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X := by
  let e : Fin (Ix X.letters).card ≃ ↥(Ix X.letters) := (Ix X.letters).equivFin.symm
  refine ⟨(Ix X.letters).card, fun a => line (deg (e a).1), fun a => incl X (e a).1,
    fun a => proj X (e a).1, fun a => ⟨_, rfl⟩, ?_⟩
  rw [← sum_proj_comp_incl X,
    Fintype.sum_equiv e (fun a => proj X (e a).1 ≫ incl X (e a).1)
      (fun x : ↥(Ix X.letters) => proj X x.1 ≫ incl X x.1) fun _ => rfl]
  exact Finset.sum_coe_sort (Ix X.letters) fun x => proj X x ≫ incl X x

/-- A line is not a zero object. -/
theorem not_isZero_line (g : G) : ¬IsZero (line g : Word G k) := by
  intro h
  have h1 : (𝟙 (line g : Word G k) : line g ⟶ line g).toFun [(g, 0)] [(g, 0)] = 0 := by
    rw [(IsZero.iff_id_eq_zero _).1 h, zero_toFun]
  rw [id_toFun, if_pos ⟨rfl, mem_Ix_line.2 rfl⟩] at h1
  exact one_ne_zero h1

/-- The lines are simple. -/
theorem simple_line (g : G) : Simple (line g : Word G k) :=
  SemisimpleAbelian.simple_of_schur IsLine isIso_of_isLine exists_cover ⟨g, rfl⟩
    (not_isZero_line g)

/-- Every simple word is isomorphic to a line. -/
theorem exists_line_iso_of_simple (X : Word G k) [Simple X] :
    ∃ g : G, Nonempty (line g ≅ X) := by
  obtain ⟨S, ⟨g, rfl⟩, h⟩ :=
    SemisimpleAbelian.exists_iso_of_simple IsLine isIso_of_isLine exists_cover X
  exact ⟨g, h⟩

/-- Every word is the direct sum of the lines of its multi-indices. -/
theorem isSemisimpleObject (X : Word G k) : IsSemisimpleObject X := by
  let e : Fin (Ix X.letters).card ≃ ↥(Ix X.letters) := (Ix X.letters).equivFin.symm
  let b : Bicone fun a : Fin (Ix X.letters).card => (line (deg (e a).1) : Word G k) :=
    { pt := X
      π := fun a => proj X (e a).1
      ι := fun a => incl X (e a).1
      ι_π := fun a a' => by
        by_cases h : a = a'
        · subst h
          rw [dif_pos rfl, eqToHom_refl]
          exact incl_comp_proj_self X (e a).2
        · rw [dif_neg h]
          exact incl_comp_proj_of_ne X fun h' => h (e.injective (Subtype.ext h')) }
  refine ⟨_, _, b, fun a => simple_line _, ⟨isBilimitOfTotal b ?_⟩, ⟨Iso.refl _⟩⟩
  change ∑ a, proj X (e a).1 ≫ incl X (e a).1 = 𝟙 X
  rw [← sum_proj_comp_incl X,
    Fintype.sum_equiv e (fun a => proj X (e a).1 ≫ incl X (e a).1)
      (fun x : ↥(Ix X.letters) => proj X x.1 ≫ incl X x.1) fun _ => rfl]
  exact Finset.sum_coe_sort (Ix X.letters) fun x => proj X x ≫ incl X x

/-- The word of one letter without elements is a zero object. -/
theorem isZero_empty : IsZero (Word.of [∅] : Word G k) := by
  rw [IsZero.iff_id_eq_zero]
  apply hom_ext_valid
  intro x hx
  simp [Word.of, Word.letters, Ix] at hx

instance : HasZeroObject (Word G k) :=
  ⟨⟨_, isZero_empty⟩⟩

section Biproducts

variable [Countable G] {n : ℕ} (F : Fin n → Word G k)

/-- A number for each pair of an index and a list, different pairs having different numbers. -/
noncomputable def code (p : Fin n × List (G × ℕ)) : ℕ :=
  (exists_injective_nat (Fin n × List (G × ℕ))).choose p

omit [DecidableEq G] [AddCommGroup G] in
/-- Different pairs of an index and a list have different numbers. -/
theorem code_injective : Function.Injective (code (G := G) (n := n)) :=
  (exists_injective_nat (Fin n × List (G × ℕ))).choose_spec

/-- The letter of the direct sum of the words `F j`: one element for each multi-index of each
`F j`, of the degree of the multi-index. -/
noncomputable def sumLetter : Finset (G × ℕ) :=
  Finset.univ.biUnion fun j => (Ix (F j).letters).image fun x => (deg x, code (j, x))

/-- The inclusion of `F j` into the direct sum. -/
noncomputable def sumι (j : Fin n) : F j ⟶ (Word.of [sumLetter F] : Word G k) where
  toFun x b := if x ∈ Ix (F j).letters ∧ b = [(deg x, code (j, x))] then 1 else 0
  supp x b h := by
    have h' : x ∈ Ix (F j).letters ∧ b = [(deg x, code (j, x))] := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨hx, rfl⟩ := h'
    refine ⟨hx, ?_, by simp⟩
    change _ ∈ Ix [sumLetter F]
    rw [cons_mem_Ix_cons]
    exact ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩, by simp⟩

/-- The projection of the direct sum onto `F j`. -/
noncomputable def sumπ (j : Fin n) : (Word.of [sumLetter F] : Word G k) ⟶ F j where
  toFun b x := if x ∈ Ix (F j).letters ∧ b = [(deg x, code (j, x))] then 1 else 0
  supp b x h := by
    have h' : x ∈ Ix (F j).letters ∧ b = [(deg x, code (j, x))] := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨hx, rfl⟩ := h'
    refine ⟨?_, hx, by simp⟩
    change _ ∈ Ix [sumLetter F]
    rw [cons_mem_Ix_cons]
    exact ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩, by simp⟩

/-- The inclusion of the `j`-th word into the direct sum followed by the projection onto the
`j'`-th word is the identity if `j = j'` and zero otherwise. -/
theorem sumι_comp_sumπ (j j' : Fin n) :
    sumι F j ≫ sumπ F j' = if h : j = j' then eqToHom (congrArg F h) else 0 := by
  apply hom_ext_valid
  intro x hx y hy
  rw [comp_toFun, Finset.sum_eq_single [(deg x, code (j, x))]]
  · simp only [sumι, sumπ, hx, hy, true_and, if_true, one_mul]
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl, eqToHom_refl, id_toFun]
      by_cases hxy : x = y
      · subst hxy
        simp [hx]
      · rw [if_neg, if_neg (fun h => hxy h.1)]
        intro h
        have := (List.cons.inj h).1
        exact hxy (Prod.ext_iff.1 (code_injective (Prod.ext_iff.1 this).2)).2
    · rw [dif_neg h, zero_toFun, if_neg]
      intro h'
      have := (List.cons.inj h').1
      exact h (Prod.ext_iff.1 (code_injective (Prod.ext_iff.1 this).2)).1
  · intro b _ hb
    simp [sumι, hb]
  · intro h
    simp [sumι, sumπ, hx] at h ⊢
    exfalso
    apply h
    change _ ∈ Ix [sumLetter F]
    rw [cons_mem_Ix_cons]
    exact ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩, by simp⟩

/-- The projections of the direct sum of words followed by the inclusions add up to the identity. -/
theorem sum_sumπ_comp_sumι :
    ∑ j, sumπ F j ≫ sumι F j = 𝟙 (Word.of [sumLetter F] : Word G k) := by
  apply hom_ext_valid
  intro b hb b' _
  have hb0 := hb
  change b ∈ Ix [sumLetter F] at hb
  obtain ⟨p, hp, y, hy, rfl⟩ := mem_Ix_cons.1 hb
  rw [mem_Ix_nil] at hy
  subst hy
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
  rw [sum_toFun, Finset.sum_eq_single j]
  · rw [comp_toFun, Finset.sum_eq_single x]
    · simp only [sumπ, sumι, hx, true_and, if_true, one_mul, id_toFun]
      by_cases h : b' = [(deg x, code (j, x))]
      · subst h
        rw [if_pos rfl, if_pos ⟨rfl, hb0⟩]
      · rw [if_neg h, if_neg fun h' => h h'.1.symm]
    · intro y _ hy
      simp only [sumπ]
      rw [if_neg, zero_mul]
      intro h
      have := (List.cons.inj h.2).1
      exact hy (Prod.ext_iff.1 (code_injective (Prod.ext_iff.1 this).2)).2.symm
    · intro h
      exact absurd hx h
  · intro j' _ hj'
    rw [comp_toFun]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [sumπ]
    rw [if_neg, zero_mul]
    intro h
    have := (List.cons.inj h.2).1
    exact hj' (Prod.ext_iff.1 (code_injective (Prod.ext_iff.1 this).2)).1.symm
  · intro h
    exact absurd (Finset.mem_univ j) h

instance : HasFiniteBiproducts (Word G k) :=
  ⟨fun _ => ⟨fun F => ⟨⟨⟨{ pt := Word.of [sumLetter F]
                           π := sumπ F
                           ι := sumι F
                           ι_π := fun j j' => by convert sumι_comp_sumπ F j j' },
    isBilimitOfTotal _ (sum_sumπ_comp_sumι F)⟩⟩⟩⟩⟩

end Biproducts

instance [Countable G] : IsIdempotentComplete (Word G k) :=
  haveI : HasBinaryBiproducts (Word G k) := hasBinaryBiproducts_of_finite_biproducts _
  SemisimpleAbelian.isIdempotentComplete_of_schur (Word G k) IsLine isIso_of_isLine exists_cover

/-- A morphism between simple words is zero or an isomorphism. -/
theorem eq_zero_or_isIso_of_simple {X Y : Word G k} [Simple X] [Simple Y] (f : X ⟶ Y) :
    f = 0 ∨ IsIso f :=
  SemisimpleAbelian.eq_zero_or_isIso_of_simple IsLine isIso_of_isLine exists_cover f

/-- The category of words of graded finite sets over a countable group is semisimple. -/
instance instIsSemisimpleCategoryWord [Countable G] : IsSemisimpleCategory (Word G k) where
  isSemisimpleObject := isSemisimpleObject
  comp_ne_zero {X Y Z} _ _ _ {f g} hf hg := by
    have hf' : IsIso f := (eq_zero_or_isIso_of_simple f).resolve_left hf
    have hg' : IsIso g := (eq_zero_or_isIso_of_simple g).resolve_left hg
    intro h
    apply id_nonzero Z
    have h1 : inv (f ≫ g) ≫ (f ≫ g) = 𝟙 Z := IsIso.inv_hom_id _
    have h2 : inv (f ≫ g) ≫ (f ≫ g) = inv (f ≫ g) ≫ 0 :=
      congrArg (fun t => inv (f ≫ g) ≫ t) h
    rw [← h1, h2, comp_zero]

variable [Fintype G]

/-- The category of words of graded finite sets over a finite group is finite semisimple. -/
instance instIsFiniteSemisimpleCategoryWord : IsFiniteSemisimpleCategory (Word G k) k where
  finiteDimensional_hom := inferInstance
  finite_simpleClasses := by
    classical
    have hex : ∀ x : {x : Quotient (isIsomorphicSetoid (Word G k)) // Simple x.out},
        ∃ g : G, Nonempty (line g ≅ x.1.out) := fun x =>
      haveI := x.2
      exists_line_iso_of_simple x.1.out
    choose φ hφ using hex
    refine Finite.of_injective φ fun x y hxy => Subtype.ext ?_
    obtain ⟨e⟩ := hφ x
    obtain ⟨e'⟩ := hφ y
    rw [hxy] at e
    rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
    exact Quotient.sound ⟨e.symm ≪≫ e'⟩

end GradedWords
