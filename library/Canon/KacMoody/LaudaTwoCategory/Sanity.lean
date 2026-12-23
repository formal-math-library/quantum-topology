/-
Tests for the 2-categories `U*` and `U` of Lauda for quantum `sl₂`.
-/
import Canon.KacMoody.LaudaTwoCategory
import Canon.KacMoody.Grading.Sanity
import Canon.KacMoody.KhovanovLaudaRelations.Sanity
import Canon.KacMoody.KhovanovLaudaTwoCategory
import Canon.Lemmas.Bicategory.LocalMatAdditive
import Canon.Lemmas.Bicategory.ShiftedTranslated

/-!
# Tests for the 2-category `U` of Lauda for quantum `sl₂`

* Objects and 1-morphisms: the objects of `U` are the integers (`obj_bijective`); its 1-morphisms
  from `m` to `n` are the finite families of grading-shifted words in `E` and `F` leading from `m`
  to `n` (`hom_eq`, `wordAct_eq`, `eq_of_hom`, `exists_hom_E_iff`, `exists_hom_F_iff`,
  `eq_of_summand`, `exists_summand_E_iff_and_F_iff`).
* 2-morphisms: a 2-morphism of `U` is a matrix of 2-morphisms of diagrams (`entry_injective`)
  whose entry from a summand `x{t}` to a summand `y{t'}` has degree `t - t'`
  (`exists_entry_eq_iff`, `exists_entry_shifted_eq_iff`), the 2-morphisms of degree zero of the
  shifted 2-category of diagrams (`exists_entry_shifted_eq_iff_exists_shifted`).
* Identities, composites and direct sums: the identity 1-morphism of `n` is `1_n{0}`
  (`id_eq_shifted`) and the composite of `x{s}` and `y{t}` is `(x ≫ y){s + t}`
  (`shifted_comp_shifted_X`); `U` is enriched in additive categories, the direct sums being the
  formal ones and the empty family a zero object (`hasFiniteBiproducts`,
  `exists_isBilimit_sum`, `isZero_empty`); shifting source and target by the same integer does
  not change the 2-morphisms (`exists_entry_shifted_add_iff`).
* Values: the dot on `E`, of degree 2 and not zero, is a 2-morphism of `U` from `E{t}` to
  `E{t'}` exactly when `t - t' = 2`, so from `E{2}` to `E` and not from `E` to `E`
  (`exists_entry_eq_dDot_iff`, `exists_entry_eq_dDot`, `not_exists_entry_eq_dDot`); the cup
  `1_n ⇒ F E 1_n`, of degree `1 + n`, is a 2-morphism of `U` from `1_n{1 + n}` to `F E 1_n`
  (`exists_entry_eq_unit`); the identity of `E` is a 2-morphism of `U` from `E{t}` to `E{t'}`
  only for `t = t'` (`exists_entry_eq_id_iff`).
* `U` inside `U*`: the inclusion `toStar` is bijective on objects and on 1-morphisms and
  injective on 2-morphisms, with image the 2-morphisms of degree zero (`toStar_obj_bijective`,
  `toStar_map_bijective`, `toStar_map₂_injective`, `exists_toStar_map₂_eq_iff`); the degree of
  a 2-morphism of `U*` is read off its entries (`mem_starGrading_deg_iff`), and in `U*` the
  shifts of one composite are isomorphic (`exists_iso_toStar_map_shifted`); the groups of
  2-morphisms of `U*` are graded (`isInternal_starGrading`) and `U*` is a graded additive
  2-category with translation (`starGrading_isAdditiveWithTranslation`,
  `exists_iso_toStar_map`).
* The relations of the diagrams are those of Khovanov and Lauda for `sl₂`
  (`rel_eq_khovanovLaudaRel`), and a homogeneous combination of diagrams is zero as a
  2-morphism of `U` exactly when it is zero in the 2-category
  `KacMoody.KhovanovLaudaTwoCategory` of Khovanov and Lauda for the Cartan datum of `sl₂`
  (`exists_entry_eq_cell_and_eq_zero_iff`).
-/

namespace KacMoody.Lauda.Tests

open CategoryTheory Bicategory

noncomputable section

/-! ### Objects and 1-morphisms -/

/-- The integer `n` as an object of the 2-category of diagrams. -/
abbrev dObj (n : ℤ) : Diagrams :=
  KacMoody.U.obj ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) n

/-- The integer `n` as an object of `U*`. -/
def starObj (n : ℤ) : UStar :=
  (⟨dObj n⟩ : Translated Diagrams)

/-- The integer `n` as an object of `U`. -/
def obj (n : ℤ) : U :=
  starObj n

/-- The objects of `U` are the integers: every object is the object of exactly one integer. -/
theorem obj_bijective : Function.Bijective obj :=
  ⟨fun _ _ h => congrArg (fun a : Translated Diagrams => a.as.as) h,
    fun a => ⟨(show Translated Diagrams from a).as.as, rfl⟩⟩

/-- The 1-morphisms of `U` from `m` to `n` are the 1-morphisms of `U*`: the finite families of
pairs of a word in `E` and `F` that leads from `m` to `n` and an integer, the grading shift. -/
theorem hom_eq (m n : ℤ) :
    (obj m ⟶ obj n) =
      Mat_ ({w : List (Letter Unit) //
        PresentedBicategory.wordAct (act RankOne.root) w m = n} × ℤ) :=
  rfl

/-- The words in `E` and `F` that lead from `m` to `n`, with a grading shift: the 1-morphisms
from `m` to `n` of the translation closure of the diagrams. -/
abbrev Words (m n : ℤ) : Type :=
  ((⟨dObj m⟩ : Translated Diagrams) ⟶ ⟨dObj n⟩)

/-- The formal direct sum with the one summand `x{s}`, a 1-morphism of `U`. -/
def shifted {m n : ℤ} (x : dObj m ⟶ dObj n) (s : ℤ) : obj m ⟶ obj n :=
  (Mat_.embedding (Words m n)).obj (Translated.shift x s)

/-- The matrix of 2-morphisms of diagrams of a 2-morphism of `U`: the entry from the summand
`i` of the source to the summand `j` of the target. -/
def entry {m n : ℤ} {M N : obj m ⟶ obj n} (η : M ⟶ N) (i : M.ι) (j : N.ι) :
    (M.X i).1 ⟶ (N.X j).1 :=
  η.1 i j

/-- A 2-morphism of `U` is determined by its matrix of 2-morphisms of diagrams. -/
theorem entry_injective {m n : ℤ} (M N : obj m ⟶ obj n) :
    Function.Injective (entry (M := M) (N := N)) :=
  fun _ _ h => Subtype.ext h

/-- The 2-morphisms of `U`: a matrix of 2-morphisms of diagrams between the summands of two
1-morphisms is the matrix of a 2-morphism of `U` exactly when its entry from a summand `x{t}`
to a summand `y{t'}` has degree `t - t'`. -/
theorem exists_entry_eq_iff {m n : ℤ} (M N : obj m ⟶ obj n)
    (f : ∀ (i : M.ι) (j : N.ι), (M.X i).1 ⟶ (N.X j).1) :
    (∃ η : M ⟶ N, entry η = f) ↔
      ∀ i j, f i j ∈ diagramsGrading.deg (M.X i).1 (N.X j).1 ((M.X i).2 - (N.X j).2) :=
  letI := diagramsGrading
  ⟨fun ⟨η, h⟩ i j => h ▸ Grading.mem_of_eq
      (show 0 + (M.X i).2 - (N.X j).2 = (M.X i).2 - (N.X j).2 by ring) (η.2 i j),
    fun h => ⟨⟨f, fun i j => Grading.mem_of_eq
      (show (M.X i).2 - (N.X j).2 = 0 + (M.X i).2 - (N.X j).2 by ring) (h i j)⟩, rfl⟩⟩

/-- The 2-morphisms of `U` between two shifted composites: a 2-morphism of diagrams from `x` to
`y` is a 2-morphism of `U` from `x{t}` to `y{t'}` exactly when it has degree `t - t'`. -/
theorem exists_entry_shifted_eq_iff {m n : ℤ} (x y : dObj m ⟶ dObj n) (t t' : ℤ) (θ : x ⟶ y) :
    (∃ η : shifted x t ⟶ shifted y t', entry η PUnit.unit PUnit.unit = θ) ↔
      θ ∈ diagramsGrading.deg x y (t - t') := by
  constructor
  · rintro ⟨η, rfl⟩
    exact (exists_entry_eq_iff (shifted x t) (shifted y t') (entry η)).1 ⟨η, rfl⟩ _ _
  · intro h
    obtain ⟨η, hη⟩ := (exists_entry_eq_iff (shifted x t) (shifted y t') fun _ _ => θ).2
      fun _ _ => h
    exact ⟨η, congrFun (congrFun hη _) _⟩

/-- The 2-morphisms of `U` between two shifted composites are the 2-morphisms of the bicategory
`Shifted` of the shifted 1-morphisms of the diagrams. -/
theorem exists_entry_shifted_eq_iff_exists_shifted {m n : ℤ} (x y : dObj m ⟶ dObj n)
    (t t' : ℤ) (θ : x ⟶ y) :
    letI := diagramsGrading
    (∃ η : shifted x t ⟶ shifted y t', entry η PUnit.unit PUnit.unit = θ) ↔
      ∃ ζ : Shifted.shift x t ⟶ Shifted.shift y t', ζ.1 = θ :=
  (exists_entry_shifted_eq_iff x y t t' θ).trans
    ⟨fun h => ⟨⟨θ, h⟩, rfl⟩, fun ⟨ζ, h⟩ => h ▸ ζ.2⟩

/-! ### Identities, composites and direct sums of 1-morphisms -/

/-- The identity 1-morphism of `n` in `U` is the formal direct sum with the one summand
`1_n{0}`. -/
theorem id_eq_shifted (n : ℤ) : 𝟙 (obj n) = shifted (𝟙 (dObj n)) 0 :=
  rfl

/-- Composition of 1-morphisms of `U` composes the summands, and the composite of the shifted
composites `x{s}` and `y{t}` is `(x ≫ y){s + t}`: the composite of the formal direct sums
`x{s}` and `y{t}` has this one summand. -/
theorem shifted_comp_shifted_X {l m n : ℤ} (x : dObj l ⟶ dObj m) (y : dObj m ⟶ dObj n)
    (s t : ℤ) (i : (shifted x s ≫ shifted y t).ι) :
    (shifted x s ≫ shifted y t).ι = (PUnit × PUnit) ∧
      (shifted x s ≫ shifted y t).X i = Translated.shift (x ≫ y) (s + t) :=
  ⟨rfl, rfl⟩

/-- `U` is enriched in additive categories: each category of 1-morphisms of `U` has finite
direct sums. -/
theorem hasFiniteBiproducts (m n : ℤ) : Limits.HasFiniteBiproducts (obj m ⟶ obj n) :=
  DegreeZero.localMat_hasFiniteBiproducts (B := Translated Diagrams)
    (G := Translated.grading (G := diagramsGrading)) (obj m) (obj n)

/-- The direct sums of `U` are the formal ones: the family of the summands of `M` and of the
summands of `N` is a direct sum of `M` and `N` in the category of 1-morphisms of `U`. -/
theorem exists_isBilimit_sum {m n : ℤ} (M N : obj m ⟶ obj n) :
    ∃ c : Limits.BinaryBicone M N,
      c.pt = Mat_.sum (C := Words m n) M N ∧ Nonempty c.IsBilimit :=
  ⟨DegreeZero.localMat_sumBicone (B := Translated Diagrams)
      (G := Translated.grading (G := diagramsGrading)) M N, rfl,
    ⟨DegreeZero.localMat_sumBiconeIsBilimit (B := Translated Diagrams)
      (G := Translated.grading (G := diagramsGrading)) M N⟩⟩

/-- The empty formal direct sum is a zero object of each category of 1-morphisms of `U`. -/
theorem isZero_empty (m n : ℤ) :
    Limits.IsZero (C := obj m ⟶ obj n) (⟨PEmpty, PEmpty.elim⟩ : Mat_ (Words m n)) :=
  DegreeZero.localMat_isZero_empty (B := Translated Diagrams)
    (G := Translated.grading (G := diagramsGrading)) (obj m) (obj n)

/-- The shift of `U`: the 2-morphisms of `U` from `x{t + s}` to `y{t' + s}` are those from
`x{t}` to `y{t'}`. -/
theorem exists_entry_shifted_add_iff {m n : ℤ} (x y : dObj m ⟶ dObj n) (t t' s : ℤ)
    (θ : x ⟶ y) :
    (∃ η : shifted x (t + s) ⟶ shifted y (t' + s), entry η PUnit.unit PUnit.unit = θ) ↔
      ∃ η : shifted x t ⟶ shifted y t', entry η PUnit.unit PUnit.unit = θ := by
  rw [exists_entry_shifted_eq_iff, exists_entry_shifted_eq_iff, add_sub_add_right_eq_sub]

/-! ### The generators `E` and `F`, and the weights -/

/-- The 1-morphism `E 1_n` of the diagrams, from `n` to `n + 2`. -/
abbrev dE (n : ℤ) : dObj n ⟶ dObj (n + 2) :=
  KacMoody.U.E ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n (n + 2) rfl

/-- The 1-morphism `F 1_n` of the diagrams, from `n` to `n - 2`. -/
abbrev dF (n : ℤ) : dObj n ⟶ dObj (n - 2) :=
  KacMoody.U.F ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n (n - 2) rfl

/-- A word in `E` and `F` leads from `m` to `m + 2 (a - b)`, where `a` is the number of its
letters `E` and `b` the number of its letters `F`. -/
theorem wordAct_eq (w : List (Letter Unit)) (m : ℤ) :
    PresentedBicategory.wordAct (act RankOne.root) w m =
      m + 2 * (w.map fun l : Letter Unit => ((l.1 : ℤˣ) : ℤ)).sum := by
  induction w with
  | nil => simp [PresentedBicategory.wordAct]
  | cons l w ih =>
    rw [PresentedBicategory.wordAct_cons, ih]
    simp only [act, RankOne.root, List.map_cons, List.sum_cons, smul_eq_mul]
    ring

/-- There is a composite of `E` and `F` from `m` to `n` only if `n - m` is even: a word with
`a` letters `E` and `b` letters `F` leads from `m` to `n = m + 2 (a - b)`. -/
theorem eq_of_hom {m n : ℤ} (x : dObj m ⟶ dObj n) :
    n = m + 2 * (x.1.map fun l : Letter Unit => ((l.1 : ℤˣ) : ℤ)).sum :=
  x.2.symm.trans (wordAct_eq x.1 m)

/-- `E` raises the weight by two: the word `E` is a 1-morphism from `m` to `n` exactly when
`n = m + 2`. -/
theorem exists_hom_E_iff (m n : ℤ) : (∃ x : dObj m ⟶ dObj n, x.1 = [(1, ())]) ↔ n = m + 2 := by
  constructor
  · rintro ⟨x, hx⟩
    have h := eq_of_hom x
    rw [hx] at h
    simpa using h
  · rintro rfl
    exact ⟨dE m, rfl⟩

/-- `F` lowers the weight by two: the word `F` is a 1-morphism from `m` to `n` exactly when
`n = m - 2`. -/
theorem exists_hom_F_iff (m n : ℤ) : (∃ x : dObj m ⟶ dObj n, x.1 = [(-1, ())]) ↔ n = m - 2 := by
  constructor
  · rintro ⟨x, hx⟩
    have h := eq_of_hom x
    rw [hx] at h
    simp at h
    omega
  · rintro rfl
    exact ⟨dF m, rfl⟩

/-- A summand `x{s}` of a 1-morphism of `U` from `m` to `n` is a shifted word with `a` letters
`E` and `b` letters `F`, where `n = m + 2 (a - b)`. -/
theorem eq_of_summand {m n : ℤ} (M : obj m ⟶ obj n) (i : M.ι) :
    n = m + 2 * ((M.X i).1.1.map fun l : Letter Unit => ((l.1 : ℤˣ) : ℤ)).sum :=
  eq_of_hom (M.X i).1

/-- `E` raises the weight by two and `F` lowers it by two: `U` has a 1-morphism from `m` to
`n` with a summand `E{s}` exactly when `n = m + 2`, and one with a summand `F{s}` exactly when
`n = m - 2`. -/
theorem exists_summand_E_iff_and_F_iff (m n : ℤ) :
    ((∃ (M : obj m ⟶ obj n) (i : M.ι), (M.X i).1.1 = [(1, ())]) ↔ n = m + 2) ∧
      ((∃ (M : obj m ⟶ obj n) (i : M.ι), (M.X i).1.1 = [(-1, ())]) ↔ n = m - 2) :=
  ⟨⟨fun ⟨M, i, h⟩ => (exists_hom_E_iff m n).1 ⟨(M.X i).1, h⟩, fun h => by
      obtain ⟨x, hx⟩ := (exists_hom_E_iff m n).2 h
      exact ⟨shifted x 0, PUnit.unit, hx⟩⟩,
    ⟨fun ⟨M, i, h⟩ => (exists_hom_F_iff m n).1 ⟨(M.X i).1, h⟩, fun h => by
      obtain ⟨x, hx⟩ := (exists_hom_F_iff m n).2 h
      exact ⟨shifted x 0, PUnit.unit, hx⟩⟩⟩

/-! ### The dot, a cup and the identity of `E` -/

/-- The dot on `E 1_{-1}`, a 2-morphism of the diagrams. -/
abbrev dDot : dE (-1) ⟶ dE (-1) :=
  KacMoody.U.dot ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)

/-- The dot has degree `2`. -/
theorem dDot_mem_deg : dDot ∈ diagramsGrading.deg (dE (-1)) (dE (-1)) 2 :=
  KacMoody.Sanity.U_dot_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
    sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-1)

/-- The dot on `E 1_{-1}` is not zero. -/
theorem dDot_ne_zero : dDot ≠ 0 := by
  intro h
  have h1 := RankOne.characterU_dot (k := ℤ) (fun _ _ => 0) 1 1
  have h2 : KacMoody.U.dot ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
      (-1) = 0 := h
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

/-- The identity 2-morphism of `E 1_{-1}` is not zero. -/
theorem id_dE_ne_zero : 𝟙 (dE (-1)) ≠ 0 := by
  intro h
  have h1 := RankOne.characterU_id_E (k := ℤ) (fun _ _ => 0) 1 1
  have h2 : 𝟙 (KacMoody.U.E ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
      (-1) (-1 + RankOne.root ()) rfl) = 0 := h
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

/-- A nonzero homogeneous 2-morphism of diagrams from `x` to `y` of degree `d` is a 2-morphism
of `U` from `x{t}` to `y{t'}` exactly when `t - t' = d`: in `U` a diagram is read with the
shifts of its source and target that make its degree zero. -/
theorem exists_entry_shifted_eq_iff_of_mem {m n : ℤ} (x y : dObj m ⟶ dObj n) (t t' d : ℤ)
    (θ : x ⟶ y) (hθ : θ ∈ diagramsGrading.deg x y d) (h0 : θ ≠ 0) :
    (∃ η : shifted x t ⟶ shifted y t', entry η PUnit.unit PUnit.unit = θ) ↔ t - t' = d := by
  rw [exists_entry_shifted_eq_iff]
  constructor
  · intro h
    by_contra hne
    let _ := diagramsGrading
    exact h0 (Grading.eq_zero_of_mem_of_mem hne h hθ)
  · rintro rfl
    exact hθ

/-- The dot on `E 1_{-1}` is a 2-morphism of `U` from `E 1_{-1}{t}` to `E 1_{-1}{t'}` exactly
when `t - t' = 2`: it has degree two and is not zero. -/
theorem exists_entry_eq_dDot_iff (t t' : ℤ) :
    (∃ η : shifted (dE (-1)) t ⟶ shifted (dE (-1)) t', entry η PUnit.unit PUnit.unit = dDot) ↔
      t - t' = 2 :=
  exists_entry_shifted_eq_iff_of_mem _ _ t t' 2 dDot dDot_mem_deg dDot_ne_zero

/-- The dot is a 2-morphism of `U` from `E 1_{-1}{2}` to `E 1_{-1}`. -/
theorem exists_entry_eq_dDot :
    ∃ η : shifted (dE (-1)) 2 ⟶ shifted (dE (-1)) 0, entry η PUnit.unit PUnit.unit = dDot :=
  (exists_entry_eq_dDot_iff 2 0).2 (sub_zero 2)

/-- The dot is not a 2-morphism of `U` from `E 1_{-1}` to itself: it does not preserve the
degree. -/
theorem not_exists_entry_eq_dDot :
    ¬∃ η : shifted (dE (-1)) 0 ⟶ shifted (dE (-1)) 0, entry η PUnit.unit PUnit.unit = dDot :=
  fun h => absurd ((exists_entry_eq_dDot_iff 0 0).1 h) (by norm_num)

/-- The cup `1_n ⇒ F E 1_n` in the region `n`, a 2-morphism of diagrams of degree `1 + n`, is a
2-morphism of `U` from `1_n{1 + n}` to `F E 1_n`: in `U` a diagram is read with the shift of
its source that makes its degree zero. -/
theorem exists_entry_eq_unit (n : ℤ) :
    ∃ η : shifted (𝟙 (dObj n)) (1 + n) ⟶
        shifted (dE n ≫ KacMoody.U.F ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
          (fun _ _ => 1) () (n + 2) n (add_sub_cancel_right n 2)) 0,
      entry η PUnit.unit PUnit.unit =
        KacMoody.U.unit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n := by
  let _ := diagramsGrading
  have h1 : ((sl2CartanDatum.d () : ℕ) : ℤ) * (1 + RankOne.coroot () n) = 1 + n - 0 := by
    simp [sl2CartanDatum, RankOne.coroot]
  exact (exists_entry_shifted_eq_iff _ _ (1 + n) 0 _).2 (Grading.mem_of_eq h1
    (KacMoody.Sanity.U_unit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) () n))

/-- The identity of `E 1_{-1}` is a 2-morphism of `U` from `E 1_{-1}{t}` to `E 1_{-1}{t'}`
only for `t = t'`: the isomorphism of degree `s` between `x` and `x{s}` of `U*` is not a
2-morphism of `U` unless `s = 0`. -/
theorem exists_entry_eq_id_iff (t t' : ℤ) :
    (∃ η : shifted (dE (-1)) t ⟶ shifted (dE (-1)) t',
      entry η PUnit.unit PUnit.unit = 𝟙 (dE (-1))) ↔ t = t' :=
  (exists_entry_shifted_eq_iff_of_mem _ _ t t' 0 (𝟙 (dE (-1)))
    (diagramsGrading.id_mem _) id_dE_ne_zero).trans sub_eq_zero

/-! ### `U` inside `U*` -/

/-- The inclusion of `U` into `U*`, a strict 2-functor. -/
def toStar : StrictPseudofunctor U UStar :=
  DegreeZero.inclusion starGrading

/-- The inclusion sends the object `n` of `U` to the object `n` of `U*`, and every object of
`U*` is the image of exactly one object of `U`. -/
theorem toStar_obj_bijective :
    Function.Bijective toStar.obj ∧ ∀ n, toStar.obj (obj n) = starObj n :=
  ⟨⟨fun _ _ h => h, fun a => ⟨a, rfl⟩⟩, fun _ => rfl⟩

/-- The 1-morphisms of `U` are the 1-morphisms of `U*`: between any two objects the inclusion
is a bijection on 1-morphisms. -/
theorem toStar_map_bijective (a b : U) : Function.Bijective fun M : a ⟶ b => toStar.map M :=
  ⟨fun _ _ h => h, fun M => ⟨M, rfl⟩⟩

/-- The inclusion is injective on 2-morphisms. -/
theorem toStar_map₂_injective {a b : U} (M N : a ⟶ b) :
    Function.Injective fun η : M ⟶ N => toStar.map₂ η :=
  DegreeZero.inclusion_map₂_injective (G := starGrading) M N

/-- The 2-morphisms of `U` are the 2-morphisms of degree zero of `U*`: a 2-morphism of `U*`
between two 1-morphisms of `U` comes from `U` exactly when it is homogeneous of degree zero. -/
theorem exists_toStar_map₂_eq_iff {a b : U} (M N : a ⟶ b) (θ : toStar.map M ⟶ toStar.map N) :
    (∃ η : M ⟶ N, toStar.map₂ η = θ) ↔ θ ∈ starGrading.deg (toStar.map M) (toStar.map N) 0 :=
  DegreeZero.exists_inclusion_map₂_eq_iff (G := starGrading) M N θ

/-! ### The grading of `U*` -/

/-- The degrees of `U*`: a 2-morphism of `U*` between two 1-morphisms of `U`, a matrix of
2-morphisms of diagrams, has degree `d` exactly when its entry from a summand `x{t}` to a
summand `y{t'}` has degree `d + t - t'`. -/
theorem mem_starGrading_deg_iff {m n : ℤ} (M N : obj m ⟶ obj n) (d : ℤ)
    (f : toStar.map M ⟶ toStar.map N) :
    f ∈ starGrading.deg (toStar.map M) (toStar.map N) d ↔
      ∀ i j, f i j ∈ diagramsGrading.deg (M.X i).1 (N.X j).1 (d + (M.X i).2 - (N.X j).2) :=
  Iff.rfl

/-- The groups of 2-morphisms of `U*` are graded: the group of the 2-morphisms of `U*` between
two 1-morphisms of `U` is the direct sum of its subgroups of the homogeneous 2-morphisms of
the degrees `d`. -/
theorem isInternal_starGrading {m n : ℤ} (M N : obj m ⟶ obj n) :
    DirectSum.IsInternal (starGrading.deg (toStar.map M) (toStar.map N)) :=
  starGrading.isInternal _ _

/-- In `U*` every shifted composite `x{t}` is isomorphic to `x{t + s}` by an isomorphism of
degree `s`, whose inverse has degree `-s`; by `exists_entry_eq_id_iff` it is not a 2-morphism
of `U` unless `s = 0`. -/
theorem exists_iso_toStar_map_shifted {m n : ℤ} (x : dObj m ⟶ dObj n) (t s : ℤ) :
    ∃ e : toStar.map (shifted x t) ≅ toStar.map (shifted x (t + s)),
      e.hom ∈ starGrading.deg _ _ s ∧ e.inv ∈ starGrading.deg _ _ (-s) := by
  let _ := diagramsGrading
  refine ⟨(Mat_.embedding (Words m n)).mapIso (Translated.shiftIso x t (t + s)), ?_, ?_⟩
  · intro i j
    exact Grading.mem_of_eq (show (0 : ℤ) = s + t - (t + s) by ring) (Grading.id_mem x)
  · intro i j
    exact Grading.mem_of_eq (show (0 : ℤ) = -s + (t + s) - t by ring) (Grading.id_mem x)

/-- `U*` is a graded additive 2-category with translation: its categories of 1-morphisms have
a zero object and direct sums with injections and projections of degree zero, and every
1-morphism has a translate by every integer `s`, to which it is isomorphic by an isomorphism
of degree `s`. -/
theorem starGrading_isAdditiveWithTranslation : starGrading.IsAdditiveWithTranslation :=
  LocalMat.isAdditiveWithTranslation_translated (G := diagramsGrading)

/-- `U*` admits translation: every 1-morphism of `U` is isomorphic in `U*`, by an isomorphism
of degree `s`, to a 1-morphism of `U`, its translate by `s`. -/
theorem exists_iso_toStar_map {m n : ℤ} (M : obj m ⟶ obj n) (s : ℤ) :
    ∃ (N : obj m ⟶ obj n) (e : toStar.map M ≅ toStar.map N),
      e.hom ∈ starGrading.deg (toStar.map M) (toStar.map N) s :=
  starGrading_isAdditiveWithTranslation.exists_translation (toStar.map M) s

/-! ### The relations -/

/-- The relations between the diagrams are the relations of Khovanov and Lauda for the Cartan
datum of `sl₂`. -/
theorem rel_eq_khovanovLaudaRel (lam : ℤ) (x y : List (Letter Unit)) :
    coreRel ℤ RankOne.root (fun _ _ => 0) lam x y ∪
        extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) lam x y =
      khovanovLaudaRel ℤ RankOne.root RankOne.coroot sl2CartanDatum lam x y := by
  rw [KhovanovLaudaRelations.khovanovLaudaRel_eq_coreRel_union_extendedRel ℤ RankOne.root
    RankOne.coroot sl2CartanDatum (fun _ _ => rfl)]
  have h : standardDatum ℤ sl2CartanDatum = fun _ _ => 0 := by
    funext i j
    simp [standardDatum]
  rw [h]

/-! ### The 2-category of Khovanov and Lauda for `sl₂` -/

/-- The simple root and the simple coroot of `sl₂` pair to the Cartan matrix `(2)`. -/
theorem coroot_root (i j : Unit) :
    RankOne.coroot i (RankOne.root j) = sl2CartanDatum.cartan i j :=
  rfl

open PresentedBicategory in
/-- The link with the 2-category `KacMoody.KhovanovLaudaTwoCategory` of Khovanov and Lauda for
the Cartan datum of `sl₂`, with weights `ℤ` and simple root `2`. A combination `c` of diagrams
from `x` to `y` that is homogeneous of degree `t - t'` is a 2-morphism of `U` from `x{t}` to
`y{t'}`, and a 2-morphism from `E_x 1_λ{t}` to `E_y 1_λ{t'}` of the 2-category of Khovanov and
Lauda; the one is zero exactly when the other is. -/
theorem exists_entry_eq_cell_and_eq_zero_iff {lam mu : ℤ} (x y : dObj lam ⟶ dObj mu)
    (t t' : ℤ) (c : PreCell ℤ (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ)))
    (hc : c ∈ cells ℤ (act RankOne.root) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam x.1 y.1)
    (hd : c ∈ PreCell.homogeneousPart ℤ
      (KhovanovLaudaTwoCategory.degree sl2CartanDatum RankOne.coroot) (t - t')) :
    ∃ η : shifted x t ⟶ shifted y t', entry η PUnit.unit PUnit.unit = cell x y c hc ∧
      (η = 0 ↔ KhovanovLaudaTwoCategory.ofDiagram ℤ sl2CartanDatum RankOne.root RankOne.coroot
        coroot_root x.2 y.2 t t' c hc hd = 0) := by
  have hd' : c ∈ PreCell.homogeneousPart ℤ (Gen.deg sl2CartanDatum RankOne.coroot
      (leftDeg sl2CartanDatum RankOne.coroot)) (t - t') := hd
  have hmem : cell x y c hc ∈ (U.grading ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).deg x y (t - t') :=
    mk_mem_grading_deg (Gen.deg sl2CartanDatum RankOne.coroot
      (leftDeg sl2CartanDatum RankOne.coroot)) _ (f := x) (g := y) hc hd'
  obtain ⟨η, hη⟩ := (exists_entry_shifted_eq_iff x y t t' (cell x y c hc)).2 hmem
  have hrel : (fun lam x y => coreRel ℤ RankOne.root (fun _ _ => 0) lam x y ∪
      extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) lam x y) =
      khovanovLaudaRel ℤ RankOne.root RankOne.coroot sl2CartanDatum := by
    funext lam x y
    exact rel_eq_khovanovLaudaRel lam x y
  have h1 : η = 0 ↔ cell x y c hc = (0 : x ⟶ y) :=
    ⟨fun e => hη.symm.trans (by rw [e]; rfl),
      fun e => entry_injective _ _ (funext₂ fun _ _ => hη.trans e)⟩
  have h2 : cell x y c hc = (0 : x ⟶ y) ↔ c ∈ ideal ℤ (act RankOne.root) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod)
      (khovanovLaudaRel ℤ RankOne.root RankOne.coroot sl2CartanDatum) lam x.1 y.1 := by
    rw [← hrel]
    exact cell_eq_zero_iff
  have h3 : cell (homMk x.1 x.2 : (PresentedBicategory.mk lam :
      KhovanovLaudaTwoCategory.Diagrams ℤ sl2CartanDatum RankOne.root RankOne.coroot) ⟶ mk mu)
      (homMk y.1 y.2) c hc = 0 ↔ c ∈ ideal ℤ (act RankOne.root) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod)
        (khovanovLaudaRel ℤ RankOne.root RankOne.coroot sl2CartanDatum) lam x.1 y.1 :=
    cell_eq_zero_iff
  refine ⟨η, hη, h1.trans (h2.trans (h3.symm.trans
    ⟨fun e => Mat_.hom_ext _ _ fun _ _ => Subtype.ext e, fun e => ?_⟩))⟩
  exact congrArg (fun θ : Mat_.Hom
    (KhovanovLaudaTwoCategory.ofSequence ℤ sl2CartanDatum RankOne.root RankOne.coroot
      coroot_root x.1 t lam mu x.2)
    (KhovanovLaudaTwoCategory.ofSequence ℤ sl2CartanDatum RankOne.root RankOne.coroot
      coroot_root y.1 t' lam mu y.2) => (θ PUnit.unit PUnit.unit).1) e

end

end KacMoody.Lauda.Tests
