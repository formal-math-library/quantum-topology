/-
Tests for the hom categories `U*(n, m)` of the 2-category `U*` of Lauda for quantum `sl₂`.
-/
import Canon.CategoryTheory.Preadditive.GradedTranslation
import Canon.KacMoody.LaudaHomCategory
import Canon.KacMoody.LaudaTwoCategory.Sanity

/-!
# Tests for the hom categories `U*(n, m)`

* Objects: the objects of `U*(n, m)` are the finite families of grading-shifted words in `E`
  and `F` leading from `n` to `m` (`coe_eq`); a word with `a` letters `E` and `b` letters `F`
  leads from `n` to `m = n + 2 (a - b)` (`eq_of_summand`, `exists_summand_E_iff_and_F_iff`).
* Morphisms: a morphism is a matrix of 2-morphisms of diagrams (`hom_eq`, `entry_injective`);
  the groups of morphisms are graded (`isInternal_homDeg`), a matrix having degree `d` when
  its entry from `x{t}` to `y{t'}` has degree `d + t - t'` (`mem_homDeg_iff`,
  `exists_entry_shifted_eq_iff`); identities have degree `0` and composition adds degrees
  (`id_mem_homDeg`, `comp_mem_homDeg`).
* Shifts: the identity 2-morphism of `x` is an isomorphism of degree `s` from `x{t}` to
  `x{t + s}`, with inverse of degree `-s` (`exists_iso_shifted`), and it has no other degree
  (`exists_entry_eq_id_iff`).
* Generators: between composites without shifts the dot has degree `2`, the crossing `-2`,
  the cup `1_n ⇒ F E 1_n` and the cap `F E 1_n ⇒ 1_n` have degree `n + 1`, the cup
  `1_n ⇒ E F 1_n` and the cap `E F 1_n ⇒ 1_n` have degree `1 - n` (`exists_entry_eq_dot`,
  `exists_entry_eq_cross`, `exists_entry_eq_unit`, `exists_entry_eq_lcounit`,
  `exists_entry_eq_lunit`, `exists_entry_eq_counit`); the dot on `E 1_{-1}` is not zero and
  has degree `d` from `E{t}` to `E{t'}` exactly when `d + t - t' = 2`
  (`exists_entry_eq_dDot_iff`, `not_exists_entry_eq_dDot`); the cup and the cap of `F E 1_{-1}`
  and those of `E F 1_1` are not zero and have the degree zero only
  (`exists_entry_eq_unit_iff`, `exists_entry_eq_lcounit_iff`, `exists_entry_eq_lunit_iff`,
  `exists_entry_eq_counit_iff`).
* The coefficients are integers: the identity of `E 1_{-1}` is not twice a morphism
  (`not_exists_two_nsmul_eq_id`).
* Relations: the bubbles of degree zero are identities, the cup `1_{-1} ⇒ F E 1_{-1}` followed
  by the cap `F E 1_{-1} ⇒ 1_{-1}` and the cup `1_1 ⇒ E F 1_1` followed by the cap
  `E F 1_1 ⇒ 1_1` (`unit_comp_lcounit_eq_id`, `lunit_comp_counit_eq_id`).
* The representation `Γ_1` on the generators: the scalar `1` on the identity of `E 1_{-1}` and
  on the cups and caps of degree zero, the scalar `0` on the dot (`exists_gammaOne`).
* The dot on `F` and the crossing on `F F`, the mates of the dot on `E` and of the crossing on
  `E E` under the cups and caps, have the degrees `2` and `-2` (`exists_entry_eq_mate_dot`,
  `exists_entry_eq_mate_cross`).
* Adjunctions: the cups and caps are the units and the counits of two adjunctions between
  `E 1_n` and `F 1_{n + 2}`, with their zigzag identities (`exists_adjunction_unit_counit`,
  `exists_adjunction_lunit_lcounit`).
* `U*(n, m)` is a graded additive category with translation
  (`isGradedAdditiveWithTranslation`); its direct sums are the formal ones, with injections and
  projections of degree zero (`exists_isBilimit_sum`).
* Composition: the composition functor `KacMoody.Lauda.StarHom.comp` from
  `U*(n, n') × U*(n', n'')` to `U*(n, n'')` is the horizontal composition of `U*`
  (`comp_eq_and_hcomp_eq`); on objects it joins the words and adds the shifts (`comp_X`,
  `comp_shifted`); on morphisms it is additive in each variable, adds degrees and places the
  diagrams of the entries side by side (`hcomp_id`, `hcomp_comp`, `hcomp_add_left`,
  `hcomp_add_right`, `hcomp_mem_homDeg`, `entry_hcomp`).
* The 2-morphisms of the 2-category `KacMoody.Lauda.U` are the morphisms of degree zero of the
  categories `U*(n, m)` (`exists_entry_eq_iff_mem_homDeg_zero`).
-/

namespace KacMoody.Lauda.StarHomTests

open CategoryTheory Bicategory GradedPreadditive
open KacMoody.Lauda.Tests (dObj dE dF dDot Words)

noncomputable section

/-! ### Objects -/

/-- The objects of `U*(n, m)` are the finite families of pairs of a word in `E` and `F` that
leads from `n` to `m` and an integer, the grading shift. -/
theorem coe_eq (n m : ℤ) :
    (StarHom n m : Type 1) =
      Mat_ ({w : List (Letter Unit) //
        PresentedBicategory.wordAct (act RankOne.root) w n = m} × ℤ) :=
  rfl

/-- A summand `x{s}` of an object of `U*(n, m)` is a shifted word with `a` letters `E` and `b`
letters `F`, where `m = n + 2 (a - b)`. -/
theorem eq_of_summand {n m : ℤ} (M : StarHom n m) (i : M.ι) :
    m = n + 2 * ((M.X i).1.1.map fun l : Letter Unit => ((l.1 : ℤˣ) : ℤ)).sum :=
  Tests.eq_of_hom (m := n) (n := m) (M.X i).1

/-- `E` raises the weight by two and `F` lowers it by two: `U*(n, m)` has an object with a
summand `E{s}` exactly when `m = n + 2`, and one with a summand `F{s}` exactly when
`m = n - 2`. -/
theorem exists_summand_E_iff_and_F_iff (n m : ℤ) :
    ((∃ (M : StarHom n m) (i : M.ι), (M.X i).1.1 = [(1, ())]) ↔ m = n + 2) ∧
      ((∃ (M : StarHom n m) (i : M.ι), (M.X i).1.1 = [(-1, ())]) ↔ m = n - 2) :=
  ⟨⟨fun ⟨M, i, h⟩ => (Tests.exists_hom_E_iff n m).1 ⟨(M.X i).1, h⟩, fun h => by
      obtain ⟨x, hx⟩ := (Tests.exists_hom_E_iff n m).2 h
      exact ⟨⟨PUnit, fun _ => Translated.shift x 0⟩, PUnit.unit, hx⟩⟩,
    ⟨fun ⟨M, i, h⟩ => (Tests.exists_hom_F_iff n m).1 ⟨(M.X i).1, h⟩, fun h => by
      obtain ⟨x, hx⟩ := (Tests.exists_hom_F_iff n m).2 h
      exact ⟨⟨PUnit, fun _ => Translated.shift x 0⟩, PUnit.unit, hx⟩⟩⟩

/-- The formal direct sum with the one summand `x{s}`, an object of `U*(n, m)`. -/
def shifted {n m : ℤ} (x : dObj n ⟶ dObj m) (s : ℤ) : StarHom n m :=
  (Mat_.embedding (Words n m)).obj (Translated.shift x s)

/-! ### Morphisms and their degrees -/

/-- A morphism of `U*(n, m)` is a matrix of 2-morphisms of diagrams between the words of the
summands. -/
theorem hom_eq {n m : ℤ} (M N : StarHom n m) :
    (M ⟶ N) = ∀ (i : M.ι) (j : N.ι), ((M.X i).1 ⟶ (N.X j).1) :=
  rfl

/-- The matrix of 2-morphisms of diagrams of a morphism of `U*(n, m)`: the entry from the
summand `i` of the source to the summand `j` of the target. -/
def entry {n m : ℤ} {M N : StarHom n m} (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    (M.X i).1 ⟶ (N.X j).1 :=
  f i j

/-- A morphism of `U*(n, m)` is determined by its matrix of 2-morphisms of diagrams. -/
theorem entry_injective {n m : ℤ} (M N : StarHom n m) :
    Function.Injective (entry (M := M) (N := N)) :=
  fun _ _ h => h

/-- The degrees of `U*(n, m)`: a morphism has degree `d` exactly when its entry from a summand
`x{t}` to a summand `y{t'}` has degree `d + t - t'` as a 2-morphism of diagrams. -/
theorem mem_homDeg_iff {n m : ℤ} (M N : StarHom n m) (d : ℤ) (f : M ⟶ N) :
    f ∈ homDeg M N d ↔ ∀ i j, entry f i j ∈
      diagramsGrading.deg (M.X i).1 (N.X j).1 (d + (M.X i).2 - (N.X j).2) :=
  Iff.rfl

/-- The groups of morphisms of `U*(n, m)` are graded: the group of the morphisms from `M` to
`N` is the direct sum of its subgroups of the homogeneous morphisms of the degrees `s`. -/
theorem isInternal_homDeg {n m : ℤ} (M N : StarHom n m) :
    DirectSum.IsInternal (homDeg M N) :=
  GradedPreadditive.isInternal M N

/-- The identity of an object of `U*(n, m)` has degree zero. -/
theorem id_mem_homDeg {n m : ℤ} (M : StarHom n m) : 𝟙 M ∈ homDeg M M 0 :=
  GradedPreadditive.id_mem M

/-- Composition in `U*(n, m)`, the vertical composition of 2-morphisms, adds degrees. -/
theorem comp_mem_homDeg {n m : ℤ} {M N K : StarHom n m} {s t : ℤ} {f : M ⟶ N} {g : N ⟶ K}
    (hf : f ∈ homDeg M N s) (hg : g ∈ homDeg N K t) : f ≫ g ∈ homDeg M K (s + t) :=
  GradedPreadditive.comp_mem hf hg

/-- The morphisms of degree `d` between two shifted composites: a 2-morphism of diagrams from
`x` to `y` is a morphism of degree `d` from `x{t}` to `y{t'}` exactly when it has degree
`d + t - t'`. -/
theorem exists_entry_shifted_eq_iff {n m : ℤ} (x y : dObj n ⟶ dObj m) (t t' d : ℤ)
    (θ : x ⟶ y) :
    (∃ f : shifted x t ⟶ shifted y t',
      f ∈ homDeg (shifted x t) (shifted y t') d ∧ entry f PUnit.unit PUnit.unit = θ) ↔
      θ ∈ diagramsGrading.deg x y (d + t - t') :=
  ⟨fun ⟨_, hf, h⟩ => h ▸ hf PUnit.unit PUnit.unit, fun h => ⟨fun _ _ => θ, fun _ _ => h, rfl⟩⟩

/-- A nonzero homogeneous 2-morphism of diagrams from `x` to `y` of degree `e` is a morphism
of degree `d` from `x{t}` to `y{t'}` exactly when `d + t - t' = e`. -/
theorem exists_entry_shifted_eq_iff_of_mem {n m : ℤ} (x y : dObj n ⟶ dObj m) (t t' d e : ℤ)
    (θ : x ⟶ y) (hθ : θ ∈ diagramsGrading.deg x y e) (h0 : θ ≠ 0) :
    (∃ f : shifted x t ⟶ shifted y t',
      f ∈ homDeg (shifted x t) (shifted y t') d ∧ entry f PUnit.unit PUnit.unit = θ) ↔
      d + t - t' = e := by
  rw [exists_entry_shifted_eq_iff]
  constructor
  · intro h
    by_contra hne
    let _ := diagramsGrading
    exact h0 (Grading.eq_zero_of_mem_of_mem hne h hθ)
  · rintro rfl
    exact hθ

/-! ### Shifts -/

/-- The identity 2-morphism of `x` is an isomorphism of degree `s` from `x{t}` to `x{t + s}`,
and its inverse, again the identity 2-morphism of `x`, has degree `-s`. -/
theorem exists_iso_shifted {n m : ℤ} (x : dObj n ⟶ dObj m) (t s : ℤ) :
    ∃ e : shifted x t ≅ shifted x (t + s),
      e.hom ∈ homDeg (shifted x t) (shifted x (t + s)) s ∧
        e.inv ∈ homDeg (shifted x (t + s)) (shifted x t) (-s) ∧
          entry e.hom PUnit.unit PUnit.unit = 𝟙 x ∧ entry e.inv PUnit.unit PUnit.unit = 𝟙 x := by
  let _ := diagramsGrading
  refine ⟨(Mat_.embedding (Words n m)).mapIso (Translated.shiftIso x t (t + s)), ?_, ?_,
    rfl, rfl⟩
  · intro i j
    exact Grading.mem_of_eq (show (0 : ℤ) = s + t - (t + s) by ring) (Grading.id_mem x)
  · intro i j
    exact Grading.mem_of_eq (show (0 : ℤ) = -s + (t + s) - t by ring) (Grading.id_mem x)

/-- The identity 2-morphism of `E 1_{-1}` is a morphism of degree `d` from `E 1_{-1}{t}` to
`E 1_{-1}{t'}` exactly when `d = t' - t`: from `x` to `x{s}` it has the degree `s` only. -/
theorem exists_entry_eq_id_iff (t t' d : ℤ) :
    (∃ f : shifted (dE (-1)) t ⟶ shifted (dE (-1)) t',
      f ∈ homDeg (shifted (dE (-1)) t) (shifted (dE (-1)) t') d ∧
        entry f PUnit.unit PUnit.unit = 𝟙 (dE (-1))) ↔ d = t' - t :=
  (exists_entry_shifted_eq_iff_of_mem _ _ t t' d 0 (𝟙 (dE (-1)))
    (diagramsGrading.id_mem _) Tests.id_dE_ne_zero).trans
      ⟨fun h => by linarith, fun h => by rw [h]; ring⟩

/-! ### The generators -/

/-- The dot on `E 1_{-1}`, of degree two and not zero, is a morphism of degree `d` from
`E 1_{-1}{t}` to `E 1_{-1}{t'}` exactly when `d + t - t' = 2`. -/
theorem exists_entry_eq_dDot_iff (t t' d : ℤ) :
    (∃ f : shifted (dE (-1)) t ⟶ shifted (dE (-1)) t',
      f ∈ homDeg (shifted (dE (-1)) t) (shifted (dE (-1)) t') d ∧
        entry f PUnit.unit PUnit.unit = dDot) ↔ d + t - t' = 2 :=
  exists_entry_shifted_eq_iff_of_mem _ _ t t' d 2 dDot Tests.dDot_mem_deg Tests.dDot_ne_zero

/-- The dot on `E 1_{-1}` is not a morphism of degree zero from `E 1_{-1}` to itself. -/
theorem not_exists_entry_eq_dDot :
    ¬∃ f : shifted (dE (-1)) 0 ⟶ shifted (dE (-1)) 0,
      f ∈ homDeg (shifted (dE (-1)) 0) (shifted (dE (-1)) 0) 0 ∧
        entry f PUnit.unit PUnit.unit = dDot :=
  fun h => absurd ((exists_entry_eq_dDot_iff 0 0 0).1 h) (by norm_num)

/-- A 2-morphism of diagrams of degree `e` is a morphism of degree `e` between the composites
without shifts. -/
theorem exists_entry_eq_of_mem {n m : ℤ} {x y : dObj n ⟶ dObj m} {θ : x ⟶ y} {e : ℤ}
    (h : θ ∈ diagramsGrading.deg x y e) (d : ℤ) (hd : e = d) :
    ∃ f : shifted x 0 ⟶ shifted y 0,
      f ∈ homDeg (shifted x 0) (shifted y 0) d ∧ entry f PUnit.unit PUnit.unit = θ :=
  letI := diagramsGrading
  (exists_entry_shifted_eq_iff x y 0 0 d θ).2
    (Grading.mem_of_eq (show e = d + 0 - 0 by rw [hd]; ring) h)

/-- The dot on `E 1_n` is a morphism of degree `2` of `U*(n, n + 2)` from `E 1_n` to itself. -/
theorem exists_entry_eq_dot (n : ℤ) :
    ∃ f : shifted (dE n) 0 ⟶ shifted (dE n) 0,
      f ∈ homDeg (shifted (dE n) 0) (shifted (dE n) 0) 2 ∧ entry f PUnit.unit PUnit.unit =
        KacMoody.U.dot ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n :=
  exists_entry_eq_of_mem
    (KacMoody.Sanity.U_dot_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) () n) 2 (by simp [sl2CartanDatum])

/-- The 1-morphism `E E 1_n` of the diagrams, from `n` to `n + 2 + 2`. -/
abbrev dEE (n : ℤ) : dObj n ⟶ dObj (n + 2 + 2) :=
  dE n ≫ dE (n + 2)

/-- The crossing on `E E 1_n` is a morphism of degree `-2` of `U*(n, n + 4)` from `E E 1_n` to
itself. -/
theorem exists_entry_eq_cross (n : ℤ) :
    ∃ f : shifted (dEE n) 0 ⟶
        shifted (dEE n ≫ eqToHom (congrArg dObj (add_right_comm n 2 2))) 0,
      f ∈ homDeg (shifted (dEE n) 0)
          (shifted (dEE n ≫ eqToHom (congrArg dObj (add_right_comm n 2 2))) 0) (-2) ∧
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.cross ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () () n :=
  exists_entry_eq_of_mem
    (KacMoody.Sanity.U_cross_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) () () n) (-2)
    (by simp [sl2CartanDatum])

/-- The 1-morphism `F E 1_n` of the diagrams, from `n` to `n`: `E 1_n` followed by
`F 1_{n + 2}`. -/
abbrev dFE (n : ℤ) : dObj n ⟶ dObj n :=
  dE n ≫ KacMoody.U.F ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (n + 2) n
    (add_sub_cancel_right n 2)

/-- The 1-morphism `E F 1_n` of the diagrams, from `n` to `n`: `F 1_n` followed by
`E 1_{n - 2}`. -/
abbrev dEF (n : ℤ) : dObj n ⟶ dObj n :=
  dF n ≫ KacMoody.U.E ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (n - 2) n
    (sub_add_cancel n 2)

/-- The cup `1_n ⇒ F E 1_n` is a morphism of degree `n + 1` of `U*(n, n)`. -/
theorem exists_entry_eq_unit (n : ℤ) :
    ∃ f : shifted (𝟙 (dObj n)) 0 ⟶ shifted (dFE n) 0,
      f ∈ homDeg (shifted (𝟙 (dObj n)) 0) (shifted (dFE n) 0) (n + 1) ∧
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.unit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n :=
  exists_entry_eq_of_mem
    (KacMoody.Sanity.U_unit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) () n) (n + 1)
    (by simp [sl2CartanDatum, RankOne.coroot, add_comm])

/-- The cap `F E 1_n ⇒ 1_n` is a morphism of degree `n + 1` of `U*(n, n)`. -/
theorem exists_entry_eq_lcounit (n : ℤ) :
    ∃ f : shifted (dFE n) 0 ⟶ shifted (𝟙 (dObj n)) 0,
      f ∈ homDeg (shifted (dFE n) 0) (shifted (𝟙 (dObj n)) 0) (n + 1) ∧
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.lcounit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n :=
  exists_entry_eq_of_mem
    (KacMoody.Sanity.U_lcounit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) () n) (n + 1)
    (by simp [sl2CartanDatum, RankOne.coroot, add_comm])

/-- The cup `1_n ⇒ E F 1_n` is a morphism of degree `1 - n` of `U*(n, n)`. -/
theorem exists_entry_eq_lunit (n : ℤ) :
    ∃ f : shifted (𝟙 (dObj n)) 0 ⟶ shifted (dEF n) 0,
      f ∈ homDeg (shifted (𝟙 (dObj n)) 0) (shifted (dEF n) 0) (1 - n) ∧
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.lunit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n :=
  exists_entry_eq_of_mem
    (KacMoody.Sanity.U_lunit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) () n) (1 - n)
    (by simp [sl2CartanDatum, RankOne.coroot])

/-- The cap `E F 1_n ⇒ 1_n` is a morphism of degree `1 - n` of `U*(n, n)`. -/
theorem exists_entry_eq_counit (n : ℤ) :
    ∃ f : shifted (dEF n) 0 ⟶ shifted (𝟙 (dObj n)) 0,
      f ∈ homDeg (shifted (dEF n) 0) (shifted (𝟙 (dObj n)) 0) (1 - n) ∧
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.counit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n :=
  exists_entry_eq_of_mem
    (KacMoody.Sanity.U_counit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) () n) (1 - n)
    (by simp [sl2CartanDatum, RankOne.coroot])

/-! ### The cups and caps of degree zero, and the coefficients -/

/-- The cup `1_{-1} ⇒ F E 1_{-1}`, of degree zero and not zero, is a morphism of degree `d`
from `1_{-1}{t}` to `F E 1_{-1}{t'}` exactly when `d + t - t' = 0`. -/
theorem exists_entry_eq_unit_iff (t t' d : ℤ) :
    (∃ f : shifted (𝟙 (dObj (-1))) t ⟶ shifted (dFE (-1)) t',
      f ∈ homDeg (shifted (𝟙 (dObj (-1))) t) (shifted (dFE (-1)) t') d ∧
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.unit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
            (-1)) ↔ d + t - t' = 0 := by
  let _ := diagramsGrading
  refine exists_entry_shifted_eq_iff_of_mem _ _ t t' d 0 _ ?_ ?_
  · exact Grading.mem_of_eq (by simp [sl2CartanDatum, RankOne.coroot])
      (KacMoody.Sanity.U_unit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
        (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-1))
  · intro h
    have h1 := RankOne.characterU_unit (k := ℤ) (fun _ _ => 0) 1 1
    have h2 := congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 1 _ _) h
    exact zero_ne_one ((map_zero _).symm.trans (h2.symm.trans h1))

/-- The cap `F E 1_{-1} ⇒ 1_{-1}`, of degree zero and not zero, is a morphism of degree `d`
from `F E 1_{-1}{t}` to `1_{-1}{t'}` exactly when `d + t - t' = 0`. -/
theorem exists_entry_eq_lcounit_iff (t t' d : ℤ) :
    (∃ f : shifted (dFE (-1)) t ⟶ shifted (𝟙 (dObj (-1))) t',
      f ∈ homDeg (shifted (dFE (-1)) t) (shifted (𝟙 (dObj (-1))) t') d ∧
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.lcounit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
            (-1)) ↔ d + t - t' = 0 := by
  let _ := diagramsGrading
  refine exists_entry_shifted_eq_iff_of_mem _ _ t t' d 0 _ ?_ ?_
  · exact Grading.mem_of_eq (by simp [sl2CartanDatum, RankOne.coroot])
      (KacMoody.Sanity.U_lcounit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
        (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-1))
  · intro h
    have h1 := RankOne.characterU_lcounit (k := ℤ) (fun _ _ => 0) 1 1
    have h2 := congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 1 _ _) h
    exact zero_ne_one ((map_zero _).symm.trans (h2.symm.trans (h1.trans (by simp))))

/-- The cup `1_1 ⇒ E F 1_1`, of degree zero and not zero, is a morphism of degree `d` from
`1_1{t}` to `E F 1_1{t'}` exactly when `d + t - t' = 0`. -/
theorem exists_entry_eq_lunit_iff (t t' d : ℤ) :
    (∃ f : shifted (𝟙 (dObj 1)) t ⟶ shifted (dEF 1) t',
      f ∈ homDeg (shifted (𝟙 (dObj 1)) t) (shifted (dEF 1) t') d ∧
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.lunit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
            1) ↔ d + t - t' = 0 := by
  let _ := diagramsGrading
  refine exists_entry_shifted_eq_iff_of_mem _ _ t t' d 0 _ ?_ ?_
  · exact Grading.mem_of_eq (by simp [sl2CartanDatum, RankOne.coroot])
      (KacMoody.Sanity.U_lunit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
        (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) () 1)
  · intro h
    have h1 := RankOne.characterU_lunit (k := ℤ) (fun _ _ => 0) 1 1
    have h2 := congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 1 _ _) h
    exact zero_ne_one ((map_zero _).symm.trans (h2.symm.trans (h1.trans (by simp))))

/-- The cap `E F 1_1 ⇒ 1_1`, of degree zero and not zero, is a morphism of degree `d` from
`E F 1_1{t}` to `1_1{t'}` exactly when `d + t - t' = 0`. -/
theorem exists_entry_eq_counit_iff (t t' d : ℤ) :
    (∃ f : shifted (dEF 1) t ⟶ shifted (𝟙 (dObj 1)) t',
      f ∈ homDeg (shifted (dEF 1) t) (shifted (𝟙 (dObj 1)) t') d ∧
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.counit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
            1) ↔ d + t - t' = 0 := by
  let _ := diagramsGrading
  refine exists_entry_shifted_eq_iff_of_mem _ _ t t' d 0 _ ?_ ?_
  · exact Grading.mem_of_eq (by simp [sl2CartanDatum, RankOne.coroot])
      (KacMoody.Sanity.U_counit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
        (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) () 1)
  · intro h
    have h1 := RankOne.characterU_counit (k := ℤ) (fun _ _ => 0) 1 1
    have h2 := congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 1 _ _) h
    exact zero_ne_one ((map_zero _).symm.trans (h2.symm.trans h1))

/-- The coefficients are the integers: the identity of `E 1_{-1}` is not twice a morphism of
`U*(-1, 1)`. -/
theorem not_exists_two_nsmul_eq_id :
    ¬∃ f : shifted (dE (-1)) 0 ⟶ shifted (dE (-1)) 0, 2 • f = 𝟙 (shifted (dE (-1)) 0) := by
  rintro ⟨f, hf⟩
  have h := congrArg (fun g => entry g PUnit.unit PUnit.unit) hf
  have h' : entry f PUnit.unit PUnit.unit + entry f PUnit.unit PUnit.unit = 𝟙 (dE (-1)) :=
    (two_nsmul _).symm.trans (h.trans (Mat_.id_apply_self _ _))
  have h1 := RankOne.characterU_id_E (k := ℤ) (fun _ _ => 0) 1 1
  have h2 := congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 1 _ _) h'
  rw [map_add] at h2
  have h4 := h2.trans h1
  omega

/-! ### Relations, and the representation `Γ_1` -/

/-- The entry of a composite of morphisms between formal direct sums with one summand. -/
theorem entry_comp_shifted {n m : ℤ} {x y z : dObj n ⟶ dObj m} {s t u : ℤ}
    (f : shifted x s ⟶ shifted y t) (g : shifted y t ⟶ shifted z u) :
    entry (f ≫ g) PUnit.unit PUnit.unit =
      entry f PUnit.unit PUnit.unit ≫ entry g PUnit.unit PUnit.unit :=
  Fintype.sum_unique fun j : PUnit => entry f PUnit.unit j ≫ entry g j PUnit.unit

/-- A relation of `U*` in `U*(-1, -1)`: the cup `1_{-1} ⇒ F E 1_{-1}` followed by the cap
`F E 1_{-1} ⇒ 1_{-1}`, a bubble of degree zero, is the identity of `1_{-1}`. -/
theorem unit_comp_lcounit_eq_id (f : shifted (𝟙 (dObj (-1))) 0 ⟶ shifted (dFE (-1)) 0)
    (g : shifted (dFE (-1)) 0 ⟶ shifted (𝟙 (dObj (-1))) 0)
    (hf : entry f PUnit.unit PUnit.unit =
      KacMoody.U.unit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1))
    (hg : entry g PUnit.unit PUnit.unit =
      KacMoody.U.lcounit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)) :
    f ≫ g = 𝟙 (shifted (𝟙 (dObj (-1))) 0) := by
  have h := KacMoody.Sanity.U_unit_comp_lcounit ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
    (fun _ _ => 1) () (-1) rfl
  have h1 : (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) • 𝟙 (𝟙 (dObj (-1))) = 𝟙 (𝟙 (dObj (-1))) := by simp
  have h2 : entry (𝟙 (shifted (𝟙 (dObj (-1))) 0)) PUnit.unit PUnit.unit = 𝟙 (𝟙 (dObj (-1))) :=
    Mat_.id_apply_self _ _
  refine entry_injective _ _ (funext fun _ => funext fun _ => ?_)
  exact (entry_comp_shifted f g).trans ((congrArg₂ (· ≫ ·) hf hg).trans
    ((h.trans h1).trans h2.symm))

/-- A relation of `U*` in `U*(1, 1)`: the cup `1_1 ⇒ E F 1_1` followed by the cap
`E F 1_1 ⇒ 1_1`, a bubble of degree zero, is the identity of `1_1`. -/
theorem lunit_comp_counit_eq_id (f : shifted (𝟙 (dObj 1)) 0 ⟶ shifted (dEF 1) 0)
    (g : shifted (dEF 1) 0 ⟶ shifted (𝟙 (dObj 1)) 0)
    (hf : entry f PUnit.unit PUnit.unit =
      KacMoody.U.lunit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () 1)
    (hg : entry g PUnit.unit PUnit.unit =
      KacMoody.U.counit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () 1) :
    f ≫ g = 𝟙 (shifted (𝟙 (dObj 1)) 0) := by
  have key : ∀ μ : ℤ, μ = -1 + RankOne.root () →
      KacMoody.U.lunit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () μ ≫
        KacMoody.U.counit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () μ =
          ((1 : ℤˣ) : ℤ) • 𝟙 (𝟙 (dObj μ)) := by
    rintro _ rfl
    exact KacMoody.Sanity.U_lunit_comp_counit ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) () (-1) rfl
  have h1 : ((1 : ℤˣ) : ℤ) • 𝟙 (𝟙 (dObj 1)) = 𝟙 (𝟙 (dObj 1)) := by simp
  have h2 : entry (𝟙 (shifted (𝟙 (dObj 1)) 0)) PUnit.unit PUnit.unit = 𝟙 (𝟙 (dObj 1)) :=
    Mat_.id_apply_self _ _
  refine entry_injective _ _ (funext fun _ => funext fun _ => ?_)
  exact (entry_comp_shifted f g).trans ((congrArg₂ (· ≫ ·) hf hg).trans
    (((key 1 rfl).trans h1).trans h2.symm))

/-- The values on the generators of the representation `Γ_1`, which has the line `ℚ` at the
weights `-1` and `1`: there are additive maps `Γ` from the morphisms of `U*` between the
composites without shifts to `ℚ`, multiplicative for the composition, which send the identity
of `E 1_{-1}` to `1`, the dot on `E 1_{-1}` to `0`, and the cup and the cap of `F E 1_{-1}` and
those of `E F 1_1`, the cups and caps of degree zero, to `1`. -/
theorem exists_gammaOne :
    ∃ Γ : ∀ {n m : ℤ} (x y : dObj n ⟶ dObj m), (shifted x 0 ⟶ shifted y 0) →+ ℚ,
      (∀ {n m : ℤ} {x y z : dObj n ⟶ dObj m} (f : shifted x 0 ⟶ shifted y 0)
        (g : shifted y 0 ⟶ shifted z 0), Γ x z (f ≫ g) = Γ x y f * Γ y z g) ∧
      Γ (dE (-1)) (dE (-1)) (𝟙 (shifted (dE (-1)) 0)) = 1 ∧
      (∀ f : shifted (dE (-1)) 0 ⟶ shifted (dE (-1)) 0,
        entry f PUnit.unit PUnit.unit = dDot → Γ (dE (-1)) (dE (-1)) f = 0) ∧
      (∀ f : shifted (𝟙 (dObj (-1))) 0 ⟶ shifted (dFE (-1)) 0,
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.unit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) →
        Γ (𝟙 (dObj (-1))) (dFE (-1)) f = 1) ∧
      (∀ f : shifted (dFE (-1)) 0 ⟶ shifted (𝟙 (dObj (-1))) 0,
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.lcounit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
            (-1) →
        Γ (dFE (-1)) (𝟙 (dObj (-1))) f = 1) ∧
      (∀ f : shifted (𝟙 (dObj 1)) 0 ⟶ shifted (dEF 1) 0,
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.lunit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () 1 →
        Γ (𝟙 (dObj 1)) (dEF 1) f = 1) ∧
      ∀ f : shifted (dEF 1) 0 ⟶ shifted (𝟙 (dObj 1)) 0,
        entry f PUnit.unit PUnit.unit =
          KacMoody.U.counit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () 1 →
        Γ (dEF 1) (𝟙 (dObj 1)) f = 1 := by
  refine ⟨fun x y => (Int.castAddHom ℚ).comp (AddMonoidHom.mk'
    (fun f => RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 0 x y (entry f PUnit.unit PUnit.unit))
    fun f g => map_add _ _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m x y z f g
    exact (congrArg (fun t : ℤ => (t : ℚ))
      ((congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 0 x z)
        (entry_comp_shifted f g)).trans
          (RankOne.characterU_comp (k := ℤ) (fun _ _ => 0) 1 0 _ _))).trans (Int.cast_mul _ _)
  · have h2 : entry (𝟙 (shifted (dE (-1)) 0)) PUnit.unit PUnit.unit = 𝟙 (dE (-1)) :=
      Mat_.id_apply_self _ _
    exact (congrArg (fun t : ℤ => (t : ℚ))
      ((congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 0 _ _) h2).trans
        (RankOne.characterU_id_E (k := ℤ) (fun _ _ => 0) 1 0))).trans Int.cast_one
  · intro f hf
    exact (congrArg (fun t : ℤ => (t : ℚ))
      ((congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 0 _ _) hf).trans
        (RankOne.characterU_dot (k := ℤ) (fun _ _ => 0) 1 0))).trans Int.cast_zero
  · intro f hf
    exact (congrArg (fun t : ℤ => (t : ℚ))
      ((congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 0 _ _) hf).trans
        (RankOne.characterU_unit (k := ℤ) (fun _ _ => 0) 1 0))).trans Int.cast_one
  · intro f hf
    exact (congrArg (fun t : ℤ => (t : ℚ))
      ((congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 0 _ _) hf).trans
        ((RankOne.characterU_lcounit (k := ℤ) (fun _ _ => 0) 1 0).trans (by simp)))).trans
          Int.cast_one
  · intro f hf
    exact (congrArg (fun t : ℤ => (t : ℚ))
      ((congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 0 _ _) hf).trans
        ((RankOne.characterU_lunit (k := ℤ) (fun _ _ => 0) 1 0).trans (by simp)))).trans
          Int.cast_one
  · intro f hf
    exact (congrArg (fun t : ℤ => (t : ℚ))
      ((congrArg (RankOne.characterU (k := ℤ) (fun _ _ => 0) 1 0 _ _) hf).trans
        (RankOne.characterU_counit (k := ℤ) (fun _ _ => 0) 1 0))).trans Int.cast_one

/-! ### The dot on `F` and the crossing on `F F` -/

/-- The mate of a 2-morphism `θ : x ⇒ x'` under a cup `η : 1 ⇒ y x` and a cap `ε : x' y' ⇒ 1`:
the 2-morphism `y' ⇒ y` obtained by bending the strands of `θ` round with the cup and the
cap. -/
def mate {B : Type*} [Bicategory B] {a b : B} {x x' : a ⟶ b} {y y' : b ⟶ a}
    (η : 𝟙 a ⟶ x ≫ y) (ε : y' ≫ x' ⟶ 𝟙 b) (θ : x ⟶ x') : y' ⟶ y :=
  (ρ_ y').inv ≫ y' ◁ η ≫ y' ◁ θ ▷ y ≫ (α_ y' x' y).inv ≫ ε ▷ y ≫ (λ_ y).hom

/-- The degree of a mate is the sum of the degrees of the cup, the 2-morphism and the cap. -/
theorem mate_mem_deg {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} {x x' : a ⟶ b} {y y' : b ⟶ a} {η : 𝟙 a ⟶ x ≫ y}
    {ε : y' ≫ x' ⟶ 𝟙 b} {θ : x ⟶ x'} {p q r : ℤ} (hη : η ∈ Grading.deg _ _ p)
    (hε : ε ∈ Grading.deg _ _ q) (hθ : θ ∈ Grading.deg _ _ r) :
    mate η ε θ ∈ Grading.deg y' y (p + r + q) := by
  have h := Grading.comp_mem (Grading.rightUnitor_inv_mem y')
    (Grading.comp_mem (Grading.whiskerLeft_mem y' hη)
      (Grading.comp_mem (Grading.whiskerLeft_mem y' (Grading.whiskerRight_mem y hθ))
        (Grading.comp_mem (Grading.associator_inv_mem y' x' y)
          (Grading.comp_mem (Grading.whiskerRight_mem y hε) (Grading.leftUnitor_hom_mem y)))))
  exact Grading.mem_of_eq (by ring) h

/-- The cup of a composite: from cups `η : 1 ⇒ y x` and `η' : 1 ⇒ y' x'` the nested cup
`1 ⇒ (y' y) (x x')`. -/
def cupComp {B : Type*} [Bicategory B] {a b c : B} {x : a ⟶ b} {y : b ⟶ a} {x' : b ⟶ c}
    {y' : c ⟶ b} (η : 𝟙 a ⟶ x ≫ y) (η' : 𝟙 b ⟶ x' ≫ y') : 𝟙 a ⟶ (x ≫ x') ≫ y' ≫ y :=
  η ≫ x ◁ (λ_ y).inv ≫ x ◁ η' ▷ y ≫ x ◁ (α_ x' y' y).hom ≫ (α_ x x' (y' ≫ y)).inv

/-- The cap of a composite: from caps `ε : x y ⇒ 1` and `ε' : x' y' ⇒ 1` the nested cap
`(x x') (y' y) ⇒ 1`. -/
def capComp {B : Type*} [Bicategory B] {a b c : B} {x : a ⟶ b} {y : b ⟶ a} {x' : b ⟶ c}
    {y' : c ⟶ b} (ε : y ≫ x ⟶ 𝟙 b) (ε' : y' ≫ x' ⟶ 𝟙 c) : (y' ≫ y) ≫ x ≫ x' ⟶ 𝟙 c :=
  (α_ y' y (x ≫ x')).hom ≫ y' ◁ (α_ y x x').inv ≫ y' ◁ ε ▷ x' ≫ y' ◁ (λ_ x').hom ≫ ε'

/-- The degree of a nested cup is the sum of the degrees of the two cups. -/
theorem cupComp_mem_deg {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b c : B} {x : a ⟶ b} {y : b ⟶ a} {x' : b ⟶ c} {y' : c ⟶ b}
    {η : 𝟙 a ⟶ x ≫ y} {η' : 𝟙 b ⟶ x' ≫ y'} {p q : ℤ} (hη : η ∈ Grading.deg _ _ p)
    (hη' : η' ∈ Grading.deg _ _ q) : cupComp η η' ∈ Grading.deg _ _ (p + q) := by
  have h := Grading.comp_mem hη
    (Grading.comp_mem (Grading.whiskerLeft_mem x (Grading.leftUnitor_inv_mem y))
      (Grading.comp_mem (Grading.whiskerLeft_mem x (Grading.whiskerRight_mem y hη'))
        (Grading.comp_mem (Grading.whiskerLeft_mem x (Grading.associator_hom_mem x' y' y))
          (Grading.associator_inv_mem x x' (y' ≫ y)))))
  exact Grading.mem_of_eq (by ring) h

/-- The degree of a nested cap is the sum of the degrees of the two caps. -/
theorem capComp_mem_deg {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b c : B} {x : a ⟶ b} {y : b ⟶ a} {x' : b ⟶ c} {y' : c ⟶ b}
    {ε : y ≫ x ⟶ 𝟙 b} {ε' : y' ≫ x' ⟶ 𝟙 c} {p q : ℤ} (hε : ε ∈ Grading.deg _ _ p)
    (hε' : ε' ∈ Grading.deg _ _ q) : capComp ε ε' ∈ Grading.deg _ _ (p + q) := by
  have h := Grading.comp_mem (Grading.associator_hom_mem y' y (x ≫ x'))
    (Grading.comp_mem (Grading.whiskerLeft_mem y' (Grading.associator_inv_mem y x x'))
      (Grading.comp_mem (Grading.whiskerLeft_mem y' (Grading.whiskerRight_mem x' hε))
        (Grading.comp_mem (Grading.whiskerLeft_mem y' (Grading.leftUnitor_hom_mem x')) hε')))
  exact Grading.mem_of_eq (by ring) h

/-- The 1-morphism `F 1_{n + 2}` of the diagrams, from `n + 2` to `n`. -/
abbrev dFto (n : ℤ) : dObj (n + 2) ⟶ dObj n :=
  KacMoody.U.F ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (n + 2) n
    (add_sub_cancel_right n 2)

/-- The cap `E F 1_m ⇒ 1_m`, with the weight `c = m - 2` between `F` and `E` named. -/
def capAt (m c : ℤ) (hc : m - 2 = c) :
    KacMoody.U.F ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () m c hc ≫
        KacMoody.U.E ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () c m
          (by rw [← hc]; exact sub_add_cancel m 2) ⟶ 𝟙 (dObj m) := by
  subst hc
  exact KacMoody.U.counit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () m

/-- The cap `E F 1_m ⇒ 1_m` has degree `1 - m`. -/
theorem capAt_mem_deg (m c : ℤ) (hc : m - 2 = c) :
    capAt m c hc ∈ diagramsGrading.deg _ _ (1 - m) := by
  subst hc
  let _ := diagramsGrading
  exact Grading.mem_of_eq (by simp [sl2CartanDatum, RankOne.coroot])
    (KacMoody.Sanity.U_counit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) () m)

/-- The dot on `F 1_{n + 2}`, the mate of the dot on `E 1_n` under the cup `1_n ⇒ F E 1_n` and
the cap `E F 1_{n + 2} ⇒ 1_{n + 2}`, is a morphism of degree `2` of `U*(n + 2, n)` from
`F 1_{n + 2}` to itself. -/
theorem exists_entry_eq_mate_dot (n : ℤ) :
    ∃ f : shifted (dFto n) 0 ⟶ shifted (dFto n) 0,
      f ∈ homDeg (shifted (dFto n) 0) (shifted (dFto n) 0) 2 ∧
        entry f PUnit.unit PUnit.unit =
          mate (KacMoody.U.unit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n)
            (capAt (n + 2) n (add_sub_cancel_right n 2))
            (KacMoody.U.dot ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n) :=
  letI := diagramsGrading
  exists_entry_eq_of_mem
    (mate_mem_deg
      (KacMoody.Sanity.U_unit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
        sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) () n)
      (capAt_mem_deg (n + 2) n (add_sub_cancel_right n 2))
      (KacMoody.Sanity.U_dot_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
        sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) () n)) 2
    (by simp [sl2CartanDatum, RankOne.coroot]; ring)

/-- The nested cap `E E F F 1_{n + 4} ⇒ 1_{n + 4}` on the target of the crossing of `E E 1_n`. -/
def capEE (n : ℤ) :
    (dFto (n + 2) ≫ dFto n) ≫ dEE n ≫ eqToHom (congrArg dObj (add_right_comm n 2 2)) ⟶
      𝟙 (dObj (n + 2 + 2)) :=
  (dFto (n + 2) ≫ dFto n) ◁ (ρ_ (dEE n)).hom ≫
    capComp (capAt (n + 2) n (add_sub_cancel_right n 2))
      (capAt (n + 2 + 2) (n + 2) (add_sub_cancel_right (n + 2) 2))

/-- The crossing on `F F 1_{n + 4}`, the mate of the crossing on `E E 1_n` under the nested cups
`1_n ⇒ F F E E 1_n` and caps `E E F F 1_{n + 4} ⇒ 1_{n + 4}`, is a morphism of degree `-2` of
`U*(n + 4, n)` from `F F 1_{n + 4}` to itself. -/
theorem exists_entry_eq_mate_cross (n : ℤ) :
    ∃ f : shifted (dFto (n + 2) ≫ dFto n) 0 ⟶ shifted (dFto (n + 2) ≫ dFto n) 0,
      f ∈ homDeg (shifted (dFto (n + 2) ≫ dFto n) 0) (shifted (dFto (n + 2) ≫ dFto n) 0) (-2) ∧
        entry f PUnit.unit PUnit.unit =
          mate
            (cupComp
              (KacMoody.U.unit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n)
              (KacMoody.U.unit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
                (n + 2)))
            (capEE n)
            (KacMoody.U.cross ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () ()
              n) :=
  letI := diagramsGrading
  exists_entry_eq_of_mem
    (mate_mem_deg
      (cupComp_mem_deg
        (KacMoody.Sanity.U_unit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
          (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
          (fun i j hij => absurd (Subsingleton.elim i j) hij) () n)
        (KacMoody.Sanity.U_unit_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
          (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
          (fun i j hij => absurd (Subsingleton.elim i j) hij) () (n + 2)))
      (Grading.comp_mem
        (Grading.whiskerLeft_mem _ (Grading.rightUnitor_hom_mem (dEE n)))
        (capComp_mem_deg (capAt_mem_deg (n + 2) n (add_sub_cancel_right n 2))
          (capAt_mem_deg (n + 2 + 2) (n + 2) (add_sub_cancel_right (n + 2) 2))))
      (KacMoody.Sanity.U_cross_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
        (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) () () n)) (-2)
    (by simp [sl2CartanDatum, RankOne.coroot]; ring)

/-! ### The adjunctions between `E` and `F` -/

/-- The cups and caps are units and counits of adjunctions: the cup `1_n ⇒ F E 1_n` and the cap
`E F 1_{n + 2} ⇒ 1_{n + 2}`, entries of a morphism of `U*(n, n)` and of a morphism of
`U*(n + 2, n + 2)`, are the unit and the counit of an adjunction between the 1-morphisms
`E 1_n` and `F 1_{n + 2}` of the diagrams: they satisfy the two zigzag identities. -/
theorem exists_adjunction_unit_counit (n : ℤ) (f : shifted (𝟙 (dObj n)) 0 ⟶ shifted (dFE n) 0)
    (g : shifted (dEF (n + 2)) 0 ⟶ shifted (𝟙 (dObj (n + 2))) 0)
    (hf : entry f PUnit.unit PUnit.unit =
      KacMoody.U.unit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n)
    (hg : entry g PUnit.unit PUnit.unit =
      KacMoody.U.counit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (n + 2)) :
    ∃ a : Bicategory.Adjunction (dE n) (dFto n),
      a.unit = entry f PUnit.unit PUnit.unit ∧ a.counit = entry g PUnit.unit PUnit.unit :=
  ⟨KacMoody.Sanity.U_adjunction ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n,
    hf.symm, hg.symm⟩

/-- The second adjunction: the cup `1_{n + 2} ⇒ E F 1_{n + 2}` and the cap `F E 1_n ⇒ 1_n`,
entries of a morphism of `U*(n + 2, n + 2)` and of a morphism of `U*(n, n)`, are the unit and
the counit of an adjunction between the 1-morphisms `F 1_{n + 2}` and `E 1_n` of the diagrams:
they satisfy the two zigzag identities. -/
theorem exists_adjunction_lunit_lcounit (n : ℤ)
    (f : shifted (𝟙 (dObj (n + 2))) 0 ⟶ shifted (dEF (n + 2)) 0)
    (g : shifted (dFE n) 0 ⟶ shifted (𝟙 (dObj n)) 0)
    (hf : entry f PUnit.unit PUnit.unit =
      KacMoody.U.lunit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (n + 2))
    (hg : entry g PUnit.unit PUnit.unit =
      KacMoody.U.lcounit ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () n) :
    ∃ a : Bicategory.Adjunction (dFto n) (dE n),
      a.unit = entry f PUnit.unit PUnit.unit ∧ a.counit = entry g PUnit.unit PUnit.unit :=
  ⟨KacMoody.Sanity.U_adjunction' ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
    n, hf.symm, hg.symm⟩

/-! ### Direct sums and translation -/

/-- `U*(n, m)` is a graded additive category with translation: it has a zero object, direct
sums with homogeneous injections and projections, and every object has a translate by every
integer `s`, to which it is isomorphic by an isomorphism of degree `s`. -/
theorem isGradedAdditiveWithTranslation (n m : ℤ) :
    IsGradedAdditiveWithTranslation (StarHom n m) := by
  have h := Tests.starGrading_isAdditiveWithTranslation
  refine ⟨⟨h.hasZeroObject (UStar.ofInt n) (UStar.ofInt m), fun M N => ?_⟩,
    fun M s => h.exists_translation M s⟩
  obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := h.exists_bicone M N
  exact ⟨c, hc, h₃, h₄, h₁, h₂⟩

/-- The direct sums of `U*(n, m)` are the formal ones, with injections and projections of
degree zero: the family of the summands of `M` and of the summands of `N` is a direct sum of
`M` and `N`. -/
theorem exists_isBilimit_sum {n m : ℤ} (M N : StarHom n m) :
    ∃ c : Limits.BinaryBicone M N,
      c.pt = Mat_.sum (C := Words n m) M N ∧ Nonempty c.IsBilimit ∧
        c.inl ∈ homDeg M c.pt 0 ∧ c.inr ∈ homDeg N c.pt 0 ∧
          c.fst ∈ homDeg c.pt M 0 ∧ c.snd ∈ homDeg c.pt N 0 :=
  letI := Translated.grading (G := diagramsGrading)
  ⟨Mat_.sumBicone (C := Words n m) M N, rfl,
    ⟨Limits.isBinaryBilimitOfTotal _ (Mat_.sumFst_sumInl_add (C := Words n m) M N)⟩,
    LocalMat.sumInl_mem (a := (⟨dObj n⟩ : Translated Diagrams)) (b := ⟨dObj m⟩) M N,
    LocalMat.sumInr_mem (a := (⟨dObj n⟩ : Translated Diagrams)) (b := ⟨dObj m⟩) M N,
    LocalMat.sumFst_mem (a := (⟨dObj n⟩ : Translated Diagrams)) (b := ⟨dObj m⟩) M N,
    LocalMat.sumSnd_mem (a := (⟨dObj n⟩ : Translated Diagrams)) (b := ⟨dObj m⟩) M N⟩

/-! ### Composition -/

/-- In the additive completion of a bicategory, whiskering `φ` on the right by `G` and then
`ψ` on the left by `F'` gives the matrix of the horizontal composites of the entries. -/
theorem whiskerRightMat_comp_whiskerLeftMat_apply {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [WhiskeringAdditive B] {a b c : B}
    {F F' : Mat_ (a ⟶ b)} {G G' : Mat_ (b ⟶ c)} (φ : F ⟶ F') (ψ : G ⟶ G')
    (x : F.ι × G.ι) (y : F'.ι × G'.ι) :
    (LocalMat.whiskerRightMat φ G ≫ LocalMat.whiskerLeftMat F' ψ) x y =
      φ x.1 y.1 ▷ G.X x.2 ≫ F'.X y.1 ◁ ψ x.2 y.2 := by
  simp only [Mat_.comp_apply, LocalMat.whiskerLeftMat, LocalMat.whiskerRightMat,
    hcomp₂_comp_hcomp₂, Fintype.sum_prod_type]
  simp only [hcomp₂_sum, sum_hcomp₂, Mat_.sum_comp_id, Mat_.sum_id_comp]
  rfl


/-- The composite of an object of `U*(n, n')` and an object of `U*(n', n'')`, an object of
`U*(n, n'')`: the value of the composition functor `KacMoody.Lauda.StarHom.comp` on the pair. -/
def comp {n n' n'' : ℤ} (M : StarHom n n') (N : StarHom n' n'') : StarHom n n'' :=
  (StarHom.comp n n' n'').obj (M, N)

/-- The horizontal composite of a morphism of `U*(n, n')` and a morphism of `U*(n', n'')`, a
morphism of `U*(n, n'')`: the value of the composition functor `KacMoody.Lauda.StarHom.comp`
on the pair of morphisms. -/
def hcomp {n n' n'' : ℤ} {M M' : StarHom n n'} {N N' : StarHom n' n''} (f : M ⟶ M')
    (g : N ⟶ N') : comp M N ⟶ comp M' N' :=
  (StarHom.comp n n' n'').map (Prod.mkHom f g)

/-- The composition functor is the horizontal composition of `U*`: on objects it is the
composition of 1-morphisms, and on morphisms it whiskers the first morphism on the right and
the second on the left. -/
theorem comp_eq_and_hcomp_eq {n n' n'' : ℤ} {M M' : StarHom n n'} {N N' : StarHom n' n''}
    (f : M ⟶ M') (g : N ⟶ N') :
    comp M N = ((show UStar.ofInt n ⟶ UStar.ofInt n' from M) ≫
        (show UStar.ofInt n' ⟶ UStar.ofInt n'' from N) : UStar.ofInt n ⟶ UStar.ofInt n'') ∧
      hcomp f g = hcomp₂B (B := UStar) (a := UStar.ofInt n) (b := UStar.ofInt n')
        (c := UStar.ofInt n'') (f := M) (f' := M') (g := N) (g' := N') f g :=
  ⟨rfl, rfl⟩

/-- Composition joins the words end to end and adds the grading shifts: the summands of the
composite of `M` and `N` are indexed by the pairs of a summand `x{s}` of `M` and a summand
`y{t}` of `N`, and the summand of such a pair is the word of `y` followed by the word of `x`,
with the shift `s + t`. -/
theorem comp_X {n n' n'' : ℤ} (M : StarHom n n') (N : StarHom n' n'') :
    (comp M N).ι = (M.ι × N.ι) ∧ ∀ (i : M.ι) (j : N.ι),
      ((comp M N).X (i, j)).1.1 = (N.X j).1.1 ++ (M.X i).1.1 ∧
        ((comp M N).X (i, j)).2 = (M.X i).2 + (N.X j).2 :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The composite of the shifted composites `x{s}` and `y{t}` is `(x ≫ y){s + t}`: the
composite of the two formal direct sums has this one summand. -/
theorem comp_shifted {n n' n'' : ℤ} (x : dObj n ⟶ dObj n') (y : dObj n' ⟶ dObj n'') (s t : ℤ)
    (i : (comp (shifted x s) (shifted y t)).ι) :
    (comp (shifted x s) (shifted y t)).X i = Translated.shift (x ≫ y) (s + t) :=
  rfl

/-- Horizontal composition preserves identities. -/
theorem hcomp_id {n n' n'' : ℤ} (M : StarHom n n') (N : StarHom n' n'') :
    hcomp (𝟙 M) (𝟙 N) = 𝟙 (comp M N) :=
  hcomp₂_idB (B := UStar) (a := UStar.ofInt n) (b := UStar.ofInt n') (c := UStar.ofInt n'') M N

/-- Horizontal composition preserves composition: the interchange law. -/
theorem hcomp_comp {n n' n'' : ℤ} {M M' M'' : StarHom n n'} {N N' N'' : StarHom n' n''}
    (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    hcomp (f ≫ f') (g ≫ g') = hcomp f g ≫ hcomp f' g' :=
  hcomp₂_comp (B := UStar) (a := UStar.ofInt n) (b := UStar.ofInt n') (c := UStar.ofInt n'')
    (f := M) (f' := M') (f'' := M'') (g := N) (g' := N') (g'' := N'') f f' g g'

/-- Horizontal composition is additive in the first variable. -/
theorem hcomp_add_left {n n' n'' : ℤ} {M M' : StarHom n n'} {N N' : StarHom n' n''}
    (f f' : M ⟶ M') (g : N ⟶ N') : hcomp (f + f') g = hcomp f g + hcomp f' g :=
  hcomp₂_add_left (B := UStar) (a := UStar.ofInt n) (b := UStar.ofInt n') (c := UStar.ofInt n'')
    (f := M) (f' := M') (g := N) (g' := N') f f' g

/-- Horizontal composition is additive in the second variable. -/
theorem hcomp_add_right {n n' n'' : ℤ} {M M' : StarHom n n'} {N N' : StarHom n' n''}
    (f : M ⟶ M') (g g' : N ⟶ N') : hcomp f (g + g') = hcomp f g + hcomp f g' :=
  hcomp₂_add_right (B := UStar) (a := UStar.ofInt n) (b := UStar.ofInt n')
    (c := UStar.ofInt n'') (f := M) (f' := M') (g := N) (g' := N') f g g'

/-- Horizontal composition adds degrees. -/
theorem hcomp_mem_homDeg {n n' n'' : ℤ} {M M' : StarHom n n'} {N N' : StarHom n' n''}
    {s t : ℤ} {f : M ⟶ M'} {g : N ⟶ N'} (hf : f ∈ homDeg M M' s) (hg : g ∈ homDeg N N' t) :
    hcomp f g ∈ homDeg (comp M N) (comp M' N') (s + t) :=
  starGrading.comp_mem (starGrading.whiskerRight_mem _ hf) (starGrading.whiskerLeft_mem _ hg)

/-- Horizontal composition places two diagrams side by side: the entry of the horizontal
composite of `f` and `g` from the summand of `(i, j)` to the summand of `(i', j')` is the
horizontal composite, in the 2-category of diagrams, of the entry of `f` from `i` to `i'` and
the entry of `g` from `j` to `j'`. -/
theorem entry_hcomp {n n' n'' : ℤ} {M M' : StarHom n n'} {N N' : StarHom n' n''} (f : M ⟶ M')
    (g : N ⟶ N') (i : M.ι) (j : N.ι) (i' : M'.ι) (j' : N'.ι) :
    entry (hcomp f g) (i, j) (i', j') =
      entry f i i' ▷ (N.X j).1 ≫ (M'.X i').1 ◁ entry g j j' :=
  whiskerRightMat_comp_whiskerLeftMat_apply (B := Translated Diagrams) (a := ⟨dObj n⟩)
    (b := ⟨dObj n'⟩) (c := ⟨dObj n''⟩) (F := M) (F' := M') (G := N) (G' := N') f g (i, j)
    (i', j')

/-! ### The 2-category `U` -/

/-- The 2-morphisms of the 2-category `KacMoody.Lauda.U` between two 1-morphisms from `n` to
`m` are the morphisms of degree zero of `U*(n, m)`: a morphism of `U*(n, m)` has the matrix of
a 2-morphism of `U` exactly when it is homogeneous of degree zero. -/
theorem exists_entry_eq_iff_mem_homDeg_zero {n m : ℤ} (M N : StarHom n m) (f : M ⟶ N) :
    (∃ η : (show Tests.obj n ⟶ Tests.obj m from M) ⟶ (show Tests.obj n ⟶ Tests.obj m from N),
      Tests.entry η = entry f) ↔ f ∈ homDeg M N 0 :=
  ⟨fun ⟨η, h⟩ => by
      have h2 : η.1 = f := h
      exact h2 ▸ η.2,
    fun h => ⟨⟨f, h⟩, rfl⟩⟩

end

end KacMoody.Lauda.StarHomTests
