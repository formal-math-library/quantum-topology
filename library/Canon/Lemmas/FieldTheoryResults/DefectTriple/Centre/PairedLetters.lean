/-
Small families with a second letter.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallFamilies

/-!
# Small families with a second letter

A small family with its own letters and one more, that no colour carries and that receives the
absorbed letters, projects to the family with its own letters by forgetting the extra one and to
the family with a single letter by merging, naturally in the family (Lurie, *Higher algebra*,
4.7.1).

## Main definitions

* `FieldTheoryResults.DefectTriple.pairedLetters`, with `pairedToOwn` and `pairedToOne`.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.leftModuleOperad ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

/-- A list without repetition of two values that has the first one only at the head is sorted. -/
theorem pairwise_lt_of_head {n : ℕ} (hn : n ≤ 1) :
    ∀ L : List (Fin (n + 1)), L.Nodup → ((0 : Fin (n + 1)) ∈ L → L.head? = some 0) →
      L.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | a :: L, hL, h => by
    obtain ⟨ha, hL'⟩ := List.nodup_cons.1 hL
    have h0 : (0 : Fin (n + 1)) ∉ L := fun h0 => by
      obtain rfl : a = 0 := Option.some.inj (h (List.mem_cons_of_mem _ h0))
      exact ha h0
    refine List.pairwise_cons.2
      ⟨fun b hb => ?_, pairwise_lt_of_head hn L hL' fun h' => absurd h' h0⟩
    have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb)
    have hba : b ≠ a := fun e => ha (e ▸ hb)
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero] at hb0 hba
    rw [Fin.lt_def]
    omega

variable {n m : ℕ}

/-- Morphisms of at most two letters that have the first one only at the head of the lists are
determined by the maps. -/
theorem hom_ext_of_head (hn : n ≤ 1)
    {φ ψ : Pair.Hom (Pair.mk (n + 1) ∅) (Pair.mk (m + 1) ∅)}
    (hmap : φ.map = ψ.map)
    (hφ : ∀ t, (0 : Fin (n + 1)) ∈ φ.fibre t → (φ.fibre t).head? = some 0)
    (hψ : ∀ t, (0 : Fin (n + 1)) ∈ ψ.fibre t → (ψ.fibre t).head? = some 0) : φ = ψ := by
  refine Pair.Hom.ext hmap (funext fun t => ?_)
  have h₁ := pairwise_lt_of_head hn _ (φ.nodup_fibre t) (hφ t)
  have h₂ := pairwise_lt_of_head hn _ (ψ.nodup_fibre t) (hψ t)
  refine ((List.perm_ext_iff_of_nodup (φ.nodup_fibre t) (ψ.nodup_fibre t)).2 fun i => ?_)
    |>.eq_of_pairwise (fun a b _ _ h h' => absurd h' h.asymm) h₁ h₂
  rw [φ.mem_fibre, ψ.mem_fibre, hmap]

/-- The letters sent along, the absorbed ones to the extra letter. -/
def withExtraMap (o : Pair.Hom (Pair.mk n ∅) (Pair.mk m ∅)) (i : Fin (n + 1)) :
    Option (Fin (m + 1)) :=
  Fin.cases (some 0) (fun k => some ((o.map k).elim 0 Fin.succ)) i

/-- Their lists, the extra letter first. -/
def withExtraFibre (o : Pair.Hom (Pair.mk n ∅) (Pair.mk m ∅)) (t : Fin (m + 1)) :
    List (Fin (n + 1)) :=
  Fin.cases (0 :: ((List.finRange n).filter fun k => (o.map k).isNone).map Fin.succ)
    (fun j => (o.fibre j).map Fin.succ) t

/-- A morphism of letters with an extra letter that receives the absorbed ones. -/
def withExtra (o : Pair.Hom (Pair.mk n ∅) (Pair.mk m ∅)) :
    Pair.Hom (Pair.mk (n + 1) ∅) (Pair.mk (m + 1) ∅) :=
  ⟨(withExtraMap o, withExtraFibre o), fun t => by
      refine Fin.cases ?_ (fun j => ?_) t
      · refine List.nodup_cons.2
          ⟨?_, ((List.nodup_finRange n).filter _).map (Fin.succ_injective _)⟩
        simp [Fin.succ_ne_zero]
      · exact (o.nodup_fibre j).map (Fin.succ_injective _),
    fun i t => by
      refine Fin.cases ?_ (fun j => ?_) t <;> refine Fin.cases ?_ (fun k => ?_) i
      · simp [withExtraMap, withExtraFibre]
      · change Fin.succ k ∈ (0 :: _ : List (Fin (n + 1))) ↔
          some ((o.map k).elim 0 Fin.succ) = some 0
        rcases hk : o.map k with _ | j' <;> simp [hk, Fin.succ_ne_zero]
      · change (0 : Fin (n + 1)) ∈ (o.fibre j).map Fin.succ ↔
          some (0 : Fin (m + 1)) = some j.succ
        simp [Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
      · change Fin.succ k ∈ (o.fibre j).map Fin.succ ↔
          some ((o.map k).elim 0 Fin.succ) = some j.succ
        rw [List.mem_map_of_injective (Fin.succ_injective _), o.mem_fibre]
        rcases hk : o.map k with _ | j' <;> simp [(Fin.succ_ne_zero j).symm],
    fun _ h => h.elim, fun _ h => h.elim⟩

/-- The extra letter heads the list it is in. -/
theorem head_withExtra (o : Pair.Hom (Pair.mk n ∅) (Pair.mk m ∅)) (t : Fin (m + 1))
    (h : (0 : Fin (n + 1)) ∈ (withExtra o).fibre t) :
    ((withExtra o).fibre t).head? = some 0 := by
  obtain rfl : t = 0 := Option.some.inj
    ((((withExtra o).mem_fibre 0 t).1 h).symm.trans (rfl : withExtraMap o 0 = some 0))
  rfl

/-- Forgetting the extra letter. -/
def forgetExtra (n : ℕ) : Pair.Hom (Pair.mk (n + 1) ∅) (Pair.mk n ∅) :=
  ⟨(fun i => Fin.cases none some i, fun j => [j.succ]), fun _ => List.nodup_singleton _,
    fun i j => by
      refine Fin.cases ?_ (fun k => ?_) i <;> simp [(Fin.succ_ne_zero j).symm],
    fun _ h => h.elim, fun _ h => h.elim⟩

/-- Merging all letters into one, the extra one first. -/
def mergeExtra (n : ℕ) : Pair.Hom (Pair.mk (n + 1) ∅) (Pair.mk 1 ∅) :=
  ⟨(fun _ => some (0 : Fin 1), fun _ => List.finRange (n + 1)), fun _ => List.nodup_finRange _,
    fun i t =>
      iff_of_true (List.mem_finRange i) (congrArg some (Subsingleton.elim (α := Fin 1) 0 t)),
    fun _ h => h.elim, fun _ h => h.elim⟩

/-- A small family has at most one letter of its own. -/
theorem letters_ownLetters_le (X : SmallFamily.{u}) :
    (LetteredFamily.ownLetters.obj X.obj).letters.down ≤ 1 := by
  have : Subsingleton (AlgebraPoint X.obj) :=
    ⟨fun a a' => Subtype.ext (X.property _ _ (iff_of_false a.2 a'.2))⟩
  exact Fintype.card_le_one_iff_subsingleton.2 this

/-- The letters of a small family and one more. -/
abbrev pairedObj (X : SmallFamily.{u}) : LetteredFamily.{u} where
  letters := ULift.up ((LetteredFamily.ownLetters.obj X.obj).letters.down + 1)
  family := X.obj
  label i := ((LetteredFamily.ownLetters.obj X.obj).label i).map Fin.succ
  label_eq_none_iff i :=
    Option.map_eq_none_iff.trans ((LetteredFamily.ownLetters.obj X.obj).label_eq_none_iff i)
  label_injective i j l hi hj := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 hj
    obtain rfl := Fin.succ_injective _ e
    exact (LetteredFamily.ownLetters.obj X.obj).label_injective i j _ ha hc

/-- **Small families with their letters and one more, that receives the absorbed letters.** -/
def pairedLetters : SmallFamily.{u} ⥤ LetteredFamily.{u} where
  obj := pairedObj
  map {X Y} f :=
    { onLetters := InducedCategory.homMk
        (withExtra (LetteredFamily.ownLetters.map f.hom).onLetters.hom)
      onFamily := f.hom
      sublist := fun t l hl => by
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hl
        refine (LetteredFamily.sublist_of_eq ?_).trans
          (((LetteredFamily.ownLetters.map f.hom).sublist t j hj).map Fin.succ)
        exact List.map_filterMap.symm }
  map_id X := LetteredFamily.Hom.ext (InducedCategory.hom_ext (hom_ext_of_head
    (letters_ownLetters_le X) (funext fun i => by
      refine Fin.cases rfl (fun k => ?_) i
      change some (((LetteredFamily.ownLetters.map (𝟙 X.obj)).onLetters.hom.map k).elim 0
        Fin.succ) = some k.succ
      rw [LetteredFamily.ownLetters.map_id]
      rfl)
    (head_withExtra _) fun t ht => by
      obtain rfl : (0 : Fin _) = t := List.mem_singleton.1 ht
      rfl)) rfl
  map_comp {X Y Z} f g := LetteredFamily.Hom.ext (InducedCategory.hom_ext (hom_ext_of_head
    (letters_ownLetters_le X) (funext fun i => by
      refine Fin.cases rfl (fun k => ?_) i
      change some (((LetteredFamily.ownLetters.map (f.hom ≫ g.hom)).onLetters.hom.map k).elim 0
        Fin.succ) = (some (((LetteredFamily.ownLetters.map f.hom).onLetters.hom.map k).elim 0
          Fin.succ)).bind (withExtraMap (LetteredFamily.ownLetters.map g.hom).onLetters.hom)
      rw [LetteredFamily.ownLetters.map_comp, Option.bind_some]
      change some ((((LetteredFamily.ownLetters.map f.hom).onLetters.hom.map k).bind
        (LetteredFamily.ownLetters.map g.hom).onLetters.hom.map).elim 0 Fin.succ) = _
      rcases (LetteredFamily.ownLetters.map f.hom).onLetters.hom.map k with _ | j <;> rfl)
    (head_withExtra _) fun t ht => by
      obtain ⟨s, hs, h0⟩ := List.mem_flatMap.1 ht
      obtain rfl : s = 0 := Option.some.inj
        ((((withExtra (LetteredFamily.ownLetters.map f.hom).onLetters.hom).mem_fibre 0 s).1
          h0).symm.trans rfl)
      have := head_withExtra (LetteredFamily.ownLetters.map g.hom).onLetters.hom t hs
      obtain ⟨L, hL⟩ := List.head?_eq_some_iff.1 this
      change (((withExtra (LetteredFamily.ownLetters.map g.hom).onLetters.hom).fibre t).flatMap
        (withExtra (LetteredFamily.ownLetters.map f.hom).onLetters.hom).fibre).head? = some 0
      rw [hL]
      rfl)) rfl

/-- Forgetting the extra letter, naturally. -/
def pairedToOwn : pairedLetters.{u} ⟶ isSmall.ι ⋙ LetteredFamily.ownLetters where
  app X :=
    { onLetters := InducedCategory.homMk (forgetExtra _)
      onFamily := 𝟙 X.obj
      sublist := fun t l hl => LetteredFamily.sublist_of_eq (List.filterMap_cons_some
        (f := fun i => ((LetteredFamily.ownLetters.obj X.obj).label i).map Fin.succ)
        (congrArg (Option.map Fin.succ) hl)) }
  naturality {X Y} f := LetteredFamily.Hom.ext (InducedCategory.hom_ext (Pair.Hom.ext
    (funext fun i => by
      refine Fin.cases rfl (fun k => ?_) i
      change (some (((LetteredFamily.ownLetters.map f.hom).onLetters.hom.map k).elim 0
        Fin.succ)).bind (Fin.cases none some) = (some k).bind _
      rw [Option.bind_some, Option.bind_some]
      rcases h : (LetteredFamily.ownLetters.map f.hom).onLetters.hom.map k with _ | j
      · exact h.symm
      · exact h.symm)
    (funext fun j => (List.flatMap_singleton _ _).trans (List.map_eq_flatMap ..))))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The set of one letter. -/
abbrev oneLetter : Letters.{u} :=
  ULift.up 1

/-- Merging the letters, naturally. -/
def pairedToOne : pairedLetters.{u} ⟶ LetterFibre.ofSmall (S := oneLetter) (0 : Fin 1) ⋙
    ObjectProperty.ι _ ⋙ Functor.Fiber.fiberInclusion where
  app X :=
    { onLetters := InducedCategory.homMk (mergeExtra _)
      onFamily := 𝟙 X.obj
      sublist := fun t l hl => by
        classical
        change (if t ∈ X.obj.obj.points.2 then none else some (0 : Fin 1)) = some l at hl
        split at hl
        · cases hl
        next ht =>
          obtain ⟨j, hj⟩ := (LetteredFamily.ownLetters.obj X.obj).exists_label_eq ht
          refine (LetteredFamily.sublist_of_eq (List.filterMap_cons_some
            (f := fun i => ((LetteredFamily.ownLetters.obj X.obj).label i).map Fin.succ)
            (congrArg (Option.map Fin.succ) hj))).trans ?_
          exact List.singleton_sublist.2 (List.mem_finRange _) }
  naturality {X Y} f := LetteredFamily.Hom.ext (InducedCategory.hom_ext (hom_ext_of_head
    (m := 0) (letters_ownLetters_le X) (funext fun i => by
      refine Fin.cases rfl (fun k => ?_) i
      rfl)
    (fun t _ => by
      change ((List.finRange (_ + 1)).flatMap (withExtra _).fibre).head? = some 0
      rw [List.finRange_succ]
      rfl)
    fun t _ => by
      change (([t] : List (Fin 1)).flatMap fun _ => List.finRange (_ + 1)).head? = some 0
      rw [List.finRange_succ]
      rfl))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end FieldTheoryResults.DefectTriple

end
