/-
Doubling the module colours of a split family.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.NonAbsorbing
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LetteredFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian
import Mathlib.Data.Finite.Sum

/-!
# The morphisms that absorb no algebra colour are coreflective

Every morphism of split families of colours of left modules factors in one way through doubling
the target, an algebra colour set before each module colour, by a morphism that absorbs no
algebra colour followed by the absorption; projections to points double to projections
(Lurie, *Higher algebra*, Proposition 4.2.4.2: free modules).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.doubled`, `FieldTheoryResults.DefectTriple.absorption`
* `FieldTheoryResults.DefectTriple.existsUnique_doubled`
* `FieldTheoryResults.DefectTriple.exists_doubled_singletons`
-/

universe u

open CategoryTheory InfinityCat InfinityCat.leftModuleOperad ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

variable (X : SplitFamily.{u})

/-- The points of the doubled family: the points, and one for each module point. -/
abbrev DoubledPoint : Type :=
  Points X ⊕ {i : Points X // i ∈ X.obj.points.2}

/-- There are finitely many doubled points. -/
instance : Fintype (DoubledPoint X) :=
  Fintype.ofFinite _

/-- The module colours of the doubled family are those of the family. -/
def IsDoubledModule : DoubledPoint X → Prop :=
  Sum.elim (· ∈ X.obj.points.2) fun _ => False

/-- The family with an algebra colour added for each module colour. -/
def doubled : SplitFamily.{u} :=
  ofPoints (DoubledPoint X) (IsDoubledModule X)

/-- The points of the doubled family. -/
def doubledEquiv : DoubledPoint X ≃ Points (doubled X) :=
  Fintype.equivFin _

/-- The module points of the doubled family. -/
theorem mem_doubled_iff (k : DoubledPoint X) :
    doubledEquiv X k ∈ (doubled X).obj.points.2 ↔ IsDoubledModule X k := by
  change IsDoubledModule X ((Fintype.equivFin _).symm (doubledEquiv X k)) ↔ _
  rw [show (Fintype.equivFin (DoubledPoint X)).symm (doubledEquiv X k) = k from
    (Fintype.equivFin _).symm_apply_apply k]

/-- The point under a doubled point. -/
def underPoint (k : Points (doubled X)) : Points X :=
  Sum.elim id Subtype.val ((doubledEquiv X).symm k)

/-- The point under an original point. -/
@[simp]
theorem underPoint_inl (i : Points X) : underPoint X (doubledEquiv X (.inl i)) = i := by
  rw [underPoint, Equiv.symm_apply_apply]
  rfl

/-- The point under an added point. -/
@[simp]
theorem underPoint_inr (i : {i : Points X // i ∈ X.obj.points.2}) :
    underPoint X (doubledEquiv X (.inr i)) = i.1 := by
  rw [underPoint, Equiv.symm_apply_apply]
  rfl

open Classical in
/-- The doubled points over a point, the added one first. -/
def doubledFibre (j : Points X) : List (Points (doubled X)) :=
  if h : j ∈ X.obj.points.2 then [doubledEquiv X (.inr ⟨j, h⟩), doubledEquiv X (.inl j)]
  else [doubledEquiv X (.inl j)]

/-- The doubled points over a point are those under which it is. -/
theorem mem_doubledFibre (k : Points (doubled X)) (j : Points X) :
    k ∈ doubledFibre X j ↔ underPoint X k = j := by
  obtain ⟨s, rfl⟩ := (doubledEquiv X).surjective k
  rcases s with i | ⟨i, hi⟩ <;> unfold doubledFibre <;> split <;>
    simp_all [(doubledEquiv X).apply_eq_iff_eq]
  all_goals (intro h; subst_vars; simp_all)

/-- The absorption of the added algebra colours. -/
def absorption : doubled X ⟶ X :=
  homOfPair ⟨(fun k => some (underPoint X k), doubledFibre X),
    fun j => by
      show (doubledFibre X j).Nodup
      rw [doubledFibre]
      split <;> simp [(doubledEquiv X).apply_eq_iff_eq],
    fun k j => (mem_doubledFibre X k j).trans Option.some_inj.symm,
    fun k hk j hj => by
      obtain ⟨s, rfl⟩ := (doubledEquiv X).surjective k
      rw [mem_doubled_iff] at hk
      obtain rfl := Option.some.inj hj
      rcases s with i | i
      · simpa [IsDoubledModule] using hk
      · exact hk.elim,
    fun j hj => ⟨[doubledEquiv X (.inr ⟨j, hj⟩)], doubledEquiv X (.inl j),
      show doubledFibre X j = _ from dif_pos hj, (mem_doubled_iff X _).2 hj,
      fun k hk => by
        obtain rfl := List.mem_singleton.1 hk
        exact fun h => ((mem_doubled_iff X _).1 h)⟩⟩

/-- The map of points of the absorption. -/
theorem absorption_map (k : Points (doubled X)) :
    (absorption X).hom.1.1.map k = some (underPoint X k) :=
  rfl

variable {X} {Y : SplitFamily.{u}} (f : Y ⟶ X)

open Classical in
/-- The doubled point that a point goes to. -/
def liftPoint (a : Points Y) : Option (Points (doubled X)) :=
  (f.hom.1.1.map a).map fun i => doubledEquiv X
    (if h : i ∈ X.obj.points.2 ∧ a ∉ Y.obj.points.2 then .inr ⟨i, h.1⟩ else .inl i)

/-- The lifted point lies over the image. -/
theorem liftPoint_underPoint (a : Points Y) :
    (liftPoint f a).map (underPoint X) = f.hom.1.1.map a := by
  rw [liftPoint, Option.map_map]
  rcases f.hom.1.1.map a with _ | i
  · rfl
  · simp only [Option.map_some, Function.comp_apply]
    split <;> simp

/-- The points that go to a doubled point, in their order. -/
def liftFibre (k : Points (doubled X)) : List (Points Y) :=
  (f.hom.1.1.fibre (underPoint X k)).filter fun a => decide (liftPoint f a = some k)

/-- The lift to the doubled family. -/
def liftDoubled : Y ⟶ doubled X :=
  homOfPair ⟨(liftPoint f, liftFibre f),
    fun k => (f.hom.1.1.nodup_fibre _).filter _,
    fun a k => by
      show a ∈ liftFibre f k ↔ liftPoint f a = some k
      rw [liftFibre, List.mem_filter, decide_eq_true_iff]
      refine ⟨fun h => h.2, fun h => ⟨(f.hom.1.1.mem_fibre _ _).2 ?_, h⟩⟩
      rw [← liftPoint_underPoint f a, h, Option.map_some],
    fun a ha k hk => by
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hk
      rw [mem_doubled_iff, dif_neg fun h => h.2 ha]
      exact f.hom.1.1.mem_of_map_eq ha hi,
    fun k hk => by
      obtain ⟨s, rfl⟩ := (doubledEquiv X).surjective k
      rw [mem_doubled_iff] at hk
      rcases s with i | i
      · obtain ⟨l, t, hl, ht, hlt⟩ := f.hom.1.1.exists_fibre_eq (j := i) hk
        have hmap : ∀ a ∈ l ++ [t], f.hom.1.1.map a = some i := fun a ha =>
          (f.hom.1.1.mem_fibre a i).1 (hl ▸ ha)
        refine ⟨[], t, ?_, ht, fun _ h => absurd h List.not_mem_nil⟩
        show liftFibre f _ = _
        rw [liftFibre, underPoint_inl, hl, List.filter_append, List.filter_eq_nil_iff.2 fun a ha => ?_,
          List.filter_singleton, decide_eq_true (show liftPoint f t = _ by
            rw [liftPoint, hmap t (by simp), Option.map_some, dif_neg fun h => h.2 ht])]
        · rfl
        · rw [decide_eq_true_iff, liftPoint, hmap a (List.mem_append_left _ ha), Option.map_some,
            dif_pos ⟨hk, hlt a ha⟩]
          simp
      · exact hk.elim⟩

/-- The lift absorbs nothing. -/
theorem nonAbsorbing_liftDoubled : nonAbsorbing (liftDoubled f) := fun k hk => by
  obtain ⟨l, t, hl, -, hlt⟩ := (liftDoubled f).hom.1.1.exists_fibre_eq hk
  obtain ⟨s, rfl⟩ := (doubledEquiv X).surjective k
  rcases s with i | i
  · rcases l with _ | ⟨b, l⟩
    · exact ⟨t, hl⟩
    · exfalso
      have hb : liftPoint f b = some (doubledEquiv X (.inl i)) :=
        ((liftDoubled f).hom.1.1.mem_fibre b _).1 (hl ▸ List.mem_cons_self)
      obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 hb
      rw [(doubledEquiv X).apply_eq_iff_eq] at hj
      have hi : IsDoubledModule X (.inl i) := (mem_doubled_iff X _).1 hk
      split at hj
      · cases hj
      · next h =>
        obtain rfl := Sum.inl.inj hj
        exact h ⟨hi, hlt b List.mem_cons_self⟩
  · exact ((mem_doubled_iff X _).1 hk).elim

/-- A morphism is determined by its map of points and its composite with the absorption. -/
theorem doubled_hom_ext {g g' : Y ⟶ doubled X} (h : g ≫ absorption X = g' ≫ absorption X)
    (hmap : g.hom.1.1.map = g'.hom.1.1.map) : g = g' := by
  refine hom_ext' (Pair.Hom.ext hmap (funext fun k => ?_))
  have hsub : ∀ e : Y ⟶ doubled X, (e.hom.1.1.fibre k).Sublist
      ((doubledFibre X (underPoint X k)).flatMap e.hom.1.1.fibre) := fun e => by
    have h' : ([k].flatMap e.hom.1.1.fibre).Sublist _ := List.Sublist.flatMap
      (List.singleton_sublist.2 ((mem_doubledFibre X k (underPoint X k)).2 rfl)) e.hom.1.1.fibre
    simpa using h'
  have e : (doubledFibre X (underPoint X k)).flatMap g.hom.1.1.fibre =
      (doubledFibre X (underPoint X k)).flatMap g'.hom.1.1.fibre :=
    congrArg (fun φ : Y ⟶ X => φ.hom.1.1.fibre (underPoint X k)) h
  refine LetteredFamily.eq_of_sublist_of_mem_iff
    ((g ≫ absorption X).hom.1.1.nodup_fibre (underPoint X k)) (hsub g)
    ((hsub g').trans (LetteredFamily.sublist_of_eq e.symm)) fun a => ?_
  rw [g.hom.1.1.mem_fibre, g'.hom.1.1.mem_fibre, hmap]

/-- The lift followed by the absorption is the morphism. -/
theorem liftDoubled_absorption : liftDoubled f ≫ absorption X = f := by
  refine hom_ext' (Pair.Hom.ext (funext fun a => ?_) (funext fun j => ?_))
  · change (liftPoint f a).bind (fun k => some (underPoint X k)) = _
    rw [← liftPoint_underPoint f a, Option.map_eq_bind]
    rfl
  · change (doubledFibre X j).flatMap (liftFibre f) = _
    rw [doubledFibre]
    split
    · next hj =>
      obtain ⟨l, t, hl, ht, hlt⟩ := f.hom.1.1.exists_fibre_eq (j := j) hj
      have hmap : ∀ a ∈ l ++ [t], f.hom.1.1.map a = some j := fun a ha =>
        (f.hom.1.1.mem_fibre a j).1 (hl ▸ ha)
      have ht' : liftPoint f t = some (doubledEquiv X (.inl j)) := by
        rw [liftPoint, hmap t (by simp), Option.map_some, dif_neg fun h => h.2 ht]
      have hl' : ∀ a ∈ l, liftPoint f a = some (doubledEquiv X (.inr ⟨j, hj⟩)) := fun a ha => by
        rw [liftPoint, hmap a (List.mem_append_left _ ha), Option.map_some,
          dif_pos ⟨hj, hlt a ha⟩]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, liftFibre, underPoint_inl,
        underPoint_inr, hl, List.filter_append, List.filter_singleton, ht']
      rw [List.filter_eq_self.2 fun a ha => decide_eq_true (hl' a ha),
        List.filter_eq_nil_iff.2 fun a ha => by rw [hl' a ha]; simp]
      simp
    · next hj =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, liftFibre, underPoint_inl]
      refine List.filter_eq_self.2 fun a ha => decide_eq_true ?_
      rw [liftPoint, (f.hom.1.1.mem_fibre a j).1 ha, Option.map_some, dif_neg fun h => hj h.1]

/-- **Every morphism lifts in one way to the doubled family without absorption.** -/
theorem existsUnique_doubled {Y X : SplitFamily.{u}} (f : Y ⟶ X) :
    ∃! g : Y ⟶ doubled X, nonAbsorbing g ∧ g ≫ absorption X = f := by
  refine ⟨liftDoubled f, ⟨nonAbsorbing_liftDoubled f, liftDoubled_absorption f⟩, ?_⟩
  rintro g ⟨hg, hgf⟩
  refine doubled_hom_ext (hgf.trans (liftDoubled_absorption f).symm) (funext fun a => ?_)
  have hu : (g.hom.1.1.map a).map (underPoint X) = f.hom.1.1.map a := by
    rw [← hgf, Option.map_eq_bind]
    rfl
  change g.hom.1.1.map a = liftPoint f a
  rcases hga : g.hom.1.1.map a with _ | k
  · rw [hga, Option.map_none] at hu
    rw [liftPoint, ← hu, Option.map_none]
  · obtain ⟨s, rfl⟩ := (doubledEquiv X).surjective k
    rw [hga, Option.map_some] at hu
    rw [liftPoint, ← hu, Option.map_some]
    refine congrArg (fun z => some (doubledEquiv X z)) ?_
    rcases s with i | ⟨i, hi⟩
    · rw [underPoint_inl, dif_neg]
      rintro ⟨hi, ha⟩
      have hk := (mem_doubled_iff X (.inl i)).2 hi
      obtain ⟨b, hb⟩ := hg _ hk
      obtain ⟨l, t, hl, ht, -⟩ := g.hom.1.1.exists_fibre_eq hk
      have hab : a ∈ g.hom.1.1.fibre (doubledEquiv X (.inl i)) := (g.hom.1.1.mem_fibre _ _).2 hga
      have htb : t ∈ g.hom.1.1.fibre (doubledEquiv X (.inl i)) := hl ▸ by simp
      rw [hb, List.mem_singleton] at hab htb
      exact ha (hab.trans htb.symm ▸ ht)
    · have ha : a ∉ Y.obj.points.2 := fun ha =>
        (mem_doubled_iff X (.inr ⟨i, hi⟩)).1 (g.hom.1.1.mem_of_map_eq ha hga)
      rw [underPoint_inr, dif_pos ⟨hi, ha⟩]

/-- **A morphism under which every point has one preimage doubles to one.** -/
theorem exists_doubled_singletons {X P : SplitFamily.{u}} (π : X ⟶ P)
    (ι : Points P → Points X) (hι : ∀ j, π.hom.1.1.fibre j = [ι j]) :
    ∃ (g : doubled X ⟶ doubled P) (κ : Points (doubled P) → Points (doubled X)),
      nonAbsorbing g ∧ g ≫ absorption P = absorption X ≫ π ∧
        ∀ k, g.hom.1.1.fibre k = [κ k] := by
  have hmem : ∀ j, j ∈ P.obj.points.2 ↔ ι j ∈ X.obj.points.2 := fun j => by
    refine ⟨fun hj => ?_, fun hj => π.hom.1.1.mem_of_map_eq hj ((π.hom.1.1.mem_fibre _ _).1 ?_)⟩
    · obtain ⟨l, t, hl, ht, -⟩ := π.hom.1.1.exists_fibre_eq (j := j) hj
      obtain rfl : ι j = t := List.singleton_inj.1
        (by simpa using congrArg List.getLast? ((hι j).symm.trans hl) : [ι j] = [t])
      exact ht
    · rw [hι]
      exact List.mem_singleton_self _
  have hπ : ∀ j, π.hom.1.1.map (ι j) = some j := fun j =>
    (π.hom.1.1.mem_fibre _ _).1 (by rw [hι]; exact List.mem_singleton_self _)
  let f := absorption X ≫ π
  have hfib : ∀ j, f.hom.1.1.fibre j = doubledFibre X (ι j) := fun j => by
    change (π.hom.1.1.fibre j).flatMap (doubledFibre X) = _
    rw [hι, List.flatMap_singleton]
  have hmap : ∀ k, f.hom.1.1.map k = π.hom.1.1.map (underPoint X k) := fun k => rfl
  refine ⟨liftDoubled f, fun k => doubledEquiv X (Sum.elim (fun j => .inl (ι j))
    (fun j => .inr ⟨ι j.1, (hmem j.1).1 j.2⟩) ((doubledEquiv P).symm k)),
    nonAbsorbing_liftDoubled f, liftDoubled_absorption f, fun k => ?_⟩
  obtain ⟨s, rfl⟩ := (doubledEquiv P).surjective k
  change liftFibre f _ = _
  rw [liftFibre]
  simp only [Equiv.symm_apply_apply]
  rcases s with j | ⟨j, hj⟩
  · by_cases hj : j ∈ P.obj.points.2
    · have h1 : ¬ (doubledEquiv X (.inr ⟨ι j, (hmem j).1 hj⟩)) ∈ (doubled X).obj.points.2 :=
        fun h => (mem_doubled_iff X _).1 h
      have h2 : doubledEquiv X (.inl (ι j)) ∈ (doubled X).obj.points.2 :=
        (mem_doubled_iff X _).2 ((hmem j).1 hj)
      simp [hfib, doubledFibre, (hmem j).1 hj, liftPoint, hmap, hπ, hj, h1, h2]
    · simp [hfib, doubledFibre, (hmem j).not.1 hj, liftPoint, hmap, hπ, hj]
  · have h1 : ¬ (doubledEquiv X (.inr ⟨ι j, (hmem j).1 hj⟩)) ∈ (doubled X).obj.points.2 :=
      fun h => (mem_doubled_iff X _).1 h
    have h2 : doubledEquiv X (.inl (ι j)) ∈ (doubled X).obj.points.2 :=
      (mem_doubled_iff X _).2 ((hmem j).1 hj)
    simp [hfib, doubledFibre, (hmem j).1 hj, liftPoint, hmap, hπ, hj, h1, h2]

end FieldTheoryResults.DefectTriple

end
