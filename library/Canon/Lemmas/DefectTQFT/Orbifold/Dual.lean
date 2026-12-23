import Canon.DefectTQFT.Orbifold.Decoration
import Canon.Lemmas.DefectTQFT.Bord.Map
import Canon.Lemmas.SimplicialComplex.Pachner.Faces
import Canon.Lemmas.DefectTQFT.Orbifold.FlagSigns
import Mathlib.Combinatorics.Colex

/-!
# Decorated duals of complexes on the natural numbers

A finite complex on `ℕ`, ordered by the numbers, with signs on the listings of its top simplices
has a decorated dual on the numbers of its faces, a face being numbered by the sum of the powers
of two at its vertices.  The decorated dual of a triangulation is the one of its image in `ℕ`.
A renaming of the vertices that keeps the order within each face carries duals to duals.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.OrbifoldLabels.natDual A c K hK o`: the decorated dual.

## Main results

* `DefectTQFT.OrbifoldLabels.dualComplex_eq_natDual`: the comparison with `dualComplex`.
* `DefectTQFT.OrbifoldLabels.natDual_rename`: renamings that keep the order within each face.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

/-- The family of sets numbered by the members of `u`. -/
def natChainOf (u : Finset ℕ) : Finset (Finset ℕ) := u.image Finset.equivBitIndices

/-- The sets numbered by `u` form a chain of nonempty faces of `K`. -/
def IsNatChain (K : Set (Finset ℕ)) (u : Finset ℕ) : Prop :=
  u.Nonempty ∧ (∀ t ∈ natChainOf u, t ∈ K ∧ t.Nonempty) ∧
    IsChain (· ⊆ ·) (natChainOf u : Set (Finset ℕ))

theorem card_natChainOf (u : Finset ℕ) : (natChainOf u).card = u.card :=
  card_image_of_injective _ Finset.equivBitIndices.injective

theorem natChainOf_mono {t u : Finset ℕ} (h : t ⊆ u) : natChainOf t ⊆ natChainOf u :=
  image_subset_image h

theorem IsNatChain.mono {K : Set (Finset ℕ)} {u t : Finset ℕ} (hu : IsNatChain K u) (htu : t ⊆ u)
    (ht : t.Nonempty) : IsNatChain K t :=
  ⟨ht, fun s hs => hu.2.1 s (natChainOf_mono htu hs), hu.2.2.mono (natChainOf_mono htu)⟩

theorem IsNatChain.nonempty_chain {K : Set (Finset ℕ)} {u : Finset ℕ} (hu : IsNatChain K u) :
    (natChainOf u).Nonempty :=
  hu.1.image _

/-- The least member of a chain of sets is a member of it and lies in each member. -/
theorem dualCell_spec {V : Type*} [DecidableEq V] {c : Finset (Finset V)}
    (hc : IsChain (· ⊆ ·) (c : Set (Finset V))) (hne : c.Nonempty) :
    dualCell c ∈ c ∧ ∀ t ∈ c, dualCell c ⊆ t := by
  obtain ⟨a, ha, hmin⟩ := c.exists_min_image Finset.card hne
  have hle : ∀ t ∈ c, a ⊆ t := fun t ht => by
    rcases hc.total ha ht with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmin t ht)).ge
  have hd : dualCell c = a := by
    rw [dualCell, dif_pos hne]
    exact le_antisymm (Finset.inf'_le id ha) (Finset.le_inf' hne id fun t ht => hle t ht)
  exact hd ▸ ⟨ha, hle⟩

/-- A chain has at most as many members as the numbers from its least card to a bound. -/
theorem card_chain_add_card_le {V : Type*} [DecidableEq V] {c : Finset (Finset V)}
    (hc : IsChain (· ⊆ ·) (c : Set (Finset V))) (hne : c.Nonempty) {b : ℕ}
    (hb : ∀ s ∈ c, s.card ≤ b) : c.card + (dualCell c).card ≤ b + 1 := by
  classical
  obtain ⟨hmem, hle⟩ := dualCell_spec hc hne
  have hinj : Set.InjOn Finset.card (c : Set (Finset V)) := fun x hx y hy hxy => by
    rcases hc.total hx hy with h | h
    · exact Finset.eq_of_subset_of_card_le h hxy.ge
    · exact (Finset.eq_of_subset_of_card_le h hxy.le).symm
  have := Finset.card_le_card (show c.image Finset.card ⊆ Finset.Icc (dualCell c).card b from
    fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Icc.2 ⟨Finset.card_le_card (hle t ht), hb t ht⟩)
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at this
  have := hb _ hmem
  omega

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

open Classical in
/-- The index and label of the open simplex of the dual on the numbers `u`. -/
def natLabel (c : ℕ) (K : Set (Finset ℕ)) (o : List ℕ → ℤˣ) (u : Finset ℕ) :
    Option (Σ i, D.Label i) :=
  if IsNatChain K u ∧ ∀ t ∈ natChainOf u, t.card + c ≤ n + 1 then
    some (A.stratum (dualCell (natChainOf u)).card (o ((dualCell (natChainOf u)).sort (· ≤ ·))))
  else none

/-- The decorated dual of the finite complex `K` on `ℕ` with the signs `o` on the listings of its
simplices with `n + 1 - c` vertices. -/
def natDual (c : ℕ) (K : Set (Finset ℕ)) (hK : IsFiniteComplex K) (o : List ℕ → ℤˣ) :
    StratifiedComplex D.Label c where
  label := A.natLabel c K o
  label_empty := by
    rw [natLabel, if_neg]
    rintro ⟨⟨h, -⟩, -⟩
    exact not_nonempty_empty h
  finite_faces := by
    obtain ⟨U, hU⟩ := hK.bounded
    refine ((U.powerset.image Finset.equivBitIndices.symm).powerset.finite_toSet).subset
      fun u hu => ?_
    simp only [Set.mem_ofPred_eq, natLabel] at hu
    split_ifs at hu with h
    · exact mem_powerset.2 fun x hx => mem_image.2 ⟨_, mem_powerset.2
        (hU _ (h.1.2.1 _ (mem_image_of_mem _ hx)).1), Equiv.symm_apply_apply _ x⟩
    · simp at hu
  isSome_of_subset u t hu htu ht := by
    simp only [natLabel] at hu ⊢
    split_ifs at hu with h
    · rw [if_pos ⟨h.1.mono htu ht, fun s hs => h.2 s (natChainOf_mono htu hs)⟩]
      simp
    · simp at hu
  card_le u x hx := by
    simp only [natLabel] at hx
    split_ifs at hx with h
    obtain rfl := Option.some.inj hx
    obtain ⟨hmem, -⟩ := dualCell_spec h.1.2.2 h.1.nonempty_chain
    have hp := h.2 _ hmem
    have hp0 := Finset.card_pos.2 (h.1.2.1 _ hmem).2
    have key := card_chain_add_card_le h.1.2.2 h.1.nonempty_chain (b := n + 1 - c)
      fun s hs => by have := h.2 s hs; omega
    rw [card_natChainOf] at key
    unfold stratum
    split_ifs with h₁
    · simp only [Fin.val_succ]
      omega
    all_goals
      simp only [Fin.val_zero]
      omega
  orient := StratifiedComplex.topOrient (A.natLabel c K o) c fun u =>
    (-1) ^ (c * (n + 1 - (dualCell (natChainOf u)).card + 1)) *
      flagSign o ((u.sort (· ≤ ·)).map Finset.equivBitIndices)
  orient_eq_one := StratifiedComplex.topOrient_eq_one _ _ _

end OrbifoldLabels

/-- A face of a complex on `Fin N`, seen in `ℕ`. -/
def natFace {N : ℕ} (t : Finset (Fin N)) : Finset ℕ := t.image Fin.val

/-- The image in `ℕ` of a complex on `Fin N`, with the empty face. -/
def natFaces {N : ℕ} (K : PreAbstractSimplicialComplex (Fin N)) : Set (Finset ℕ) :=
  Pachner.rename Fin.val (Pachner.augment K)

theorem natFace_injective (N : ℕ) : Function.Injective (natFace (N := N)) :=
  image_injective Fin.val_injective

/-- The number of a set is the number of its image. -/
theorem equivBitIndices_barycentreNumber {N : ℕ} (t : Finset (Fin N)) :
    Finset.equivBitIndices (barycentreNumber t) = natFace t := by
  rw [← Finset.equivBitIndices.symm.injective.eq_iff, Equiv.symm_apply_apply]
  show barycentreNumber t = ∑ i ∈ natFace t, 2 ^ i
  rw [natFace, sum_image fun a _ b _ h => Fin.val_injective h]
  rfl

/-- A set numbered `m` with all members below `N` is the set that `m` stands for in `Fin N`. -/
theorem natFace_vertexSetOf {N m : ℕ} (h : ∀ i ∈ Finset.equivBitIndices m, i < N) :
    natFace (vertexSetOf N m) = Finset.equivBitIndices m := by
  ext i
  simp only [natFace, vertexSetOf, mem_image, mem_filter, mem_univ, true_and,
    Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices]
  refine ⟨fun ⟨j, hj, e⟩ => e ▸ hj, fun hi => ⟨⟨i, h i ?_⟩, hi, rfl⟩⟩
  simpa using hi

/-- The numbers of a chain in `Fin N` are those of the image chain. -/
theorem isNumberedChain_iff {N : ℕ} (K : PreAbstractSimplicialComplex (Fin N)) (u : Finset ℕ) :
    IsNumberedChain K u ↔ IsNatChain (natFaces K) u := by
  constructor
  · rintro ⟨hnum, hne, hmem, hch⟩
    have e : ∀ x ∈ u, Finset.equivBitIndices x = natFace (vertexSetOf N x) := fun x hx => by
      rw [← equivBitIndices_barycentreNumber, hnum x hx]
    refine ⟨image_nonempty.1 hne, fun t ht => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      have hm := hmem _ (mem_image_of_mem _ hx)
      rw [e x hx]
      exact ⟨⟨_, Or.inr hm, rfl⟩, (K.isRelLowerSet_faces hm).1.image _⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      rw [e x hx, e y hy] at hab ⊢
      exact (hch (mem_coe.2 (mem_image_of_mem _ hx)) (mem_coe.2 (mem_image_of_mem _ hy))
        fun h => hab (by rw [h])).imp image_subset_image image_subset_image
  · rintro ⟨hne, hmem, hch⟩
    have key : ∀ x ∈ u, ∃ t ∈ K.faces, Finset.equivBitIndices x = natFace t ∧
        vertexSetOf N x = t ∧ barycentreNumber t = x := fun x hx => by
      obtain ⟨⟨t, ht, e⟩, htne⟩ := hmem _ (mem_image_of_mem _ hx)
      replace e : natFace t = Finset.equivBitIndices x := e
      have htK : t ∈ K.faces := (Pachner.mem_augment_iff_of_nonempty
        (image_nonempty.1 (show (natFace t).Nonempty from e ▸ htne))).1 ht
      refine ⟨t, htK, e.symm, natFace_injective N ?_, ?_⟩
      · rw [natFace_vertexSetOf fun i hi => ?_, e]
        rw [← e] at hi
        obtain ⟨j, -, rfl⟩ := mem_image.1 hi
        exact j.isLt
      · exact Finset.equivBitIndices.injective ((equivBitIndices_barycentreNumber t).trans e)
    refine ⟨fun x hx => ?_, hne.image _, fun t ht => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨t, -, -, e, e'⟩ := key x hx
      rw [e, e']
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      obtain ⟨t, ht, -, e, -⟩ := key x hx
      exact e.symm ▸ ht
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      obtain ⟨s, -, es, es', -⟩ := key x hx
      obtain ⟨t, -, et, et', -⟩ := key y hy
      rw [es', et'] at hab ⊢
      have := hch (mem_coe.2 (mem_image_of_mem _ hx)) (mem_coe.2 (mem_image_of_mem _ hy))
      rw [es, et] at this
      exact (this fun h => hab (natFace_injective N h)).imp
        (image_subset_image_iff Fin.val_injective).1 (image_subset_image_iff Fin.val_injective).1

/-- The sets of a numbered chain in `ℕ` are those in `Fin N`. -/
theorem natChainOf_eq {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)} {u : Finset ℕ}
    (hu : IsNumberedChain K u) : natChainOf u = (chainOf N u).image natFace := by
  rw [chainOf, natChainOf, image_image]
  refine image_congr fun x hx => ?_
  rw [Function.comp_apply, ← equivBitIndices_barycentreNumber, hu.1 x hx]

/-- The least member of the image of a chain is the image of its least member. -/
theorem dualCell_image {V W : Type*} [DecidableEq V] [DecidableEq W] {f : V → W}
    {c : Finset (Finset V)} (hc : IsChain (· ⊆ ·) (c : Set (Finset V))) (hne : c.Nonempty) :
    dualCell (c.image (Finset.image f)) = (dualCell c).image f := by
  obtain ⟨hmem, hle⟩ := dualCell_spec hc hne
  rw [dualCell, dif_pos (hne.image _)]
  refine le_antisymm (Finset.inf'_le id (mem_image_of_mem _ hmem))
    (Finset.le_inf' _ id fun t ht => ?_)
  obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
  exact image_subset_image (hle s hs)

theorem sort_image_eq_map {V W : Type*} [LinearOrder V] [LinearOrder W] {f : V → W}
    (s : Finset V) (hf : StrictMonoOn f s) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
  · exact List.pairwise_map.2 ((Finset.pairwise_sort s (· ≤ ·)).imp_of_mem fun ha hb h =>
      hf.monotoneOn (mem_coe.2 ((mem_sort _).1 ha)) (mem_coe.2 ((mem_sort _).1 hb)) h)
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun x => ?_
    · exact List.Nodup.map_on (fun a ha b hb h => hf.injOn
        (mem_coe.2 ((mem_sort _).1 ha)) (mem_coe.2 ((mem_sort _).1 hb)) h) (Finset.sort_nodup _ _)
    · simp

/-- The flag listing of the images of sets in a chain under a map increasing on all of them. -/
theorem flagList_map {V W : Type*} [LinearOrder V] [LinearOrder W] {f : V → W} {U : Finset V}
    (hf : StrictMonoOn f U) :
    ∀ (l : List (Finset V)) (t : Finset V), t ⊆ U → (∀ s ∈ l, s ⊆ U) →
      flagList (t.image f) (l.map (Finset.image f)) = (flagList t l).map f
  | [], _, _, _ => rfl
  | s :: l, t, ht, hl => by
    have hs : s ⊆ U := hl s (List.mem_cons_self ..)
    rw [List.map_cons, flagList, flagList, List.map_append,
      flagList_map hf l s hs fun r hr => hl r (List.mem_cons_of_mem _ hr),
      ← sort_image_eq_map _ (hf.mono (coe_subset.2 (sdiff_subset.trans hs)))]
    congr 2
    ext x
    simp only [mem_sdiff, mem_image]
    exact ⟨fun ⟨⟨a, ha, e⟩, hn⟩ => ⟨a, ⟨ha, fun hat => hn ⟨a, hat, e⟩⟩, e⟩,
      fun ⟨a, ⟨ha, hat⟩, e⟩ => ⟨⟨a, ha, e⟩, fun ⟨b, hb, e'⟩ =>
        hat (hf.injOn (hs ha) (ht hb) (e.trans e'.symm) ▸ hb)⟩⟩

/-- A flag listing lists vertices of the sets in the family. -/
theorem mem_flagList {V : Type*} [LinearOrder V] {U : Finset V} :
    ∀ {l : List (Finset V)} {t : Finset V}, (∀ s ∈ l, s ⊆ U) → ∀ {x : V}, x ∈ flagList t l →
      x ∈ U
  | [], _, _, _, h => by simp [flagList] at h
  | s :: l, _, hl, _, h => by
    rcases List.mem_append.1 h with h | h
    · exact hl s (List.mem_cons_self ..) (mem_sdiff.1 ((mem_sort _).1 h)).1
    · exact mem_flagList (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) {c : ℕ}

/-- The decorated dual of a complex on `Fin N` is that of its image in `ℕ`. -/
theorem dualComplex_eq_natDual {N : ℕ} (K : PreAbstractSimplicialComplex (Fin N))
    (sign : Finset (Fin N) → ℤˣ) (hK : IsFiniteComplex (natFaces K)) (o : List ℕ → ℤˣ)
    (ho : ∀ l : List (Fin N), o (l.map Fin.val) = listingSign sign l) :
    A.dualComplex c K sign = A.natDual c (natFaces K) hK o := by
  classical
  have hlab : A.dualLabel c K sign = A.natLabel c (natFaces K) o := funext fun u => by
    simp only [dualLabel, natLabel, ← isNumberedChain_iff]
    by_cases h : IsNumberedChain K u
    swap
    · simp [h]
    rw [natChainOf_eq h, show (natFace : Finset (Fin N) → Finset ℕ) = Finset.image Fin.val from rfl,
      dualCell_image h.2.2.2 h.2.1, sort_image_eq_map _ (Fin.val_strictMono.strictMonoOn _),
      ho, card_image_of_injective _ Fin.val_injective]
    simp [h, listingSign, Finset.sort_toFinset, inversions_eq_zero (Finset.pairwise_sort _ _),
      card_image_of_injective _ Fin.val_injective]
  refine StratifiedComplex.ext hlab (funext fun u => ?_)
  simp only [dualComplex, natDual]
  simp only [StratifiedComplex.topOrient, hlab]
  split_ifs with htop
  swap
  · rfl
  obtain ⟨x, hx, -⟩ := htop
  rw [natLabel] at hx
  split_ifs at hx with h
  have hnum := (isNumberedChain_iff K u).2 h.1
  rw [natChainOf_eq hnum,
    show (natFace : Finset (Fin N) → Finset ℕ) = Finset.image Fin.val from rfl,
    dualCell_image hnum.2.2.2 hnum.2.1, card_image_of_injective _ Fin.val_injective]
  congr 1
  have e : (u.sort (· ≤ ·)).map Finset.equivBitIndices =
      ((u.sort (· ≤ ·)).map (vertexSetOf N)).map (Finset.image Fin.val) := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    rw [← hnum.1 x ((mem_sort _).1 hx), equivBitIndices_barycentreNumber, Function.comp_apply,
      hnum.1 x ((mem_sort _).1 hx)]
    rfl
  rw [e]
  cases (u.sort (· ≤ ·)).map (vertexSetOf N) with
  | nil => rfl
  | cons s l =>
    rw [dualOrientation, List.map_cons, flagSign, flagSign, List.length_map,
      card_image_of_injective _ Fin.val_injective, ← List.map_cons,
      ← image_empty (Fin.val : Fin N → ℕ),
      flagList_map (U := univ) (Fin.val_strictMono.strictMonoOn _) _ _ (subset_univ _)
        fun _ _ => subset_univ _]
    rw [ho]

end OrbifoldLabels

/-- The renumbering of the barycentres that goes with a renaming of the vertices. -/
def barycentreMap (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  Finset.equivBitIndices.symm ((Finset.equivBitIndices x).image f)

theorem equivBitIndices_barycentreMap (f : ℕ → ℕ) (x : ℕ) :
    Finset.equivBitIndices (barycentreMap f x) = (Finset.equivBitIndices x).image f :=
  Equiv.apply_symm_apply _ _

theorem natChainOf_image (f : ℕ → ℕ) (u : Finset ℕ) :
    natChainOf (u.image (barycentreMap f)) = (natChainOf u).image (Finset.image f) := by
  simp only [natChainOf, image_image]
  exact image_congr fun x _ => equivBitIndices_barycentreMap f x

/-- Numbers increase along inclusions of the sets they stand for. -/
theorem le_of_equivBitIndices_subset {x y : ℕ}
    (h : Finset.equivBitIndices x ⊆ Finset.equivBitIndices y) : x ≤ y := by
  rw [← Finset.equivBitIndices.symm_apply_apply x, ← Finset.equivBitIndices.symm_apply_apply y]
  exact sum_le_sum_of_subset h

/-- Along a chain the renumbering increases. -/
theorem strictMonoOn_barycentreMap {K : Set (Finset ℕ)} {f : ℕ → ℕ} {u : Finset ℕ}
    (hu : IsNatChain K u) (hf : ∀ t ∈ K, Set.InjOn f t) :
    StrictMonoOn (barycentreMap f) (u : Set ℕ) := by
  intro x hx y hy hxy
  have hne : Finset.equivBitIndices x ≠ Finset.equivBitIndices y :=
    fun h => hxy.ne (Finset.equivBitIndices.injective h)
  have hsub : Finset.equivBitIndices x ⊆ Finset.equivBitIndices y :=
    (hu.2.2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hne).resolve_right fun h =>
      hxy.not_ge (le_of_equivBitIndices_subset h)
  refine lt_of_le_of_ne (le_of_equivBitIndices_subset ?_) fun h => hne ?_
  · rw [equivBitIndices_barycentreMap, equivBitIndices_barycentreMap]
    exact image_subset_image hsub
  · have e := congrArg Finset.equivBitIndices h
    rw [equivBitIndices_barycentreMap, equivBitIndices_barycentreMap] at e
    refine eq_of_subset_of_card_le hsub ?_
    have hy' := (hu.2.1 _ (mem_image_of_mem _ hy)).1
    have hx' := (hu.2.1 _ (mem_image_of_mem _ hx)).1
    rw [← card_image_of_injOn (hf _ hx'), e, card_image_of_injOn (hf _ hy')]

/-- A renaming increasing on a set does not change the sign of its listing. -/
theorem relabelSign_eq_one {f : ℕ → ℕ} {s : Finset ℕ} (hf : StrictMonoOn f (s : Set ℕ)) :
    relabelSign f s = 1 := by
  rw [relabelSign, filter_eq_empty_iff.2, card_empty, pow_zero]
  rintro ⟨a, b⟩ hab ⟨h, h'⟩
  rw [mem_product] at hab
  exact (hf hab.1 hab.2 h).asymm h'

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) {c : ℕ}

open Classical in
/-- A renaming of the vertices, injective on them and increasing on each face, carries the dual
to the dual, renumbered. -/
theorem natDual_rename {K : Set (Finset ℕ)} (hK : IsFiniteComplex K) {f : ℕ → ℕ}
    (hf : Set.InjOn f (vertexSet K)) (hmono : ∀ t ∈ K, StrictMonoOn f (t : Set ℕ))
    {o o' : List ℕ → ℤˣ} (ho : ∀ l : List ℕ, (∀ x ∈ l, x ∈ vertexSet K) → o' (l.map f) = o l) :
    Set.InjOn (barycentreMap f) (A.natDual c K hK o).vertices ∧
      A.natDual c (Pachner.rename f K) (hK.rename f) o' =
        (A.natDual c K hK o).map (barycentreMap f) := by
  set P := A.natDual c K hK o with hP
  have hvert : ∀ x ∈ P.vertices, Finset.equivBitIndices x ∈ K := fun x hx => by
    change (A.natLabel c K o {x}).isSome at hx
    unfold natLabel at hx
    split_ifs at hx with h
    · exact (h.1.2.1 _ (mem_image_of_mem _ (mem_singleton_self x))).1
    · simp at hx
  have hinj : Set.InjOn (barycentreMap f) P.vertices := fun x hx y hy h => by
    have e := congrArg Finset.equivBitIndices h
    rw [equivBitIndices_barycentreMap, equivBitIndices_barycentreMap] at e
    refine Finset.equivBitIndices.injective (Subset.antisymm ?_ ?_)
    · exact (image_subset_image_iff_of_injOn hf (hK.subset_vertexSet (hvert x hx))
        (hK.subset_vertexSet (hvert y hy))).1 e.subset
    · exact (image_subset_image_iff_of_injOn hf (hK.subset_vertexSet (hvert y hy))
        (hK.subset_vertexSet (hvert x hx))).1 e.ge
  refine ⟨hinj, ?_⟩
  set g := barycentreMap f
  set back : Finset ℕ → Finset ℕ := fun v => P.vertexFinset.filter (g · ∈ v)
  have hback : ∀ v, IsNatChain (Pachner.rename f K) v →
      (∀ t ∈ natChainOf v, t.card + c ≤ n + 1) → (back v).image g = v := fun v hv hc => by
    refine subset_antisymm (image_subset_iff.2 fun x hx => (mem_filter.1 hx).2) fun y hy => ?_
    obtain ⟨⟨t, ht, e⟩, hne⟩ := hv.2.1 _ (mem_image_of_mem _ hy)
    replace e : t.image f = Finset.equivBitIndices y := e
    have htne : t.Nonempty := image_nonempty.1 (show (t.image f).Nonempty from e ▸ hne)
    refine mem_image.2 ⟨Finset.equivBitIndices.symm t, mem_filter.2 ⟨?_, ?_⟩, ?_⟩
    · refine StratifiedComplex.mem_vertexFinset.2 ?_
      change (A.natLabel c K o _).isSome
      unfold natLabel
      rw [if_pos]
      · simp
      have e' : natChainOf {Finset.equivBitIndices.symm t} = {t} := by
        rw [natChainOf, image_singleton, Equiv.apply_symm_apply]
      refine ⟨⟨singleton_nonempty _, ?_, ?_⟩, ?_⟩ <;> rw [e']
      · simpa using ⟨ht, htne⟩
      · simp [IsChain.singleton]
      · have h1 := hc _ (mem_image_of_mem _ hy)
        rw [← e, card_image_of_injOn (hf.mono (hK.subset_vertexSet ht))] at h1
        simpa using h1
    all_goals
      have e'' : g (Finset.equivBitIndices.symm t) = y := Finset.equivBitIndices.injective (by
        rw [equivBitIndices_barycentreMap, Equiv.apply_symm_apply, e])
    · exact e'' ▸ hy
    · exact e''
  have hchain : ∀ v, (IsNatChain (Pachner.rename f K) v ∧
      ∀ t ∈ natChainOf v, t.card + c ≤ n + 1) ↔
      ((back v).image g = v ∧ IsNatChain K (back v) ∧
        ∀ t ∈ natChainOf (back v), t.card + c ≤ n + 1) := fun v => by
    have hcard : ∀ x ∈ back v, ((Finset.equivBitIndices x).image f).card =
        (Finset.equivBitIndices x).card := fun x hx => card_image_of_injOn (hf.mono
      (hK.subset_vertexSet (hvert x (StratifiedComplex.mem_vertexFinset.1 (mem_filter.1 hx).1))))
    constructor
    · rintro ⟨hv, hc⟩
      have e := hback v hv hc
      refine ⟨e, ⟨image_nonempty.1 (e.symm ▸ hv.1), fun t ht => ?_, fun a ha b hb hab => ?_⟩,
        fun t ht => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
        refine ⟨hvert x (StratifiedComplex.mem_vertexFinset.1 (mem_filter.1 hx).1),
          (image_nonempty (f := f)).1 ?_⟩
        rw [← equivBitIndices_barycentreMap]
        exact (hv.2.1 _ (mem_image_of_mem _ (mem_filter.1 hx).2)).2
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 ha)
        obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hb)
        have hX := hK.subset_vertexSet (hvert x
          (StratifiedComplex.mem_vertexFinset.1 (mem_filter.1 hx).1))
        have hY := hK.subset_vertexSet (hvert y
          (StratifiedComplex.mem_vertexFinset.1 (mem_filter.1 hy).1))
        have := hv.2.2 (mem_coe.2 (mem_image_of_mem _ (mem_filter.1 hx).2))
          (mem_coe.2 (mem_image_of_mem _ (mem_filter.1 hy).2)) fun h => hab (by
            rw [Finset.equivBitIndices.injective.eq_iff] at h ⊢
            exact hinj (StratifiedComplex.mem_vertexFinset.1 (mem_filter.1 hx).1)
              (StratifiedComplex.mem_vertexFinset.1 (mem_filter.1 hy).1) h)
        rw [equivBitIndices_barycentreMap, equivBitIndices_barycentreMap] at this
        exact this.imp (image_subset_image_iff_of_injOn hf hX hY).1
          (image_subset_image_iff_of_injOn hf hY hX).1
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
        rw [← hcard x hx, ← equivBitIndices_barycentreMap]
        exact hc _ (mem_image_of_mem _ (mem_filter.1 hx).2)
    · rintro ⟨e, hb, hc⟩
      have e' : natChainOf v = (natChainOf (back v)).image (Finset.image f) := by
        conv_lhs => rw [← e]
        exact natChainOf_image f _
      refine ⟨⟨e ▸ hb.1.image g, ?_, ?_⟩, ?_⟩
      · rw [e']
        intro s hs
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
        exact ⟨⟨t, (hb.2.1 t ht).1, rfl⟩, (hb.2.1 t ht).2.image f⟩
      · rw [e', coe_image]
        exact IsChain.image_of_map_rel _ _ _ (fun a b h => image_subset_image h) hb.2.2
      · rw [e']
        intro s hs
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
        exact (Nat.add_le_add_right card_image_le c).trans (hc t ht)
  have hdata : ∀ v, IsNatChain (Pachner.rename f K) v →
      (∀ t ∈ natChainOf v, t.card + c ≤ n + 1) →
      dualCell (natChainOf v) = (dualCell (natChainOf (back v))).image f ∧
        dualCell (natChainOf (back v)) ∈ K := fun v hv hc => by
    obtain ⟨e, hb, -⟩ := (hchain v).1 ⟨hv, hc⟩
    refine ⟨?_, (hb.2.1 _ (dualCell_spec hb.2.2 hb.nonempty_chain).1).1⟩
    conv_lhs => rw [← e, natChainOf_image]
    exact dualCell_image hb.2.2 hb.nonempty_chain
  have hlab : A.natLabel c (Pachner.rename f K) o' = (P.map g).label := funext fun v => by
    change _ = if (back v).image g = v then A.natLabel c K o (back v) else none
    by_cases hv : IsNatChain (Pachner.rename f K) v ∧ ∀ t ∈ natChainOf v, t.card + c ≤ n + 1
    · obtain ⟨e, hb⟩ := (hchain v).1 hv
      obtain ⟨ed, hdK⟩ := hdata v hv.1 hv.2
      rw [if_pos e, natLabel, if_pos hv, natLabel, if_pos hb, ed,
        card_image_of_injOn (hf.mono (hK.subset_vertexSet hdK)),
        sort_image_eq_map _ (hmono _ hdK),
        ho _ fun x hx => hK.subset_vertexSet hdK ((mem_sort _).1 hx)]
    · rw [natLabel, if_neg hv]
      split_ifs with e
      · rw [natLabel, if_neg fun hb => hv ((hchain v).2 ⟨e, hb⟩)]
      · rfl
  refine StratifiedComplex.ext hlab (funext fun v => ?_)
  have hlab' : A.natLabel c (Pachner.rename f K) o' =
      fun s => if (back s).image g = s then P.label (back s) else none := hlab
  simp only [natDual, StratifiedComplex.map, StratifiedComplex.topOrient, hlab']
  refine ite_congr rfl (fun htop => ?_) fun _ => rfl
  obtain ⟨x, hx, hxc⟩ := htop
  have hv : IsNatChain (Pachner.rename f K) v ∧ ∀ t ∈ natChainOf v, t.card + c ≤ n + 1 := by
    have hx' : A.natLabel c (Pachner.rename f K) o' v = some x := by rw [hlab']; exact hx
    rw [natLabel] at hx'
    split_ifs at hx' with h
    exact h
  obtain ⟨e, hb⟩ := (hchain v).1 hv
  have hgm : StrictMonoOn g (back v : Set ℕ) :=
    strictMonoOn_barycentreMap hb.1 fun t ht => (hmono t ht).injOn
  have hPtop : P.IsTop (back v) := by
    change ∃ x, A.natLabel c K o (back v) = some x ∧ _
    refine ⟨x, ?_, ?_⟩
    · rw [← hx]
      exact (if_pos e).symm
    · rw [← card_image_of_injOn hgm.injOn, e, hxc]
  show _ = P.orient (back v) * relabelSign g (back v)
  rw [relabelSign_eq_one hgm, mul_one]
  have horient : P.orient (back v) =
      (-1) ^ (c * (n + 1 - (dualCell (natChainOf (back v))).card + 1)) *
      flagSign o (((back v).sort (· ≤ ·)).map Finset.equivBitIndices) := by
    simp only [hP, natDual, StratifiedComplex.topOrient]
    exact if_pos hPtop
  rw [horient]
  obtain ⟨ed, hdK⟩ := hdata v hv.1 hv.2
  rw [ed, card_image_of_injOn (hf.mono (hK.subset_vertexSet hdK))]
  congr 1
  have e' : (v.sort (· ≤ ·)).map Finset.equivBitIndices =
      (((back v).sort (· ≤ ·)).map Finset.equivBitIndices).map (Finset.image f) := by
    conv_lhs => rw [← e, sort_image_eq_map _ hgm]
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => equivBitIndices_barycentreMap f x
  rw [e']
  obtain ⟨U, hU, hUK, hUm⟩ : ∃ U, (∀ t ∈ natChainOf (back v), t ⊆ U) ∧
      (U : Set ℕ) ⊆ vertexSet K ∧ StrictMonoOn f (U : Set ℕ) := by
    obtain ⟨U, hmem, hmax⟩ := (natChainOf (back v)).exists_max_image Finset.card
      hb.1.nonempty_chain
    refine ⟨U, fun t ht => ?_, hK.subset_vertexSet (hb.1.2.1 U hmem).1,
      hmono U (hb.1.2.1 U hmem).1⟩
    rcases hb.1.2.2.total hmem ht with h | h
    · exact (eq_of_subset_of_card_le h (hmax t ht)).ge
    · exact h
  have hl : ∀ s ∈ ((back v).sort (· ≤ ·)).map Finset.equivBitIndices, s ⊆ U := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    exact hU _ (mem_image_of_mem _ ((mem_sort _).1 hx))
  generalize ((back v).sort (· ≤ ·)).map Finset.equivBitIndices = L at hl
  cases L with
  | nil => rfl
  | cons s l =>
    rw [List.map_cons, flagSign, flagSign, List.length_map,
      card_image_of_injOn (hUm.injOn.mono (coe_subset.2 (hl s (List.mem_cons_self ..)))),
      ← List.map_cons, ← image_empty f, flagList_map hUm _ _ (empty_subset U) hl, image_empty,
      ho _ fun x hx => hUK (mem_flagList hl hx)]

end OrbifoldLabels

end DefectTQFT

end
