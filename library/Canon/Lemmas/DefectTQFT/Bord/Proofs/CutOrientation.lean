/-
Orientations of three-manifolds cut open along surfaces.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.DefectTQFT.Bord.Proofs.CutManifold
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Signs
import Canon.Lemmas.PL.CutOpen.Proofs.ChainSign

/-!
# Orientations of three-manifolds cut open

Let the tetrahedra of a triangulated three-manifold be oriented, coherently at each triangle outside
a surface.  These orientations give coherent signs of the three-manifold cut open along the surface.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isCoherentSign_cutSpace`
-/

open Finset PL Canon.TriangleSurface

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {P : StratifiedComplex L 0} {A R : Set (Finset ℕ)}

/-- The numbers `x 0, …, x 3` list the vertices in the order in which the faces of `F` get them. -/
def IsListing (F : Finset (Side R)) (x : Fin 4 → ℕ) : Prop :=
  ∀ a ∈ F, ∀ i : Fin 4, x i ∈ a.face ↔ (i : ℕ) < a.face.card

theorem card_le_card {a b : Side R} (hab : a ≤ b ∨ b ≤ a) : a ≤ b ↔ a.face.card ≤ b.face.card := by
  refine ⟨fun h => Finset.card_le_card h.1, fun h => hab.elim id fun h' => ?_⟩
  exact (Side.eq_of_le le_rfl h' (Finset.eq_of_subset_of_card_le h'.1 h).symm).le

/-- The longest chains have faces of all dimensions. -/
theorem exists_card_eq (hR : R ⊆ P.faces) {F : Finset (Side R)} (hF : F.card = 4)
    (hc : ∀ a ∈ F, ∀ b ∈ F, a ≤ b ∨ b ≤ a) (i : Fin 4) : ∃ a ∈ F, a.face.card = i + 1 := by
  have h : F.image (fun a => a.face.card) = Icc 1 4 := by
    refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hn
      obtain ⟨t, ht⟩ := a.side_nonempty
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (P.isSome_of_subset
        (hR (Side.mem_and_subset ht).1) (Side.mem_and_subset ht).2 a.face_nonempty)
      exact mem_Icc.2 ⟨a.face_nonempty.card_pos,
        (P.card_le hx).trans (Nat.succ_le_succ (Nat.lt_succ_iff.1 x.1.2))⟩
    · rw [card_image_of_injOn fun a ha b hb e => ?_, hF, Nat.card_Icc]
      exact le_antisymm ((card_le_card (hc a ha b hb)).2 e.le)
        ((card_le_card (hc b hb a ha)).2 e.ge)
  have hi := i.2
  exact mem_image.1 (h ▸ mem_Icc.2 ⟨by omega, by omega⟩)

/-- The longest chains have listings. -/
theorem exists_isListing (hR : R ⊆ P.faces) {F : Finset (Side R)} (hF : F.card = 4)
    (hc : ∀ a ∈ F, ∀ b ∈ F, a ≤ b ∨ b ≤ a) : ∃ x, IsListing F x := by
  choose a ha hai using exists_card_eq hR hF hc
  have hex (i : Fin 4) : ∃ x ∈ (a i).face, ∀ b ∈ F, b.face.card ≤ i → x ∉ b.face := by
    induction i using Fin.cases with
    | zero =>
      obtain ⟨x, hx⟩ := (a 0).face_nonempty
      exact ⟨x, hx, fun b _ h => absurd b.face_nonempty.card_pos (by simpa using h)⟩
    | succ j =>
      obtain ⟨x, hx, hxj⟩ := exists_mem_notMem_of_card_lt_card
        (s := (a j.castSucc).face) (t := (a j.succ).face) (by rw [hai, hai]; simp)
      refine ⟨x, hx, fun b hb h h' => hxj (((card_le_card (hc b hb _ (ha _))).2 ?_).1 h')⟩
      rw [hai]
      simpa using h
  choose x hx hxb using hex
  refine ⟨x, fun b hb i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra h'
    exact hxb i b hb (not_lt.1 h') h
  · exact ((card_le_card (hc _ (ha i) b hb)).2 ((hai i).trans_le h)).1 (hx i)

namespace IsListing

variable {F : Finset (Side R)} {x x' : Fin 4 → ℕ} (h : IsListing F x) (hR : R ⊆ P.faces)
  (hF : F.card = 4) (hc : ∀ a ∈ F, ∀ b ∈ F, a ≤ b ∨ b ≤ a)
include h hR hF hc

/-- The listed vertices are different. -/
theorem injective : Function.Injective x := by
  suffices hlt : ∀ i j : Fin 4, i < j → x i ≠ x j from fun i j e => by
    by_contra hij
    exact (lt_or_gt_of_ne hij).elim (fun h => hlt i j h e) fun h => hlt j i h e.symm
  intro i j hij e
  obtain ⟨a, ha, hai⟩ := exists_card_eq hR hF hc i
  have h1 : x i ∈ a.face := (h a ha i).2 (hai ▸ Nat.lt_succ_self i)
  have h2 := (h a ha j).1 (e ▸ h1)
  rw [hai] at h2
  exact absurd hij (by rw [Fin.lt_def]; omega)

/-- The faces are sets of the first listed vertices. -/
theorem face_eq {a : Side R} (ha : a ∈ F) :
    a.face = (univ.filter fun i : Fin 4 => (i : ℕ) < a.face.card).image x := by
  refine (eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    exact (h a ha i).2 (mem_filter.1 hi).2
  · obtain ⟨t, ht⟩ := a.side_nonempty
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (P.isSome_of_subset
      (hR (Side.mem_and_subset ht).1) (Side.mem_and_subset ht).2 a.face_nonempty)
    have h4 : a.face.card ≤ 4 := (P.card_le hy).trans (Nat.succ_le_succ (Nat.lt_succ_iff.1 y.1.2))
    rw [card_image_of_injective _ (h.injective hR hF hc), Fin.card_filter_val_lt]
    omega

/-- There is only one listing. -/
theorem unique (h' : IsListing F x') : x = x' := by
  funext i
  obtain ⟨a, ha, hai⟩ := exists_card_eq hR hF hc i
  have h1 : x' i ∈ a.face := (h' a ha i).2 (hai ▸ Nat.lt_succ_self i)
  rw [h.face_eq hR hF hc ha] at h1
  obtain ⟨j, hj, hji⟩ := mem_image.1 h1
  have hj' := (mem_filter.1 hj).2
  rw [hai] at hj'
  obtain ⟨b, hb, hbj⟩ := exists_card_eq hR hF hc j
  have h2 := (h' b hb i).1 (hji ▸ (h b hb j).2 (hbj ▸ Nat.lt_succ_self j))
  rw [hbj] at h2
  rw [← hji, show j = i from Fin.ext (by omega)]

end IsListing

open scoped Classical in
/-- The orientation of a longest chain by that of its tetrahedron. -/
def chainSign (P : StratifiedComplex L 0) (F : Finset (Side R)) : ℤˣ :=
  if h : ∃ x, IsListing F x then natSign P.orient (List.ofFn h.choose) else 1

theorem chainSign_eq (hR : R ⊆ P.faces) {F : Finset (Side R)} (hF : F.card = 4)
    (hc : ∀ a ∈ F, ∀ b ∈ F, a ≤ b ∨ b ≤ a) {x : Fin 4 → ℕ} (h : IsListing F x) :
    chainSign P F = natSign P.orient (List.ofFn x) := by
  have hex : ∃ x, IsListing F x := ⟨x, h⟩
  rw [chainSign, dif_pos hex, hex.choose_spec.unique hR hF hc h]

section Exchange

variable [DecidableEq (Side R)] {c : Finset (Side R)} {b b' : Side R} (hR : R ⊆ P.faces)
  (hc3 : c.card = 3) (hb : b ∉ c) (hb' : b' ∉ c) (hne : b ≠ b')
  (hch : ∀ x ∈ insert b c, ∀ y ∈ insert b c, x ≤ y ∨ y ≤ x)
  (hch' : ∀ x ∈ insert b' c, ∀ y ∈ insert b' c, x ≤ y ∨ y ≤ x)
include hR hc3 hb hb' hch hch'

/-- Elements that can be exchanged in a longest chain have the same dimension. -/
theorem card_eq_of_exchange : b.face.card = b'.face.card := by
  have hF' : (insert b' c).card = 4 := by rw [card_insert_of_notMem hb', hc3]
  have hF : (insert b c).card = 4 := by rw [card_insert_of_notMem hb, hc3]
  obtain ⟨t, ht⟩ := b'.side_nonempty
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (P.isSome_of_subset
    (hR (Side.mem_and_subset ht).1) (Side.mem_and_subset ht).2 b'.face_nonempty)
  have h4 : b'.face.card ≤ 4 := (P.card_le hy).trans (Nat.succ_le_succ (Nat.lt_succ_iff.1 y.1.2))
  have h0 := b'.face_nonempty.card_pos
  obtain ⟨a, ha, hab'⟩ := exists_card_eq hR hF hch ⟨b'.face.card - 1, by omega⟩
  have hab : a.face.card = b'.face.card := hab'.trans (Nat.sub_add_cancel h0)
  rcases mem_insert.1 ha with e | ha
  · exact e ▸ hab
  · have h1 := hch' a (mem_insert_of_mem ha) b' (mem_insert_self b' c)
    exact absurd (le_antisymm ((card_le_card h1).2 hab.le) ((card_le_card h1.symm).2 hab.ge) ▸ ha)
      hb'

include hne

/-- The exchange of a face below the tetrahedron changes the sign. -/
theorem chainSign_eq_neg_of_lt (hm : b.face.card < 4) :
    chainSign P (insert b c) = -chainSign P (insert b' c) := by
  have hF' : (insert b' c).card = 4 := by rw [card_insert_of_notMem hb', hc3]
  have hF : (insert b c).card = 4 := by rw [card_insert_of_notMem hb, hc3]
  have hcard := card_eq_of_exchange hR hc3 hb hb' hch hch'
  obtain ⟨x, hx⟩ := exists_isListing hR hF hch
  have hxinj := hx.injective hR hF hch
  have h0 := b.face_nonempty.card_pos
  have hca {a : Side R} (ha : a ∈ c) : a.face.card ≠ b.face.card := fun e => hb <| by
    have h1 := hch a (mem_insert_of_mem ha) b (mem_insert_self b c)
    exact le_antisymm ((card_le_card h1).2 e.le) ((card_le_card h1.symm).2 e.ge) ▸ ha
  let j : Fin 4 := ⟨b.face.card - 1, by omega⟩
  let j' : Fin 4 := ⟨b.face.card, hm⟩
  have hjj : j ≠ j' := fun e => by
    have := congrArg Fin.val e
    simp only [j, j'] at this
    omega
  -- the next face
  obtain ⟨N, hN, hNm⟩ := exists_card_eq hR hF hch j'
  have hNm : N.face.card = b.face.card + 1 := hNm
  have hNc : N ∈ c := (mem_insert.1 hN).resolve_left fun e => by
    rw [e] at hNm
    omega
  have hbN : b ≤ N := (card_le_card (hch b (mem_insert_self b c) N hN)).2 (by omega)
  have hbN' : b' ≤ N :=
    (card_le_card (hch' b' (mem_insert_self b' c) N (mem_insert_of_mem hNc))).2 (by omega)
  have hxj : x j ∉ b'.face := fun hxj => by
    refine hne (Side.eq_of_le hbN hbN' (eq_of_subset_of_card_le (fun y hy => ?_) hcard.ge))
    rw [hx.face_eq hR hF hch (mem_insert_self b c)] at hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    have hi := (mem_filter.1 hi).2
    rcases eq_or_ne i j with rfl | hij
    · exact hxj
    have hij' : (i : ℕ) < b.face.card - 1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt hi) fun e =>
      hij (Fin.ext e)
    obtain ⟨a, ha, hai⟩ := exists_card_eq hR hF hch ⟨b.face.card - 2, by omega⟩
    have hai : a.face.card = b.face.card - 2 + 1 := hai
    have hac : a ∈ c := (mem_insert.1 ha).resolve_left fun e => by
      rw [e] at hai
      omega
    exact ((card_le_card (hch' a (mem_insert_of_mem hac) b' (mem_insert_self b' c))).2
      (by omega)).1 ((hx a ha i).2 (by omega))
  have hb'e : b'.face = N.face.erase (x j) := eq_of_subset_of_card_le
    (subset_erase.2 ⟨hbN'.1, hxj⟩) (by
      rw [card_erase_of_mem ((hx N hN j).2 (by simp only [j]; omega))]
      omega)
  have hx' : IsListing (insert b' c) (x ∘ Equiv.swap j j') := by
    intro a ha i
    rw [Function.comp_apply]
    rcases mem_insert.1 ha with e | ha
    · have h1 : x (Equiv.swap j j' i) ∈ b'.face ↔
          Equiv.swap j j' i ≠ j ∧ (Equiv.swap j j' i : ℕ) < b.face.card + 1 := by
        rw [hb'e, mem_erase, hxinj.ne_iff, hx N hN, hNm]
      rw [e, h1, ← hcard, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1
        simp only [j, j', ne_eq, Fin.mk.injEq]
        omega
      · subst h2
        simp only [j', ne_eq, not_true, false_and, lt_irrefl]
      · have : (i : ℕ) ≠ b.face.card := fun e => h2 (Fin.ext e)
        simp only [ne_eq, h1, not_false_iff, true_and]
        omega
    · have := hca ha
      rw [hx a (mem_insert_of_mem ha), Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1
        simp only [j, j']
        omega
      · subst h2
        simp only [j, j']
        omega
      · rfl
  have hswap : List.ofFn (x ∘ Equiv.swap j j') =
      (List.ofFn x).map (Equiv.swap (x j) (x j')) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (hxinj.swap_apply j j' i).symm)
  rw [chainSign_eq hR hF hch hx, chainSign_eq hR hF' hch' hx', hswap,
    natSign_map_swap _ (List.nodup_ofFn.2 hxinj) (List.mem_ofFn.2 ⟨j, rfl⟩)
      (List.mem_ofFn.2 ⟨j', rfl⟩) (hxinj.ne hjj), neg_neg]

/-- The exchange of the tetrahedron changes the sign. -/
theorem chainSign_eq_neg_of_eq (hm : b.face.card = 4)
    (htwo : ∀ f ∈ R, f.card = 3 → P.HasTwoCofaces f)
    (hcof : ∀ f ∈ R, f.card = 3 → ∀ d ∉ f, insert d f ∈ P.faces → P.IsCoface f d) :
    chainSign P (insert b c) = -chainSign P (insert b' c) := by
  have hF' : (insert b' c).card = 4 := by rw [card_insert_of_notMem hb', hc3]
  have hF : (insert b c).card = 4 := by rw [card_insert_of_notMem hb, hc3]
  have hcard := card_eq_of_exchange hR hc3 hb hb' hch hch'
  have h4 {t : Finset ℕ} (ht : t ∈ R) : t.card ≤ 4 := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hR ht)
    exact (P.card_le hy).trans (Nat.succ_le_succ (Nat.lt_succ_iff.1 y.1.2))
  have hbR {b : Side R} (hb : b.face.card = 4) : b.face ∈ R := by
    obtain ⟨t, ht⟩ := b.side_nonempty
    obtain ⟨htR, hbt⟩ := Side.mem_and_subset ht
    rwa [eq_of_subset_of_card_le hbt ((h4 htR).trans hb.ge)]
  obtain ⟨x, hx⟩ := exists_isListing hR hF hch
  have hxinj := hx.injective hR hF hch
  -- the triangle
  obtain ⟨T, hT, hT3⟩ := exists_card_eq hR hF hch 2
  have hT3 : T.face.card = 3 := hT3
  have hTc : T ∈ c := (mem_insert.1 hT).resolve_left fun e => by
    rw [e] at hT3
    omega
  have hTb : T ≤ b := (card_le_card (hch T hT b (mem_insert_self b c))).2 (by omega)
  have hTb' : T ≤ b' := (card_le_card (hch' T (mem_insert_of_mem hTc) b' (mem_insert_self b' c))).2
    (by omega)
  have hTR : T.face ∈ R := by
    by_contra hTR
    have h1 := hTb'.2 (Side.face_mem_side (hbR (hcard ▸ hm)))
    rw [Side.side_eq (hTb.2 (Side.face_mem_side (hbR hm)))] at h1
    suffices h2 : ∀ {t u : Finset ℕ}, SameSide R T.face t u → t = u from
      hne (Side.eq_of_mem (hbR hm) (h2 h1))
    intro t u htu
    induction htu with
    | rel t u htu =>
      obtain ⟨htR, huR, hTt, htu⟩ := htu
      refine eq_of_subset_of_card_le htu ((h4 huR).trans ?_)
      have h3 := Finset.card_lt_card (hTt.ssubset_of_ne fun e => hTR (e ▸ htR))
      omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hins {b : Side R} {y : ℕ} (hb : b.face.card = 4) (hTb : T ≤ b) (hy : y ∈ b.face)
      (hyT : y ∉ T.face) : b.face = insert y T.face :=
    (eq_of_subset_of_card_le (insert_subset hy hTb.1)
      (by rw [card_insert_of_notMem hyT]; omega)).symm
  have hx3 : x 3 ∈ b.face := (hx b (mem_insert_self b c) 3).2 (by rw [hm]; norm_num)
  have hx3T : x 3 ∉ T.face := fun h => absurd ((hx T hT 3).1 h) (by rw [hT3]; norm_num)
  obtain ⟨y, hy, hyT⟩ := exists_mem_notMem_of_card_lt_card
    (show T.face.card < b'.face.card by omega)
  have hxy : x 3 ≠ y := fun e => hne (Side.eq_of_mem (hbR hm) (by
    rw [hins hm hTb hx3 hx3T, hins (hcard ▸ hm) hTb' hy hyT, e]))
  have hx' : IsListing (insert b' c) (Function.update x 3 y) := by
    intro a ha i
    rcases mem_insert.1 ha with e | ha
    · refine iff_of_true ?_ (by rw [e, ← hcard, hm]; exact i.2)
      rw [e]
      rcases eq_or_ne i 3 with rfl | hi
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hi]
        refine hTb'.1 ((hx T hT i).2 ?_)
        have := i.2
        have : (i : ℕ) ≠ 3 := fun e => hi (Fin.ext e)
        omega
    · have haT : a ≤ T := by
        refine (card_le_card (hch a (mem_insert_of_mem ha) T hT)).2 ?_
        have h1 : a.face.card ≠ b.face.card := fun e => hb <| by
          have h1 := hch a (mem_insert_of_mem ha) b (mem_insert_self b c)
          exact le_antisymm ((card_le_card h1).2 e.le) ((card_le_card h1.symm).2 e.ge) ▸ ha
        have h2 : a ≤ b ∨ b ≤ a := hch a (mem_insert_of_mem ha) b (mem_insert_self b c)
        have h3 : a.face.card ≤ 4 := by
          obtain ⟨t, ht⟩ := a.side_nonempty
          obtain ⟨htR, hat⟩ := Side.mem_and_subset ht
          exact (Finset.card_le_card hat).trans (h4 htR)
        omega
      rcases eq_or_ne i 3 with rfl | hi
      · rw [Function.update_self]
        refine iff_of_false (fun h => hyT (haT.1 h)) ?_
        have := Finset.card_le_card haT.1
        simp only [Fin.isValue, Fin.coe_ofNat_eq_mod]
        omega
      · rw [Function.update_of_ne hi, hx a (mem_insert_of_mem ha)]
  have hsign {x : Fin 4 → ℕ} (hx : Function.Injective x)
      (hT : ({x 0, x 1, x 2} : Finset ℕ) = T.face) : natSign P.orient (List.ofFn x) =
        (-1) ^ inversions [x 0, x 1, x 2] * P.cofaceSign T.face (x 3) := by
    have h1 : [x 0, x 1, x 2].Nodup := by simp [hx.eq_iff]
    have h2 : [x 0, x 1, x 2].toFinset = T.face := by simp [← hT]
    rw [show List.ofFn x = [x 0, x 1, x 2] ++ [x 3] by simp [List.ofFn_succ],
      natSign_append _ h1 (List.nodup_singleton _), h2, cofaceSign]
    simp [inversions]
  have hT012 : ({x 0, x 1, x 2} : Finset ℕ) = T.face := by
    refine eq_of_subset_of_card_le ?_ ?_
    · simp [insert_subset_iff, hx T hT, hT3]
    · rw [card_eq_three.2 ⟨_, _, _, hxinj.ne (by decide : (0 : Fin 4) ≠ 1),
        hxinj.ne (by decide : (0 : Fin 4) ≠ 2), hxinj.ne (by decide : (1 : Fin 4) ≠ 2), rfl⟩, hT3]
  have h0 : Function.update x 3 y 0 = x 0 := Function.update_of_ne (by decide) _ _
  have h1 : Function.update x 3 y 1 = x 1 := Function.update_of_ne (by decide) _ _
  have h2 : Function.update x 3 y 2 = x 2 := Function.update_of_ne (by decide) _ _
  have h3 : Function.update x 3 y 3 = y := Function.update_self ..
  rw [chainSign_eq hR hF hch hx, chainSign_eq hR hF' hch' hx', hsign hxinj hT012,
    hsign (hx'.injective hR hF' hch') (by rw [h0, h1, h2, hT012]), h0, h1, h2, h3, ← mul_neg]
  congr 1
  obtain ⟨p, q, hpq, hiff, hneg⟩ := htwo _ hTR hT3
  have hp := (hiff _).1 (hcof _ hTR hT3 _ hx3T (hins hm hTb hx3 hx3T ▸ hR (hbR hm)))
  have hq := (hiff _).1
    (hcof _ hTR hT3 _ hyT (hins (hcard ▸ hm) hTb' hy hyT ▸ hR (hbR (hcard ▸ hm))))
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact absurd (hp.trans hq.symm) hxy
  · rw [hp, hq, hneg, neg_neg]
  · rw [hp, hq, hneg]
  · exact absurd (hp.trans hq.symm) hxy

end Exchange

/-- In a three-manifold the two cofaces of a triangle in its stratum are all. -/
theorem isCoface_of_mem (hP : ∀ x : P.Space,
    ∃ e : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ e.source) {f : Finset ℕ}
    (hf : f ∈ P.faces) (hf3 : f.card = 3) (htwo : P.HasTwoCofaces f) {d : ℕ} (hd : d ∉ f)
    (hdf : insert d f ∈ P.faces) : P.IsCoface f d := by
  classical
  have : Finite P.faces := P.finite_faces
  have := Fintype.ofFinite (Side P.faces)
  obtain ⟨p, q, hpq, hiff, -⟩ := htwo
  by_contra hno
  obtain ⟨hdp, hdq⟩ := not_or.1 (hno.imp (hiff d).2)
  have hcof {r : ℕ} (hr : r = p ∨ r = q) : r ∉ f ∧ insert r f ∈ P.faces := by
    obtain ⟨h1, h2⟩ := (hiff r).2 hr
    exact ⟨h1, by rw [mem_faces, h2]; exact hf⟩
  have hO := isChainManifold hP
  obtain ⟨T, rfl⟩ := exists_face_eq hf
  obtain ⟨t, ht, -⟩ := hO.exists_mem T ∅ (notMem_empty T) (by simp)
  obtain ⟨htc, hTt, hch⟩ := mem_chainLink.1 ht
  obtain ⟨w, hw, hw4⟩ := mem_image.1
    ((image_card_face ht).symm ▸ mem_Icc.2 ⟨by norm_num, le_rfl⟩ : 4 ∈ _)
  have hwt : w ∈ t := (mem_insert.1 hw).resolve_left fun e => by
    rw [e] at hw4
    omega
  have he : t.erase w ∈ edges (chainLink T) :=
    mem_edges.2 ⟨by rw [card_erase_of_mem hwt, htc], t, ht, erase_subset w t⟩
  have hinj := injOn_card_face hch
  have hxT {x : Side P.faces} (hx : x ∈ t.erase w) : x ≤ T ∧ x ≠ T := by
    obtain ⟨hxw, hx⟩ := mem_erase.1 hx
    have h1 : x.face.card ≠ 4 := fun h => hxw (hinj (mem_insert_of_mem hx) hw (h.trans hw4.symm))
    have h2 : x ≠ T := fun e => hTt (e ▸ hx)
    refine ⟨(hch x (mem_insert_of_mem hx) T (mem_insert_self T t)).resolve_right fun h => h2 ?_, h2⟩
    refine (eq_of_face_eq (eq_of_subset_of_card_le h.1 ?_)).symm
    have := card_face_le x
    omega
  have hD (r : ℕ) (hr : r ∉ T.face ∧ insert r T.face ∈ P.faces) : ∃ D : Side P.faces,
      D.face = insert r T.face ∧ D ∉ t.erase w ∧ insert D (t.erase w) ∈ chainLink T := by
    obtain ⟨D, hD⟩ := exists_face_eq hr.2
    have hTD : T ≤ D := face_subset_iff.2 (hD ▸ subset_insert r T.face)
    have hDT : D ≠ T := fun e => hr.1 (e ▸ hD ▸ mem_insert_self r T.face)
    have hDw : D ∉ t.erase w := fun h => hDT (le_antisymm (hxT h).1 hTD)
    refine ⟨D, hD, hDw, mem_chainLink.2 ⟨?_, ?_, ?_⟩⟩
    · rw [card_insert_of_notMem hDw, card_erase_of_mem hwt, htc]
    · rw [mem_insert, not_or]
      exact ⟨hDT.symm, fun h => (hxT h).2 rfl⟩
    · rw [insert_comm]
      refine forall_insert (fun x hx y hy => hch x (insert_subset_insert T (erase_subset w t) hx) y
        (insert_subset_insert T (erase_subset w t) hy)) fun x hx => ?_
      exact (mem_insert.1 hx).elim (fun e => e ▸ hTD) fun hx => (hxT hx).1.trans hTD
  obtain ⟨D₁, h1, h1', h1''⟩ := hD p (hcof (.inl rfl))
  obtain ⟨D₂, h2, h2', h2''⟩ := hD q (hcof (.inr rfl))
  obtain ⟨D₃, h3, h3', h3''⟩ := hD d ⟨hd, hdf⟩
  have hne {D D' : Side P.faces} {r r' : ℕ} (h : D.face = insert r T.face)
      (h' : D'.face = insert r' T.face) (hr : r ∉ T.face) (hrr : r ≠ r') (hDe : D ∉ t.erase w) :
      insert D (t.erase w) ≠ insert D' (t.erase w) := fun e => by
    have h4 : D = D' := (mem_insert.1 (e ▸ mem_insert_self D _)).resolve_right hDe
    have h5 : r ∈ insert r' T.face := by
      rw [← h', ← h4, h]
      exact mem_insert_self r T.face
    exact (mem_insert.1 h5).elim hrr hr
  have h5 : ({insert D₁ (t.erase w), insert D₂ (t.erase w), insert D₃ (t.erase w)} :
      Finset (Finset (Side P.faces))) ⊆ (chainLink T).filter (t.erase w ⊆ ·) := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
    exact ⟨⟨h1'', subset_insert _ _⟩, ⟨h2'', subset_insert _ _⟩, h3'', subset_insert _ _⟩
  have h6 := (Finset.card_le_card h5).trans ((hO.isSurface T).1.degree_le _ he)
  rw [card_eq_three.2 ⟨_, _, _, hne h1 h2 (hcof (.inl rfl)).1 hpq h1',
    hne h1 h3 (hcof (.inl rfl)).1 (Ne.symm hdp) h1',
    hne h2 h3 (hcof (.inr rfl)).1 (Ne.symm hdq) h2', rfl⟩] at h6
  omega

/-- **Coherent signs of the three-manifold cut open.** -/
theorem exists_isCoherentSign_cutSpace (hP : ∀ x : P.Space,
    ∃ e : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ e.source) (hR : R ⊆ P.faces)
    (htwo : ∀ f ∈ R, f.card = 3 → P.HasTwoCofaces f) [Fintype (Side R)] [DecidableEq (Side R)] :
    ∃ o : (Fin 4 → Side R → ℝ) → ℤˣ, IsCoherentSign (chainComplex (Side R)) o := by
  have h4 (a : Side R) : a.face.card ≤ 4 := by
    obtain ⟨t, ht⟩ := a.side_nonempty
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hR (Side.mem_and_subset ht).1)
    exact (Finset.card_le_card (Side.mem_and_subset ht).2).trans
      ((P.card_le hy).trans (Nat.succ_le_succ (Nat.lt_succ_iff.1 y.1.2)))
  have h0 (a : Side R) : 0 < a.face.card := a.face_nonempty.card_pos
  refine exists_isCoherentSign_chainComplex
    (fun a => ⟨a.face.card - 1, by have := h4 a; have := h0 a; omega⟩) (fun a b hab => ?_)
    (chainSign P) fun c a b hc ha hb hab hac hbc => ?_
  · have h1 : a.face.card < b.face.card := by
      refine (Finset.card_le_card hab.le.1).lt_of_ne fun e => hab.ne ?_
      exact Side.eq_of_le hab.le le_rfl (eq_of_subset_of_card_le hab.le.1 e.ge)
    have := h0 a
    exact Fin.lt_def.2 (show a.face.card - 1 < b.face.card - 1 by omega)
  · rcases (h4 a).lt_or_eq with h | h
    · exact chainSign_eq_neg_of_lt hR hc ha hb hab hac hbc h
    · exact chainSign_eq_neg_of_eq hR hc ha hb hab hac hbc h htwo fun f hf hf3 d hd hdf =>
        isCoface_of_mem hP (hR hf) hf3 (htwo f hf hf3) hd hdf

end DefectTQFT.StratifiedComplex
