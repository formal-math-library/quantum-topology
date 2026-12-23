/-
The full twist of a word as a braid with curls, and the value of its braid.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BraidValue
import Canon.Lemmas.StrandChord.AllChords
import Canon.Lemmas.Tangle.Ribbon.CableTurns
import Canon.Lemmas.Tangle.Ribbon.TwistWord

/-!
# The full twist as a braid with curls

The twist of a word in the ribbon category is the pure braid in which the strands turn round each
other once, followed by one curl on every strand. In the braid representation of an associator
the braid is the exponential of the sum of all chords between two strands.

## Main definitions

* `FiniteTypeFoundations.twistBraidWord`, `twistCurlWord`: the crossings and the curls.
* `FiniteTypeFoundations.twistBraidAut`, `twistCurlAut`: their automorphisms of the word.

## Main results

* `FiniteTypeFoundations.exists_twist_zpow_words`: powers of the twist.
* `FiniteTypeFoundations.exists_braidRep_twistBraidWord`: the value of the braid.
-/

noncomputable section

namespace Garside.ArtinFamily

/-- **The full twist, the first strand split off.** -/
theorem halfTwist_sq_succ_left {G : Type*} [Group G] {s : ℕ → G} {m k : ℕ} (h : ArtinFamily s m)
    (hk : k + 1 ≤ m) :
    halfTwist s (k + 1) ^ 2 =
      halfTwist (fun i => s (i + 1)) k ^ 2 * (ascProd s (k + 1) * descProd s (k + 1)) := by
  have e1 : ∀ j, j ≤ k → ascProd (fun i => s (i + 1)) j * ascProd s (k + 1) =
      ascProd s (k + 1) * ascProd s j := by
    intro j hj
    induction j with
    | zero => simp [ascProd]
    | succ j ih =>
      rw [ascProd_succ, mul_assoc, h.mul_ascProd (by omega) hk, ← mul_assoc, ih (by omega),
        mul_assoc, ← ascProd_succ]
  have e2 : ∀ j, j ≤ k → halfTwist (fun i => s (i + 1)) j * ascProd s (k + 1) =
      ascProd s (k + 1) * halfTwist s j := by
    intro j hj
    induction j with
    | zero => simp [halfTwist]
    | succ j ih =>
      rw [halfTwist_succ, mul_assoc, ih (by omega), ← mul_assoc, e1 (j + 1) hj, mul_assoc,
        ← halfTwist_succ]
  have e3 := h.descProd_mul_halfTwist_shift le_rfl hk
  have a1 := halfTwist_succ s k
  have a2 := h.halfTwist_succ_eq_mul_descProd hk
  rw [← e2 k le_rfl] at a1
  rw [← e3] at a2
  have e4 : ascProd s (k + 1) * descProd s (k + 1) * halfTwist (fun i => s (i + 1)) k =
      halfTwist (fun i => s (i + 1)) k * (ascProd s (k + 1) * descProd s (k + 1)) := by
    rw [mul_assoc, e3, ← mul_assoc, ← e2 k le_rfl, mul_assoc]
  rw [sq, sq]
  nth_rewrite 2 [a2]
  rw [a1, mul_assoc, ← mul_assoc (ascProd s (k + 1)), e4, ← mul_assoc, ← mul_assoc]

end Garside.ArtinFamily

namespace FiniteTypeFoundations

open CategoryTheory MonoidalCategory
open Autonomous.WordCat (Slab Gen IsPath isPath_append_iff)
open TangleB (RibbonCat twistSlabs isPath_twistSlabs)
open TangleB.RibbonCat
open Kontsevich StrandChord SemidirectProduct Braid BraidGroup

/-- The crossings of the twist of a word: each strand runs once round those on its right. -/
def twistBraidWord : List Bool → List (Slab sig)
  | [] => []
  | s :: w =>
    strandPass true s [] w [] ++ blockPass true s [] w [] ++
      (twistBraidWord w).map (Slab.addLeft [s])

/-- One positive curl on every strand of a word. -/
def twistCurlWord : List Bool → List (Slab sig)
  | [] => []
  | s :: w => twistSlabs 1 s [] w ++ (twistCurlWord w).map (Slab.addLeft [s])

theorem isPath_map_singleton {s : Bool} {v w : List Bool} {W : List (Slab sig)}
    (h : IsPath v W w) : IsPath (s :: v) (W.map (Slab.addLeft [s])) (s :: w) :=
  IsPath.addLeft (S := sig) [s] h

theorem isPath_twistBraidWord : ∀ v : List Bool, IsPath v (twistBraidWord v) v
  | [] => rfl
  | s :: w => by
    have h1 := isPath_strandPass true s [] w []
    have h2 := isPath_blockPass true s [] w []
    simp only [List.nil_append, List.append_nil] at h1 h2
    exact (h1.append h2).append (isPath_map_singleton (isPath_twistBraidWord w))

theorem isPath_twistCurlWord : ∀ v : List Bool, IsPath v (twistCurlWord v) v
  | [] => rfl
  | s :: w => (isPath_twistSlabs 1 s [] w).append (isPath_map_singleton (isPath_twistCurlWord w))

theorem IsBraidWord.append {W W' : List (Slab sig)} (h : IsBraidWord W) (h' : IsBraidWord W') :
    IsBraidWord (W ++ W') := fun s hs => (List.mem_append.mp hs).elim (h s) (h' s)

theorem isBraidWord_twistBraidWord : ∀ v : List Bool, IsBraidWord (twistBraidWord v)
  | [] => fun _ hs => absurd hs List.not_mem_nil
  | s :: w => by
    have h1 : ∀ l : List Bool, IsBraidWord (strandPass true s l w []) ∧
        IsBraidWord (blockPass true s l w []) := by
      induction w with
      | nil => exact fun l => ⟨fun _ hs => absurd hs List.not_mem_nil,
          fun _ hs => absurd hs List.not_mem_nil⟩
      | cons t w ih =>
        intro l
        obtain ⟨i1, i2⟩ := ih (l ++ [t])
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu
          exacts [⟨_, rfl⟩, i1 u hu]
        · rcases List.mem_append.mp hu with hu | hu
          exacts [i2 u hu, ⟨_, by rw [List.mem_singleton.mp hu]⟩]
    refine ((h1 []).1.append (h1 []).2).append fun u hu => ?_
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hu
    obtain ⟨g, hg⟩ := isBraidWord_twistBraidWord w u hu'
    exact ⟨g, hg⟩

/-- The crossings and the curls compose to the twist. -/
theorem ofWord_twistBraidWord_comp : ∀ v : List Bool,
    ofWord _ (isPath_twistBraidWord v) ≫ ofWord _ (isPath_twistCurlWord v) = twistHom v
  | [] => Category.id_comp _
  | s :: w => by
    have h1 := isPath_strandPass true s [] w []
    have h2 := isPath_blockPass true s [] w []
    simp only [List.nil_append, List.append_nil] at h1 h2
    have hT := isPath_twistSlabs 1 s [] w
    have hb := isPath_map_singleton (s := s) (isPath_twistBraidWord w)
    have hc := isPath_map_singleton (s := s) (isPath_twistCurlWord w)
    have eT : ofWord _ hT = (show ofList (s :: w) ⟶ ofList (s :: w) from
        ofWord _ (isPath_twistSlabs 1 s [] []) ▷ ofList w) :=
      (ofWord_congr (twistSlabs_map_addRight 1 s w [] []).symm hT _).trans
        (ofWord_map_addRight w (isPath_twistSlabs 1 s [] [])
          (by simpa [twistSlabs_map_addRight] using hT))
    refine Eq.trans ?_ (ofWord_twist_cons s w h1 h2 hT)
    rw [← ofWord_twistBraidWord_comp w, eT]
    show ((ofWord _ h1 ≫ ofWord _ h2) ≫ ofWord _ hb) ≫ ofWord _ hT ≫ ofWord _ hc = _
    rw [eT, ofWord_map_addLeft [s] (isPath_twistBraidWord w) hb,
      ofWord_map_addLeft [s] (isPath_twistCurlWord w) hc]
    show ((ofWord _ h1 ≫ ofWord _ h2) ≫ pt s ◁ ofWord _ (isPath_twistBraidWord w)) ≫
      ofWord _ (isPath_twistSlabs 1 s [] []) ▷ ofList w ≫
        pt s ◁ ofWord _ (isPath_twistCurlWord w) =
      ofWord _ h1 ≫ ofWord _ h2 ≫ ofWord _ (isPath_twistSlabs 1 s [] []) ▷ ofList w ≫
        pt s ◁ (ofWord _ (isPath_twistBraidWord w) ≫ ofWord _ (isPath_twistCurlWord w))
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg _ (congrArg _ ?_)))
    erw [MonoidalCategory.whiskerLeft_comp]
    exact whisker_exchange_assoc _ _ _

/-- The opposite crossing, its strands in the exchanged order. -/
def inverseSlab (s : Slab sig) : Slab sig :=
  match s.gen with
  | .box g => ⟨s.left, Gen.box (S := sig) (!g.1, g.2.2, g.2.1), s.right⟩
  | _ => s

/-- A word of crossings backwards, with the opposite crossings. -/
def inverseWord (W : List (Slab sig)) : List (Slab sig) := (W.map inverseSlab).reverse

theorem wordBraid_inverseWord {G : Type*} [Group G] (f : ℕ → G) {W : List (Slab sig)}
    (hW : IsBraidWord W) : wordBraid f (inverseWord W) = (wordBraid f W)⁻¹ := by
  induction W with
  | nil => simp [inverseWord, wordBraid_nil]
  | cons s W ih =>
    rw [show inverseWord (s :: W) = inverseWord W ++ [inverseSlab s] by simp [inverseWord],
      wordBraid_append, wordBraid_singleton, ih fun u hu => hW u (List.mem_cons_of_mem _ hu),
      show s :: W = [s] ++ W from rfl, wordBraid_append, wordBraid_singleton, mul_inv_rev]
    congr 1
    obtain ⟨g, hg⟩ := hW s (List.mem_cons_self ..)
    obtain ⟨l, gen, r⟩ := s
    obtain rfl : gen = Gen.box g := hg
    obtain ⟨p, a, b⟩ := g
    cases p <;> simp [slabCrossing, inverseSlab]

theorem isBraidWord_inverseWord {W : List (Slab sig)} (hW : IsBraidWord W) :
    IsBraidWord (inverseWord W) := fun u hu => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
  obtain ⟨g, hg⟩ := hW s hs
  exact ⟨_, by simp only [inverseSlab, hg]; rfl⟩

/-- **A word of crossings is inverted backwards.** -/
theorem exists_inverse_ofWord {v w : List Bool} {W : List (Slab sig)} (hW : IsBraidWord W)
    (h : IsPath v W w) : ∃ h' : IsPath w (inverseWord W) v,
      ofWord _ h ≫ ofWord _ h' = 𝟙 _ ∧ ofWord _ h' ≫ ofWord _ h = 𝟙 _ := by
  induction W generalizing v with
  | nil =>
    obtain rfl : v = w := h
    exact ⟨rfl, Category.id_comp _, Category.id_comp _⟩
  | cons s W ih =>
    obtain ⟨g, hg⟩ := hW s (List.mem_cons_self ..)
    obtain ⟨l, gen, r⟩ := s
    obtain rfl : gen = Gen.box g := hg
    obtain ⟨p, a, b⟩ := g
    obtain ⟨h', e, e'⟩ := ih (fun u hu => hW u (List.mem_cons_of_mem _ hu)) h.2
    obtain rfl : v = l ++ ([a, b] ++ r) := h.1
    have hs : IsPath (S := sig) (l ++ ([a, b] ++ r)) [⟨l, .box (p, a, b), r⟩]
        (l ++ ([b, a] ++ r)) :=
      ⟨rfl, rfl⟩
    have hs' : IsPath (S := sig) (l ++ ([b, a] ++ r)) [⟨l, .box (!p, b, a), r⟩]
        (l ++ ([a, b] ++ r)) := ⟨rfl, rfl⟩
    have hrev : inverseWord (⟨l, Gen.box (S := sig) (p, a, b), r⟩ :: W) =
        inverseWord W ++ [⟨l, Gen.box (S := sig) (!p, b, a), r⟩] := by
      simp [inverseWord, inverseSlab]
    have hp := IsPath.append h' hs'
    have k1 : ∀ (q c d : Bool)
        (k : IsPath (S := sig) (l ++ ([c, d] ++ r)) [⟨l, .box (q, c, d), r⟩] (l ++ ([d, c] ++ r)))
        (k' : IsPath (S := sig) (l ++ ([d, c] ++ r)) [⟨l, .box (!q, d, c), r⟩]
          (l ++ ([c, d] ++ r))),
        ofWord _ k ≫ ofWord _ k' = 𝟙 _ := by
      intro q c d k k'
      rw [show ofWord _ k = ofList l ◁ (proj.map (Diag.cross q c d) ▷ ofList r) from
          ofWord_singleton l (.box (q, c, d)) r k,
        show ofWord _ k' = ofList l ◁ (proj.map (Diag.cross (!q) d c) ▷ ofList r) from
          ofWord_singleton l (.box (!q, d, c)) r k']
      refine ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg _
        (comp_whiskerRight _ _ _).symm)).trans ?_
      rw [← Functor.map_comp, MonoidalQuotient.functor_map_eq (Rel.inv q c d)]
      erw [CategoryTheory.Functor.map_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id]
      rfl
    refine ⟨hrev ▸ hp, ?_, ?_⟩
    · rw [ofWord_congr hrev _ hp, ofWord_append h' hs']
      show (ofWord _ hs ≫ ofWord _ h.2) ≫ ofWord _ h' ≫ ofWord _ hs' = 𝟙 _
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (ofWord _ hs ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ofWord _ hs') e).trans (Category.id_comp _)))).trans ?_
      exact k1 p a b hs hs'
    · rw [ofWord_congr hrev _ hp, ofWord_append h' hs']
      show (ofWord _ h' ≫ ofWord _ hs') ≫ ofWord _ hs ≫ ofWord _ h.2 = 𝟙 _
      have k2 := k1 (!p) b a hs'
      simp only [Bool.not_not] at k2
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (ofWord _ h' ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ofWord _ h.2) (k2 hs)).trans (Category.id_comp _)))).trans ?_
      exact e'

/-- The braid of the twist of a word, as an automorphism. -/
def twistBraidAut (v : List Bool) : Aut (ofList v) where
  hom := ofWord _ (isPath_twistBraidWord v)
  inv := ofWord _ (exists_inverse_ofWord (isBraidWord_twistBraidWord v)
    (isPath_twistBraidWord v)).choose
  hom_inv_id :=
    (exists_inverse_ofWord (isBraidWord_twistBraidWord v) (isPath_twistBraidWord v)).choose_spec.1
  inv_hom_id :=
    (exists_inverse_ofWord (isBraidWord_twistBraidWord v) (isPath_twistBraidWord v)).choose_spec.2

/-- The curls of the twist of a word, as an automorphism. -/
def twistCurlAut (v : List Bool) : Aut (ofList v) := twistWordAut v * (twistBraidAut v)⁻¹

theorem twistCurlAut_hom (v : List Bool) :
    (twistCurlAut v).hom = ofWord _ (isPath_twistCurlWord v) := by
  show (twistBraidAut v).inv ≫ twistHom v = _
  exact (Iso.inv_comp_eq (twistBraidAut v)).mpr (ofWord_twistBraidWord_comp v).symm

theorem commute_twistCurlAut_twistBraidAut (v : List Bool) :
    Commute (twistCurlAut v) (twistBraidAut v) := by
  have h : Commute (twistWordAut v) (twistBraidAut v) :=
    Iso.ext (twistApp_naturality (twistBraidAut v).hom)
  exact h.mul_left (Commute.refl _).inv_left

/-- A power of an automorphism of a word is the word repeated. -/
theorem exists_ofWord_pow {v : List Bool} (A : Aut (ofList v)) {W : List (Slab sig)}
    (h : IsPath v W v) (hA : A.hom = ofWord W h) (k : ℕ) :
    ∃ hk : IsPath v (List.replicate k W).flatten v, (A ^ k).hom = ofWord _ hk := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hk, e⟩ := ih
    refine ⟨h.append hk, ?_⟩
    rw [pow_succ]
    show A.hom ≫ (A ^ k).hom = _
    rw [hA, e]
    rfl

/-- **Powers of the twist of a word**: with curls added, a pure braid with curls. -/
theorem exists_twist_zpow_words (v : List Bool) {n : ℤ} {a b : ℕ} (hn : n + a = b)
    {W : List (Slab sig)} (h : IsPath v W v) (hW : ofWord W h = (twistWordAut v ^ n).hom) :
    ∃ Y, IsBraidWord Y ∧
      (∀ {G : Type} [Group G] (f : ℕ → G),
        wordBraid f Y = wordBraid f (twistBraidWord v) ^ n) ∧
      ∃ (hY : IsPath v Y v) (ha : IsPath v (List.replicate a (twistCurlWord v)).flatten v)
        (hb : IsPath v (List.replicate b (twistCurlWord v)).flatten v),
        ofWord _ (h.append ha) = ofWord _ (hY.append hb) := by
  have hB := isBraidWord_twistBraidWord v
  obtain ⟨hI, hI1, hI2⟩ := exists_inverse_ofWord hB (isPath_twistBraidWord v)
  obtain ⟨Y, hYb, hYf, hY, eY⟩ : ∃ Y, IsBraidWord Y ∧
      (∀ {G : Type} [Group G] (f : ℕ → G),
        wordBraid f Y = wordBraid f (twistBraidWord v) ^ n) ∧
      ∃ hY : IsPath (S := sig) v Y v,
        (twistBraidAut v ^ n).hom = (ofWord Y hY : ofList v ⟶ ofList v) := by
    have hrep : ∀ {W' : List (Slab sig)}, IsBraidWord W' → ∀ k : ℕ,
        IsBraidWord (List.replicate k W').flatten ∧ ∀ {G : Type} [Group G] (f : ℕ → G),
          wordBraid f (List.replicate k W').flatten = wordBraid f W' ^ k := by
      intro W' hW' k
      induction k with
      | zero => exact ⟨fun _ hs => absurd hs List.not_mem_nil, fun f => by simp [wordBraid_nil]⟩
      | succ k ih =>
        refine ⟨by rw [List.replicate_succ, List.flatten_cons]; exact hW'.append ih.1, fun f => ?_⟩
        rw [List.replicate_succ, List.flatten_cons, wordBraid_append, ih.2 f, pow_succ]
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · obtain ⟨hk, e⟩ := exists_ofWord_pow (twistBraidAut v) (isPath_twistBraidWord v) rfl k
      exact ⟨_, (hrep hB k).1, fun f => by rw [(hrep hB k).2 f, zpow_natCast],
        hk, by rw [zpow_natCast, e]⟩
    · obtain ⟨hk, e⟩ := exists_ofWord_pow (twistBraidAut v)⁻¹ hI rfl k
      refine ⟨_, (hrep (isBraidWord_inverseWord hB) k).1, fun f => ?_, hk, ?_⟩
      · rw [(hrep (isBraidWord_inverseWord hB) k).2 f, wordBraid_inverseWord f hB, zpow_neg,
          zpow_natCast, inv_pow]
      · rw [zpow_neg, zpow_natCast, ← inv_pow, e]
  have hγ := twistCurlAut_hom v
  obtain ⟨ha, ea⟩ := exists_ofWord_pow (twistCurlAut v) (isPath_twistCurlWord v) hγ a
  obtain ⟨hb, eb⟩ := exists_ofWord_pow (twistCurlAut v) (isPath_twistCurlWord v) hγ b
  refine ⟨Y, hYb, hYf, hY, ha, hb, ?_⟩
  rw [ofWord_append h ha, ofWord_append hY hb, hW, ← ea, ← eY, ← eb]
  show (twistCurlAut v ^ a * twistWordAut v ^ n).hom =
    (twistCurlAut v ^ b * twistBraidAut v ^ n).hom
  have e : twistWordAut v = twistCurlAut v * twistBraidAut v := by
    rw [twistCurlAut, inv_mul_cancel_right]
  rw [e, (commute_twistCurlAut_twistBraidAut v).mul_zpow, ← mul_assoc, ← zpow_natCast,
    ← zpow_add, add_comm, hn, zpow_natCast]

open Garside in
/-- The braid of the crossings of the twist is the square of the half twist. -/
theorem wordBraid_twistBraidWord {G : Type*} [Group G] : ∀ {w : List Bool} {f : ℕ → G},
    ArtinFamily f (w.length - 1) →
      wordBraid f (twistBraidWord w) = halfTwist f (w.length - 1) ^ 2
  | [], f, _ => by simp [twistBraidWord, wordBraid_nil, halfTwist]
  | s :: w, f, h => by
    have hp : ∀ (u l : List Bool), wordBraid f (strandPass true s l u []) =
          descRun f l.length u.length ∧
        wordBraid f (blockPass true s l u []) = ascRun f l.length u.length := by
      intro u
      induction u with
      | nil => exact fun l => ⟨by simp [strandPass, wordBraid_nil],
          by simp [blockPass, wordBraid_nil]⟩
      | cons t u ih =>
        intro l
        obtain ⟨i1, i2⟩ := ih (l ++ [t])
        rw [List.length_append, List.length_singleton] at i1 i2
        constructor
        · rw [strandPass, ← List.singleton_append, wordBraid_append, wordBraid_singleton, i1,
            List.length_cons, descRun_succ']
          simp [slabCrossing]
        · rw [blockPass, wordBraid_append, wordBraid_singleton, i2, List.length_cons, ascRun_succ']
          simp [slabCrossing]
    obtain ⟨hd, ha⟩ := hp w []
    rw [twistBraidWord, wordBraid_append, wordBraid_append, hd, ha, wordBraid_map_addLeft,
      ascRun_eq_ascProd, descRun_eq_descProd, List.length_singleton, List.length_nil]
    simp only [Nat.add_zero, List.length_cons, Nat.add_sub_cancel]
    rcases w with _ | ⟨t, w⟩
    · simp [twistBraidWord, wordBraid_nil, halfTwist, ascProd, descProd]
    · have h' : ArtinFamily f (w.length + 1) := by simpa using h
      rw [wordBraid_twistBraidWord (by simpa using h'.shift), List.length_cons,
        Nat.add_sub_cancel, h'.halfTwist_sq_succ_left le_rfl]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The first `k` of `N` strands lie over themselves, and no strand lies under the others. -/
def firstStrands (N k : ℕ) : Fin N → Option (Fin k) := fun c =>
  if h : c.val < k then some ⟨c.val, h⟩ else none

/-- The chords between the first strands. -/
theorem pull_firstStrands_allChords {N k : ℕ} (hk : k ≤ N) :
    CompletedChordAlgebra.pull R (firstStrands N k) (BraidRep.allChords R k) =
      ∑ j : Fin N, if j.val < k then CompletedChordAlgebra.chordSum R j else 0 := by
  have hf : ∀ i : Fin k, Finset.univ.filter (fun a => firstStrands N k a = some i) =
      {Fin.castLE hk i} := fun i => by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    unfold firstStrands
    have := i.isLt
    split_ifs with h <;> simp [Fin.ext_iff]
    omega
  rw [BraidRep.allChords_eq_sum_chordSum, map_sum, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun j _ => Fin.castLE hk j) (fun j hj => ⟨j.val, (Finset.mem_filter.mp
    hj).2⟩) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩) (fun j _ =>
    Finset.mem_univ _) (fun j _ => rfl) (fun j _ => rfl) fun j _ => ?_
  unfold CompletedChordAlgebra.chordSum
  rw [map_sum]
  refine Finset.sum_bij' (fun i _ => Fin.castLE hk i) (fun i hi => ⟨i.val, ?_⟩) ?_ ?_
    (fun i _ => rfl) (fun i _ => rfl) fun i _ => ?_
  · have := Fin.lt_def.mp (Finset.mem_filter.mp hi).2
    have := j.isLt
    simp only [Fin.val_castLE] at *
    omega
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · rw [← CompletedChordAlgebra.two_nsmul_halfChord, ← CompletedChordAlgebra.two_nsmul_halfChord,
      map_nsmul, CompletedChordAlgebra.pull_halfChord, hf, hf, Finset.sum_singleton,
      Finset.sum_singleton]

/-- **The value of the crossings of the twist**, on the first of `N` strands. -/
theorem exists_braidRep_twistBraidWord (hΦ : IsAssociator R Φ) (v : List Bool) {N : ℕ}
    (hN : v.length ≤ N) :
    ∃ u : (CompletedChordAlgebra R (Fin N))ˣ,
      braidRep hΦ N (wordBraid (σNat N) (twistBraidWord v)) = inl u ∧
        u.val = GradedCompletion.exp (CompletedChordAlgebra.pull R (firstStrands N v.length)
          (BraidRep.allChords R v.length)) := by
  rcases eq_or_ne v [] with rfl | hne
  · refine ⟨1, by rw [twistBraidWord, wordBraid_nil, map_one, map_one], ?_⟩
    simp [BraidRep.allChords, GradedCompletion.exp_zero]
  have hk : v.length - 1 < N := by
    have := List.length_pos_iff.mpr hne
    omega
  obtain ⟨u, hu, hval⟩ := exists_braidRep_fullTwist_eq_inl hΦ hk
  refine ⟨u, ?_, ?_⟩
  · rw [wordBraid_twistBraidWord ((artinFamily_σNat _).mono (by omega)),
      ← Garside.fullTwist_zero_left]
    exact hu
  · rw [hval, pull_firstStrands_allChords hN]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl)
    have := List.length_pos_iff.mpr hne
    omega

end FiniteTypeFoundations

end
