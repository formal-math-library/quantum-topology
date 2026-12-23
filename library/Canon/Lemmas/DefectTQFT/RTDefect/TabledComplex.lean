/-
Comparing small complexes through tables of their labels and signs.
-/
import Canon.Lemmas.DefectTQFT.Bord.MapLabel
import Canon.Lemmas.DefectTQFT.Bord.StarEdge

/-!
# Small complexes

A complex with known signs on its top simplices and with few vertices is isomorphic to a renamed
one as soon as finitely many labels and signs agree; the known signs pass to links, to starred
edges and to changes of labels.

## Main results

* `DefectTQFT.RTDefect.HasSigns P g`: `g` gives the sign of every top simplex.
* `DefectTQFT.RTDefect.equivalent_of_table`: the comparison.
-/

noncomputable section

open Finset

namespace DefectTQFT.RTDefect

open StratifiedComplex

universe u u'

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {L' : Fin (n + 1) → Type u'}

/-- The function `g` gives the signs of the top simplices of `P`. -/
def HasSigns (P : StratifiedComplex L c) (g : Finset ℕ → ℤˣ) : Prop :=
  ∀ s, P.IsTop s → P.orient s = g s

/-- All simplices of `P` have their vertices in `V`. -/
def LiesIn (P : StratifiedComplex L c) (V : Finset ℕ) : Prop :=
  ∀ s ∈ P.faces, s ⊆ V

/-- The signs of a link. -/
theorem HasSigns.link {P : StratifiedComplex L c} {g : Finset ℕ → ℤˣ} (h : HasSigns P g) (v : ℕ) :
    HasSigns (P.link v) fun u => g (insert v u) * shuffleSign u {v} := fun u hu => by
  obtain ⟨x, hx, hc⟩ := hu
  have hf : u ∈ (P.link v).faces := mem_faces.2 (by rw [hx]; rfl)
  rw [orient_link ⟨x, hx, hc⟩, h _ ((isTop_link hf).1 ⟨x, hx, hc⟩)]

/-- The signs after cutting an edge. -/
theorem HasSigns.starEdge {P : StratifiedComplex L c} {g : Finset ℕ → ℤˣ} (h : HasSigns P g)
    (p q w : ℕ) :
    HasSigns (P.starEdge p q w) fun s =>
      if w ∈ s then g (starParent p q w s) * relabelSign (starRenaming p q w s) s else g s := by
  intro s hs
  beta_reduce
  by_cases hw : w ∈ s
  · rw [orient_starEdge_of_mem hs hw, h _ (isTop_starParent hs).1, if_pos hw]
  · rw [orient_starEdge_of_notMem hs hw, if_neg hw]
    refine h s ?_
    have hT := (isTop_starParent hs).1
    rwa [starParent_of_notMem hw] at hT

/-- The signs of a join with a sphere. -/
theorem HasSigns.joinSphere {x : Σ i, L i} {S : StratifiedComplex L (x.1 + 1)}
    {gS : Finset ℕ → ℤˣ} (h : ∀ s, S.orient s = gS s) (o : ℤˣ) :
    HasSigns (StratifiedComplex.joinSphere c x o S) fun u =>
      o * (-1) ^ ((range (x.1 + 1 - c + 1) \ evenPart u).sum id) *
        (if oddPart u = ∅ then 1 else -(gS (oddPart u))) *
        shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) := fun u hu => by
  obtain ⟨y, hy, hc⟩ := hu
  beta_reduce
  rw [← h]
  exact if_pos ⟨y, hy, hc⟩

/-- A change of labels keeps the signs. -/
theorem HasSigns.mapLabel {P : StratifiedComplex L c} {g : Finset ℕ → ℤˣ} (h : HasSigns P g)
    (f : ∀ i, L i → L' i) : HasSigns (P.mapLabel f) g := fun s hs =>
  h s ((isTop_mapLabel f).1 hs)

/-- The vertices of a link. -/
theorem LiesIn.link {P : StratifiedComplex L c} {V : Finset ℕ} (h : LiesIn P V) (v : ℕ) :
    LiesIn (P.link v) (V.erase v) := fun u hu w hw => by
  obtain ⟨hv, -, hf⟩ := mem_faces_link.1 hu
  exact mem_erase.2 ⟨fun e => hv (e ▸ hw), h _ hf (mem_insert_of_mem hw)⟩

/-- The vertices after cutting an edge. -/
theorem LiesIn.starEdge {P : StratifiedComplex L c} {V : Finset ℕ} (h : LiesIn P V) (p q w : ℕ) :
    LiesIn (P.starEdge p q w) (insert w V) := fun s hs a ha => by
  obtain ⟨-, hf⟩ := mem_faces_starEdge.1 hs
  by_cases haw : a = w
  · exact haw ▸ mem_insert_self _ _
  · refine mem_insert_of_mem (h _ hf ?_)
    unfold starParent
    split_ifs
    · exact mem_union_left _ (mem_erase.2 ⟨haw, ha⟩)
    · exact ha

/-- The vertices of a join with a sphere. -/
theorem LiesIn.joinSphere {x : Σ i, L i} {S : StratifiedComplex L (x.1 + 1)} {V : Finset ℕ}
    (hS : LiesIn S V) (o : ℤˣ) :
    LiesIn (StratifiedComplex.joinSphere c x o S)
      ((range (x.1 + 1 - c + 1)).image (2 * ·) ∪ V.image (2 * · + 1)) := fun u hu => by
  have hu' : (joinLabel c x S u).isSome := hu
  simp only [joinLabel] at hu'
  split_ifs at hu' with h h'
  · simp at hu'
  all_goals simp only [not_or, not_not] at h
  all_goals refine subset_of_parts h.2.1.1 ?_
  · simp [h']
  · exact hS _ (mem_faces.2 hu')

/-- Starring an edge does not change the isomorphism class. -/
theorem equivalent_starEdge {P : StratifiedComplex L c} {p q w : ℕ}
    (h : p ≠ q ∧ P.label {w} = none ∧ (P.label {p, q}).isSome) :
    Equivalent P (P.starEdge p q w) := by
  obtain ⟨hpq, hw, he⟩ := h
  refine ⟨isoStarEdge hpq (fun hv => ?_) he⟩
  have hv' : (P.label {w}).isSome := hv
  simp [hw] at hv'

/-- Two complexes with vertices in a small set and in its image are isomorphic when the labels
and the signs agree there. -/
theorem equivalent_of_table {P Q : StratifiedComplex L c} {V W : Finset ℕ} {f : ℕ → ℕ}
    {gP gQ : Finset ℕ → ℤˣ} (hgP : HasSigns P gP) (hgQ : HasSigns Q gQ) (hP : LiesIn P V)
    (hQ : LiesIn Q W)
    (hf : ∀ a ∈ V, ∀ b ∈ V, f a = f b → a = b) (hW : W ⊆ V.image f)
    (h : ∀ s ∈ V.powerset, Q.label (s.image f) = P.label s ∧
      (((P.label s).map fun x => (x.1 : ℕ) + 1) = some (s.card + c) →
        gQ (s.image f) = gP s * relabelSign f s)) : Equivalent P Q := by
  have hlab : ∀ s ∈ V.powerset, Q.label (s.image f) = P.label s := fun s hs => (h s hs).1
  have hinj : Set.InjOn f P.vertices := fun a ha b hb =>
    hf a (hP {a} ha (mem_singleton_self a)) b (hP {b} hb (mem_singleton_self b))
  obtain ⟨e, -⟩ := exists_iso_map P hinj
  refine ⟨(congrArg (Iso P) (eq_map hinj (fun s hs => hlab s (mem_powerset.2 (hP s hs)))
    (fun t ht => ?_) fun s hs => ?_)).mpr e⟩
  · have hsub : t ⊆ V.image f := (hQ t ht).trans hW
    obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 hsub
    refine ⟨s, ?_, rfl⟩
    rw [mem_faces, ← hlab s (mem_powerset.2 (coe_subset.1 hs))]
    exact ht
  · obtain ⟨x, hx, hc⟩ := hs
    have hsV : s ⊆ V := hP s (mem_faces.2 (by rw [hx]; rfl))
    have hl := hlab s (mem_powerset.2 hsV)
    have hcard : (s.image f).card = s.card :=
      card_image_of_injOn fun a ha b hb => hf a (hsV ha) b (hsV hb)
    rw [hgQ _ ⟨x, hl.trans hx, by rwa [hcard]⟩, hgP s ⟨x, hx, hc⟩]
    exact (h s (mem_powerset.2 hsV)).2 (by rw [hx]; simp [hc])

end DefectTQFT.RTDefect

end
