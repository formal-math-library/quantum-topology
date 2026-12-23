import Canon.CobordismLow.DimensionOne.Proofs.Local.Evaluation
import Canon.CobordismLow.DimensionOne.Proofs.Local.Faces
import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable

/-!
# Local subdiagrams of the corepresentable diagrams in one direction

The local subdiagrams of `CobordismLow.Local` read in the only direction: for `r ≠ 1` the proper
faces are local, two intervals with a common end are, and so is a convex set of faces containing
the short ones.  It follows that inner horns are local.

## Main results

* `CobordismLow.DimensionOne.isLocal_boundary`: the boundary for `r ≠ 1`.
* `CobordismLow.DimensionOne.isLocal_twoIntervals`: two intervals with a common end.
* `CobordismLow.DimensionOne.isLocal_part_of_short`: convex families containing the short faces.
* `CobordismLow.DimensionOne.isLocal_horn`: inner horns.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace CobordismLow.DimensionOne

open Local

variable {r k p q : ℕ} {d : Index}

/-- The inert map keeping all vertices and one label is the Segal morphism. -/
theorem faceHom_singleLabel (β : Fin r) :
    faceHom (OrderIso.refl (Fin (k + 1))).toOrderEmbedding (singleLabel β) =
      segalIndex r k β :=
  Local.faceHom_singleLabel (k := fun _ : Fin 1 ↦ SimplexCategory.mk k) β

/-- The inert map keeping all labels is the map of a map of ordinals. -/
theorem faceHom_refl (v : Fin (q + 1) ↪o Fin (k + 1)) (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (h : ∀ i, g.toOrderHom i = v i) :
    faceHom v (Function.Embedding.refl (Fin r)) = vertexIndex r g :=
  Local.faceHom_refl (fun _ ↦ v) (fun _ : Fin 1 ↦ g) fun _ x ↦ h x

/-- The faces without labels. -/
def noLabels (r k : ℕ) : LowerSet (Face r k) where
  carrier := {G | G.2 = ∅}
  lower' _ _ hle h := Finset.subset_empty.1 (hle.2.trans (le_of_eq h))

/-- The faces with at most one label and at most two adjacent vertices. -/
def short (r k : ℕ) : LowerSet (Face r k) where
  carrier := {G | G.2.card ≤ 1 ∧ ∀ a ∈ G.1, ∀ b ∈ G.1, b.val ≤ a.val + 1}
  lower' _ _ hle h :=
    ⟨(Finset.card_le_card hle.2).trans h.1, fun a ha b hb ↦ h.2 a (hle.1 ha) b (hle.1 hb)⟩

/-- For `r ≠ 1` the proper faces of `(⟨r⟩, [k])` are local. -/
theorem isLocal_boundary (hr : r ≠ 1) (k : ℕ) : IsLocal (part (boundary r k)).ι := by
  rw [part, toFaces_boundary]
  exact Local.isLocal_boundary hr _

/-- The faces in one of the two intervals `[0, m]` and `[m, m + n]`. -/
def twoIntervals (r m n : ℕ) : LowerSet (Face r (m + n)) where
  carrier := {G | (∀ a ∈ G.1, a.val ≤ m) ∨ ∀ a ∈ G.1, m ≤ a.val}
  lower' _ _ hle h := h.imp (fun h a ha ↦ h a (hle.1 ha)) fun h a ha ↦ h a (hle.1 ha)

/-- The inclusion of the last `n + 1` vertices. -/
def lastVertices (m n : ℕ) : Fin (n + 1) ↪o Fin (m + n + 1) :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val + m, by omega⟩) fun _ _ h ↦ Nat.add_lt_add_right h m

/-- The vertices in the image of `lastVertices` are those from `m` on. -/
theorem mem_map_lastVertices {m n : ℕ} {a : Fin (m + n + 1)} :
    a ∈ (Finset.univ : Finset (Fin (n + 1))).map (lastVertices m n).toEmbedding ↔ m ≤ a.val := by
  refine Finset.mem_map.trans ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ Nat.le_add_left m i.val, fun h ↦
    ⟨⟨a.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.sub_add_cancel h)⟩⟩

/-- Two intervals with a common end are local in the interval which they cover. -/
theorem isLocal_twoIntervals (r m n : ℕ) : IsLocal (part (twoIntervals r m n)).ι :=
  Local.isLocal_twoIntervals r (fun _ : Fin 1 ↦ SimplexCategory.mk (m + n)) 0
    (Nat.le_add_right m n)

/-- A convex set of faces containing the short ones is local. -/
theorem isLocal_part_of_short {s : LowerSet (Face r k)} (hs : IsConvex s) (h : short r k ≤ s) :
    IsLocal (part s).ι :=
  Local.isLocal_part_of_short (fun _ hG a b ha hb ↦ hs _ hG (a 0) (ha 0) (b 0) (hb 0))
    fun _ hG ↦ h ⟨hG.1, hG.2 0⟩

/-! ### Horns -/

/-- The faces missing a vertex outside a given set. -/
def horn (r : ℕ) (S : Finset (Fin (k + 1))) : LowerSet (Face r k) where
  carrier := {G | ∃ j ∉ S, j ∉ G.1}
  lower' _ _ hle := fun ⟨j, hS, hj⟩ ↦ ⟨j, hS, fun h ↦ hj (hle.1 h)⟩

/-- Membership in a horn. -/
theorem mem_horn {S : Finset (Fin (k + 1))} {G : Face r k} :
    G ∈ horn r S ↔ ∃ j ∉ S, j ∉ G.1 :=
  Iff.rfl

/-- Inner horns are local: the faces missing a vertex outside a nonempty set of inner
vertices. -/
theorem isLocal_horn (r : ℕ) {S : Finset (Fin (k + 1))} (hne : S.Nonempty)
    (hS : ∀ i ∈ S, i ≠ 0 ∧ i ≠ Fin.last k) : IsLocal (part (horn r S)).ι := by
  generalize hn : k + 1 - S.card = n
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    obtain ⟨i, hi⟩ := hne
    by_cases hfull : ∀ j, j ≠ 0 → j ≠ Fin.last k → j ∈ S
    · refine isLocal_part_of_short (fun G hG a ha b hb ↦ ?_) fun G hG ↦ ?_
      · obtain ⟨j, hjS, hj⟩ := hG
        refine ⟨j, hjS, fun hjab ↦ ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          exact hj (le_antisymm (Finset.mem_Icc.1 hjab).1 (Fin.zero_le a) ▸ ha)
        · have hjl : j = Fin.last k := by_contra fun h ↦ hjS (hfull j hj0 h)
          subst hjl
          exact hj (le_antisymm (Fin.le_last b) (Finset.mem_Icc.1 hjab).2 ▸ hb)
      · by_contra h
        have h0 : (0 : Fin (k + 1)) ∈ G.1 := by_contra fun h' ↦
          h ⟨0, fun h'' ↦ (hS 0 h'').1 rfl, h'⟩
        have hl : Fin.last k ∈ G.1 := by_contra fun h' ↦
          h ⟨Fin.last k, fun h'' ↦ (hS _ h'').2 rfl, h'⟩
        have := hG.2 0 h0 _ hl
        have h1 : i.val ≠ 0 := fun h' ↦ (hS i hi).1 (Fin.ext h')
        have h2 : i.val ≠ k := fun h' ↦ (hS i hi).2 (Fin.ext h')
        have := i.is_le
        simp only [Fin.val_last, Fin.val_zero] at *
        omega
    · push Not at hfull
      obtain ⟨j, hj0, hjl, hjS⟩ := hfull
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
        have := i.is_le
        have : i.val ≠ 0 := fun h' ↦ (hS i hi).1 (Fin.ext h')
        omega⟩
      have hle : horn r (insert j S) ≤ horn r S := fun _ ⟨a, ha, ha'⟩ ↦
        ⟨a, fun h ↦ ha (Finset.mem_insert_of_mem h), ha'⟩
      have hcard : S.card < k + 1 + 1 := by
        have := Finset.card_lt_univ_of_notMem hjS
        simpa using this
      refine (isLocal_part_attach (Fin.succAboveOrderEmb j) (Function.Embedding.refl (Fin r)) hle
        ⟨j, hjS, fun h ↦ ?_⟩ (fun G hG ↦ ?_) ?_).of_comp_left ?_
      · obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
        exact Fin.succAbove_ne j a ha
      · obtain ⟨a, ha, ha'⟩ := hG
        by_cases haj : a = j
        · subst haj
          refine Or.inr ⟨fun b hb ↦ ?_, fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
          obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq fun h : b = a ↦ ha' (h ▸ hb)
          exact Finset.mem_map.2 ⟨c, Finset.mem_univ _, hc⟩
        · exact Or.inl ⟨a, by simp [haj, ha], ha'⟩
      · let S' := Finset.univ.filter fun a ↦ j.succAbove a ∈ S
        have e : pullFaces (Fin.succAboveOrderEmb j) (Function.Embedding.refl (Fin r))
            (horn r (insert j S)) = horn r S' := SetLike.ext fun G ↦ by
          refine ⟨fun ⟨a, ha, ha'⟩ ↦ ?_, fun ⟨a, ha, ha'⟩ ↦ ⟨j.succAbove a, ?_, ?_⟩⟩
          · simp only [Finset.mem_insert, not_or] at ha
            obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha.1
            exact ⟨b, by simpa [S'] using ha.2, fun h ↦ ha' (Finset.mem_map_of_mem _ h)⟩
          · simpa [S', Fin.succAbove_ne] using ha
          · exact fun h ↦ ha' ((Finset.mem_map' (Fin.succAboveOrderEmb j).toEmbedding).1 h)
        rw [e]
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (x := i) fun h : i = j ↦ hjS (h ▸ hi)
        have hS' : S'.card = S.card := by
          refine Finset.card_bij (fun a _ ↦ j.succAbove a) (fun a ha ↦ by simpa [S'] using ha)
            (fun a _ a' _ h ↦ Fin.succAbove_right_injective h) fun x hx ↦ ?_
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq fun h : x = j ↦ hjS (h ▸ hx)
          exact ⟨a, by simpa [S'] using hx, rfl⟩
        refine ih _ ?_ (S := S') ⟨b, by simpa [S', hb] using hi⟩ (fun a ha ↦ ?_) rfl
        · omega
        · have ha' := hS (j.succAbove a) (by simpa [S'] using ha)
          refine ⟨fun h ↦ ha'.1 ?_, fun h ↦ ha'.2 ?_⟩
          · subst h
            exact Fin.succAbove_ne_zero_zero hj0
          · subst h
            exact Fin.succAbove_ne_last_last hjl
      · rw [Sub.homOfLE_ι]
        refine ih _ ?_ (S := insert j S) ⟨j, Finset.mem_insert_self j S⟩ (fun a ha ↦ ?_) rfl
        · rw [Finset.card_insert_of_notMem hjS]
          omega
        · rcases Finset.mem_insert.1 ha with rfl | ha
          · exact ⟨hj0, hjl⟩
          · exact hS a ha

/-- Inner horns together with all the faces without labels are local. -/
theorem isLocal_horn_sup_noLabels (r : ℕ) {S : Finset (Fin (k + 1))} (hne : S.Nonempty)
    (hS : ∀ i ∈ S, i ≠ 0 ∧ i ≠ Fin.last k) : IsLocal (part (horn r S ⊔ noLabels r k)).ι := by
  refine (isLocal_part_of_boundary le_sup_left fun G hG hGh _ ↦ isLocal_boundary ?_ _).of_comp_left
    (by rw [Sub.homOfLE_ι]; exact isLocal_horn r hne hS)
  rcases hG with h | h
  · exact absurd h hGh
  · rw [show G.2 = ∅ from h]
    simp

end CobordismLow.DimensionOne
