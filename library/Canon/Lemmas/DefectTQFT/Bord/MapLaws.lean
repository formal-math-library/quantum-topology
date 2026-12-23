/-
Algebra of renamed complexes, unions and links.
-/
import Canon.DefectTQFT.Bord.DefectData
import Canon.Lemmas.DefectTQFT.Bord.Map
import Canon.Lemmas.DefectTQFT.Bord.Union

/-!
# Algebra of renamings, unions and links

* `DefectTQFT.StratifiedComplex.eq_map`: the image under a renaming is determined by its values on
  images of simplices.
* `map_map`, `map_congr`, `map_id`, `map_union`, `union_comm`: the laws used to renumber composites.
* `link_map`, `link_union`: links commute with renamings and unions.
* `exists_fixes_map`, `exists_fixes_union`: isomorphisms relative to marked simplices pass to
  renamings and unions.
* `EquivalentRel.map`, `IsModelledAt.of_equivalent`: the local conditions pass to renamings.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

/-- A power of `-1` to the number of elements with a property, as a product. -/
theorem neg_one_pow_card_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((-1 : ℤˣ)) ^ (s.filter p).card = ∏ x ∈ s, if p x then -1 else 1 := by
  rw [← Finset.prod_const, Finset.prod_filter]

/-- Renaming a set with one more vertex: the sign in terms of that of the set. -/
theorem relabelSign_insert {f : ℕ → ℕ} {v : ℕ} {u : Finset ℕ} (hv : v ∉ u)
    (hf : Set.InjOn f (insert v u : Finset ℕ)) :
    relabelSign f (insert v u) * shuffleSign (u.image f) {f v} =
      shuffleSign u {v} * relabelSign f u := by
  classical
  have hinj : ∀ x ∈ u, ∀ y ∈ u, f x = f y → x = y := fun x hx y hy h =>
    hf (by simp [hx]) (by simp [hy]) h
  have hne : ∀ x ∈ u, f x ≠ f v := fun x hx h =>
    hv (hf (by simp [hx]) (by simp) h ▸ hx)
  simp only [relabelSign, shuffleSign, neg_one_pow_card_filter, Finset.prod_product,
    Finset.prod_insert hv, Finset.prod_singleton, lt_irrefl, false_and, if_false, one_mul]
  rw [Finset.prod_image hinj, Finset.prod_mul_distrib]
  have hx : ∀ x ∈ u, (if v < x ∧ f x < f v then (-1 : ℤˣ) else 1) *
      (if x < v ∧ f v < f x then (-1 : ℤˣ) else 1) * (if f v < f x then (-1 : ℤˣ) else 1) =
      if v < x then -1 else 1 := fun x hx => by
    rcases lt_or_gt_of_ne (fun h : x = v => hv (h ▸ hx)) with h | h <;>
      rcases lt_or_gt_of_ne (hne x hx) with h' | h' <;>
      simp [h, h', not_lt.2 h.le, not_lt.2 h'.le]
  rw [← Finset.prod_congr rfl hx, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ac_rfl

/-- Renamings compose on signs. -/
theorem relabelSign_comp {f g : ℕ → ℕ} {s : Finset ℕ} (hf : Set.InjOn f s)
    (hg : Set.InjOn g (s.image f)) :
    relabelSign (g ∘ f) s = relabelSign f s * relabelSign g (s.image f) := by
  classical
  set k := s.card with hk
  have h1 : (s.image f).card = k := card_image_of_injOn hf
  have h2 : ((s.image f).image g).card = k := (card_image_of_injOn hg).trans h1
  have h3 : (s.image (g ∘ f)).card = k := by rw [← image_image]; exact h2
  have hgf : Set.InjOn (g ∘ f) s := fun x hx y hy h =>
    hf hx hy (hg (mem_coe.2 (mem_image_of_mem f hx)) (mem_coe.2 (mem_image_of_mem f hy)) h)
  let δ : ℕ → Fin k → ℝ := fun p j =>
    if p = ((s.image f).image g).orderEmbOfFin h2 j then 1 else 0
  have e1 := det_of_relabel hf hk.symm h1 fun p => δ (g p)
  have e2 := det_of_relabel hg h1 h2 δ
  have e3 := det_of_relabel hgf hk.symm h3 δ
  have hI : (Matrix.of fun i j => δ (((s.image f).image g).orderEmbOfFin h2 i) j).det = 1 := by
    rw [show (Matrix.of fun i j => δ (((s.image f).image g).orderEmbOfFin h2 i) j) = 1 from
      Matrix.ext fun i j => by simp [δ, Matrix.one_apply], Matrix.det_one]
  have hI' : (Matrix.of fun i j => δ ((s.image (g ∘ f)).orderEmbOfFin h3 i) j).det = 1 := by
    have he : ∀ {A B : Finset ℕ} (hA : A.card = k) (hB : B.card = k), A = B → ∀ i,
        A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := fun hA hB h i => by subst h; rfl
    simpa only [he h2 h3 image_image] using hI
  rw [hI, mul_one] at e2
  rw [e2] at e1
  rw [hI', mul_one] at e3
  have := e3.symm.trans e1
  exact Units.ext (by exact_mod_cast this)

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q R : StratifiedComplex L c} {f g : ℕ → ℕ}

/-- Two complexes with the same labels and the same signs on top simplices are equal. -/
theorem ext_of_isTop (hl : ∀ s, P.label s = Q.label s)
    (ho : ∀ s, P.IsTop s → P.orient s = Q.orient s) : P = Q := by
  refine StratifiedComplex.ext (funext hl) (funext fun s => ?_)
  by_cases hs : P.IsTop s
  · exact ho s hs
  · rw [P.orient_eq_one s fun x hx hc => hs ⟨x, hx, hc⟩,
      Q.orient_eq_one s fun x hx hc => hs ⟨x, (hl s).trans hx, hc⟩]

theorem coe_subset_vertices {s : Finset ℕ} (hs : s ∈ P.faces) : (s : Set ℕ) ⊆ P.vertices :=
  fun _ hv => mem_vertices_of_mem hs hv

/-- The simplices of the image are the images of the simplices. -/
theorem mem_faces_map (hf : Set.InjOn f P.vertices) {t : Finset ℕ} :
    t ∈ (P.map f).faces ↔ ∃ s ∈ P.faces, s.image f = t := by
  refine ⟨exists_of_mem_faces_map, ?_⟩
  rintro ⟨s, hs, rfl⟩
  rw [mem_faces, label_map_image hf (subset_vertexFinset hs)]
  exact hs

theorem vertices_map (hf : Set.InjOn f P.vertices) : (P.map f).vertices = f '' P.vertices := by
  ext p
  rw [← mem_vertexFinset, vertexFinset_map hf, mem_image, Set.mem_image]
  simp only [mem_vertexFinset]

/-- The sign of the image of a top simplex. -/
theorem orient_map_image (hf : Set.InjOn f P.vertices) {s : Finset ℕ} (hs : P.IsTop s) :
    (P.map f).IsTop (s.image f) ∧ (P.map f).orient (s.image f) = P.orient s * relabelSign f s := by
  have hsf := hs.mem_faces
  have hsV := subset_vertexFinset hsf
  obtain ⟨x, hx, hc⟩ := hs
  have hT : (P.map f).IsTop (s.image f) :=
    ⟨x, (label_map_image hf hsV).trans hx,
      by rwa [card_image_of_injOn (hf.mono (coe_subset_vertices hsf))]⟩
  refine ⟨hT, ?_⟩
  obtain ⟨s', -, hs'V, he, -, ho⟩ := exists_of_isTop_map hf hT
  rw [ho, show s' = s by
    rw [← filter_image_of_injOn hf hs'V, he, filter_image_of_injOn hf hsV]]

/-- The image under a renaming is determined by its values on images of simplices. -/
theorem eq_map (hf : Set.InjOn f P.vertices)
    (h1 : ∀ s ∈ P.faces, R.label (s.image f) = P.label s)
    (h2 : ∀ t ∈ R.faces, ∃ s ∈ P.faces, s.image f = t)
    (h3 : ∀ s, P.IsTop s → R.orient (s.image f) = P.orient s * relabelSign f s) :
    R = P.map f := by
  have hl : ∀ t, R.label t = (P.map f).label t := fun t => by
    by_cases ht : ∃ s ∈ P.faces, s.image f = t
    · obtain ⟨s, hs, rfl⟩ := ht
      rw [h1 s hs, label_map_image hf (subset_vertexFinset hs)]
    · have hR : R.label t = none :=
        Option.not_isSome_iff_eq_none.1 fun h => ht (h2 t h)
      have hP : (P.map f).label t = none :=
        Option.not_isSome_iff_eq_none.1 fun h => ht (exists_of_mem_faces_map h)
      rw [hR, hP]
  refine ext_of_isTop hl fun t ht => ?_
  obtain ⟨x, hx, hc⟩ := ht
  obtain ⟨s, hsT, -, rfl, -, ho⟩ := exists_of_isTop_map hf ⟨x, (hl t).symm.trans hx, hc⟩
  rw [ho, h3 s hsT]

/-- Renamings compose. -/
theorem map_map (hf : Set.InjOn f P.vertices) (hg : Set.InjOn g (f '' P.vertices)) :
    (P.map f).map g = P.map (g ∘ f) := by
  have hg' : Set.InjOn g (P.map f).vertices := by rwa [vertices_map hf]
  refine eq_map (hg.comp hf (Set.mapsTo_image _ _)) (fun s hs => ?_) (fun t ht => ?_)
    fun s hs => ?_
  · rw [← image_image, label_map_image hg'
      (subset_vertexFinset ((mem_faces_map hf).2 ⟨s, hs, rfl⟩)),
      label_map_image hf (subset_vertexFinset hs)]
  · obtain ⟨t', ht', rfl⟩ := exists_of_mem_faces_map ht
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht'
    exact ⟨s, hs, image_image.symm⟩
  · obtain ⟨hT, ho⟩ := orient_map_image hf hs
    obtain ⟨-, ho'⟩ := orient_map_image hg' hT
    rw [← image_image, ho', ho, mul_assoc,
      relabelSign_comp (hf.mono (coe_subset_vertices hs.mem_faces))
        (hg.mono (by rw [coe_image]; exact Set.image_mono (coe_subset_vertices hs.mem_faces)))]

/-- The image depends on the values of the renaming at the vertices only. -/
theorem map_congr (hfg : Set.EqOn f g P.vertices) (hf : Set.InjOn f P.vertices) :
    P.map f = P.map g := by
  have himg : ∀ s ∈ P.faces, s.image g = s.image f := fun s hs =>
    (image_congr (hfg.mono (coe_subset_vertices hs))).symm
  refine eq_map (hfg.injOn_iff.1 hf) (fun s hs => ?_) (fun t ht => ?_) fun s hs => ?_
  · rw [himg s hs, label_map_image hf (subset_vertexFinset hs)]
  · obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    exact ⟨s, hs, himg s hs⟩
  · rw [himg s hs.mem_faces, (orient_map_image hf hs).2]
    congr 1
    simp only [relabelSign]
    congr 2
    refine filter_congr fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [hfg (mem_vertices_of_mem hs.mem_faces h1), hfg (mem_vertices_of_mem hs.mem_faces h2)]

theorem relabelSign_id (s : Finset ℕ) : relabelSign id s = 1 := by
  rw [relabelSign, filter_false_of_mem fun p _ h => (lt_asymm h.1 h.2).elim, card_empty, pow_zero]

/-- The identity renaming. -/
theorem map_id : P.map id = P :=
  (eq_map (Set.injOn_id _) (fun s _ => by rw [image_id])
    (fun t ht => ⟨t, ht, image_id⟩) fun s _ => by rw [image_id, relabelSign_id, mul_one]).symm

theorem vertices_union : (P.union Q).vertices = P.vertices ∪ Q.vertices := by
  ext v
  simp [vertices, faces_union]

/-- Renaming commutes with union. -/
theorem map_union (hf : Set.InjOn f (P.vertices ∪ Q.vertices)) :
    (P.union Q).map f = (P.map f).union (Q.map f) := by
  have hP := hf.mono Set.subset_union_left
  have hQ := hf.mono Set.subset_union_right
  have hU : Set.InjOn f (P.union Q).vertices := by rwa [vertices_union]
  have key : ∀ s ∈ (P.union Q).faces, s ∉ P.faces → s.image f ∉ (P.map f).faces := by
    intro s hs hsP h
    obtain ⟨s', hs', he⟩ := exists_of_mem_faces_map h
    refine hsP ?_
    rwa [← filter_image_of_injOn hU (subset_vertexFinset hs), ← he,
      filter_image_of_injOn hU (subset_vertexFinset (P := P.union Q) (by
        rw [faces_union]; exact Or.inl hs'))]
  refine (eq_map hU (fun s hs => ?_) (fun t ht => ?_) fun s hs => ?_).symm
  · show ((P.map f).label _).or ((Q.map f).label _) = (P.label s).or (Q.label s)
    by_cases hsP : s ∈ P.faces
    · rw [label_map_image hP (subset_vertexFinset hsP), Option.or_of_isSome hsP,
        Option.or_of_isSome hsP]
    · have hsQ : s ∈ Q.faces := ((faces_union P Q).subset hs).resolve_left hsP
      rw [Option.not_isSome_iff_eq_none.1 (key s hs hsP),
        Option.not_isSome_iff_eq_none.1 hsP, label_map_image hQ (subset_vertexFinset hsQ)]
  · rw [faces_union] at ht ⊢
    rcases ht with ht | ht <;> obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    · exact ⟨s, Or.inl hs, rfl⟩
    · exact ⟨s, Or.inr hs, rfl⟩
  · have hsf := hs.mem_faces
    obtain ⟨x, hx, hc⟩ := hs
    change (P.label s).or (Q.label s) = some x at hx
    show (if ((P.map f).label (s.image f)).isSome then (P.map f).orient (s.image f)
        else (Q.map f).orient (s.image f)) =
      (if (P.label s).isSome then P.orient s else Q.orient s) * relabelSign f s
    by_cases hsP : s ∈ P.faces
    · rw [if_pos (show (P.label s).isSome from hsP),
        if_pos ((label_map_image hP (subset_vertexFinset hsP)).symm ▸ hsP)]
      exact (orient_map_image hP ⟨x, by rwa [Option.or_of_isSome hsP] at hx, hc⟩).2
    · rw [if_neg (show ¬ (P.label s).isSome from hsP),
        if_neg (show ¬ ((P.map f).label (s.image f)).isSome from key s hsf hsP)]
      exact (orient_map_image hQ
        ⟨x, by rwa [Option.not_isSome_iff_eq_none.1 hsP, Option.none_or] at hx, hc⟩).2

/-- Union is commutative when the data agree on the common simplices. -/
theorem union_comm (hl : ∀ s ∈ P.faces, s ∈ Q.faces → P.label s = Q.label s)
    (ho : ∀ s, P.IsTop s → Q.IsTop s → P.orient s = Q.orient s) : P.union Q = Q.union P := by
  have h₂ := Sub.union_right hl ho
  refine ext_of_isTop (fun s => ?_) fun s hs => ?_
  · by_cases hQ : s ∈ Q.faces
    · rw [h₂.label_eq s hQ, (Sub.union_left Q P).label_eq s hQ]
    · show (P.label s).or (Q.label s) = (Q.label s).or (P.label s)
      rw [Option.not_isSome_iff_eq_none.1 hQ, Option.or_none, Option.none_or]
  · by_cases hQ : s ∈ Q.faces
    · have hQT := (h₂.isTop_iff hQ).1 hs
      rw [h₂.orient_eq s hQT, (Sub.union_left Q P).orient_eq s hQT]
    · have hP : s ∈ P.faces := ((faces_union P Q).subset hs.mem_faces).resolve_right hQ
      show (if (P.label s).isSome then _ else _) = if (Q.label s).isSome then _ else _
      rw [if_pos (show (P.label s).isSome from hP), if_neg (show ¬ (Q.label s).isSome from hQ)]

/-- The union with the complex without simplices. -/
theorem union_empty : P.union (StratifiedComplex.empty L c) = P := by
  refine ext_of_isTop (fun s => Option.or_none) fun s hs => ?_
  obtain ⟨x, hx, -⟩ := hs
  refine if_pos ?_
  change (P.label s).or none = some x at hx
  rw [Option.or_none] at hx
  rw [hx]; rfl

/-- The union with the complex without simplices, on the left. -/
theorem empty_union : (StratifiedComplex.empty L c).union P = P :=
  ext_of_isTop (fun _ => Option.none_or) fun _ _ => rfl

/-- The simplices of a link. -/
theorem mem_faces_link {v : ℕ} {u : Finset ℕ} :
    u ∈ (P.link v).faces ↔ v ∉ u ∧ u.Nonempty ∧ insert v u ∈ P.faces := by
  show (if v ∈ u ∨ u = ∅ then none else P.label (insert v u)).isSome ↔ _
  split_ifs with h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    exact fun hv hu => absurd h (not_or.2 ⟨hv, hu.ne_empty⟩)
  · exact ⟨fun hs => ⟨fun hv => h (.inl hv), nonempty_iff_ne_empty.2 fun he => h (.inr he), hs⟩,
      fun hs => hs.2.2⟩

theorem label_link_of_mem {v : ℕ} {u : Finset ℕ} (hu : u ∈ (P.link v).faces) :
    (P.link v).label u = P.label (insert v u) := by
  obtain ⟨hv, hne, -⟩ := mem_faces_link.1 hu
  exact if_neg (not_or.2 ⟨hv, hne.ne_empty⟩)

theorem isTop_link {v : ℕ} {u : Finset ℕ} (hu : u ∈ (P.link v).faces) :
    (P.link v).IsTop u ↔ P.IsTop (insert v u) := by
  simp only [IsTop, label_link_of_mem hu, card_insert_of_notMem (mem_faces_link.1 hu).1]
  exact exists_congr fun x => and_congr_right fun _ => by omega

theorem orient_link {v : ℕ} {u : Finset ℕ} (hu : (P.link v).IsTop u) :
    (P.link v).orient u = P.orient (insert v u) * shuffleSign u {v} :=
  if_pos hu

theorem vertices_link_subset {v : ℕ} : (P.link v).vertices ⊆ P.vertices := fun w hw =>
  mem_vertices_of_mem (mem_faces_link.1 hw).2.2 (mem_insert_of_mem (mem_singleton_self w))

/-- The link of a point that is no vertex has no simplices. -/
theorem link_eq_empty {v : ℕ} (hv : v ∉ P.vertices) :
    P.link v = StratifiedComplex.empty L (c + 1) := by
  have h : ∀ u, u ∉ (P.link v).faces := fun u hu =>
    hv (mem_vertices_of_mem (mem_faces_link.1 hu).2.2 (mem_insert_self v u))
  refine ext_of_isTop (fun u => Option.not_isSome_iff_eq_none.1 (h u)) fun u hu => ?_
  exact absurd hu.mem_faces (h u)

/-- The link in a union. -/
theorem link_union {v : ℕ} : (P.union Q).link v = (P.link v).union (Q.link v) := by
  have hl : ∀ u, ((P.union Q).link v).label u = ((P.link v).union (Q.link v)).label u := fun u => by
    show (if v ∈ u ∨ u = ∅ then none else (P.label (insert v u)).or (Q.label (insert v u))) =
      (if v ∈ u ∨ u = ∅ then none else P.label (insert v u)).or
        (if v ∈ u ∨ u = ∅ then none else Q.label (insert v u))
    split_ifs <;> rfl
  refine ext_of_isTop hl fun u hu => ?_
  have huf := hu.mem_faces
  obtain ⟨x, hx, hc⟩ := hu
  rw [orient_link ⟨x, hx, hc⟩]
  show (if (P.label (insert v u)).isSome then _ else _) * _ =
    if ((P.link v).label u).isSome then _ else _
  have hx' := (label_link_of_mem huf).symm.trans hx
  change (P.label (insert v u)).or (Q.label (insert v u)) = some x at hx'
  by_cases hP : (P.label (insert v u)).isSome
  · have hPf : u ∈ (P.link v).faces :=
      mem_faces_link.2 ⟨(mem_faces_link.1 huf).1, (mem_faces_link.1 huf).2.1, hP⟩
    rw [if_pos hP, if_pos (show ((P.link v).label u).isSome from hPf)]
    refine (orient_link ⟨x, ?_, hc⟩).symm
    rw [label_link_of_mem hPf]
    rwa [Option.or_of_isSome hP] at hx'
  · rw [Option.not_isSome_iff_eq_none.1 hP, Option.none_or] at hx'
    have hQf : u ∈ (Q.link v).faces := mem_faces_link.2
      ⟨(mem_faces_link.1 huf).1, (mem_faces_link.1 huf).2.1, mem_faces.2 (by rw [hx']; rfl)⟩
    have hPn : ¬ ((P.link v).label u).isSome := fun h => hP ((mem_faces_link.1 h).2.2)
    rw [if_neg hP, if_neg hPn]
    exact (orient_link ⟨x, (label_link_of_mem hQf).trans hx', hc⟩).symm

/-- The link in a renamed complex. -/
theorem link_map (hf : Set.InjOn f P.vertices) {v : ℕ} (hv : v ∈ P.vertices) :
    (P.map f).link (f v) = (P.link v).map f := by
  refine eq_map (hf.mono vertices_link_subset) (fun u hu => ?_) (fun t ht => ?_) fun u hu => ?_
  · obtain ⟨hvu, hne, hins⟩ := mem_faces_link.1 hu
    have hmem : f v ∉ u.image f := fun h => by
      obtain ⟨w, hw, he⟩ := mem_image.1 h
      exact hvu (hf (mem_vertices_of_mem hins (mem_insert_of_mem hw)) hv he ▸ hw)
    rw [label_link_of_mem hu]
    show (if _ ∨ _ then none else _) = _
    rw [if_neg (not_or.2 ⟨hmem, (hne.image f).ne_empty⟩), ← image_insert,
      label_map_image hf (subset_vertexFinset hins)]
  · obtain ⟨hfv, hne, hins⟩ := mem_faces_link.1 ht
    obtain ⟨s, hs, he⟩ := exists_of_mem_faces_map hins
    obtain ⟨w, hw, hwv⟩ := mem_image.1 (he.symm ▸ mem_insert_self (f v) t)
    obtain rfl : w = v := hf (mem_vertices_of_mem hs hw) hv hwv
    have ht' : (s.erase w).image f = t := by
      refine subset_antisymm (fun p hp => ?_) fun p hp => ?_
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        obtain ⟨hxw, hxs⟩ := mem_erase.1 hx
        rcases mem_insert.1 (he ▸ mem_image_of_mem f hxs) with h | h
        · exact absurd (hf (mem_vertices_of_mem hs hxs) hv h) hxw
        · exact h
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 (he.symm ▸ mem_insert_of_mem hp)
        exact mem_image_of_mem f (mem_erase.2 ⟨fun h => hfv (h ▸ hp), hx⟩)
    refine ⟨s.erase w, mem_faces_link.2 ⟨notMem_erase w s, image_nonempty.1 (ht'.symm ▸ hne),
      by rwa [insert_erase hw]⟩, ht'⟩
  · have huf := hu.mem_faces
    obtain ⟨hvu, -, hins⟩ := mem_faces_link.1 huf
    have hins' : Set.InjOn f (insert v u : Finset ℕ) := hf.mono (coe_subset_vertices hins)
    obtain ⟨hT, ho⟩ := orient_map_image hf ((isTop_link huf).1 hu)
    rw [image_insert] at hT ho
    have hmem : f v ∉ u.image f := fun h => by
      obtain ⟨w, hw, he⟩ := mem_image.1 h
      exact hvu (hins' (by simp [hw]) (by simp) he ▸ hw)
    have hface : u.image f ∈ ((P.map f).link (f v)).faces := mem_faces_link.2
      ⟨hmem, (nonempty_of_mem_faces huf).image f, hT.mem_faces⟩
    rw [orient_link ((isTop_link hface).2 hT), orient_link hu, ho, mul_assoc, mul_assoc,
      relabelSign_insert hvu hins']

/-- Carrying coordinates along twice. -/
theorem markPoint_markPoint {V s : Finset ℕ} {w : ℕ → ℝ}
    (h : ∀ v ∈ s, w v ≠ 0 → f v ∈ V) :
    markPoint g V (markPoint f s w) = markPoint (g ∘ f) s w := by
  funext p
  simp only [markPoint, Function.comp_apply, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun a _ => show (if g a = p then _ else 0) =
      ∑ x ∈ s, if f x = a then (if g a = p then w x else 0) else 0 by split_ifs <;> simp,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq V (f x) fun a => if g a = p then w x else 0]
  split_ifs with hV hp <;> first | rfl | exact (not_not.1 fun hne => hV (h x hx hne)).symm

/-- Isomorphisms relative to marked simplices pass to renamings of both complexes. -/
theorem exists_fixes_map (e : Iso P Q) (hf : Set.InjOn f P.vertices)
    (hg : Set.InjOn g Q.vertices) :
    ∃ e' : Iso (P.map f) (Q.map g), ∀ B m m',
      e.Fixes B m m' → e'.Fixes B (f ∘ m) (g ∘ m') := by
  obtain ⟨a, ha⟩ := exists_iso_map P hf
  obtain ⟨b, hb⟩ := exists_iso_map Q hg
  refine ⟨a.symm.trans (e.trans b), fun B m m' h s hs w h0 h1 => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h s hs w h0 h1
  have key : ∀ {R : StratifiedComplex L c} (y : R.Space) (m₀ : ℕ → ℕ),
      y.1 = markPoint m₀ s w → ∀ v ∈ s, w v ≠ 0 → m₀ v ∈ R.vertexFinset := by
    intro R y m₀ hy v hv hne
    by_contra hV
    have h' := congrFun hy (m₀ v)
    rw [y.2.2.1 _ hV, markPoint] at h'
    exact hne ((Finset.sum_eq_zero_iff_of_nonneg fun u _ => h0 u).1 h'.symm v
      (Finset.mem_filter.2 ⟨hv, rfl⟩))
  refine ⟨a.toHomeomorph x, ?_, ?_⟩
  · rw [ha x, hx, markPoint_markPoint (key x m hx)]
  · show (b.toHomeomorph (e.toHomeomorph (a.toHomeomorph.symm (a.toHomeomorph x)))).1 = _
    rw [Homeomorph.symm_apply_apply, hb, hx', markPoint_markPoint (key _ m' hx')]

/-- A link of a complex that equals a model relative to marked simplices does so after
renaming. -/
theorem EquivalentRel.map {B : Set (Finset ℕ)} {X : StratifiedComplex L c × (ℕ → ℕ)} {m : ℕ → ℕ}
    (h : EquivalentRel B (P, m) X) (hf : Set.InjOn f P.vertices) :
    EquivalentRel B (P.map f, f ∘ m) X := by
  obtain ⟨e, he⟩ := h
  have hid : Set.InjOn id X.1.vertices := Set.injOn_id _
  have hex := exists_fixes_map e hf hid
  rw [map_id] at hex
  obtain ⟨e', he'⟩ := hex
  exact ⟨e', he' B m X.2 he⟩

/-- The local model passes to a complex with equal data at the vertex and an isomorphic link. -/
theorem IsModelledAt.of_equivalent {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    {v w : ℕ} {P' : StratifiedComplex L c} (h : IsModelledAt adj P v)
    (hlab : P'.label {w} = P.label {v})
    (hor : P.IsTop {v} → P'.orient {w} = P.orient {v})
    (hlink : Equivalent (P'.link w) (P.link v)) : IsModelledAt adj P' w := by
  obtain ⟨x, o, hx, hc, h⟩ := h
  refine ⟨x, o, hlab.trans hx, hc, ?_⟩
  have htop : (x.1 : ℕ) = c → P'.orient {w} = P.orient {v} := fun hxc =>
    hor ⟨x, hx, by rw [card_singleton]; omega⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨i, y, ε, S, hxy, hS, h4, h5, h6, h7⟩
  · exact Or.inl ⟨h1, fun hxc => (h2 hxc).trans (htop hxc).symm,
      equivalence_equivalent.trans hlink h3⟩
  · refine Or.inr ⟨i, y, ε, S, hxy, hS, fun hic => ?_, h5, h6,
      equivalence_equivalent.trans hlink h7⟩
    exact (h4 hic).trans (htop (by rw [hxy]; exact hic)).symm

/-- The local model passes to renamed complexes. -/
theorem IsModelledAt.map {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)} {v : ℕ}
    (h : IsModelledAt adj P v) (hf : Set.InjOn f P.vertices) (hv : v ∈ P.vertices) :
    IsModelledAt adj (P.map f) (f v) := by
  refine h.of_equivalent ?_ (fun hT => ?_) ?_
  · rw [← image_singleton]
    exact label_map_image hf (singleton_subset_iff.2 (mem_vertexFinset.2 hv))
  · rw [← image_singleton, (orient_map_image hf hT).2]
    simp [relabelSign, filter_singleton]
  · rw [link_map hf hv]
    obtain ⟨e, -⟩ := exists_iso_map (P.link v) (hf.mono vertices_link_subset)
    exact ⟨e.symm⟩

/-- A point of a complex on a marked simplex has the marked coordinates. -/
theorem eq_markPoint_of_support (x : P.Space) {t : Finset ℕ} (ht : t.image f ∈ P.faces)
    (hx : P.support x.1 ⊆ t.image f) (hf : Set.InjOn f t) :
    x.1 = markPoint f t (fun v => x.1 (f v)) ∧ ∑ v ∈ t, x.1 (f v) = 1 := by
  refine ⟨funext fun p => ?_, ?_⟩
  · rw [markPoint]
    by_cases hp : p ∈ t.image f
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      rw [show t.filter (f · = f v) = {v} by
        ext u
        simp only [mem_filter, mem_singleton]
        refine ⟨fun h => hf h.1 hv h.2, ?_⟩
        rintro rfl
        exact ⟨hv, rfl⟩, sum_singleton]
    · rw [eq_zero_of_support_subset x hx hp]
      exact (sum_eq_zero fun v hv => (hp (mem_image.2
        ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩)).elim).symm
  · rw [← sum_image hf]
    exact sum_eq_one P x (subset_vertexFinset ht) hx

/-- The data of two complexes agree on their common simplices, which are marked ones, not top in
their strata. -/
structure MeetAlong (P Q : StratifiedComplex L c) (B : Set (Finset ℕ)) (f : ℕ → ℕ) : Prop where
  exists_image : ∀ s ∈ P.faces, s ∈ Q.faces → ∃ t ∈ B, t.image f = s ∧ Set.InjOn f t
  label_eq : ∀ s ∈ P.faces, s ∈ Q.faces → P.label s = Q.label s
  orient_eq : ∀ s, P.IsTop s → Q.IsTop s → P.orient s = Q.orient s

/-- Meeting along marked simplices is symmetric. -/
theorem MeetAlong.symm {B : Set (Finset ℕ)} {f : ℕ → ℕ} (h : MeetAlong P Q B f) :
    MeetAlong Q P B f :=
  ⟨fun s hQ hP => h.exists_image s hP hQ, fun s hQ hP => (h.label_eq s hP hQ).symm,
    fun s hQ hP => (h.orient_eq s hP hQ).symm⟩

/-- Isomorphisms of two parts, both the identity on their common simplices, give one of the
unions, which keeps what either part fixes. -/
theorem exists_fixes_union {P₁ P₂ Q₁ Q₂ : StratifiedComplex L c} {B : Set (Finset ℕ)}
    (hP : MeetAlong P₁ P₂ B f) (hQ : MeetAlong Q₁ Q₂ B g) (e₁ : Iso P₁ Q₁) (e₂ : Iso P₂ Q₂)
    (h₁ : e₁.Fixes B f g) (h₂ : e₂.Fixes B f g) :
    ∃ e : Iso (P₁.union P₂) (Q₁.union Q₂), ∀ B' m m',
      (e₁.Fixes B' m m' ∨ e₂.Fixes B' m m') → e.Fixes B' m m' := by
  have hp₁ := Sub.union_left P₁ P₂
  have hp₂ := Sub.union_right hP.label_eq hP.orient_eq
  have hq₁ := Sub.union_left Q₁ Q₂
  have hq₂ := Sub.union_right hQ.label_eq hQ.orient_eq
  have agree : ∀ {R₁ R₂ S₁ S₂ : StratifiedComplex L c} {u u' : ℕ → ℕ},
      MeetAlong R₁ R₂ B u → ∀ (a₁ : Iso R₁ S₁) (a₂ : Iso R₂ S₂),
      a₁.Fixes B u u' → a₂.Fixes B u u' → ∀ y z, y.1 = z.1 →
        (a₁.toHomeomorph y).1 = (a₂.toHomeomorph z).1 := by
    intro R₁ R₂ S₁ S₂ u u' hR a₁ a₂ k₁ k₂ y z hyz
    have hsupp : R₁.support y.1 = R₂.support z.1 := by
      ext v
      rw [← ne_zero_iff_mem_support y, ← ne_zero_iff_mem_support z, hyz]
    obtain ⟨t, htB, hts, hinj⟩ := hR.exists_image _ y.2.2.2.1 (hsupp ▸ z.2.2.2.1)
    obtain ⟨hy, hsum⟩ := eq_markPoint_of_support y (hts ▸ y.2.2.2.1) hts.ge hinj
    obtain ⟨x₁, hx₁, hx₁'⟩ := k₁ t htB _ (fun v => y.2.1 (u v)) hsum
    obtain ⟨x₂, hx₂, hx₂'⟩ := k₂ t htB _ (fun v => y.2.1 (u v)) hsum
    rw [show y = x₁ from Subtype.ext (hy.trans hx₁.symm),
      show z = x₂ from Subtype.ext (hyz.symm.trans (hy.trans hx₂.symm)), hx₁', hx₂']
  obtain ⟨e, he₁, he₂⟩ := exists_iso_of_cover hp₁ hp₂ hq₁ hq₂ e₁ e₂
    (faces_union _ _).subset (faces_union _ _).subset (agree hP e₁ e₂ h₁ h₂)
    (agree hQ e₁.symm e₂.symm h₁.symm h₂.symm)
  refine ⟨e, fun B' m m' h s hs w h0 hsum => ?_⟩
  rcases h with h | h <;> obtain ⟨x, hx, hx'⟩ := h s hs w h0 hsum
  · exact ⟨hp₁.point x, hx, (congrArg Subtype.val (he₁ x)).trans hx'⟩
  · exact ⟨hp₂.point x, hx, (congrArg Subtype.val (he₂ x)).trans hx'⟩

end StratifiedComplex

end DefectTQFT

end
