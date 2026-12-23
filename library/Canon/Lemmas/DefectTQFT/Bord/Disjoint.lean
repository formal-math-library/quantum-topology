/-
Subcomplexes at a vertex, renamed end cones and disjoint unions.
-/
import Canon.Lemmas.DefectTQFT.Bord.Gluing

/-!
# Local data in subcomplexes and under renaming

* `DefectTQFT.StratifiedComplex.Sub.link`: the link of a subcomplex is a subcomplex of the link.
* `IsModelledAt.of_sub`, `endCone_of_sub`: the local data when the link lies in a subcomplex.
* `endCone_map`, `EquivalentRel.transport`: end cones and their identifications follow renamings.
* `isModelledAt_union_of_disjoint`: disjoint unions of modelled complexes are modelled.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P P₁ Q : StratifiedComplex L c}

/-- The link in a subcomplex is a subcomplex of the link. -/
theorem Sub.link (h : Sub P₁ P) (v : ℕ) : Sub (P₁.link v) (P.link v) := by
  have hf : ∀ u ∈ (P₁.link v).faces, u ∈ (P.link v).faces := fun u hu => by
    obtain ⟨h1, h2, h3⟩ := mem_faces_link.1 hu
    exact mem_faces_link.2 ⟨h1, h2, h.mem_faces h3⟩
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rw [label_link_of_mem (hf u hu), label_link_of_mem hu,
      h.label_eq _ (mem_faces_link.1 hu).2.2]
  · have hT := (isTop_link hu.mem_faces).1 hu
    rw [orient_link ((isTop_link (hf u hu.mem_faces)).2 (h.isTop hT)), orient_link hu,
      h.orient_eq _ hT]

/-- A vertex modelled in a subcomplex that holds its link is modelled. -/
theorem IsModelledAt.of_sub {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)} {u : ℕ}
    (h : IsModelledAt adj P₁ u) (hs : Sub P₁ P) (hu : u ∈ P₁.vertices)
    (hlink : P.link u = P₁.link u) : IsModelledAt adj P u :=
  h.of_equivalent (hs.label_eq _ hu) (hs.orient_eq _) (hlink ▸ ⟨Iso.refl _⟩)

/-- End cones only see the link. -/
theorem endCone_of_sub {M M₁ : StratifiedComplex L (c + 1)} {v : ℕ} (hs : Sub M₁ M)
    (hv : v ∈ M₁.vertices) (hlink : M.link v = M₁.link v) (κ : ℤˣ) :
    M.endCone v κ = M₁.endCone v κ := by
  have key : ∀ X : Finset ℕ, v ∉ X → M.label (insert v X) = M₁.label (insert v X) := fun X hX => by
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact hs.label_eq _ hv
    · have h := congrArg (fun P => P.label X) hlink
      change (if v ∈ X ∨ X = ∅ then none else M.label (insert v X)) =
        if v ∈ X ∨ X = ∅ then none else M₁.label (insert v X) at h
      rwa [if_neg (not_or.2 ⟨hX, hne.ne_empty⟩), if_neg (not_or.2 ⟨hX, hne.ne_empty⟩)] at h
  have hl : ∀ u, (M.endCone v κ).label u = (M₁.endCone v κ).label u := fun u => by
    show (if _ then none else _) = (if _ then none else _)
    split_ifs with hc
    · rfl
    · exact key _ fun h => hc (.inr h)
  refine ext_of_isTop hl fun u hu => ?_
  obtain ⟨x, hx, hxc⟩ := hu
  have hx₁ : (M₁.endCone v κ).label u = some x := (hl u).symm.trans hx
  have hu₁ : (M₁.endCone v κ).IsTop u := ⟨x, hx₁, hxc⟩
  change (if _ then none else _) = some x at hx₁
  split_ifs at hx₁ with hc
  have hw : M₁.IsTop (insert v ((u.erase 0).image (· - 1))) := by
    refine ⟨x, hx₁, ?_⟩
    have h1 := M₁.card_le hx₁
    have h2 : u.card ≤ (u.erase 0).card + 1 := by
      have := pred_card_le_card_erase (a := 0) (s := u); omega
    have hinj : Set.InjOn (fun w => w - 1) (u.erase 0 : Set ℕ) := fun a ha b hb h => by
      have ha0 := (mem_erase.1 (mem_coe.1 ha)).1
      have hb0 := (mem_erase.1 (mem_coe.1 hb)).1
      change a - 1 = b - 1 at h
      omega
    rw [card_insert_of_notMem fun h => hc (.inr h), card_image_of_injOn hinj] at h1 ⊢
    omega
  refine (if_pos ⟨x, hx, hxc⟩).trans ((if_pos ?_).trans ?_).symm |>.trans rfl
  · exact hu₁
  · rw [hs.orient_eq _ hw]

/-- The renaming of an end cone over a renaming of the object. -/
def coneShift (f : ℕ → ℕ) (p : ℕ) : ℕ := if p = 0 then 0 else f (p - 1) + 1

theorem relabelSign_coneShift (f : ℕ → ℕ) (s : Finset ℕ) :
    relabelSign (coneShift f) s = relabelSign f ((s.erase 0).image (· - 1)) := by
  simp only [relabelSign]
  congr 1
  refine card_bij (fun p _ => (p.1 - 1, p.2 - 1)) (fun p hp => ?_) (fun p hp q hq h => ?_)
    fun p hp => ?_
  · obtain ⟨hm, h1, h2⟩ := mem_filter.1 hp
    obtain ⟨ha, hb⟩ := mem_product.1 hm
    simp only [coneShift] at h2
    have hb0 : p.2 ≠ 0 := by omega
    have ha0 : p.1 ≠ 0 := by
      intro h0
      rw [if_neg hb0, if_pos h0] at h2
      omega
    rw [if_neg hb0, if_neg ha0] at h2
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_image.2 ⟨_, mem_erase.2 ⟨ha0, ha⟩, rfl⟩,
      mem_image.2 ⟨_, mem_erase.2 ⟨hb0, hb⟩, rfl⟩⟩, ?_, ?_⟩ <;> (simp only; omega)
  · have key : ∀ r ∈ (s ×ˢ s).filter (fun p : ℕ × ℕ =>
        p.1 < p.2 ∧ coneShift f p.2 < coneShift f p.1), r.1 ≠ 0 ∧ r.2 ≠ 0 := fun r hr => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hr
      simp only [coneShift] at h2
      split_ifs at h2 <;> omega
    have := key p hp
    have := key q hq
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨hm, h1, h2⟩ := mem_filter.1 hp
    obtain ⟨ha, hb⟩ := mem_product.1 hm
    obtain ⟨x, hx, hxe⟩ := mem_image.1 ha
    obtain ⟨y, hy, hye⟩ := mem_image.1 hb
    obtain ⟨hx0, hxs⟩ := mem_erase.1 hx
    obtain ⟨hy0, hys⟩ := mem_erase.1 hy
    refine ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hxs, hys⟩, by simp only; omega, ?_⟩,
      Prod.ext hxe hye⟩
    simp only [coneShift, if_neg hx0, if_neg hy0, hxe, hye]
    omega

/-- The vertices of an end cone other than the apex sit over vertices of the object. -/
theorem mem_vertices_endCone {M : StratifiedComplex L (c + 1)} {v : ℕ} {κ : ℤˣ} {p : ℕ}
    (hp : p ∈ (M.endCone v κ).vertices) (hp0 : p ≠ 0) : p - 1 ∈ M.vertices := by
  change (if _ then none else _ : Option _).isSome at hp
  split_ifs at hp
  · simp at hp
  · refine mem_vertices_of_mem (P := M) hp (mem_insert_of_mem (mem_image.2 ⟨p, ?_, rfl⟩))
    simp [hp0]

theorem injOn_coneShift {M : StratifiedComplex L (c + 1)} {v : ℕ} {κ : ℤˣ} {f : ℕ → ℕ}
    (hf : Set.InjOn f M.vertices) : Set.InjOn (coneShift f) (M.endCone v κ).vertices := by
  intro p hp q hq h
  simp only [coneShift] at h
  by_cases h1 : p = 0
  · by_cases h2 : q = 0
    · omega
    · rw [if_pos h1, if_neg h2] at h; omega
  · by_cases h2 : q = 0
    · rw [if_neg h1, if_pos h2] at h; omega
    · rw [if_neg h1, if_neg h2] at h
      have := hf (mem_vertices_endCone hp h1) (mem_vertices_endCone hq h2) (by omega)
      omega

theorem image_coneShift (f : ℕ → ℕ) (s : Finset ℕ) :
    (((s.image (coneShift f)).erase 0).image (· - 1)) = ((s.erase 0).image (· - 1)).image f := by
  ext w
  simp only [mem_image, mem_erase, coneShift]
  constructor
  · rintro ⟨p, ⟨hp0, x, hx, hxp⟩, hpw⟩
    have hx0 : x ≠ 0 := fun h => hp0 (by rw [← hxp, if_pos h])
    refine ⟨x - 1, ⟨x, ⟨hx0, hx⟩, rfl⟩, ?_⟩
    rw [if_neg hx0] at hxp
    omega
  · rintro ⟨y, ⟨x, ⟨hx0, hx⟩, rfl⟩, rfl⟩
    exact ⟨f (x - 1) + 1, ⟨by omega, x, hx, if_neg hx0⟩, by omega⟩

/-- The end cone over a renamed object is the renamed end cone. -/
theorem endCone_map {M : StratifiedComplex L (c + 1)} {v : ℕ} {f : ℕ → ℕ}
    (hf : Set.InjOn f M.vertices) (hv : v ∈ M.vertices) (κ : ℤˣ) :
    (M.map f).endCone (f v) κ = (M.endCone v κ).map (coneShift f) := by
  have hsub : ∀ {s}, s ∈ (M.endCone v κ).faces →
      v ∉ (s.erase 0).image (· - 1) ∧ insert v ((s.erase 0).image (· - 1)) ∈ M.faces := by
    intro s hs
    change (if _ then none else _ : Option _).isSome at hs
    split_ifs at hs with hc
    · simp at hs
    · exact ⟨fun h => hc (.inr h), hs⟩
  have hlab : ∀ {s : Finset ℕ}, s ∈ (M.endCone v κ).faces →
      ((M.map f).endCone (f v) κ).label (s.image (coneShift f)) =
        (M.endCone v κ).label s := by
    intro s hs
    obtain ⟨hv', hins⟩ := hsub hs
    have hne := (nonempty_of_mem_faces hs).ne_empty
    show (if s.image (coneShift f) = ∅ ∨ f v ∈ _ then none else _) =
      (if s = ∅ ∨ v ∈ _ then none else _)
    rw [image_coneShift, if_neg, if_neg (not_or.2 ⟨hne, hv'⟩), ← image_insert,
      label_map_image hf (subset_vertexFinset hins)]
    refine not_or.2 ⟨by simpa using hne, fun h => ?_⟩
    obtain ⟨w, hw, he⟩ := mem_image.1 h
    exact hv' (hf (mem_vertices_of_mem hins (mem_insert_of_mem hw)) hv he ▸ hw)
  refine eq_map (injOn_coneShift hf) (fun s hs => hlab hs) (fun t ht => ?_) fun s hs => ?_
  · change (if _ then none else _ : Option _).isSome at ht
    split_ifs at ht with hc
    · simp at ht
    obtain ⟨hne, hv'⟩ := not_or.1 hc
    obtain ⟨r, hr, he⟩ := exists_of_mem_faces_map ht
    obtain ⟨w, hw, hwv⟩ := mem_image.1 (he.symm ▸ mem_insert_self (f v) _)
    obtain rfl : w = v := hf (mem_vertices_of_mem hr hw) hv hwv
    set s₀ := (r.erase w).image (· + 1)
    have h0 : (0 : ℕ) ∉ s₀ := by simp [s₀]
    have hpred : (s₀.erase 0).image (· - 1) = r.erase w := by
      rw [erase_eq_of_notMem h0, image_image]
      exact (image_congr fun x _ => rfl).trans image_id
    have himg : s₀.image (coneShift f) = t.erase 0 := by
      ext p
      simp only [s₀, mem_image, mem_erase, coneShift]
      constructor
      · rintro ⟨-, ⟨x, ⟨hxw, hx⟩, rfl⟩, rfl⟩
        rw [if_neg (by omega), Nat.add_sub_cancel]
        refine ⟨by omega, ?_⟩
        rcases mem_insert.1 (he ▸ mem_image_of_mem f hx) with h | h
        · exact absurd (hf (mem_vertices_of_mem hr hx) hv h) hxw
        · obtain ⟨q, hq, hq'⟩ := mem_image.1 h
          obtain ⟨hq0, hqt⟩ := mem_erase.1 hq
          rwa [← hq', Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)]
      · rintro ⟨hp0, hpt⟩
        obtain ⟨x, hx, hxp⟩ := mem_image.1 (he.symm ▸ mem_insert_of_mem
          (mem_image_of_mem (· - 1) (mem_erase.2 ⟨hp0, hpt⟩)))
        refine ⟨x + 1, ⟨x, ⟨fun h => hv' ?_, hx⟩, rfl⟩, ?_⟩
        · rw [← h, hxp]; exact mem_image.2 ⟨p, mem_erase.2 ⟨hp0, hpt⟩, rfl⟩
        · rw [if_neg (by omega), Nat.add_sub_cancel, hxp]; omega
    have hface : ∀ s : Finset ℕ, s ≠ ∅ → (s.erase 0).image (· - 1) = r.erase w →
        s ∈ (M.endCone w κ).faces := fun s hne' hs' => by
      show (if s = ∅ ∨ w ∈ _ then none else _ : Option _).isSome
      rw [hs', if_neg (not_or.2 ⟨hne', notMem_erase w r⟩), insert_erase hw]
      exact hr
    by_cases h0t : (0 : ℕ) ∈ t
    · refine ⟨insert 0 s₀, hface _ (insert_ne_empty _ _) (by
        rw [erase_insert_eq_erase, hpred]), ?_⟩
      rw [image_insert, himg, show coneShift f 0 = 0 from rfl, insert_erase h0t]
    · refine ⟨s₀, hface _ (fun h => hne ?_) hpred, himg.trans (erase_eq_of_notMem h0t)⟩
      rw [← erase_eq_of_notMem h0t, ← himg, h, image_empty]
  · obtain ⟨x, hx, hxc⟩ := hs
    obtain ⟨hv', hins⟩ := hsub (s := s) (mem_faces.2 (by rw [hx]; rfl))
    set w := (s.erase 0).image (· - 1) with hw
    have hx' : M.label (insert v w) = some x := by
      change (if _ then none else _) = some x at hx
      split_ifs at hx
      exact hx
    have hT : M.IsTop (insert v w) := by
      refine ⟨x, hx', ?_⟩
      have h1 := M.card_le hx'
      have h2 := pred_card_le_card_erase (a := 0) (s := s)
      have h3 : w.card = (s.erase 0).card := card_image_of_injOn fun a ha b hb h => by
        have ha0 := (mem_erase.1 (mem_coe.1 ha)).1
        have hb0 := (mem_erase.1 (mem_coe.1 hb)).1
        change a - 1 = b - 1 at h
        omega
      rw [card_insert_of_notMem hv'] at h1 ⊢
      omega
    have hcard : (s.image (coneShift f)).card = s.card :=
      card_image_of_injOn ((injOn_coneShift hf).mono
        (coe_subset_vertices (mem_faces.2 (by rw [hx]; rfl))))
    have hwV : Set.InjOn f (insert v w : Finset ℕ) := hf.mono (coe_subset_vertices hins)
    have hwcard : (w.image f).card = w.card :=
      card_image_of_injOn (hwV.mono (by simp))
    refine (if_pos ⟨x, (hlab (mem_faces.2 (by rw [hx]; rfl))).trans hx, hcard.symm ▸ hxc⟩).trans ?_
    have herase : ((s.image (coneShift f)).erase 0).card = (s.erase 0).card := by
      have e : ∀ u : Finset ℕ, ((u.erase 0).image (· - 1)).card = (u.erase 0).card := fun u =>
        card_image_of_injOn fun a ha b hb h => by
          have ha0 := (mem_erase.1 (mem_coe.1 ha)).1
          have hb0 := (mem_erase.1 (mem_coe.1 hb)).1
          change a - 1 = b - 1 at h
          omega
      rw [← e, ← e s, image_coneShift, hwcard]
    rw [image_coneShift, herase, show (M.endCone v κ).orient s = _ from if_pos ⟨x, hx, hxc⟩,
      relabelSign_coneShift, ← hw, ← image_insert, (orient_map_image hf hT).2]
    calc κ * (M.orient (insert v w) * relabelSign f (insert v w)) * shuffleSign (w.image f) {f v} *
          (-1) ^ (s.erase 0).card
        = κ * M.orient (insert v w) *
          (relabelSign f (insert v w) * shuffleSign (w.image f) {f v}) *
            (-1) ^ (s.erase 0).card := by ac_rfl
      _ = _ := by rw [relabelSign_insert hv' hwV]; ac_rfl

/-- Fixing marked simplices passes to the images of the marks under a renaming. -/
theorem Iso.Fixes.image {P' : StratifiedComplex L c} {e : Iso P P'} {B : Set (Finset ℕ)}
    {m m' r : ℕ → ℕ} (h : e.Fixes B (m ∘ r) (m' ∘ r)) (hr : ∀ t ∈ B, Set.InjOn r t) :
    e.Fixes ((fun t => t.image r) '' B) m m' := by
  rintro - ⟨t, ht, rfl⟩ w h0 h1
  obtain ⟨x, hx, hx'⟩ := h t ht (w ∘ r) (fun v => h0 _) ((sum_image (hr t ht)).symm.trans h1)
  have key : ∀ g : ℕ → ℕ, markPoint g (t.image r) w = markPoint (g ∘ r) t (w ∘ r) := fun g => by
    funext p
    simp only [markPoint, sum_filter, Function.comp_apply]
    rw [sum_image (hr t ht)]
  exact ⟨x, hx.trans (key m).symm, hx'.trans (key m').symm⟩

/-- An identification of a link with an end cone follows renamings of both. -/
theorem EquivalentRel.transport {M : StratifiedComplex L (c + 1)} {X : StratifiedComplex L (c + 1)}
    {v : ℕ} {κ : ℤˣ} {f g m m' : ℕ → ℕ}
    (h : EquivalentRel (M.link v).faces (X, m) (M.endCone v κ, (· + 1)))
    (hf : Set.InjOn f M.vertices) (hv : v ∈ M.vertices) (hg : Set.InjOn g X.vertices)
    (hm : ∀ w ∈ M.vertices, m' (f w) = g (m w)) :
    EquivalentRel ((M.map f).link (f v)).faces (X.map g, m')
      ((M.map f).endCone (f v) κ, (· + 1)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := exists_fixes_map e hg (injOn_coneShift (κ := κ) (v := v) hf)
  rw [endCone_map hf hv]
  have hB : ((M.map f).link (f v)).faces = (fun t => t.image f) '' (M.link v).faces := by
    ext t
    rw [link_map hf hv, mem_faces_map (hf.mono vertices_link_subset)]
    rfl
  rw [hB]
  refine ⟨e', ((he' _ _ _ he).congr (fun t ht w hw => ?_) fun t ht w hw => ?_).image fun t ht =>
    hf.mono ((coe_subset_vertices ht).trans vertices_link_subset)⟩
  · exact (hm w (vertices_link_subset (mem_vertices_of_mem ht hw))).symm
  · show coneShift f (w + 1) = f w + 1
    simp [coneShift]

/-- A vertex of one of two disjoint complexes keeps its link in the union. -/
theorem link_union_left_of_notMem {v : ℕ} (hv : v ∉ Q.vertices) :
    (P.union Q).link v = P.link v := by
  rw [link_union, link_eq_empty hv, union_empty]

/-- A vertex of one of two disjoint complexes keeps its link in the union. -/
theorem link_union_right_of_notMem {v : ℕ} (hv : v ∉ P.vertices) :
    (P.union Q).link v = Q.link v := by
  rw [link_union, link_eq_empty hv, empty_union]

/-- The second of two disjoint complexes is a subcomplex of the union. -/
theorem Sub.union_right_of_disjoint (hd : Disjoint P.vertices Q.vertices) : Sub Q (P.union Q) :=
  Sub.union_right (fun _ hP hQ => absurd hQ (not_mem_faces_of_disjoint hd hP))
    fun _ hP hQ => absurd hQ.mem_faces (not_mem_faces_of_disjoint hd hP.mem_faces)

/-- A disjoint union of two modelled complexes is modelled. -/
theorem isModelledAt_union_of_disjoint {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    (hP : ∀ v ∈ P.vertices, IsModelledAt adj P v) (hQ : ∀ v ∈ Q.vertices, IsModelledAt adj Q v)
    (hd : Disjoint P.vertices Q.vertices) :
    ∀ v ∈ (P.union Q).vertices, IsModelledAt adj (P.union Q) v := fun v hv => by
  rcases (vertices_union (P := P) (Q := Q)).subset hv with h | h
  · exact (hP v h).of_sub (Sub.union_left P Q) h
      (link_union_left_of_notMem (Set.disjoint_left.1 hd h))
  · exact (hQ v h).of_sub (Sub.union_right_of_disjoint hd) h
      (link_union_right_of_notMem (Set.disjoint_right.1 hd h))

end DefectTQFT.StratifiedComplex

end
