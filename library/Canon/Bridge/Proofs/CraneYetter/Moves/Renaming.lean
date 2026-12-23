import Canon.Bridge.Proofs.CraneYetter.Moves.SignChain

/-!
# Renaming the vertices of signed 4-simplices and unit values of top cycles

An injective renaming keeps the conditions on the 4-simplices of a closed complex and takes a
cycle of value `±1` on them to one. A cycle of a complex starred at an edge that has value `±1`
on the 4-simplices gives one on the complex itself.

## Main results

* `Canon.Pachner.IsGoodFacets.image`, `Canon.Pachner.complexOf_image`: renamed 4-simplices.
* `Canon.Pachner.push_eq_push_image`: renaming with growing carriers keeps push-forwards.
* `Canon.Pachner.isUnit_push_update`: values at the simplices before starring.
-/

namespace Canon.Pachner

open Function Stellar CraneYetter.Bridge

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {F : Finset (Finset V)} {g : V → W}

omit [DecidableEq V] in
/-- The complex of renamed 4-simplices is the renamed complex. -/
theorem complexOf_image (g : V → W) :
    complexOf (F.image (Finset.image g)) = Finset.image g '' complexOf F := by
  ext s
  constructor
  · rintro (rfl | ⟨f, hf, hs⟩)
    · exact ⟨∅, Or.inl rfl, Finset.image_empty g⟩
    · obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 hs
      exact ⟨r, Or.inr ⟨f, hf', hr⟩, rfl⟩
  · rintro ⟨r, rfl | ⟨f, hf, hr⟩, rfl⟩
    · exact Or.inl (Finset.image_empty g)
    · exact Or.inr ⟨_, Finset.mem_image_of_mem _ hf, Finset.image_subset_image hr⟩

variable {S : Set V}

omit [DecidableEq V] in
/-- A renamed 4-simplex contains a renamed face exactly when the simplex contains the face. -/
theorem image_subset_image_iff_of_injOn (hg : Set.InjOn g S) {a b : Finset V} (ha : ↑a ⊆ S)
    (hb : ↑b ⊆ S) : a.image g ⊆ b.image g ↔ a ⊆ b := by
  refine ⟨fun h x hx => ?_, Finset.image_subset_image⟩
  obtain ⟨y, hy, e⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem g hx))
  rwa [← hg (hb hy) (ha hx) e]

omit [DecidableEq V] in
/-- Renaming is injective on the sets of vertices in the domain. -/
theorem image_injOn_of_injOn (hg : Set.InjOn g S) {a b : Finset V} (ha : ↑a ⊆ S) (hb : ↑b ⊆ S)
    (h : a.image g = b.image g) : a = b :=
  ((image_subset_image_iff_of_injOn hg ha hb).1 h.le).antisymm
    ((image_subset_image_iff_of_injOn hg hb ha).1 h.ge)

/-- Renamed 4-simplices satisfy the same conditions. -/
theorem IsGoodFacets.image (h : IsGoodFacets F) (hg : Set.InjOn g S) (hS : ∀ f ∈ F, ↑f ⊆ S) :
    IsGoodFacets (F.image (Finset.image g)) := by
  have hcard : ∀ {a : Finset V}, ↑a ⊆ S → (a.image g).card = a.card := fun ha =>
    Finset.card_image_of_injOn (hg.mono ha)
  have hpre : ∀ {e : Finset W} {f : Finset V}, f ∈ F → e ⊆ f.image g →
      ∃ r, r ⊆ f ∧ ↑r ⊆ S ∧ r.image g = e ∧ r.card = e.card := by
    intro e f hf he
    obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 he
    have hrS : ↑r ⊆ S := (Finset.coe_subset.2 hr).trans (hS f hf)
    exact ⟨r, hr, hrS, rfl, (hcard hrS).symm⟩
  have hfilter : ∀ {r : Finset V}, ↑r ⊆ S →
      (F.image (Finset.image g)).filter (r.image g ⊆ ·) =
        (F.filter (r ⊆ ·)).image (Finset.image g) := by
    intro r hr
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hx⟩
      exact ⟨f, ⟨hf, (image_subset_image_iff_of_injOn hg hr (hS f hf)).1 hx⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hx⟩, rfl⟩
      exact ⟨⟨f, hf, rfl⟩, Finset.image_subset_image hx⟩
  have hinj : ∀ {T : Finset (Finset V)}, (∀ t ∈ T, ↑t ⊆ S) →
      (T.image (Finset.image g)).card = T.card := fun hT =>
    Finset.card_image_of_injOn fun a ha b hb e => image_injOn_of_injOn hg (hT a ha) (hT b hb) e
  refine ⟨fun f hf => ?_, fun τ hτ f hf hτf => ?_, fun e he f hf g' hg' hef heg => ?_,
    fun e he f hf hef => ?_⟩
  · obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hf
    rw [hcard (hS f hf'), h.card_eq f hf']
  · obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨r, hr, hrS, rfl, hrc⟩ := hpre hf' hτf
    rw [hfilter hrS, hinj fun t ht => hS t (Finset.mem_filter.1 ht).1]
    exact h.tetrahedron r (hrc.trans hτ) f hf' hr
  · obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.1 hg'
    obtain ⟨r, hr, hrS, rfl, hrc⟩ := hpre hf' hef
    have hr₂ := (image_subset_image_iff_of_injOn hg hrS (hS f₂ hf₂)).1 heg
    refine (h.star_connected r (by rwa [hrc]) f hf' f₂ hf₂ hr hr₂).lift (Finset.image g) ?_
    rintro a b ⟨ha, hb, hra, hrb, hab⟩
    refine ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb,
      Finset.image_subset_image hra, Finset.image_subset_image hrb, ?_⟩
    rw [← Finset.image_inter_of_injOn _ _ (hg.mono (Set.union_subset (hS a ha) (hS b hb)))]
    exact (hcard ((Finset.coe_subset.2 Finset.inter_subset_left).trans (hS a ha))).trans hab
  · obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨r, hr, hrS, rfl, hrc⟩ := hpre hf' hef
    have hco : ∀ n, (cofacesOfCard (F.image (Finset.image g)) (r.image g) n).card =
        (cofacesOfCard F r n).card := by
      intro n
      have : cofacesOfCard (F.image (Finset.image g)) (r.image g) n =
          (cofacesOfCard F r n).image (Finset.image g) := by
        ext x
        simp only [cofacesOfCard, facesOfCard, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨-, ⟨a, ha, rfl⟩, hx, hn⟩, hrx⟩
          obtain ⟨y, hy, hyS, rfl, hyc⟩ := hpre ha hx
          exact ⟨y, ⟨⟨a, ha, hy, hyc.trans hn⟩,
            (image_subset_image_iff_of_injOn hg hrS hyS).1 hrx⟩, rfl⟩
        · rintro ⟨y, ⟨⟨a, ha, hy, hn⟩, hry⟩, rfl⟩
          exact ⟨⟨_, ⟨a, ha, rfl⟩, Finset.image_subset_image hy,
            (hcard ((Finset.coe_subset.2 hy).trans (hS a ha))).trans hn⟩,
            Finset.image_subset_image hry⟩
      rw [this, hinj]
      intro t ht
      simp only [cofacesOfCard, facesOfCard, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_powersetCard] at ht
      obtain ⟨⟨a, ha, hta, -⟩, -⟩ := ht
      exact (Finset.coe_subset.2 hta).trans (hS a ha)
    simp only [hco]
    exact h.euler r (hrc.trans he) f hf' hr

variable {Z : Type*} [DecidableEq Z] {A : Set (Finset V)} {m : ℕ}

/-- Renaming with growing carriers keeps the push-forwards along choices in the carriers. -/
theorem push_eq_push_image {c : (Fin (m + 1) → V) →₀ ℤ} (hc : IsCycle A c) {e : V → V}
    (he : Set.InjOn e (Stellar.verts A)) {car : V → Finset Z}
    (hcar : ∀ x ∈ Stellar.verts A, car x ⊆ car (e x)) {K : Set (Finset Z)}
    (hK : ∀ M ∈ K, M.card ≤ m + 1) (hc' : Carried car K (Finset.image e '' A)) {φ : V → Z}
    (hφ : ∀ x, φ x ∈ car x) : Stellar.push φ (Stellar.push e c) = Stellar.push φ c := by
  classical
  have hd := (bijOn_push_image (m := m) he).mapsTo hc
  let φ' : V → Z := fun y => if h : ∃ x ∈ Stellar.verts A, e x = y then φ h.choose else φ y
  have hφ' : ∀ y, φ' y ∈ car y := fun y => by
    simp only [φ']
    split_ifs with h
    · exact congrArg car h.choose_spec.2 ▸ hcar _ h.choose_spec.1 (hφ _)
    · exact hφ y
  rw [hd.push_eq_push hK hc' (fun x _ => hφ x) (fun x _ => hφ' x), push_push]
  refine push_congr fun s hs => funext fun i => ?_
  have hx : s i ∈ Stellar.verts A :=
    ⟨_, hc.image_mem s hs, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hex : ∃ x ∈ Stellar.verts A, e x = e (s i) := ⟨_, hx, rfl⟩
  simp only [φ', comp_apply, dif_pos hex]
  rw [he hex.choose_spec.1 hx hex.choose_spec.2]

omit [DecidableEq V] [DecidableEq W] in
/-- The value of a push-forward at a tuple with a single preimage in the support. -/
theorem push_apply_eq {n : ℕ} {φ : V → W} {d : (Fin n → V) →₀ ℤ} {t : Fin n → V}
    (h : ∀ t', φ ∘ t' = φ ∘ t → t' ≠ t → d t' = 0) : Stellar.push φ d (φ ∘ t) = d t := by
  classical
  rw [Stellar.push, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
    Finset.sum_eq_single t]
  · simp
  · intro t' ht' hne
    refine Finsupp.single_eq_of_ne fun e => ?_
    exact Finsupp.mem_support_iff.1 ht' (h t' e.symm hne)
  · intro ht
    simp [Finsupp.notMem_support_iff.1 ht]

variable {u v w : V}

/-- A cycle of the starred complex with values `±1` at every 4-simplex gives, when the new vertex
goes to an end, such values at every 4-simplex before starring. -/
theorem isUnit_push_update (hF : ∀ f ∈ F, f.card = 5) (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hw : ∀ f ∈ F, w ∉ f) {d : (Fin 5 → V) →₀ ℤ}
    (hd : IsCycle (complexOf (starFacets F u v w)) d)
    (h : ∀ g ∈ starFacets F u v w, ∃ t, Finset.univ.image t = g ∧ IsUnit (d t)) :
    ∀ f ∈ F, ∃ t, Finset.univ.image t = f ∧
      IsUnit (Stellar.push (update id w u) d t) := by
  classical
  set π := update id w u
  have hstar5 : ∀ g ∈ starFacets F u v w, g.card = 5 := by
    intro g hg
    simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hg
    rcases hg with (⟨hg, -⟩ | ⟨f, ⟨hf, hsub⟩, rfl⟩) | ⟨f, ⟨hf, hsub⟩, rfl⟩
    · exact hF g hg
    all_goals rw [Finset.card_insert_of_notMem fun hm => hw f hf (Finset.mem_of_mem_erase hm)]
    · rw [Finset.card_erase_of_mem (hsub (Finset.mem_insert_self u _)), hF f hf]
    · rw [Finset.card_erase_of_mem (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))),
        hF f hf]
  have hmem : ∀ t', d t' ≠ 0 → Injective t' ∧ Finset.univ.image t' ∈ starFacets F u v w := by
    intro t' ht'
    have hs := Finsupp.mem_support_iff.2 ht'
    have hi := hd.injective_of_mem_support hs
    obtain he | ⟨g, hg, hsub⟩ := hd.image_mem t' hs
    · exact absurd he (Finset.univ_nonempty.image t').ne_empty
    · refine ⟨hi, ?_⟩
      rwa [Finset.eq_of_subset_of_card_le hsub (by
        rw [hstar5 g hg, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin])]
  intro f hf
  by_cases hsub : {u, v} ⊆ f
  · have huf : u ∈ f := hsub (Finset.mem_insert_self u _)
    set g := insert w (f.erase u)
    have hg : g ∈ starFacets F u v w := by
      simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      exact Or.inl (Or.inr ⟨f, ⟨hf, hsub⟩, rfl⟩)
    obtain ⟨t, ht, htu⟩ := h g hg
    have himg : Finset.univ.image (π ∘ t) = f := by
      rw [← Finset.image_image, ht, Finset.image_insert, show π w = u from update_self ..,
        Finset.image_congr (g := id) fun x (hx : x ∈ f.erase u) => update_of_ne
          (fun e : x = w => hw f hf (e ▸ Finset.mem_of_mem_erase hx)) _ _,
        Finset.image_id, Finset.insert_erase huf]
    refine ⟨π ∘ t, himg, ?_⟩
    rw [push_apply_eq fun t' he hne => ?_]
    · exact htu
    by_contra ht'
    obtain ⟨hi', hg'⟩ := hmem t' ht'
    obtain ⟨hi, -⟩ := hmem t htu.ne_zero
    -- where `t'` differs from `t` it has `u` for `w`, and then it contains both ends
    have hmem_g : ∀ i, t i = w ∨ t i ∈ f.erase u := fun i =>
      Finset.mem_insert.1 (show t i ∈ g from ht ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
    refine hne (funext fun i => ?_)
    have hei : π (t' i) = π (t i) := congrFun he i
    rcases hmem_g i with hti | hti
    · have : t' i = w ∨ t' i = u := by
        rw [hti, show π w = u from update_self ..] at hei
        rcases eq_or_ne (t' i) w with e | e
        · exact Or.inl e
        · exact Or.inr (by rwa [show π (t' i) = t' i from update_of_ne e _ _] at hei)
      refine (this.resolve_right fun hu => ?_).trans hti.symm
      -- then `t'` lists `f`
      have hsub' : Finset.univ.image t' = f := by
        rw [← himg, ← he, ← Finset.image_image]
        conv_lhs => rw [← Finset.image_id (s := Finset.univ.image t')]
        refine Finset.image_congr fun x hx => (update_of_ne ?_ _ _).symm
        rintro rfl
        obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hx
        have hli : t l = x ∨ t l = u := by
          have h2 : π (t l) = π (t' l) := (congrFun he l).symm
          rw [hl, show π x = u from update_self ..] at h2
          rcases eq_or_ne (t l) x with e | e
          · exact Or.inl e
          · exact Or.inr (by rwa [show π (t l) = t l from update_of_ne e _ _] at h2)
        rcases hli with e | e
        · obtain rfl : l = i := hi (e.trans hti.symm)
          exact hwu (hl.symm.trans hu)
        · rcases hmem_g l with e' | e'
          · exact hwu (e'.symm.trans e)
          · exact Finset.notMem_erase u f (e ▸ e')
      rw [hsub'] at hg'
      simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hg'
      rcases hg' with (⟨-, hn⟩ | ⟨f₀, -, e⟩) | ⟨f₀, -, e⟩
      · exact hn hsub
      all_goals exact hw f hf (e ▸ Finset.mem_insert_self w _)
    · have htw : t i ≠ w := fun e => hw f hf (e ▸ Finset.mem_of_mem_erase hti)
      rw [show π (t i) = t i from update_of_ne htw _ _] at hei
      rcases eq_or_ne (t' i) w with e | e
      · rw [e, show π w = u from update_self ..] at hei
        exact absurd (hei ▸ hti) (Finset.notMem_erase u f)
      · rwa [show π (t' i) = t' i from update_of_ne e _ _] at hei
  · have hfs : f ∈ starFacets F u v w := by
      simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      exact Or.inl (Or.inl ⟨hf, hsub⟩)
    obtain ⟨t, ht, htu⟩ := h f hfs
    have htw : ∀ i, t i ≠ w := fun i e =>
      hw f hf (ht ▸ e ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
    have hπt : π ∘ t = t := funext fun i => update_of_ne (htw i) _ _
    refine ⟨t, ht, ?_⟩
    rw [← hπt, push_apply_eq fun t' he hne => ?_]
    · exact htu
    by_contra ht'
    obtain ⟨hi', hg'⟩ := hmem t' ht'
    rw [hπt] at he
    obtain ⟨i, hi⟩ : ∃ i, t' i = w := by
      by_contra hn
      push Not at hn
      exact hne (funext fun i => (update_of_ne (hn i) _ _).symm.trans (congrFun he i))
    have hu : u ∈ f := by
      have h2 := congrFun he i
      rw [comp_apply, hi, show π w = u from update_self ..] at h2
      exact ht ▸ h2.symm ▸ Finset.mem_image_of_mem t (Finset.mem_univ i)
    have hnu : u ∉ Finset.univ.image t' := by
      intro hm
      obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hm
      have h1 := congrFun he l
      have h2 := congrFun he i
      rw [comp_apply, hl, show π u = u from update_of_ne hwu.symm _ _] at h1
      rw [comp_apply, hi, show π w = u from update_self ..] at h2
      obtain rfl : l = i := (hmem t htu.ne_zero).1 (h1.symm.trans h2)
      exact hwu (hi.symm.trans hl)
    -- a starred simplex at `w` without `u` has `v`
    have hv : v ∈ Finset.univ.image t' := by
      simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hg'
      rcases hg' with (⟨hm, -⟩ | ⟨f₀, ⟨-, hs⟩, e⟩) | ⟨f₀, ⟨-, hs⟩, e⟩
      · exact absurd (hi ▸ Finset.mem_image_of_mem t' (Finset.mem_univ i)) (hw _ hm)
      · exact e ▸ Finset.mem_insert_of_mem (Finset.mem_erase.2
          ⟨huv.symm, hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩)
      · exact absurd (e ▸ Finset.mem_insert_of_mem (Finset.mem_erase.2
          ⟨huv, hs (Finset.mem_insert_self u _)⟩)) hnu
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hv
    have h1 := congrFun he l
    rw [comp_apply, hl, show π v = v from update_of_ne hwv.symm _ _] at h1
    exact hsub (Finset.insert_subset hu
      (Finset.singleton_subset_iff.2
        (ht ▸ h1.symm ▸ Finset.mem_image_of_mem t (Finset.mem_univ l))))

end Canon.Pachner
