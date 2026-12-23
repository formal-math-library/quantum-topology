/-
Decorated duals of complexes made of parts.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.DualSplit

/-!
# Decorated duals of complexes made of parts

A complex covered by increasing images of two others, with their signs, has as decorated dual the
union of theirs, the barycentres renumbered along the maps of vertices.

* `DefectTQFT.OrbifoldLabels.dualComplex_eq_map`: one part, all of the complex.
* `DefectTQFT.OrbifoldLabels.dualComplex_eq_union`: two parts.
* `DefectTQFT.OrbifoldLabels.exists_image_partBarycentre_eq`: a chain inside the image of a
  complex is the image of one of it.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

variable {N N' N'' : ℕ}

/-- The number, after a map of vertices, of the barycentre with a given number. -/
def partBarycentre (g : Fin N → Fin N') (v : ℕ) : ℕ :=
  barycentreNumber ((vertexSetOf N v).image g)

/-- A set is the one that its number stands for. -/
theorem vertexSetOf_barycentreNumber (t : Finset (Fin N)) :
    vertexSetOf N (barycentreNumber t) = t := by
  refine natFace_injective N ?_
  rw [natFace_vertexSetOf fun i hi => ?_, equivBitIndices_barycentreNumber]
  rw [equivBitIndices_barycentreNumber] at hi
  obtain ⟨j, -, rfl⟩ := mem_image.1 hi
  exact j.isLt

/-- The renumbering at the number of a set. -/
theorem partBarycentre_barycentreNumber (g : Fin N → Fin N') (t : Finset (Fin N)) :
    partBarycentre g (barycentreNumber t) = barycentreNumber (t.image g) := by
  rw [partBarycentre, vertexSetOf_barycentreNumber]

/-- The renumberings compose. -/
theorem partBarycentre_comp (g : Fin N' → Fin N'') (f : Fin N → Fin N') (v : ℕ) :
    partBarycentre g (partBarycentre f v) = partBarycentre (g ∘ f) v := by
  simp only [partBarycentre, vertexSetOf_barycentreNumber, image_image]

/-- A map of vertices as a map of numbers. -/
def natMap (g : Fin N → Fin N') (x : ℕ) : ℕ :=
  if h : x < N then (g ⟨x, h⟩ : ℕ) else x

theorem natMap_val (g : Fin N → Fin N') (v : Fin N) : natMap g v = g v :=
  dif_pos v.isLt

/-- The members below `N` of a list of numbers, as vertices. -/
def finListing (N : ℕ) (l : List ℕ) : List (Fin N) :=
  l.filterMap fun x => if h : x < N then some ⟨x, h⟩ else none

theorem finListing_map_val (l : List (Fin N)) : finListing N (l.map Fin.val) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [finListing, List.map_cons] at ih ⊢
    rw [List.filterMap_cons, dif_pos a.isLt]
    exact congrArg (a :: ·) ih

/-- An increasing map of vertices keeps the inversions of a listing. -/
theorem inversions_map_of_strictMono {V W : Type*} [LinearOrder V] [LinearOrder W] {f : V → W}
    (hf : StrictMono f) : ∀ l : List V, inversions (l.map f) = inversions l
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, inversions, inversions, inversions_map_of_strictMono hf l, List.countP_map]
    congr 1
    exact List.countP_congr fun b _ => by simp [hf.lt_iff_lt]

/-- The image in `ℕ` of a complex on `Fin N` is a finite complex. -/
theorem isFiniteComplex_natFaces (K : PreAbstractSimplicialComplex (Fin N)) :
    IsFiniteComplex (natFaces K) :=
  (isFiniteComplex_augment (Set.toFinite _)).rename _

/-- A vertex of the dual stands for a face. -/
theorem mem_faces_of_mem_vertices_dualComplex {n c : ℕ} {D : DefectData.{u} n}
    {A : OrbifoldLabels D} {K : PreAbstractSimplicialComplex (Fin N)}
    {σ : Finset (Fin N) → ℤˣ} {v : ℕ} (hv : v ∈ (A.dualComplex c K σ).vertices) :
    vertexSetOf N v ∈ K.faces ∧ barycentreNumber (vertexSetOf N v) = v ∧
      (vertexSetOf N v).card + c ≤ n + 1 := by
  change (A.dualLabel c K σ {v}).isSome at hv
  rw [OrbifoldLabels.dualLabel] at hv
  split_ifs at hv with h
  · exact ⟨h.1.2.2.1 _ (mem_image_of_mem _ (mem_singleton_self v)),
      h.1.1 v (mem_singleton_self v), h.2 _ (mem_image_of_mem _ (mem_singleton_self v))⟩
  · simp at hv

namespace OrbifoldLabels

variable {n c : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)
  {K : PreAbstractSimplicialComplex (Fin N')} {σ : Finset (Fin N') → ℤˣ}

/-- The dual of the image of a part is the dual of the part, renumbered. -/
theorem natDual_part {K₁ : PreAbstractSimplicialComplex (Fin N)} {σ₁ : Finset (Fin N) → ℤˣ}
    {g : Fin N → Fin N'} (hg : StrictMono g) (hc : c ≤ n)
    (hσ : ∀ t ∈ K₁.faces, t.card + c = n + 1 → σ (t.image g) = σ₁ t) :
    Set.InjOn (partBarycentre g) (A.dualComplex c K₁ σ₁).vertices ∧
      A.natDual c (Pachner.rename (natMap g) (natFaces K₁))
          ((isFiniteComplex_natFaces K₁).rename _) (fun l => listingSign σ (finListing N' l)) =
        (A.dualComplex c K₁ σ₁).map (partBarycentre g) := by
  classical
  set o : List ℕ → ℤˣ := fun l => listingSign σ (finListing N' l)
  have hval : ∀ {t : Finset ℕ}, t ∈ natFaces K₁ → ∀ x ∈ t, ∃ v : Fin N, (v : ℕ) = x :=
    fun ⟨s, _, e⟩ x hx => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 (e.symm.le hx)
      exact ⟨v, rfl⟩
  have hlt : ∀ x ∈ Pachner.vertexSet (natFaces K₁), x < N := fun x hx => by
    obtain ⟨v, rfl⟩ := hval hx x (mem_singleton_self x)
    exact v.isLt
  have hstrict : ∀ {U : Set ℕ}, (∀ x ∈ U, x < N) → StrictMonoOn (natMap g) U :=
    fun hU a ha b hb hab => by
      simp only [natMap, dif_pos (hU a ha), dif_pos (hU b hb)]
      exact hg (show (⟨a, hU a ha⟩ : Fin N) < ⟨b, hU b hb⟩ from hab)
  have hdual : A.dualComplex c K₁ σ₁ =
      A.natDual c (natFaces K₁) (isFiniteComplex_natFaces K₁) fun l => o (l.map (natMap g)) := by
    rw [A.dualComplex_eq_natDual K₁ σ₁ (isFiniteComplex_natFaces K₁)
      (fun l => listingSign σ₁ (finListing N l)) fun l => by rw [finListing_map_val]]
    refine natDual_congr A (isFiniteComplex_natFaces K₁) fun l hnd hl hlen => ?_
    obtain ⟨l, rfl⟩ : ∃ l₁ : List (Fin N), l₁.map Fin.val = l := by
      refine ⟨finListing N l, ?_⟩
      have hall : ∀ x ∈ l, x < N := fun x hx => by
        obtain ⟨v, rfl⟩ := hval hl x (List.mem_toFinset.2 hx)
        exact v.isLt
      clear hl hlen hnd
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [finListing, List.filterMap_cons, dif_pos (hall a (List.mem_cons_self ..))]
        exact congrArg (a :: ·) (ih fun x hx => hall x (List.mem_cons_of_mem a hx))
    have hmap : ((l.map Fin.val).map (natMap g)) = (l.map g).map Fin.val := by
      simp only [List.map_map, Function.comp_def, natMap_val]
    have hset : (l.map g).toFinset = l.toFinset.image g := by ext; simp
    have hface : l.toFinset = ∅ ∨ l.toFinset ∈ K₁.faces := by
      obtain ⟨s, hs, e⟩ := hl
      rcases Pachner.mem_augment.1 hs with h | h
      · subst h
        exact Or.inl (List.toFinset_eq_empty_iff _ |>.2 (List.map_eq_nil_iff.1
          ((List.toFinset_eq_empty_iff _).1 (e.symm.trans (image_empty _)))))
      · refine Or.inr ?_
        have : l.toFinset = s := natFace_injective N (by
          rw [natFace, natFace, show s.image Fin.val = _ from e]
          ext
          simp)
        rwa [this]
    simp only [o, hmap, finListing_map_val, listingSign, hset,
      inversions_map_of_strictMono hg]
    rcases hface with h | h
    · rw [(List.toFinset_eq_empty_iff l).1 h] at hlen
      simp only [List.map_nil, List.length_nil] at hlen
      omega
    · rw [hσ _ h (by
        rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ hnd)]
        simpa using hlen)]
  have hcongr : Set.EqOn (barycentreMap (natMap g)) (partBarycentre g)
      (A.dualComplex c K₁ σ₁).vertices := fun v hv => by
    obtain ⟨-, hv', -⟩ := mem_faces_of_mem_vertices_dualComplex hv
    rw [← hv', partBarycentre_barycentreNumber]
    apply Finset.equivBitIndices.injective
    rw [equivBitIndices_barycentreMap, equivBitIndices_barycentreNumber,
      equivBitIndices_barycentreNumber, natFace, natFace, image_image, image_image]
    exact image_congr fun x _ => natMap_val g x
  obtain ⟨hinj, heq⟩ := natDual_rename A (isFiniteComplex_natFaces K₁) (hstrict hlt).injOn
    (fun t ht => hstrict fun x hx => by
      obtain ⟨v, rfl⟩ := hval ht x hx
      exact v.isLt) (o := fun l => o (l.map (natMap g))) (o' := o) fun _ _ => rfl
  rw [← hdual] at hinj heq
  exact ⟨hinj.congr hcongr, heq.trans (StratifiedComplex.map_congr hcongr hinj)⟩

/-- The dual of a complex is that of its image in `ℕ`, with the signs read there. -/
theorem dualComplex_eq_natDual_finListing :
    A.dualComplex c K σ = A.natDual c (natFaces K) (isFiniteComplex_natFaces K)
      fun l => listingSign σ (finListing N' l) :=
  A.dualComplex_eq_natDual K σ _ _ fun l => by rw [finListing_map_val]

/-- The image in `ℕ` of a complex made of the image of a part. -/
theorem rename_natMap_natFaces (K₁ : PreAbstractSimplicialComplex (Fin N)) (g : Fin N → Fin N') :
    Pachner.rename (natMap g) (natFaces K₁) =
      insert ∅ ((fun t : Finset (Fin N) => natFace (t.image g)) '' K₁.faces) := by
  have h : ∀ t : Finset (Fin N), (natFace t).image (natMap g) = natFace (t.image g) := fun t => by
    simp only [natFace, image_image]
    exact image_congr fun v _ => natMap_val g v
  simp only [natFaces, Pachner.rename, Pachner.augment, Set.image_insert_eq, Set.image_image,
    image_empty]
  exact congrArg _ (Set.image_congr fun t _ => h t)

/-- The image in `ℕ` of a complex. -/
theorem natFaces_eq (K : PreAbstractSimplicialComplex (Fin N')) :
    natFaces K = insert ∅ (natFace '' K.faces) := by
  simp only [natFaces, Pachner.rename, Pachner.augment, Set.image_insert_eq, image_empty]
  rfl

/-- A complex that is the increasing image of another, with its signs, has as dual the dual of
that, renumbered. -/
theorem dualComplex_eq_map {K₁ : PreAbstractSimplicialComplex (Fin N)}
    {σ₁ : Finset (Fin N) → ℤˣ} {g : Fin N → Fin N'} (hg : StrictMono g) (hc : c ≤ n)
    (h₁ : ∀ t ∈ K₁.faces, t.image g ∈ K.faces)
    (hcov : ∀ s ∈ K.faces, ∃ t ∈ K₁.faces, t.image g = s)
    (hσ : ∀ t ∈ K₁.faces, t.card + c = n + 1 → σ (t.image g) = σ₁ t) :
    Set.InjOn (partBarycentre g) (A.dualComplex c K₁ σ₁).vertices ∧
      A.dualComplex c K σ = (A.dualComplex c K₁ σ₁).map (partBarycentre g) := by
  obtain ⟨hinj, h⟩ := natDual_part A (σ := σ) hg hc hσ
  refine ⟨hinj, ?_⟩
  rw [← h, dualComplex_eq_natDual_finListing A]
  congr 1
  rw [rename_natMap_natFaces, natFaces_eq]
  refine congrArg _ (Set.ext fun s => ⟨?_, ?_⟩)
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hcov t ht
    exact ⟨r, hr, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, h₁ t ht, rfl⟩

/-- **A complex covered by increasing images of two others, with their signs, has as dual the
union of theirs, renumbered.** -/
theorem dualComplex_eq_union {N₂ : ℕ} {K₁ : PreAbstractSimplicialComplex (Fin N)}
    {σ₁ : Finset (Fin N) → ℤˣ} {g₁ : Fin N → Fin N'}
    {K₂ : PreAbstractSimplicialComplex (Fin N₂)} {σ₂ : Finset (Fin N₂) → ℤˣ}
    {g₂ : Fin N₂ → Fin N'} (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) (hc : c ≤ n)
    (h₁ : ∀ t ∈ K₁.faces, t.image g₁ ∈ K.faces) (h₂ : ∀ t ∈ K₂.faces, t.image g₂ ∈ K.faces)
    (hcov : ∀ s ∈ K.faces, (∃ t ∈ K₁.faces, t.image g₁ = s) ∨ ∃ t ∈ K₂.faces, t.image g₂ = s)
    (hσ₁ : ∀ t ∈ K₁.faces, t.card + c = n + 1 → σ (t.image g₁) = σ₁ t)
    (hσ₂ : ∀ t ∈ K₂.faces, t.card + c = n + 1 → σ (t.image g₂) = σ₂ t) :
    Set.InjOn (partBarycentre g₁) (A.dualComplex c K₁ σ₁).vertices ∧
    Set.InjOn (partBarycentre g₂) (A.dualComplex c K₂ σ₂).vertices ∧
      A.dualComplex c K σ = ((A.dualComplex c K₁ σ₁).map (partBarycentre g₁)).union
        ((A.dualComplex c K₂ σ₂).map (partBarycentre g₂)) := by
  obtain ⟨hinj₁, e₁⟩ := natDual_part A (σ := σ) hg₁ hc hσ₁
  obtain ⟨hinj₂, e₂⟩ := natDual_part A (σ := σ) hg₂ hc hσ₂
  refine ⟨hinj₁, hinj₂, ?_⟩
  rw [← e₁, ← e₂, dualComplex_eq_natDual_finListing A]
  refine natDual_union A _ _ _ ?_
  rw [rename_natMap_natFaces, rename_natMap_natFaces, natFaces_eq, Set.insert_union,
    Set.union_insert, Set.insert_idem]
  refine congrArg _ (Set.ext fun s => ⟨?_, ?_⟩)
  · rintro ⟨t, ht, rfl⟩
    rcases hcov t ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨_, h₁ t ht, rfl⟩
    · exact ⟨_, h₂ t ht, rfl⟩

/-- A chain of faces that are images of simplices of dimension at most `n - c'` of another complex
is the image of a simplex of the dual of that. -/
theorem exists_image_partBarycentre_eq {c' : ℕ} {u : Finset ℕ}
    (hu : u ∈ (A.dualComplex c' K σ).faces) {K₀ : PreAbstractSimplicialComplex (Fin N)}
    (σ₀ : Finset (Fin N) → ℤˣ) {ι : Fin N → Fin N'} (hι : Function.Injective ι)
    (h : ∀ x ∈ u, ∃ t ∈ K₀.faces, t.card + c ≤ n + 1 ∧ t.image ι = vertexSetOf N' x) :
    ∃ q ∈ (A.dualComplex c K₀ σ₀).faces, q.image (partBarycentre ι) = u := by
  classical
  have hu' : IsNumberedChain K u := by
    change (A.dualLabel c' K σ u).isSome at hu
    rw [dualLabel] at hu
    split_ifs at hu with hu'
    · exact hu'.1
    · simp at hu
  obtain ⟨hnum, hne, -, hch⟩ := hu'
  choose! t ht hcard hti using h
  refine ⟨u.image fun x => barycentreNumber (t x), ?_, ?_⟩
  · change (A.dualLabel c K₀ σ₀ _).isSome
    have hch₀ : chainOf N (u.image fun x => barycentreNumber (t x)) = u.image t := by
      rw [chainOf, image_image]
      exact image_congr fun x _ => vertexSetOf_barycentreNumber (t x)
    rw [dualLabel, if_pos]
    · rfl
    refine ⟨⟨fun y hy => ?_, ?_⟩, ?_⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hy
      rw [vertexSetOf_barycentreNumber]
    · rw [hch₀]
      refine ⟨(image_nonempty.1 hne).image t, fun s hs => ?_, fun a ha b hb hab => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
        exact ht x hx
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 ha)
        obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hb)
        refine (hch (mem_coe.2 (mem_image_of_mem _ hx)) (mem_coe.2 (mem_image_of_mem _ hy))
          fun e => hab (image_injective hι ((hti x hx).trans (e.trans (hti y hy).symm)))).imp
          ?_ ?_ <;> rw [← hti x hx, ← hti y hy] <;> exact (image_subset_image_iff hι).1
    · rw [hch₀]
      intro s hs
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
      exact hcard x hx
  · rw [image_image]
    refine (image_congr fun x hx => ?_).trans image_id
    rw [Function.comp_apply, partBarycentre_barycentreNumber, hti x hx]
    exact hnum x hx

end OrbifoldLabels

end DefectTQFT

end
