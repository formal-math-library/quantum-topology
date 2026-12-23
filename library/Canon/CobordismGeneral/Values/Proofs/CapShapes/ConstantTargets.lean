import Canon.CobordismLow.DimensionTwo.Proofs.Universal.BoxRestriction
import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable

/-!
# Collapsing faces into a constant target

A fibrant target whose levels at one label do not depend on the index does not see a pair of a
face and the face without one of its vertices.  So restriction of maps is a weak equivalence
between two sets of faces of an index as soon as the labelled faces added come in such pairs, for
one vertex.

## Main definitions

* `CobordismGeneral.Values.addVertex`, `removeVertex`: a face with a vertex, and without it.

## Main results

* `CobordismGeneral.Values.isLocal_part_of_unlabelled`: faces without labels are local to add.
* `CobordismGeneral.Values.isWeakEquivalence_precomp_collapse`: the collapse.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.Local (Face topFace part part_mono pullFaces embFace faceMap faceVertices
  faceIndex vertexIndex noLabels IsLocal IsTarget)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {N r : ℕ} {k : Fin N → SimplexCategory}

/-- Adding faces all of which have no label, or at least two, is local. -/
theorem isLocal_part_of_unlabelled {s t : LowerSet (Face r k)} (hle : s ≤ t)
    (h : ∀ G ∈ t, G ∉ s → (∀ i, (G.1 i).Nonempty) → G.2.card ≠ 1) :
    IsLocal (Local.Sub.homOfLE (part_mono hle)) :=
  Local.isLocal_part_of_boundary hle fun G hG hGs hne ↦ Local.isLocal_boundary (h G hG hGs hne) _

/-- A face with the vertex `x` of the direction `i`. -/
def addVertex (i : Fin N) (x : Fin ((k i).len + 1)) (G : Face r k) : Face r k :=
  (Function.update G.1 i (insert x (G.1 i)), G.2)

/-- A face without the vertex `x` of the direction `i`. -/
def removeVertex (i : Fin N) (x : Fin ((k i).len + 1)) (G : Face r k) : Face r k :=
  (Function.update G.1 i ((G.1 i).erase x), G.2)

variable {i : Fin N} {x : Fin ((k i).len + 1)} {G H : Face r k}

/-- A face lies below the face with a vertex added. -/
theorem le_addVertex (i : Fin N) (x : Fin ((k i).len + 1)) (G : Face r k) :
    G ≤ addVertex i x G := by
  refine Prod.le_def.2 ⟨fun j ↦ ?_, le_rfl⟩
  rcases eq_or_ne j i with rfl | hj
  · simp [addVertex]
  · simp [addVertex, hj]

/-- The face without a vertex lies below the face. -/
theorem removeVertex_le (i : Fin N) (x : Fin ((k i).len + 1)) (G : Face r k) :
    removeVertex i x G ≤ G := by
  refine Prod.le_def.2 ⟨fun j ↦ ?_, le_rfl⟩
  rcases eq_or_ne j i with rfl | hj
  · simp [removeVertex, Finset.erase_subset]
  · simp [removeVertex, hj]

/-- Adding a vertex does nothing to a face which has it. -/
theorem addVertex_of_mem (h : x ∈ G.1 i) : addVertex i x G = G := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  rcases eq_or_ne j i with rfl | hj
  · simp [addVertex, h]
  · simp [addVertex, hj]

/-- A face has the vertex added. -/
theorem mem_addVertex (i : Fin N) (x : Fin ((k i).len + 1)) (G : Face r k) :
    x ∈ (addVertex i x G).1 i := by
  simp [addVertex]

/-- The vertex removed is missing. -/
theorem notMem_removeVertex (i : Fin N) (x : Fin ((k i).len + 1)) (G : Face r k) :
    x ∉ (removeVertex i x G).1 i := by
  simp [removeVertex]

/-- Removing the vertex undoes adding it. -/
theorem removeVertex_addVertex : removeVertex i x (addVertex i x G) = removeVertex i x G := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  rcases eq_or_ne j i with rfl | hj
  · simp [removeVertex, addVertex, Finset.erase_insert_eq_erase]
  · simp [removeVertex, addVertex, hj]

/-- Adding the vertex undoes removing it. -/
theorem addVertex_removeVertex : addVertex i x (removeVertex i x G) = addVertex i x G := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  rcases eq_or_ne j i with rfl | hj
  · ext y
    simp only [removeVertex, addVertex, Function.update_self, Finset.mem_insert, Finset.mem_erase]
    tauto
  · simp [removeVertex, addVertex, hj]

/-- Adding a vertex keeps the order. -/
theorem addVertex_mono (h : G ≤ H) : addVertex i x G ≤ addVertex i x H := by
  refine Prod.le_def.2 ⟨fun j ↦ ?_, h.2⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa [addVertex] using Finset.insert_subset_insert x (h.1 _)
  · simpa [addVertex, hj] using h.1 j

/-- Above the face without a vertex and below the face lie these two faces only. -/
theorem eq_or_eq_of_removeVertex_le (h : removeVertex i x G ≤ H) (h' : H ≤ G) :
    H = G ∨ H = removeVertex i x G := by
  by_cases hx : x ∈ H.1 i
  · refine Or.inl (le_antisymm h' ?_)
    calc G ≤ addVertex i x G := le_addVertex _ _ _
      _ = addVertex i x (removeVertex i x G) := addVertex_removeVertex.symm
      _ ≤ addVertex i x H := addVertex_mono h
      _ = H := addVertex_of_mem hx
  · refine Or.inr (le_antisymm ?_ h)
    refine Prod.le_def.2 ⟨fun j ↦ ?_, h'.2⟩
    rcases eq_or_ne j i with rfl | hj
    · simp only [removeVertex, Function.update_self]
      intro y hy
      exact Finset.mem_erase.2 ⟨fun e ↦ hx (by subst e; exact hy), h'.1 _ hy⟩
    · simpa [removeVertex, hj] using h'.1 j

/-- The face of everything without one vertex, and what is above it, left out. -/
def horn (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) (x : Fin ((k i).len + 1)) :
    LowerSet (Face r k) where
  carrier := {G | ¬removeVertex i x (topFace r k) ≤ G}
  lower' _ _ hle h h' := h (h'.trans hle)

/-! ### Constant targets -/

variable {Z : Local.Diagram N}

/-- The attaching step: if restriction to what the new box already meets is a weak equivalence,
so is restriction from the larger part to the smaller. -/
theorem isWeakEquivalence_precomp_part_attach (hZ : Canon.IsInjectivelyFibrant Z) {p : ℕ}
    {q : Fin N → SimplexCategory} (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1))
    (l : Fin p ↪ Fin r) {s t : LowerSet (Face r k)} (hle : s ≤ t)
    (htop : embFace v l (topFace p q) ∈ t)
    (hcover : ∀ G ∈ t, G ∈ s ∨ G ≤ embFace v l (topFace p q))
    (h : Canon.IsWeakEquivalence (mapSpace.precomp (part (pullFaces v l s)).ι Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE (part_mono hle)) Z) := by
  have hmem : ∀ {d : Local.Index N} {m : SimplexCategoryᵒᵖ}
      (z : ((Local.corep (Local.Index.mk p q)).obj d).obj m),
      (part t).Mem (((faceMap v l).app d).app m z) := fun {d _} z ↦
    (congrArg (· ∈ t) (Local.face_faceHom_comp (d := d) v l z)).mpr
      (t.lower (Local.embFace_mono v l (Local.le_topFace _)) htop)
  have sq := Local.Sub.isPushout_attach (faceMap v l) (part_mono hle) hmem
    (fun {d _} z hz ↦ (hcover _ hz).imp id fun hG ↦
      Local.exists_faceHom_comp (d := d) v l hG)
    (fun {d _} y y' _ _ e ↦ Local.faceHom_comp_injective (d := d) v l e)
  rw [← Local.preimage_part] at h
  let a := Local.Sub.lift ((Local.Sub.preimage (faceMap v l) (part s)).ι ≫ faceMap v l) (part s)
    fun z ↦ z.2
  have : Mono a := by
    have : ∀ d, Mono (a.app d) := fun d ↦
      have : ∀ m, Mono ((a.app d).app m) := fun m ↦ (mono_iff_injective _).2 fun y y' e ↦
        Subtype.ext (Local.faceHom_comp_injective (d := d) v l (congrArg Subtype.val e :))
      NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have := Canon.mapSpace.kanComplex hZ (X := Local.corep (Local.Index.mk p q))
  have := Canon.mapSpace.kanComplex hZ
    (X := (Local.Sub.preimage (faceMap v l) (part s)).toDiagram)
  have := Canon.mapSpace.fibration_precomp a hZ
  exact h.of_isPullback (Canon.mapSpace.isPullback_precomp sq Z)

/-- In a constant target an inert map keeping the label is a weak equivalence. -/
theorem isWeakEquivalence_precomp_faceMap
    (hconst : ∀ {k k' : Fin N → SimplexCategory} (g : k' ⟶ k),
      Canon.IsWeakEquivalence (Z.map (vertexIndex 1 g)))
    {q : Fin N → SimplexCategory} (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (faceMap v (Function.Embedding.refl (Fin 1))) Z) := by
  let g : q ⟶ k := fun i ↦ SimplexCategory.Hom.mk (v i).toOrderHom
  rw [faceMap, Local.faceHom_refl v g fun _ _ ↦ rfl]
  let ev (d : Local.Index N) : mapSpace (Local.corep d) Z ≅ Z.obj d :=
    Canon.mapSpace.evalCorep d Z
  have e : mapSpace.precomp (Local.corepMap (vertexIndex 1 g)) Z ≫ (ev (Local.Index.mk 1 q)).hom =
      (ev (Local.Index.mk 1 k)).hom ≫ Z.map (vertexIndex 1 g) :=
    Canon.mapSpace.precomp_corepMap _ Z
  have h := (Canon.IsWeakEquivalence.of_isIso (ev (Local.Index.mk 1 k)).hom).comp (hconst g)
  rw [← e] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso (ev (Local.Index.mk 1 q)).hom)).1 h

variable (hZ : Canon.IsInjectivelyFibrant Z) (hT : IsTarget (Functor.curry.obj Z))
  (hconst : ∀ {k k' : Fin N → SimplexCategory} (g : k' ⟶ k),
    Canon.IsWeakEquivalence (Z.map (vertexIndex 1 g)))

include hZ in
/-- Adding a pair, given that its horn is not seen. -/
theorem isWeakEquivalence_precomp_pair {k : Fin N → SimplexCategory} {i : Fin N}
    {x : Fin ((k i).len + 1)} {G : Face 1 k} (hne : ∀ j, (G.1 j).Nonempty)
    (hlab : G.2 = Finset.univ) (hxG : x ∈ G.1 i) (hsingle : G.1 i ≠ {x})
    {t' t : LowerSet (Face 1 k)} (hGt : G ∈ t)
    (hmem : ∀ F, F ∈ t' ↔ F ∈ t ∧ F ≠ G ∧ F ≠ removeVertex i x G) (hle : t' ≤ t)
    (hhorn : 2 ≤ (G.1 i).card →
      ∀ y, Canon.IsWeakEquivalence (mapSpace.precomp (part (horn 1 (faceIndex G) i y)).ι Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE (part_mono hle)) Z) := by
  classical
  have htop : embFace (faceVertices G hne) (Function.Embedding.refl (Fin 1))
      (topFace 1 (faceIndex G)) = G := by
    refine Prod.ext (funext fun _ ↦ Finset.map_orderEmbOfFin_univ _ _) ?_
    rw [hlab]
    exact Finset.map_refl
  refine isWeakEquivalence_precomp_part_attach hZ (faceVertices G hne)
    (Function.Embedding.refl (Fin 1)) hle (htop.symm ▸ hGt) (fun F hF ↦ ?_) ?_
  · rw [htop]
    by_cases hF' : F = G ∨ F = removeVertex i x G
    · rcases hF' with rfl | rfl
      exacts [Or.inr le_rfl, Or.inr (removeVertex_le i x G)]
    · exact Or.inl ((hmem F).2 ⟨hF, fun e ↦ hF' (Or.inl e), fun e ↦ hF' (Or.inr e)⟩)
  obtain ⟨y, -, hy⟩ : ∃ y ∈ (Finset.univ : Finset (Fin ((faceIndex G i).len + 1))),
      faceVertices G hne i y = x := by
    have h := hxG
    rw [← congrFun (congrArg Prod.fst htop) i] at h
    exact Finset.mem_map.1 h
  have hmap : ∀ j, (Finset.univ : Finset (Fin ((faceIndex G j).len + 1))).map
      (faceVertices G hne j).toEmbedding = G.1 j := fun j ↦ Finset.map_orderEmbOfFin_univ _ _
  have hrem : embFace (faceVertices G hne) (Function.Embedding.refl (Fin 1))
      (removeVertex i y (topFace 1 (faceIndex G))) = removeVertex i x G := by
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · rcases eq_or_ne j i with rfl | hj
      · simp only [embFace, removeVertex, Function.update_self, topFace]
        rw [Finset.map_erase, hmap]
        exact congrArg (Finset.erase (G.1 j)) hy
      · simp only [embFace, removeVertex, topFace, Function.update_of_ne hj]
        exact hmap j
    · exact Finset.map_refl.trans hlab.symm
  suffices pullFaces (faceVertices G hne) (Function.Embedding.refl (Fin 1)) t' =
      horn 1 (faceIndex G) i y by
    rw [this]
    refine hhorn ?_ y
    by_contra hc
    refine hsingle (Finset.eq_singleton_iff_unique_mem.2 ⟨hxG, fun z hz ↦ ?_⟩)
    exact Finset.card_le_one.1 (by omega) z hz x hxG
  refine SetLike.ext fun F ↦ ⟨fun hF h ↦ ?_, fun hF ↦ (hmem _).2 ⟨?_, fun e ↦ ?_, fun e ↦ ?_⟩⟩
  · rcases eq_or_eq_of_removeVertex_le h (Local.le_topFace F) with rfl | rfl
    exacts [((hmem _).1 hF).2.1 htop, ((hmem _).1 hF).2.2 hrem]
  · exact t.lower ((Local.embFace_mono _ _ (Local.le_topFace F)).trans htop.le) hGt
  · exact hF (Local.embFace_injective _ _ (e.trans htop.symm) ▸ removeVertex_le i y _)
  · exact hF (Local.embFace_injective _ _ (e.trans hrem.symm) ▸ le_rfl)

include hZ hT in
/-- The collapse, given the collapse of each pair added. -/
theorem isWeakEquivalence_precomp_collapse_of {k : Fin N → SimplexCategory} {i : Fin N}
    {x : Fin ((k i).len + 1)} {s t : LowerSet (Face 1 k)} (hle : s ≤ t)
    (hinv : ∀ G ∈ t, G ∉ s → (∀ j, (G.1 j).Nonempty) → G.2 = Finset.univ ∧ G.1 i ≠ {x} ∧
      addVertex i x G ∈ t ∧ removeVertex i x G ∉ s)
    (hhorn : ∀ G ∈ t, G ∉ s → (hne : ∀ j, (G.1 j).Nonempty) → 2 ≤ (G.1 i).card →
      ∀ y, Canon.IsWeakEquivalence (mapSpace.precomp (part (horn 1 (faceIndex G) i y)).ι Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE (part_mono hle)) Z) := by
  classical
  generalize hn : (Finset.univ.filter fun G ↦ G ∈ t ∧ G ∉ s).card = c
  induction c using Nat.strong_induction_on generalizing t with
  | _ c ih =>
    by_cases hD : ∃ G : Face 1 k, G ∈ t ∧ G ∉ s ∧ ∀ j, (G.1 j).Nonempty
    · obtain ⟨G, ⟨hGt, hGs, hne⟩, hmax⟩ :=
        (Set.toFinite {G : Face 1 k | G ∈ t ∧ G ∉ s ∧ ∀ j, (G.1 j).Nonempty}).exists_maximal hD
      obtain ⟨hlab, hsingle, hadd, hrem⟩ := hinv G hGt hGs hne
      have hmax' : ∀ F, G ≤ F → F ∈ t → F = G := fun F hF hFt ↦ le_antisymm
        (hmax ⟨hFt, fun h ↦ hGs (s.lower hF h), fun j ↦ (hne j).mono (hF.1 j)⟩ hF) hF
      have hxG : x ∈ G.1 i := hmax' _ (le_addVertex i x G) hadd ▸ mem_addVertex i x G
      have hrne : ∀ j, ((removeVertex i x G).1 j).Nonempty := fun j ↦ by
        rcases eq_or_ne j i with rfl | hj
        · simp only [removeVertex, Function.update_self]
          rw [Finset.nonempty_iff_ne_empty, Ne, Finset.erase_eq_empty_iff]
          exact not_or.2 ⟨(hne j).ne_empty, hsingle⟩
        · simpa [removeVertex, hj] using hne j
      have habove : ∀ F, removeVertex i x G ≤ F → F ∈ t → F = G ∨ F = removeVertex i x G := by
        intro F hF hFt
        have hF' := hinv F hFt (fun h ↦ hrem (s.lower hF h)) fun j ↦ (hrne j).mono (hF.1 j)
        refine eq_or_eq_of_removeVertex_le hF ((le_addVertex i x F).trans (le_of_eq ?_))
        refine hmax' _ ?_ hF'.2.2.1
        rw [← addVertex_of_mem hxG, ← addVertex_removeVertex]
        exact addVertex_mono hF
      let t' : LowerSet (Face 1 k) :=
        { carrier := {F | F ∈ t ∧ F ≠ G ∧ F ≠ removeVertex i x G}
          lower' := fun F H hle h ↦ ⟨t.lower hle h.1, fun e ↦ (habove F
              ((removeVertex_le i x G).trans (e ▸ hle)) h.1).elim h.2.1 h.2.2,
            fun e ↦ (habove F (e ▸ hle) h.1).elim h.2.1 h.2.2⟩ }
      have hst' : s ≤ t' := fun F hF ↦
        ⟨hle hF, fun e ↦ hGs (e ▸ hF), fun e ↦ hrem (e ▸ hF)⟩
      have ht't : t' ≤ t := fun F hF ↦ hF.1
      have h₁ : Canon.IsWeakEquivalence
          (mapSpace.precomp (Local.Sub.homOfLE (part_mono hst')) Z) := by
        refine ih _ ?_ hst' (fun F hF hFs hFne ↦ ?_) (fun F hF ↦ hhorn F hF.1) rfl
        · rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun F hF ↦ ?_) |>.2
            ⟨G, by simp [hGt, hGs], fun hG' ↦ ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
            exact ⟨hF.1.1, hF.2⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG'
            exact hG'.1.2.1 rfl
        obtain ⟨h1, h2, h3, h4⟩ := hinv F hF.1 hFs hFne
        refine ⟨h1, h2, ⟨h3, fun e ↦ ?_, fun e ↦ ?_⟩, h4⟩
        · rcases eq_or_eq_of_removeVertex_le (H := F) (G := G) (i := i) (x := x)
            (e ▸ (removeVertex_addVertex (G := F)).le.trans (removeVertex_le i x F))
            (e ▸ le_addVertex i x F) with h | h
          exacts [hF.2.1 h, hF.2.2 h]
        · exact notMem_removeVertex i x G (e ▸ mem_addVertex i x F)
      have h₂ := isWeakEquivalence_precomp_pair hZ hne hlab hxG hsingle hGt (t' := t')
        (fun _ ↦ Iff.rfl) ht't (hhorn G hGt hGs hne)
      rw [← Local.Sub.homOfLE_comp (part_mono hst') (part_mono ht't), mapSpace.precomp_comp]
      exact h₂.comp h₁
    · push Not at hD
      refine (Local.isLocal_homOfLE_part hle (Local.part_congr fun F hF ↦
        ⟨fun h ↦ hle h, fun h ↦ ?_⟩)).isWeakEquivalence_precomp_of_fibrant hZ hT
      by_contra hFs
      obtain ⟨j, hj⟩ := hD F h hFs
      exact (hF j).ne_empty hj

include hZ hT hconst in
/-- A constant target does not see the line over a vertex in one direction. -/
theorem isWeakEquivalence_precomp_line {k : Fin N → SimplexCategory} (i : Fin N)
    (x : Fin ((k i).len + 1)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (part
      ({ carrier := {G : Face 1 k | G.1 i ⊆ {x}}
         lower' := fun _ _ hle h ↦ (hle.1 i).trans h } : LowerSet (Face 1 k))).ι Z) := by
  let line : LowerSet (Face 1 k) :=
    { carrier := {G | G.1 i ⊆ {x}}
      lower' := fun _ _ hle h ↦ (hle.1 i).trans h }
  let F₀ : Face 1 k := (Function.update (topFace 1 k).1 i {x}, Finset.univ)
  have hne : ∀ j, (F₀.1 j).Nonempty := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simp [F₀]
    · simp [F₀, hj, topFace]
  let v := faceVertices F₀ hne
  have htop : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 (faceIndex F₀)) = F₀ :=
    Prod.ext (funext fun _ ↦ Finset.map_orderEmbOfFin_univ _ _) Finset.map_refl
  have hmem : ∀ {d : Local.Index N} {m : SimplexCategoryᵒᵖ}
      (z : ((Local.corep (Local.Index.mk 1 (faceIndex F₀))).obj d).obj m),
      (part line).Mem (((faceMap v (Function.Embedding.refl (Fin 1))).app d).app m z) :=
    fun {d _} z ↦ (congrArg (· ∈ line) (Local.face_faceHom_comp (d := d) v _ z)).mpr
      (line.lower ((Local.embFace_mono _ _ (Local.le_topFace _)).trans htop.le)
        (show F₀.1 i ⊆ {x} by simp [F₀]))
  let u := Local.Sub.lift (faceMap v (Function.Embedding.refl (Fin 1))) (part line) hmem
  have : IsIso u := Local.Sub.isIso_lift _ _ _
    (fun {d _} _ _ e ↦ Local.faceHom_comp_injective (d := d) v _ e)
    fun {d _} z hz ↦ Local.exists_faceHom_comp (d := d) v _ (by
      rw [htop]
      refine Prod.le_def.2 ⟨fun j ↦ ?_, Finset.subset_univ _⟩
      rcases eq_or_ne j i with rfl | hj
      · exact (show (Local.face (d := d) z).1 j ⊆ {x} from hz).trans (by simp [F₀])
      · simp [F₀, hj, topFace])
  have h := isWeakEquivalence_precomp_faceMap hconst v
  rw [show faceMap v (Function.Embedding.refl (Fin 1)) = u ≫ (part line).ι from
    (Local.Sub.lift_ι _ _ hmem).symm, mapSpace.precomp_comp] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left
    ((Local.isLocal_of_isIso u).isWeakEquivalence_precomp_of_fibrant hZ hT)).1 h

include hZ hT hconst in
/-- A constant target does not see the horns. -/
theorem isWeakEquivalence_precomp_horn {k : Fin N → SimplexCategory} (i : Fin N)
    (hi : (k i).len ≠ 0) (x : Fin ((k i).len + 1)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (part (horn 1 k i x)).ι Z) := by
  generalize hM : Local.size k = M
  induction M using Nat.strong_induction_on generalizing k with
  | _ M ih =>
    let line : LowerSet (Face 1 k) :=
      { carrier := {G | G.1 i ⊆ {x}}
        lower' := fun _ _ hle h ↦ (hle.1 i).trans h }
    have hline : Canon.IsWeakEquivalence (mapSpace.precomp (part line).ι Z) :=
      isWeakEquivalence_precomp_line hZ hT hconst i x
    -- from the line to the horn
    have hlh : line ⊔ noLabels 1 k ≤ horn 1 k i x := by
      refine sup_le (fun G hG h ↦ hi ?_) fun G hG h ↦ ?_
      · have : Finset.univ.erase x ⊆ ({x} : Finset (Fin ((k i).len + 1))) := fun y hy ↦
          hG (h.1 i (by simpa [removeVertex, topFace] using hy))
        have hc := Finset.card_le_card
          (show (Finset.univ : Finset (Fin ((k i).len + 1))) ⊆ {x} from fun y _ ↦
            if e : y = x then Finset.mem_singleton.2 e
            else this (Finset.mem_erase.2 ⟨e, Finset.mem_univ y⟩))
        simp at hc
        omega
      · exact absurd (h.2 (Finset.mem_univ (0 : Fin 1)))
          (by rw [show G.2 = ∅ from hG]; exact Finset.notMem_empty _)
    have h₁ : Canon.IsWeakEquivalence
        (mapSpace.precomp (Local.Sub.homOfLE (part_mono (le_sup_left : line ≤ _ ⊔ noLabels 1 k)))
          Z) :=
      (isLocal_part_of_unlabelled le_sup_left fun G hG hGs _ ↦ by
        rw [show G.2 = ∅ from hG.resolve_left hGs]
        simp).isWeakEquivalence_precomp_of_fibrant hZ hT
    have h₂ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE (part_mono hlh)) Z) := by
      refine isWeakEquivalence_precomp_collapse_of hZ hT hlh (i := i) (x := x)
        (fun G hG hGs hne ↦ ?_) fun G hG hGs hne hcard y ↦ ?_
      · have hline : ¬G.1 i ⊆ {x} := fun h ↦ hGs (Or.inl h)
        have hlab : G.2 = Finset.univ := by
          refine Finset.eq_univ_of_forall fun β ↦ by_contra fun hβ ↦ hGs (Or.inr ?_)
          exact Finset.eq_empty_of_forall_notMem fun γ hγ ↦ hβ (Subsingleton.elim γ β ▸ hγ)
        refine ⟨hlab, fun e ↦ hline e.subset, fun h ↦ hG ?_, fun h ↦ ?_⟩
        · refine Prod.le_def.2 ⟨fun j ↦ ?_, h.2⟩
          rcases eq_or_ne j i with rfl | hj
          · intro y hy
            exact (Finset.mem_insert.1 (by simpa [addVertex] using h.1 j hy)).resolve_left
              (by simpa [removeVertex, topFace] using hy)
          · simpa [addVertex, hj] using h.1 j
        · rcases h with h | h
          · refine hline fun y hy ↦ ?_
            rcases eq_or_ne y x with rfl | hyx
            · exact Finset.mem_singleton_self _
            · exact h (by simpa [removeVertex] using ⟨hyx, hy⟩)
          · exact hGs (Or.inr h)
      · refine ih _ ?_ ?_ y rfl
        · rw [← hM]
          have hGtop : G ≠ topFace 1 k := fun e ↦ hG (e ▸ removeVertex_le i x _)
          obtain ⟨j, z, hz⟩ : ∃ j z, z ∉ G.1 j := by
            by_contra! h
            refine hGtop (Prod.ext (funext fun j ↦ Finset.eq_univ_of_forall (h j)) ?_)
            refine Finset.eq_univ_of_forall fun β ↦ by_contra fun hβ ↦ hGs (Or.inr ?_)
            exact Finset.eq_empty_of_forall_notMem fun γ hγ ↦ hβ (Subsingleton.elim γ β ▸ hγ)
          exact Local.size_faceIndex_lt (hne j) hz
        · change (G.1 i).card - 1 ≠ 0
          omega
    have h := h₂.comp h₁
    rw [← mapSpace.precomp_comp, Local.Sub.homOfLE_comp] at h
    rw [← Local.Sub.homOfLE_ι (part_mono (le_sup_left.trans hlh)), mapSpace.precomp_comp] at hline
    exact (Canon.IsWeakEquivalence.comp_iff_left h).1 hline

include hZ hT hconst in
/-- **A constant target does not see collapses.** If the labelled faces added come in pairs of a
face with the vertex `x` and the face without it, restriction is a weak equivalence. -/
theorem isWeakEquivalence_precomp_collapse {k : Fin N → SimplexCategory} (i : Fin N)
    (x : Fin ((k i).len + 1)) {s t : LowerSet (Face 1 k)} (hle : s ≤ t)
    (hinv : ∀ G ∈ t, G ∉ s → (∀ j, (G.1 j).Nonempty) → G.2 = Finset.univ ∧ G.1 i ≠ {x} ∧
      addVertex i x G ∈ t ∧ removeVertex i x G ∉ s) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE (part_mono hle)) Z) :=
  isWeakEquivalence_precomp_collapse_of hZ hT hle hinv fun G _ _ _ hcard y ↦
    isWeakEquivalence_precomp_horn hZ hT hconst i
      (show (G.1 i).card - 1 ≠ 0 by omega) y

end CobordismGeneral.Values
