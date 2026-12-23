/-
Two trees on every decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.Bord.Barycentric
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Connected
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Induced
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Spanning
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Trees
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.CommonStates

/-!
# Two trees on every decorated sphere

Every decorated sphere has a triangulation with a tree that meets every wall in one point and no
line, and to which all points of lines can be joined in the direction of their tangent vectors.

## Main results

* `DefectTQFT.RTDefect.exists_fullTriangulation`: triangulations in which every simplex has a vertex
  in its own stratum.
* `DefectTQFT.RTDefect.exists_isTreePair`: the two trees.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

/-- Every decorated surface has a triangulation in which every simplex has a vertex in its own
stratum, with one point `z` in `Z` for every wall that is no neighbour of a line there. -/
theorem exists_fullTriangulation {L : Fin 4 → Type u} (S : StratifiedComplex L 1) :
    ∃ (R : StratifiedComplex L 1) (Z : Set ℕ), Equivalent S R ∧
      (∀ s ∈ R.faces, ∃ v ∈ s, R.label {v} = R.label s) ∧
      (∀ z ∈ Z, (∃ w, R.label {z} = some ⟨2, w⟩) ∧
        ∀ p x, R.label {p} = some ⟨1, x⟩ → ¬ IsWallEdge R z p) ∧
      (∀ u w, R.label {u} = some ⟨2, w⟩ → ∃ z ∈ Z, Relation.ReflTransGen (IsWallStep R) u z) ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, Relation.ReflTransGen (IsWallStep R) z z' → z = z' := by
  obtain ⟨R₁, V₁, hR₁, hV₁, -, h₁⟩ := S.exists_barycentricSubdivision
  have hfull₁ (s) (hs : s ∈ R₁.faces) : ∃ v ∈ s, R₁.label {v} = R₁.label s := by
    obtain ⟨i, hi, -, hl⟩ := h₁ s hs
    obtain ⟨j, hj, -, hl'⟩ := h₁ {i} (mem_vertices_of_mem hs hi)
    obtain rfl := Finset.mem_singleton.1 hj
    exact ⟨j, hi, hl'.trans hl.symm⟩
  obtain ⟨R, V, e, hV, hf, he⟩ := R₁.exists_barycentricIso
  have hlab (s) (hs : s ∈ R.faces) :
      ∃ i ∈ s, (∀ j ∈ s, V j ⊆ V i) ∧ R.label s = R₁.label (V i) := by
    obtain ⟨w, rfl⟩ := exists_support_eq hs
    obtain ⟨i, hi, hwi, hle⟩ := he w
    exact ⟨i, hi, hle, hwi ▸ (e.labelAt_eq w).symm⟩
  have hlab₁ {i : ℕ} (hi : i ∈ R.vertices) : R.label {i} = R₁.label (V i) := by
    obtain ⟨j, hj, -, hl'⟩ := hlab {i} hi
    rwa [Finset.mem_singleton.1 hj] at hl'
  have hpair {i j : ℕ} (hi : i ∈ R.vertices) (hj : j ∈ R.vertices) (h : V i ⊆ V j) :
      R.label {i, j} = R₁.label (V j) := by
    have hs : {i, j} ∈ R.faces := (hf _).2 ⟨by simp, by simp [hi, hj], by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      simp [h]⟩
    obtain ⟨m, hm, hle, hl⟩ := hlab _ hs
    rw [hl]
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact congrArg _ (subset_antisymm h (hle j (by simp)))
    · rfl
  -- Points of walls that are no neighbours of lines in them.
  let F : Set ℕ := {v | (∃ w, R.label {v} = some ⟨2, w⟩) ∧
    ∀ p x, R.label {p} = some ⟨1, x⟩ → ¬ IsWallEdge R v p}
  have hF (u w) (hu : R.label {u} = some ⟨2, w⟩) :
      ∃ v ∈ F, Relation.ReflTransGen (IsWallStep R) u v := by
    have huV : u ∈ R.vertices := mem_faces.2 (by rw [hu]; rfl)
    have hVu := hV.mapsTo huV
    obtain ⟨x, hx, hlx⟩ := hfull₁ _ hVu
    obtain ⟨v, hv, hvx⟩ := hV.surjOn (mem_vertices_of_mem hVu hx : {x} ∈ R₁.faces)
    have hsub : V v ⊆ V u := by simpa [hvx] using hx
    have hlv : R.label {v} = some ⟨2, w⟩ := by
      rw [hlab₁ hv, hvx, hlx, ← hlab₁ huV, hu]
    refine ⟨v, ⟨⟨w, hlv⟩, fun p y hp hvp => ?_⟩, ?_⟩
    · have hpV : p ∈ R.vertices := mem_faces.2 (by rw [hp]; rfl)
      have hc := R₁.card_le ((hlab₁ hpV).symm.trans hp)
      have hc' := (V p).card_pos.2 (nonempty_of_mem_faces (hV.mapsTo hpV))
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (V p).card = 1 by simp at hc; omega)
      refine hvp.1 (hV.injOn hv hpV ?_)
      have h := ((hf _).1 hvp.mem_faces).2.2 v (by simp) p (by simp)
      rw [hvx, hz] at h ⊢
      simpa [eq_comm] using h
    · rcases eq_or_ne u v with rfl | hne
      · exact .refl
      · refine .single ⟨⟨hne, w, ?_⟩, ⟨w, hu⟩, w, hlv⟩
        rw [Finset.pair_comm, hpair hv huV hsub, ← hlab₁ huV, hu]
  have hsymm : Std.Symm (IsWallStep R) :=
    ⟨fun u v h => ⟨⟨h.1.1.symm, Finset.pair_comm u v ▸ h.1.2⟩, h.2.2, h.2.1⟩⟩
  refine ⟨R, {z ∈ F | ∀ v ∈ F, Relation.ReflTransGen (IsWallStep R) z v → z ≤ v},
    equivalence_equivalent.trans hR₁ ⟨e.symm⟩, fun s hs => ?_, fun z hz => hz.1, fun u w hu => ?_,
    fun z hz z' hz' h => le_antisymm (hz.2 z' hz'.1 h)
      (hz'.2 z hz.1 (Relation.ReflTransGen.stdSymm.symm _ _ h))⟩
  · obtain ⟨i, hi, -, hl⟩ := hlab s hs
    exact ⟨i, hi, (hlab₁ (mem_vertices_of_mem hs hi)).trans hl.symm⟩
  · have hne : {v ∈ F | Relation.ReflTransGen (IsWallStep R) u v}.Nonempty := hF u w hu
    obtain ⟨h, h'⟩ := Nat.sInf_mem hne
    exact ⟨_, ⟨h, fun v hv hzv => Nat.sInf_le ⟨hv, h'.trans hzv⟩⟩, h'⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S S' : StratifiedComplex (HigherLabel P E) 1}

/-- Edges outside of `F` between the vertices `B` are cut.  If none of them lies in a wall, the
walls and the tangent vectors on other edges remain. -/
theorem isFiner_of_isEdgeCut (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    {B : Finset ℕ} (hw : ∀ u ∈ B, ∀ v ∈ B, ¬ IsWallEdge S u v) {F : Set (Finset ℕ)}
    (hF : ∀ s, s ∉ F → s ⊆ B) (h : Relation.ReflTransGen (IsEdgeCut F) S S') :
    IsDefectSphere (higherData P E).adjacency (i := 0) S' ∧ IsFiner S S' ∧
      (∀ u v, IsWallEdge S' u v ↔ IsWallEdge S u v) ∧ ∀ p v, p ≠ v → {p, v} ∈ S.faces →
        {p, v} ∈ F → IsTangent S p v → IsTangent S' p v := by
  induction h with
  | refl => exact ⟨hS, .refl S, fun _ _ => .rfl, fun _ _ _ _ _ h => h⟩
  | tail h₀ h ih =>
    obtain ⟨a, b, w, hab, he, heF, hwS, rfl⟩ := h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    have hsub := hF _ heF
    have hnw := fun h => hw a (hsub (by simp)) b (hsub (by simp)) ((h₃ a b).1 h)
    obtain ⟨c, hc⟩ := (exists_region_of_edge hab he).resolve_left hnw
    refine ⟨FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hwS he⟩ h₁,
      h₂.trans (isFiner_starEdge hab he hwS), fun u v =>
        (isWallEdge_starEdge_of_region hab he hwS hc u v).trans (h₃ u v),
      fun p v hn hf hpF ht => ?_⟩
    have hf' := mem_faces.2 ((label_of_isEdgeCut h₀ hf fun _ => hpF) ▸ mem_faces.1 hf)
    exact ((label_and_isTangent_starEdge hab he hwS h₁ (mem_vertices_of_mem hf' (by simp))
      (mem_vertices_of_mem hf' (by simp)) hn fun e => heF (e ▸ hpF)).2 hf').2 (h₄ p v hn hf hpF ht)

section Leaves

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {A : List ℕ}

/-- The last leaf of an induced tree. -/
theorem IsInducedTree.of_cons {w : ℕ} (h : IsInducedTree S (w :: A)) (hA : A ≠ []) :
    IsInducedTree S A ∧ ∃ a ∈ A, ∀ b ∈ A, {b, w} ∈ S.faces → b = a := by
  cases h with
  | single => exact absurd rfl hA
  | cons h _ ha _ hu => exact ⟨h, _, ha, hu⟩

/-- A tree without the leaves that are joined to it last. -/
theorem IsInducedTree.of_append (hA : A ≠ []) : ∀ {l : List ℕ}, IsInducedTree S (l ++ A) →
    IsInducedTree S A
  | [], h => h
  | _ :: _, h => (h.of_cons (by simp [hA])).1.of_append hA

/-- Leaves at vertices of `A` have no other neighbours in the tree. -/
theorem IsInducedTree.eq_of_leaf : ∀ {l : List ℕ}, IsInducedTree S (l ++ A) → (l ++ A).Nodup →
    (∀ q ∈ l, ∃ a ∈ A, {a, q} ∈ S.faces) → ∀ p ∈ l, ∀ a ∈ A, {a, p} ∈ S.faces →
      ∀ b ∈ l ++ A, b ≠ p → {b, p} ∈ S.faces → b = a
  | [], _, _, _, _, hp, _, _, _, _, _, _, _ => by simp at hp
  | q :: l, h, hn, hq, p, hp, a, ha, hap, b, hb, hbp, hpb => by
    obtain ⟨a', ha', haq⟩ := hq q (by simp)
    rw [List.cons_append, List.nodup_cons] at hn
    have hA {x : ℕ} (hx : x ∈ A) : x ∈ l ++ A := List.mem_append_right l hx
    obtain ⟨h, c, -, hu⟩ := h.of_cons (List.ne_nil_of_mem (hA ha))
    rcases List.mem_cons.1 hp with rfl | hpl
    · have hb := (List.mem_cons.1 hb).resolve_left hbp
      exact (hu b hb hpb).trans (hu a (hA ha) hap).symm
    rcases List.mem_cons.1 hb with rfl | hb
    · have h₁ := hu p (List.mem_append_left A hpl) (Finset.pair_comm b p ▸ hpb)
      obtain rfl := h₁.trans (hu a' (hA ha') haq).symm
      exact absurd rfl ((List.nodup_append.1 hn.2).2.2 p hpl p ha')
    · exact h.eq_of_leaf hn.2 (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) p hpl a ha hap b hb
        hbp hpb

end Leaves

/-- **The two trees.**  Every decorated sphere has a triangulation with a tree that meets every wall
in one point, and with all points of lines as further leaves. -/
theorem exists_isTreePair {I : Finset ι}
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hI : ∀ i, i ∈ I ↔ ∃ s, S.label s = some ⟨3, i⟩) :
    ∃ (R : StratifiedComplex (HigherLabel P E) 1) (A B : List ℕ), Equivalent S R ∧
      IsTreePair R I A B := by
  classical
  obtain ⟨R, Z, hSR, hfull, hZ, hwall, hZ'⟩ := exists_fullTriangulation S
  have hR : IsDefectSphere (higherData P E).adjacency (i := 0) R :=
    FurtherNotions.DefectData.isDefectSphere_of_equivalent hSR hS
  have hV {v : ℕ} {z} (h : R.label {v} = some z) : v ∈ R.vertices := mem_faces.2 (by rw [h]; rfl)
  have hne {v : ℕ} {i j : Fin 4} {x y} (hij : i ≠ j) (h : R.label {v} = some ⟨i, x⟩)
      (h' : R.label {v} = some ⟨j, y⟩) : False :=
    hij (congrArg Sigma.fst (Option.some.inj (h.symm.trans h')))
  -- The smaller tree: the vertices in regions and one point of every wall.
  obtain ⟨a, ha⟩ : ∃ a, ∃ c, R.label {a} = some ⟨3, c⟩ := by
    obtain ⟨v, hv⟩ := nonempty_vertexFinset hR
    obtain ⟨Q⟩ := nonempty_cyclicOrder hR (mem_vertexFinset.1 hv)
    exact (exists_vertex_in_region hfull (triangle_mem_facesOf Q 0)).imp fun _ h => h.2
  have hA₀ : {v | (∃ c, R.label {v} = some ⟨3, c⟩) ∨ v ∈ Z} ⊆ R.vertices := fun v hv =>
    hv.elim (fun ⟨_, h⟩ => hV h) fun h => (hZ v h).1.elim fun _ h => hV h
  obtain ⟨A, f, hn, hA, hf, hr⟩ := exists_spanning (R.finite_vertices.subset hA₀) (.inl ha)
    fun b hb => reflTransGen_region hR hfull (fun v hv => hv.imp_right fun h => (hZ v h).1)
      (fun v c h => .inl ⟨c, h⟩) (fun u w hu => (hwall u w hu).imp fun z hz =>
        ⟨.inr hz.1, Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.2⟩) _ _ hz.2⟩) (.inl ha) hb
  -- The points of lines and their tangent vectors.
  have hg (p : ℕ) : ∃ v, ∀ x, R.label {p} = some ⟨1, x⟩ →
      (∃ c, R.label {v} = some ⟨3, c⟩) ∧ {v, p} ∈ R.faces ∧ IsTangent R p v := by
    by_cases hp : ∃ x, R.label {p} = some ⟨1, x⟩
    · obtain ⟨x, hx⟩ := hp
      obtain ⟨v, ends, h⟩ := exists_isPuncture_of_line hR hx subset_rfl ∅ fun u w huw hu hw hf => by
        obtain ⟨y, hy, c, hc⟩ := exists_vertex_in_region (D := higherData P E) hfull
          (mem_facesOf.2 ⟨hf, Finset.card_eq_three.2 ⟨_, _, _, hu.1, hw.1, huw, rfl⟩⟩)
        have hyp {y : ℕ} (h : IsWallEdge R p y) (hc : ∃ c, R.label {y} = some ⟨3, c⟩) : False :=
          not_isWallEdge_of_region (exists_label_pair hR h.mem_faces hc) h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        exacts [hne (by decide) hx hc, hyp hu ⟨c, hc⟩, hyp hw ⟨c, hc⟩]
      obtain ⟨c, hc⟩ := h.exists_region
      have hf := mem_faces.2 (show (R.label {p, v}).isSome by rw [hc]; rfl)
      obtain ⟨y, hy, hl⟩ := hfull _ hf
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (hne (by decide) hx (hl.trans hc)).elim
      · exact ⟨_, fun _ _ => ⟨⟨c, hl.trans hc⟩, Finset.pair_comm p y ▸ hf,
          isTangent_of_isPuncture hR h⟩⟩
    · exact ⟨0, fun x hx => (hp ⟨x, hx⟩).elim⟩
  choose g hg using hg
  have hT₀ : {p | ∃ x, R.label {p} = some ⟨1, x⟩}.Finite :=
    R.finite_vertices.subset fun p ⟨_, h⟩ => hV h
  obtain ⟨T, hTn, hT⟩ : ∃ T : List ℕ, T.Nodup ∧ ∀ p, p ∈ T ↔ ∃ x, R.label {p} = some ⟨1, x⟩ :=
    ⟨hT₀.toFinset.toList, Finset.nodup_toList _, by simp⟩
  have hTA {p : ℕ} (hp : p ∈ T) (hpA : p ∈ A) : False := by
    obtain ⟨x, hx⟩ := (hT p).1 hp
    rcases (hA p).1 hpA with ⟨c, hc⟩ | h
    · exact hne (by decide) hx hc
    · obtain ⟨w, hw⟩ := (hZ p h).1
      exact hne (by decide) hx hw
  have hgA {p : ℕ} (hp : p ∈ T) : g p ∈ A := by
    obtain ⟨x, hx⟩ := (hT p).1 hp
    exact (hA _).2 (.inl (hg p x hx).1)
  have hB : (T ++ A).Nodup := List.nodup_append.2 ⟨hTn, hn, fun p hp q hq e => hTA hp (e ▸ hq)⟩
  have hA₁ : A ≠ [] := List.ne_nil_of_mem ((hA a).2 (.inl ha))
  -- No edge between their vertices lies in a wall.
  have hw : ∀ u ∈ T ++ A, ∀ v ∈ T ++ A, ¬ IsWallEdge R u v := by
    have key {u v : ℕ} (hu : u ∈ T ++ A) (hv : v ∈ T ++ A) {w} (hl : R.label {u} = some ⟨2, w⟩)
        (huv : IsWallEdge R u v) : False := by
      have huZ : u ∈ Z := by
        rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨x, hx⟩ := (hT u).1 hu
          exact (hne (by decide) hx hl).elim
        · exact ((hA u).1 hu).resolve_left fun ⟨c, hc⟩ => hne (by decide) hc hl
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨x, hx⟩ := (hT v).1 hv
        exact (hZ u huZ).2 v x hx huv
      rcases (hA v).1 hv with hv | hv
      · exact not_isWallEdge_of_region (exists_label_pair hR huv.mem_faces hv) huv
      · exact huv.1 (hZ' u huZ v hv (.single ⟨huv, ⟨w, hl⟩, (hZ v hv).1⟩))
    intro u hu v hv huv
    obtain ⟨y, hy, hl⟩ := hfull _ huv.mem_faces
    obtain ⟨w, hw⟩ := huv.2
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact key hu hv (hl.trans hw) huv
    · exact key hv hu (hl.trans hw) ⟨huv.1.symm, Finset.pair_comm u y ▸ huv.2⟩
  have hpar (w l) (h : w :: l <:+ T ++ A) (hl : l ≠ []) :
      (if w ∈ T then g w else f w) ∈ l ∧ {if w ∈ T then g w else f w, w} ∈ R.faces := by
    have hwl := (List.nodup_cons.1 (hB.sublist h.sublist)).1
    split_ifs with hwT
    · obtain ⟨x, hx⟩ := (hT w).1 hwT
      refine ⟨?_, (hg w x hx).2.1⟩
      have h := (List.suffix_or_suffix_of_suffix h (List.suffix_append T A)).resolve_left fun h =>
        hTA hwT (h.subset (by simp))
      exact (List.mem_cons.1 (h.subset (hgA hwT))).resolve_left fun e => hTA hwT (e ▸ hgA hwT)
    · have hwA := (List.mem_append.1 (h.subset (by simp : w ∈ w :: l))).resolve_left hwT
      have h := (List.suffix_or_suffix_of_suffix h (List.suffix_append T A)).elim id fun h => by
        rcases List.suffix_cons_iff.1 h with h | h
        · exact h ▸ List.suffix_rfl
        · exact (hwl (h.subset hwA)).elim
      obtain ⟨h, c, hc⟩ := hf w l h hl
      exact ⟨h, mem_faces.2 (by rw [hc]; rfl)⟩
  have hroot (w) (h : [w] <:+ T ++ A) : (if w ∈ T then g w else f w) = w := by
    have h : [w] <:+ A := (List.suffix_or_suffix_of_suffix h (List.suffix_append T A)).elim id
      fun h => by
        rcases List.suffix_cons_iff.1 h with h | h
        · exact h ▸ List.suffix_rfl
        · exact (hA₁ (List.suffix_nil.1 h)).elim
    rw [if_neg fun hw => hTA hw (h.subset (by simp)), hr w h]
  have hBV (v) (hv : v ∈ T ++ A) : v ∈ R.vertices := by
    rcases List.mem_append.1 hv with hv | hv
    · exact ((hT v).1 hv).elim fun _ h => hV h
    · exact hA₀ ((hA v).1 hv)
  obtain ⟨S', hcut, hind⟩ := exists_isInducedTree (S := R) hB hBV (by simp [hA₁])
    (fun v => if v ∈ T then g v else f v) hpar hroot
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isFiner_of_isEdgeCut hR (B := (T ++ A).toFinset) (by simpa using hw)
    (fun s hs => (Classical.not_imp.1 hs).1) hcut
  have hline (p x) : S'.label {p} = some ⟨1, x⟩ ↔ R.label {p} = some ⟨1, x⟩ :=
    ⟨fun h => (h₂.label_eq p (h₂.mem_of_line p x h)).symm.trans h,
      fun h => (h₂.label_eq p (hV h)).trans h⟩
  have hstep : IsWallStep S' = IsWallStep R := funext₂ fun u v => propext <| by
    rw [IsWallStep, IsWallStep, h₃]
    refine and_congr_right fun h => ?_
    rw [h₂.label_eq u (mem_vertices_of_mem h.mem_faces (by simp)),
      h₂.label_eq v (mem_vertices_of_mem h.mem_faces (by simp))]
  have hwv {u w} (h : S'.label {u} = some ⟨2, w⟩) : u ∈ R.vertices := by
    obtain ⟨a, b, -, h, -⟩ := exists_wallEdges h₁.1 h
    exact mem_vertices_of_mem ((h₃ u a).1 ((h a).2 (.inl rfl))).mem_faces (by simp)
  have hAZ {z} (hz : z ∈ A) (hw : ∃ w, R.label {z} = some ⟨2, w⟩) : z ∈ Z :=
    ((hA z).1 hz).resolve_left fun ⟨_, hc⟩ => hw.elim fun _ hw => hne (by decide) hc hw
  have hF {p} (hp : p ∈ T) : {g p, p} ∈ {s : Finset ℕ | s ⊆ (T ++ A).toFinset →
      ∃ w ∈ T ++ A, s = {if w ∈ T then g w else f w, w}} := fun _ =>
    ⟨p, List.mem_append_left A hp, by rw [if_pos hp]⟩
  have hgf {p} (hp : p ∈ T) : {g p, p} ∈ S'.faces := by
    obtain ⟨x, hx⟩ := (hT p).1 hp
    have hf := (hg p x hx).2.1
    exact mem_faces.2 (label_of_isEdgeCut hcut hf (fun _ => hF hp) ▸ mem_faces.1 hf)
  have heq : Equivalent S S' :=
    equivalence_equivalent.trans hSR (equivalence_equivalent.symm h₂.equivalent)
  have hAV (v) (hv : v ∈ A) : S'.label {v} = R.label {v} :=
    h₂.label_eq v (hBV v (List.mem_append_right T hv))
  refine ⟨S', A, T ++ A, heq, ⟨h₁, fun i => (hI i).trans ⟨heq.exists_label,
    (equivalence_equivalent.symm heq).exists_label⟩, hind.of_append hA₁, hind, fun v => ?_,
    fun v hv x hx => ?_, fun u hu v hv h => hw u hu v hv ((h₃ u v).1 h), fun u w hu => ?_,
    fun z hz z' hz' hzw h => ?_, ?_, fun p x hp => ?_⟩⟩
  · rw [List.mem_append, hT, or_comm]
    simp only [hline]
  · exact hTA ((hT v).2 ⟨x, (hline v x).1 hx⟩) hv
  · rw [hstep]
    obtain ⟨z, hz, h⟩ := hwall u w ((h₂.label_eq u (hwv hu)).symm.trans hu)
    exact ⟨z, (hA z).2 (.inr hz), h⟩
  · rw [hstep] at h
    rw [hAV z hz] at hzw
    obtain h' | ⟨_, -, -, -, w', hw'⟩ := h.cases_tail
    · exact h'.symm
    · exact hZ' z (hAZ hz hzw) z' (hAZ hz' ⟨w', hw'⟩) h
  · obtain ⟨c, hc⟩ := ha
    have ha := (hA a).2 (.inl ⟨c, hc⟩)
    exact ⟨a, ha, c, (hAV a ha).trans hc⟩
  · replace hp := (hline p x).1 hp
    have hpT := (hT p).2 ⟨x, hp⟩
    obtain ⟨⟨c, hc⟩, hf, ht⟩ := hg p x hp
    refine ⟨g p, hgA hpT, ⟨c, (hAV _ (hgA hpT)).trans hc⟩, fun b hb hbp => ⟨fun h => ?_, ?_⟩,
      fun h => ?_⟩
    · exact hind.eq_of_leaf hB (fun q hq => ⟨g q, hgA hq, hgf hq⟩) p hpT _ (hgA hpT) (hgf hpT) b hb
        hbp (Finset.pair_comm p b ▸ h)
    · rintro rfl
      exact Finset.pair_comm (g p) p ▸ hgf hpT
    · obtain ⟨l, hl, hX⟩ := h₄ p (g p) (fun e => hTA hpT (e ▸ hgA hpT))
        (Finset.pair_comm (g p) p ▸ hf) (Finset.pair_comm (g p) p ▸ hF hpT) ht x ((hline p x).2 hp)
      exact ⟨l, hl, hX.label_point, hX.label_ends⟩

end DefectTQFT.RTDefect
