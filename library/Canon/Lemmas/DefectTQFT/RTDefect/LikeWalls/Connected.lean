/-
The regions of a triangulated sphere and one point of every wall are connected.
-/
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Basic

/-!
# Edges in the regions of a decorated sphere

If every simplex of a decorated sphere has a vertex in its own stratum, the vertices in the regions
together with one point of every wall are joined by edges in the regions.

## Main results

* `DefectTQFT.RTDefect.exists_forall_isWallEdge`: two edges run in a wall at each of its points.
* `DefectTQFT.RTDefect.reflTransGen_region`: the vertices are joined.
-/

open Finset DefectTQFT.StratifiedComplex Supplements FurtherNotions.RTDefect

universe u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3} {S : StratifiedComplex D.Label 1}

/-- An edge runs in a wall or in a region. -/
theorem isWallEdge_or_exists_region {u v : ℕ} (hne : u ≠ v) (h : {u, v} ∈ S.faces) :
    IsWallEdge S u v ∨ ∃ c, S.label {u, v} = some ⟨3, c⟩ := by
  obtain ⟨⟨i, c⟩, hc⟩ := Option.isSome_iff_exists.1 (mem_faces.1 h)
  have hi := S.card_le hc
  rw [card_pair hne] at hi
  obtain rfl | rfl : i = 2 ∨ i = 3 := by
    revert hi
    fin_cases i <;> simp
  exacts [.inl ⟨hne, c, hc⟩, .inr ⟨c, hc⟩]

variable (hS : IsDefectSphere D.adjacency (i := 0) S)

include hS

/-- At a point of a wall only two edges run in walls. -/
theorem exists_forall_isWallEdge {u : ℕ} {w : D.Label 2} (hu : S.label {u} = some ⟨2, w⟩) :
    ∃ a b, ∀ v, IsWallEdge S u v → v = a ∨ v = b := by
  obtain ⟨a, b, -, h, -⟩ := isClosedFacets_of_isModelledAt D.exists_isDefectSphere S hS.1 {u} _ hu
    (by simp)
  refine ⟨a, b, fun v ⟨hne, w', hv⟩ => (h v).1 ⟨by simpa using hne.symm, ?_⟩⟩
  rw [pair_comm, hv, hu]
  exact (frontier_of_isModelledAt D.exists_isDefectSphere S hS.1 hv (by simp) hu).elim
    (fun h => congrArg some h.symm) fun h => (lt_irrefl _ h).elim

variable (hf : ∀ s ∈ S.faces, ∃ v ∈ s, S.label {v} = S.label s)

include hf

omit hS in
/-- A triangle has a vertex in a region. -/
theorem exists_vertex_in_region {t : Finset ℕ} (ht : t ∈ facesOf S 3) :
    ∃ x ∈ t, ∃ c, S.label {x} = some ⟨3, c⟩ := by
  obtain ⟨hts, htc⟩ := mem_facesOf.1 ht
  obtain ⟨x, hx, h⟩ := hf t hts
  obtain ⟨⟨i, c⟩, hi⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hts)
  have h₁ := S.card_le hi
  obtain rfl : i = 3 := Fin.le_antisymm (Fin.le_last i) (by simpa [Fin.le_def, htc] using h₁)
  exact ⟨x, hx, c, h.trans hi⟩

/-- If the neighbours in regions of a point of a wall are equivalent, so are those of the next
point. -/
theorem equivalence_of_isWallEdge {R : ℕ → ℕ → Prop} (hR : Equivalence R)
    (h : ∀ s ∈ S.faces, ∀ x ∈ s, ∀ y ∈ s, (∃ c, S.label {x} = some ⟨3, c⟩) →
      (∃ c, S.label {y} = some ⟨3, c⟩) → R x y) {u v : ℕ} {w w' : D.Label 2}
    (hu : S.label {u} = some ⟨2, w⟩) (hv : S.label {v} = some ⟨2, w'⟩) (huv : IsWallEdge S u v)
    (hvR : ∀ x y, (∃ c, S.label {x} = some ⟨3, c⟩) → (∃ c, S.label {y} = some ⟨3, c⟩) →
      {v, x} ∈ S.faces → {v, y} ∈ S.faces → R x y) {x y : ℕ}
    (hx : ∃ c, S.label {x} = some ⟨3, c⟩) (hy : ∃ c, S.label {y} = some ⟨3, c⟩)
    (hux : {u, x} ∈ S.faces) (huy : {u, y} ∈ S.faces) : R x y := by
  obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_faces.2 (by rw [hu]; rfl) : u ∈ S.vertices)
  obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := v)
    (mem_faces_link.2 ⟨by simpa using huv.1, by simp, huv.mem_faces⟩)
  have h₃ := C.three_le
  -- the vertices around `u`, from the edge in the wall on
  let f (d : ℕ) := C.vertex (i + 1 + d)
  have hinj {d e : ℕ} (hd : d < C.size) (he : e < C.size) (h : f d = f e) : d = e :=
    Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ (C.vertex_eq_iff.1 h)) hd he
  have hfu (d : ℕ) : {u, f d, f (d + 1)} ∈ facesOf S 3 := triangle_mem_facesOf C (i + 1 + d)
  have hfl : {u, f 0, f (C.size - 1)} ∈ facesOf S 3 := by
    have h := hfu (C.size - 1)
    rwa [Nat.sub_add_cancel (by omega), show f C.size = f 0 from C.periodic _, pair_comm] at h
  have hne {x : ℕ} {w : D.Label 2} (h : S.label {x} = some ⟨2, w⟩) :
      ¬ ∃ c, S.label {x} = some ⟨3, c⟩ := by
    simp [h]
  have hreg (d : ℕ) : (∃ c, S.label {f d} = some ⟨3, c⟩) ∨ IsWallEdge S u (f d) := by
    have hd : {u, f d} ∈ S.faces := S.isSome_of_subset (mem_facesOf.1 (hfu d)).1
      (by simp [insert_subset_iff]) (by simp)
    refine ((isWallEdge_or_exists_region (ne_vertex C _) hd).imp_right fun ⟨c, hc⟩ => ?_).symm
    obtain ⟨x, hx, h⟩ := hf _ hd
    rcases mem_insert.1 hx with rfl | hx
    · exact absurd ⟨c, h.trans hc⟩ (hne hu)
    · exact ⟨c, mem_singleton.1 hx ▸ h.trans hc⟩
  have hend {x : ℕ} (hx : {u, f 0, x} ∈ facesOf S 3) : ∃ c, S.label {x} = some ⟨3, c⟩ := by
    obtain ⟨z, hz, hc⟩ := exists_vertex_in_region hf hx
    rcases mem_insert.1 hz with rfl | hz
    · exact absurd hc (hne hu)
    rcases mem_insert.1 hz with rfl | hz
    · exact absurd hc (hne hv)
    · exact mem_singleton.1 hz ▸ hc
  have hpath {d e : ℕ} (hde : d ≤ e)
      (hd : ∀ m, d ≤ m → m ≤ e → ∃ c, S.label {f m} = some ⟨3, c⟩) : R (f d) (f e) := by
    induction e, hde using Nat.le_induction with
    | base => exact hR.refl _
    | succ e hde ih =>
      exact hR.trans (ih fun m hm hm' => hd m hm (by omega)) (h _ (mem_facesOf.1 (hfu e)).1 _
        (by simp) _ (by simp) (hd e hde (by omega)) (hd _ (by omega) le_rfl))
  obtain ⟨a, b, hab⟩ := exists_forall_isWallEdge hS hu
  -- one of the two ways around `u` meets no other edge in a wall
  have hgo {d : ℕ} (hd : 1 ≤ d) (hdn : d < C.size) (h : ∃ c, S.label {f d} = some ⟨3, c⟩) :
      R (f 1) (f d) := by
    by_cases h₁ : ∀ m, 1 ≤ m → m ≤ d → ∃ c, S.label {f m} = some ⟨3, c⟩
    · exact hpath hd h₁
    push Not at h₁
    obtain ⟨e, he, hed, hce⟩ := h₁
    have hue : IsWallEdge S u (f e) := (hreg e).resolve_left fun ⟨c, hc⟩ => hce c hc
    refine hR.trans (hvR _ _ (hend (hfu 0)) (hend hfl)
      (S.isSome_of_subset (mem_facesOf.1 (hfu 0)).1 (subset_insert _ _) (by simp))
      (S.isSome_of_subset (mem_facesOf.1 hfl).1 (subset_insert _ _) (by simp)))
      (hR.symm (hpath (Nat.le_sub_one_of_lt hdn) fun m hm hmn =>
        (hreg m).resolve_right fun hum => ?_))
    have hme : e ≠ m := by
      rintro rfl
      obtain ⟨c, hc⟩ := (le_antisymm hed hm) ▸ h
      exact hce c hc
    have h0 : f 0 ≠ f e := fun h => by have := hinj (by omega) (by omega) h; omega
    have h1 : f 0 ≠ f m := fun h => by have := hinj (by omega) (by omega) h; omega
    have h2 : f e ≠ f m := fun h => hme (hinj (by omega) (by omega) h)
    grind
  have hall {x : ℕ} (hx : ∃ c, S.label {x} = some ⟨3, c⟩) (hux : {u, x} ∈ S.faces) :
      R (f 1) x := by
    obtain ⟨j, rfl⟩ := exists_vertex_eq C (u := x) (mem_faces_link.2 ⟨by
      simpa using fun h : u = x => hne hu (h ▸ hx), by simp, hux⟩)
    have hd : C.vertex (j + 1) = f ((j + i * (C.size - 1)) % C.size) :=
      (C.vertex_eq_iff.2 <| ((Nat.mod_modEq _ _).add_left _).trans <| by
        obtain ⟨n, hn⟩ : ∃ n, C.size = n + 1 := ⟨C.size - 1, by omega⟩
        rw [hn, Nat.add_sub_cancel, show i + 1 + (j + i * n) = j + 1 + (n + 1) * i by ring]
        exact Nat.add_mul_mod_self_left _ _ _).symm
    rw [hd] at hx ⊢
    refine hgo (Nat.one_le_iff_ne_zero.2 fun h => ?_) (Nat.mod_lt _ (by omega)) hx
    rw [h] at hx
    exact hne hv hx
  exact hR.trans (hR.symm (hall hx hux)) (hall hy huy)

/-- The vertices in regions are joined by edges in regions and one point of every wall. -/
theorem reflTransGen_region {A : Set ℕ}
    (hA : ∀ v, v ∈ A → (∃ c, S.label {v} = some ⟨3, c⟩) ∨ ∃ w, S.label {v} = some ⟨2, w⟩)
    (hr : ∀ v c, S.label {v} = some ⟨3, c⟩ → v ∈ A)
    (hw : ∀ u w, S.label {u} = some ⟨2, w⟩ → ∃ z ∈ A, Relation.ReflTransGen
      (fun a b => IsWallEdge S a b ∧ ∃ w, S.label {b} = some ⟨2, w⟩) u z)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    Relation.ReflTransGen (fun u v => v ∈ A ∧ ∃ c, S.label {u, v} = some ⟨3, c⟩) a b := by
  let R (u v : ℕ) : Prop := u ∈ A ∧ v ∈ A ∧ ∃ c, S.label {u, v} = some ⟨3, c⟩
  have : Std.Symm R := ⟨fun u v h => ⟨h.2.1, h.1, pair_comm u v ▸ h.2.2⟩⟩
  have hR : Equivalence (Relation.ReflTransGen R) :=
    ⟨fun _ => .refl, fun h => Relation.ReflTransGen.stdSymm.symm _ _ h, .trans⟩
  -- a vertex in a region is joined to the other vertices of its simplices
  have hface {s : Finset ℕ} {x y : ℕ} (hs : s ∈ S.faces) (hx : x ∈ s) (hy : y ∈ s) (hxA : x ∈ A)
      (hry : ∃ c, S.label {y} = some ⟨3, c⟩) : Relation.ReflTransGen R x y := by
    obtain ⟨c, hc⟩ := hry
    exact .single ⟨hxA, hr y c hc, exists_label_pair hS (S.isSome_of_subset hs
      (insert_subset hx (singleton_subset_iff.2 hy)) (by simp)) ⟨c, hc⟩⟩
  have hwall {u : ℕ} {w : D.Label 2} (hu : S.label {u} = some ⟨2, w⟩) {x y : ℕ} :
      (∃ c, S.label {x} = some ⟨3, c⟩) → (∃ c, S.label {y} = some ⟨3, c⟩) → {u, x} ∈ S.faces →
        {u, y} ∈ S.faces → Relation.ReflTransGen R x y := by
    obtain ⟨z, hz, h⟩ := hw u w hu
    induction h using Relation.ReflTransGen.head_induction_on generalizing w x y with
    | refl =>
      exact fun hx hy hxz hyz => hR.trans (hR.symm (hface hxz (by simp) (by simp) hz hx))
        (hface hyz (by simp) (by simp) hz hy)
    | head huv _ ih =>
      obtain ⟨huv, w', hv⟩ := huv
      exact equivalence_of_isWallEdge hS hf hR (fun s hs x hx y hy ⟨c, hc⟩ =>
        hface hs hx hy (hr x c hc)) hu hv huv fun x y => ih hv
  -- so the vertices of two triangles are joined
  have key {s t : Finset ℕ} (hs : s ∈ facesOf S 3) (ht : t ∈ facesOf S 3) {x y : ℕ} (hx : x ∈ s)
      (hy : y ∈ t) (hxA : x ∈ A) (hyr : ∃ c, S.label {y} = some ⟨3, c⟩) :
      Relation.ReflTransGen R x y := by
    have h := reflTransGen_areJoined hS (l := []) List.nodup_nil hs ht
    clear ht
    induction h generalizing y with
    | refl => exact hface (mem_facesOf.1 hs).1 hx hy hxA hyr
    | @tail t t' _ h ih =>
      obtain ⟨ht, ht', he, -⟩ := h
      obtain ⟨z, hz, c, hc⟩ := exists_vertex_in_region hf ht
      refine (ih hz ⟨c, hc⟩).trans ?_
      obtain ⟨p, q, hpq, he⟩ := card_eq_two.1 he
      have hpt : {p, q} ⊆ t := he ▸ inter_subset_left
      have hpt' : {p, q} ⊆ t' := he ▸ inter_subset_right
      have hpf := S.isSome_of_subset (mem_facesOf.1 ht).1 hpt (by simp)
      obtain ⟨v, hv, h⟩ := hf _ hpf
      rcases isWallEdge_or_exists_region hpq hpf with ⟨-, w, hw⟩ | ⟨d, hd⟩
      · exact hwall (h.trans hw) ⟨c, hc⟩ hyr
          (S.isSome_of_subset (mem_facesOf.1 ht).1
            (insert_subset (hpt hv) (singleton_subset_iff.2 hz)) (by simp))
          (S.isSome_of_subset (mem_facesOf.1 ht').1
            (insert_subset (hpt' hv) (singleton_subset_iff.2 hy)) (by simp))
      · exact (hface (mem_facesOf.1 ht).1 hz (hpt hv) (hr _ _ hc) ⟨d, h.trans hd⟩).trans
          (hface (mem_facesOf.1 ht').1 (hpt' hv) hy (hr _ _ (h.trans hd)) hyr)
  have hmem {a : ℕ} (ha : a ∈ A) : ∃ s ∈ facesOf S 3, a ∈ s := by
    have hav : a ∈ S.vertices := by
      rcases hA a ha with ⟨c, h⟩ | ⟨c, h⟩ <;> exact mem_faces.2 (by rw [h]; rfl)
    obtain ⟨C⟩ := nonempty_cyclicOrder hS hav
    exact ⟨_, triangle_mem_facesOf C 0, mem_insert_self _ _⟩
  obtain ⟨s, hs, has⟩ := hmem ha
  obtain ⟨t, ht, hbt⟩ := hmem hb
  obtain ⟨y, hy, hd⟩ := exists_vertex_in_region hf ht
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _
    (hR.trans (key hs ht has hy ha hd) (hR.symm (hface (mem_facesOf.1 ht).1 hbt hy hb hd)))

end DefectTQFT.RTDefect
