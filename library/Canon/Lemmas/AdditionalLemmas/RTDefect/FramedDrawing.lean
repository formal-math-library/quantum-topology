/-
Spheres inside a region with any objects at their punctures.
-/
import Canon.Lemmas.AdditionalLemmas.RTDefect.PiercedWall
import Canon.Lemmas.AdditionalLemmas.RTDefect.WallCircle
import Canon.Lemmas.FurtherTheory.RTDefect.BulkDrawing

/-!
# Any objects at the punctures

A transparent wall of a region that runs once around a sphere frames lines at any of its points.  So
the punctures on the sphere may carry any objects of the region.

## Main results

* `AdditionalLemmas.RTDefect.exists_framedDrawing`: the sphere with given objects.
-/

open CategoryTheory MonoidalCategory TensorCat Finset DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory.RTDefect

noncomputable section

universe v u

namespace AdditionalLemmas.RTDefect

section Spheres

variable {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1} {w : D.Label 2}

/-- Any points of a wall on a decorated sphere can be put on lines where the wall meets itself. -/
theorem exists_sphere_lines (A : AdjacencyReading D) (hS : IsDefectSphere D.adjacency (i := 0) S)
    {κ : Type*} (s : Finset κ) {e : κ → ℕ} (he : Function.Injective e)
    (hw : ∀ i, S.label {e i} = some ⟨2, w⟩) {x : κ → D.Label 1}
    (hx : ∀ i, A.fold (x i) = .inr ([(w, 1), (w, -1)] : List (D.Label 2 × ℤˣ))) (ε : κ → ℤˣ) :
    ∃ S' : StratifiedComplex D.Label 1, IsDefectSphere D.adjacency (i := 0) S' ∧
      (∀ i ∈ s, S'.label {e i} = some ⟨1, x i⟩ ∧ S'.orient {e i} = ε i) ∧
      ∀ u, (∀ i ∈ s, u ≠ {e i}) → S'.label u = S.label u ∧ S'.orient u = S.orient u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, hS, fun i hi => absurd hi (notMem_empty i), fun _ _ => ⟨rfl, rfl⟩⟩
  | insert j s hj ih =>
    obtain ⟨T, hT, h, h'⟩ := ih
    have hjr : T.label {e j} = some ⟨2, w⟩ :=
      (h' _ fun i hi e' => hj (by rwa [he (singleton_injective e')])).1.trans (hw j)
    have hv : e j ∈ T.vertices := mem_faces.2 (by rw [hjr]; rfl)
    refine ⟨pierce T hv (x j) (ε j), isDefectSphere_pierce_wall A hT hv hjr (hx j) _,
      fun i hi => ?_, fun u hu => ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · exact pierce_self hv _ _
      · have hne : ({e i} : Finset ℕ) ≠ {e j} := fun e' => hij (he (singleton_injective e'))
        rw [(pierce_of_ne hv _ _ hne).1, (pierce_of_ne hv _ _ hne).2]
        exact h i (mem_of_mem_insert_of_ne hi hij)
    · have h₁ := pierce_of_ne hv (x j) (ε j) (hu j (mem_insert_self j s))
      have h₂ := h' u fun i hi => hu i (mem_insert_of_mem hi)
      exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

end Spheres

/-- In a cyclic chain every entry is related to another one. -/
theorem exists_rel_of_chain {α : Type*} {R : α → α → Prop} {l : List α} (h : Cycle.Chain R l)
    {a : α} (ha : a ∈ l) : ∃ b, R a b := by
  match l, ha with
  | p :: l, ha =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have h := List.isChain_iff_getElem.1 ((Cycle.chain_coe_cons _ _ _).1 h) i (by simpa using hi)
    rw [List.getElem_of_eq (List.cons_append (as := l)).symm, List.getElem_append_left hi] at h
    exact ⟨_, h⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {r : ι}

/-- On a sphere with a circle of a transparent wall there may be any objects at some points of this
circle. -/
theorem exists_drawing_of_circle (h : IsRibbon (regionProduct E (insideRegions r 2)).twist)
    {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : IsDefectSphere (higherAdjacency P E) (i := 0) S) (hR : Supplements.IsRealisable S)
    {w : WallLabel P} (hw : w = (transparentWall P (mem_insideRegions r 2) (mem_insideRegions r 2)).1)
    {l : List ℕ} (hl : l.Nodup)
    (hc : Cycle.Chain (fun a b => a ≠ b ∧ {a, b} ∈ S.faces) l)
    (hlw : ∀ u ∈ S.faces, S.label u = some ⟨2, w⟩ ↔ ∀ v ∈ u, v ∈ l)
    (hy : ∀ y, (∃ u, S.label u = some y) ↔ y = ⟨2, w⟩ ∨ y = ⟨3, r⟩)
    {n : Bool → ℕ} (hn : n false + n true ≤ l.length) (h0 : n false + n true ≠ 0)
    (X : ∀ b, Fin (n b) → C r) :
    ∃ (d : SphereDrawing P E) (hn : ∀ b, (d.marks b).length = n b), d.regions = {r} ∧
      ∀ b (i : Fin (d.marks b).length), d.sphere.label {(d.marks b)[i]} =
        some ⟨1, framedLine P E r (X b (i.cast (hn b))) h⟩ := by
  have hne {i j : Fin 4} {a b} (hij : i ≠ j) :
      (some ⟨i, a⟩ : Option (Σ i, HigherLabel P E i)) ≠ some ⟨j, b⟩ := fun h =>
    hij (congrArg Sigma.fst (Option.some.inj h))
  have hr (i : ι) : i = r ↔ ∃ u, S.label u = some ⟨3, i⟩ := by
    rw [hy]
    refine ⟨fun h => .inr (h ▸ rfl), fun h => eq_of_heq (Sigma.mk.inj_iff.1 (h.resolve_left ?_)).2⟩
    exact fun h => hne (by decide) (congrArg some h)
  have hx (u) (x : LineLabel P E) : S.label u ≠ some ⟨1, x⟩ := fun h => by
    rcases (hy _).1 ⟨u, h⟩ with h | h <;> exact hne (by decide) (congrArg some h)
  have hlw' {u} {c : WallLabel P} (h : S.label u = some ⟨2, c⟩) : ∀ v ∈ u, v ∈ l := by
    refine (hlw u (mem_faces.2 (by rw [h]; rfl))).1 (h.trans (congrArg some ?_))
    exact ((hy _).1 ⟨u, h⟩).resolve_right fun h => hne (by decide) (congrArg some h)
  have hv : ∀ v ∈ l, S.label {v} = some ⟨2, w⟩ := fun v hv => by
    obtain ⟨u, -, hu⟩ := exists_rel_of_chain hc hv
    exact (hlw {v} (mem_vertices_of_mem hu (mem_insert_self _ _))).2 (by simpa using hv)
  let marks (b : Bool) : List ℕ := if b then (l.drop (n false)).take (n true) else l.take (n false)
  have hlen (b : Bool) : (marks b).length = n b := by
    cases b <;> simp [marks] <;> omega
  have hm : marks false ++ marks true = l.take (n false + n true) := (List.take_add ..).symm
  have hnd : (marks false ++ marks true).Nodup := hm ▸ hl.sublist (List.take_sublist _ _)
  have hsub {b : Bool} {v : ℕ} (hv : v ∈ marks b) : v ∈ l := by
    refine List.mem_of_mem_take (i := n false + n true) (hm ▸ List.mem_append.2 ?_)
    cases b
    exacts [.inl hv, .inr hv]
  let e (z : Σ b, Fin (marks b).length) : ℕ := (marks z.1)[z.2]
  have he : Function.Injective e := by
    have hnd' := List.nodup_append.1 hnd
    rintro ⟨b, i⟩ ⟨b', j⟩ hij
    have hi : e ⟨b, i⟩ ∈ marks b := List.getElem_mem _
    have hj : e ⟨b', j⟩ ∈ marks b' := List.getElem_mem _
    obtain rfl : b = b' := by
      cases b <;> cases b'
      exacts [rfl, (hnd'.2.2 _ hi _ hj hij).elim, (hnd'.2.2 _ hj _ hi hij.symm).elim, rfl]
    have hb : (marks b).Nodup := by
      cases b
      exacts [hnd'.1, hnd'.2.1]
    exact congrArg _ (Fin.ext (hb.getElem_inj_iff.1 hij))
  obtain ⟨A⟩ := exists_adjacencyReading (higherData P E)
  let x (z : Σ b, Fin (marks b).length) := framedLine P E r (X z.1 (z.2.cast (hlen z.1))) h
  obtain ⟨T, hT, hTx, hTo⟩ := exists_sphere_lines A (w := w) hS univ he
    (fun z => hv _ (hsub (List.getElem_mem _))) (x := x)
    (fun z => hw ▸ fold_framedLine A _ h) fun z => if z.1 then 1 else -1
  have hlab (u : Finset ℕ) : (∃ z, u = {e z} ∧ T.label u = some ⟨1, x z⟩) ∨
      T.label u = S.label u := by
    by_cases hu : ∃ z, u = {e z}
    · obtain ⟨z, rfl⟩ := hu
      exact .inl ⟨z, rfl, (hTx z (mem_univ z)).1⟩
    · exact .inr (hTo u fun z _ hz => hu ⟨z, hz⟩).1
  have hK : Supplements.IsRealisable T := by
    refine hR.congr (Set.ext fun u => ?_) fun u _ hu => (hTo u fun z _ hz => ?_).2
    · rw [mem_faces, mem_faces]
      rcases hlab u with ⟨z, rfl, hz⟩ | hz
      · exact iff_of_true (by rw [hz]; rfl) (by rw [hv (e z) (hsub (List.getElem_mem _))]; rfl)
      · rw [hz]
        rfl
    · rw [hz, card_singleton] at hu
      exact absurd hu (by decide)
  have hwall {u : Finset ℕ} {c} (hu : T.label u = some ⟨2, c⟩) : S.label u = some ⟨2, c⟩ := by
    rcases hlab u with ⟨z, -, hz⟩ | hz
    · exact (hne (by decide) (hz.symm.trans hu)).elim
    · exact hz.symm.trans hu
  have hedge {a b : ℕ} (hab : a ≠ b) : T.label {a, b} = S.label {a, b} := by
    refine (hTo _ fun z _ hz => hab ?_).1
    have ha := hz ▸ mem_insert_self a {b}
    have hb := hz ▸ mem_insert_of_mem (mem_singleton_self b)
    exact (mem_singleton.1 ha).trans (mem_singleton.1 hb).symm
  have hgap (p u v : ℕ) (huv : u ≠ v) (hu : IsWallEdge T p u) (hv : IsWallEdge T p v) :
      {p, u, v} ∉ T.faces := fun hface => by
    obtain ⟨hpu, c, hc⟩ := hu
    obtain ⟨hpv, c', hc'⟩ := hv
    have h3 : ({p, u, v} : Finset ℕ).card = 3 := card_eq_three.2 ⟨p, u, v, hpu, hpv, huv, rfl⟩
    have hS : {p, u, v} ∈ S.faces := by
      rw [mem_faces] at hface ⊢
      rcases hlab {p, u, v} with ⟨z, hz, -⟩ | hz
      · rw [hz] at h3
        simp at h3
      · rwa [hz] at hface
    have := S.card_le <| (hlw _ hS).2 fun a ha => by
      have h₁ := hlw' (hwall hc)
      have h₂ := hlw' (hwall hc')
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at ha h₁ h₂
      rcases ha with rfl | rfl | rfl
      exacts [h₁.1, h₁.2, h₂.2]
    rw [h3] at this
    norm_num at this
  have hp (z) := (FurtherNotions.RTDefect.exists_isPuncture_iff (p := e z) hT (R := {r})
    (fun i s hs => mem_singleton.2 ((hr i).2 ⟨s, by
      rcases hlab s with ⟨z, -, hz⟩ | hz
      · exact (hne (by decide) (hz.symm.trans hs)).elim
      · exact hz.symm.trans hs⟩)) {q | q.1 ∈ marks (decide (q.2 = 1))} (hgap _)
    (if z.1 then 1 else -1)).2 (.inl ⟨⟨x z, (hTx z (mem_univ z)).1⟩, (hTx z (mem_univ z)).2⟩)
  choose Y t ends hp using hp
  obtain ⟨z₀⟩ : Nonempty (Σ b, Fin (marks b).length) := by
    rcases Nat.eq_zero_or_pos (n false) with h' | h'
    · exact ⟨⟨true, 0, by rw [hlen]; omega⟩⟩
    · exact ⟨⟨false, 0, by rw [hlen]; omega⟩⟩
  refine ⟨{ sphere := T
            mem_defectSpheres := ⟨T, rfl, hT⟩
            regions := {r}
            mem_regions := fun i => ?_
            marks := marks
            nodup_marks := hnd
            mem_marks := fun v c hc => ?_
            exists_mark := fun a b hab => ?_
            strand := fun b i => Y ⟨b, i⟩
            tangent := fun b i => t ⟨b, i⟩
            around := fun b i => ends ⟨b, i⟩
            isPuncture := fun b i => hp ⟨b, i⟩
            surface := hK.punctured hnd (fun b i => (Y ⟨b, i⟩).obj) fun b i => t ⟨b, i⟩
            isPunctured := hK.isPunctured_punctured .. }, hlen, rfl,
          fun b i => (hTx ⟨b, i⟩ (mem_univ _)).1⟩
  · rw [mem_singleton, hr]
    refine exists_congr fun s => ?_
    rcases hlab s with ⟨z, rfl, hz⟩ | hz
    · have hz' := hv (e z) (hsub (List.getElem_mem _))
      exact iff_of_false (fun h' => hne (by decide) (hz'.symm.trans h'))
        fun h' => hne (by decide) (hz.symm.trans h')
    · rw [hz]
  · rcases hlab {v} with ⟨z, hz, -⟩ | hz
    · obtain rfl := singleton_injective hz
      rw [(hTx z (mem_univ z)).2]
      have : decide ((if z.1 then 1 else -1 : ℤˣ) = 1) = z.1 := by cases z.1 <;> decide
      rw [this]
      exact List.getElem_mem _
    · exact (hx _ _ (hz.symm.trans hc)).elim
  · obtain ⟨hab, c, hc'⟩ := hab
    refine ⟨e z₀, z₀.1, List.getElem_mem _, ?_⟩
    have ha : a ∈ l := hlw' (hwall hc') a (mem_insert_self a {b})
    match l, ha, hsub (List.getElem_mem z₀.2.2 : e z₀ ∈ marks z₀.1), hc, hlw with
    | p :: l, ha, he, hc, hlw =>
      have hc : (p :: l).IsChain (IsWallEdge T) :=
        ((Cycle.chain_coe_cons _ _ _).1 hc).left_of_append.imp_of_mem_imp fun u v hu hv huv =>
          ⟨huv.1, w, (hedge huv.1).trans ((hlw _ huv.2).2
            (by simpa using ⟨List.mem_cons.1 hu, List.mem_cons.1 hv⟩))⟩
      have : Std.Symm (IsWallEdge T) := ⟨fun u v huv =>
        ⟨huv.1.symm, by rw [pair_comm]; exact huv.2⟩⟩
      have hp := hc.induction (Relation.ReflTransGen (IsWallEdge T) p) _ (fun _ _ h h' => h'.tail h)
        fun _ => .refl
      exact (symm_of (Relation.ReflTransGen (IsWallEdge T)) (hp _ ha)).trans (hp _ he)

/-- Inside a ribbon region any objects may be at the negative punctures of a sphere and any at the
positive ones.  The morphisms between their products are those of the region. -/
theorem exists_framedDrawing (h : IsRibbon (regionProduct E (insideRegions r 2)).twist)
    {n : Bool → ℕ} (X : ∀ b, Fin (n b) → C r) :
    ∃ (d : SphereDrawing P E) (hr : r ∈ d.regions) (hn : ∀ b, (d.marks b).length = n b),
      (∀ b i, Nonempty ((regionFunctor E d.regions hr).obj (X b (i.cast (hn b))) ≅ d.obj b i)) ∧
      Nonempty ((orderedTensor (X false) ⟶ orderedTensor (X true)) ≃ₗ[k]
        (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))) := by
  by_cases h0 : n false + n true = 0
  · have hn (b) : ((bulkDrawing P E r).marks b).length = n b := by
      cases b
      exacts [(Nat.add_eq_zero_iff.1 h0).1.symm, (Nat.add_eq_zero_iff.1 h0).2.symm]
    obtain ⟨hr, h₁, h₂⟩ := nonempty_linearEquiv_framedLines h
      (bulkDrawing P E r).toSphereDrawing rfl hn X fun _ i => i.elim0
    exact ⟨_, hr, hn, h₁, h₂⟩
  · obtain ⟨S, l, hS, hR, hl, hn, hc, hlw, hy⟩ := exists_wallCircle (D := higherData P E)
      (x := (transparentWall P (mem_insideRegions r 2) (mem_insideRegions r 2)).1) rfl
      (n false + n true)
    match l, hl, hn, hc, hlw with
    | p :: q :: l, hl, hn, hc, hlw =>
      obtain ⟨d, hd, hdr, hX⟩ := exists_drawing_of_circle h hS hR rfl hn
        (chain_ne_and (List.cons_ne_nil _ _) hn hc) hlw
        (fun y => (hy y).trans (or_congr_right or_self_iff)) (by omega) h0 X
      obtain ⟨hr, h₁, h₂⟩ := nonempty_linearEquiv_framedLines h d hdr hd X hX
      exact ⟨d, hr, hd, h₁, h₂⟩

end AdditionalLemmas.RTDefect

end
