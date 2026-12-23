import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts

/-!
# The cells of a decorated dual in dimension three

In the decorated dual of a complex of dimension three the triangles of surfaces are the chains
of an edge, a triangle and a tetrahedron, the edges of lines those of a triangle and a
tetrahedron, and the orientations of the cells in one tetrahedron are its sign times signs that
depend on the positions of the vertices only.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main definitions

* `DefectTQFT.DualCells.chainCell c`: the simplex of the subdivision of a chain of faces.

## Main results

* `DefectTQFT.DualCells.label_chainCell`, `exists_chainCell`: the labelled simplices.
* `DefectTQFT.DualCells.exists_lineChain`, `exists_surfaceChain`: the cells.
* `DefectTQFT.DualCells.orient_chainCell`: their orientations.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT.DualCells

variable {N : ℕ}

/-- The simplex of the subdivision of a chain of faces. -/
def chainCell (c : Finset (Finset (Fin N))) : Finset ℕ := c.image barycentreNumber

/-- The numbers of barycentres determine the sets. -/
theorem barycentreNumber_inj {s t : Finset (Fin N)} :
    barycentreNumber s = barycentreNumber t ↔ s = t :=
  ⟨fun h => by rw [← vertexSetOf_barycentreNumber s, h, vertexSetOf_barycentreNumber],
    fun h => h ▸ rfl⟩

/-- A barycentre comes before those of the sets around it. -/
theorem barycentreNumber_lt_of_ssubset {s t : Finset (Fin N)} (h : s ⊂ t) :
    barycentreNumber s < barycentreNumber t := by
  obtain ⟨x, hx, hxs⟩ := exists_of_ssubset h
  exact sum_lt_sum_of_subset h.subset hx hxs (by positivity) fun j _ _ => Nat.zero_le _

/-- The chain of the simplex of a chain. -/
theorem chainOf_chainCell (c : Finset (Finset (Fin N))) : chainOf N (chainCell c) = c := by
  rw [chainOf, chainCell, image_image]
  simp [Function.comp_def, vertexSetOf_barycentreNumber]

/-- Simplices of chains are as large as the chains. -/
theorem card_chainCell (c : Finset (Finset (Fin N))) : (chainCell c).card = c.card :=
  card_image_of_injective _ fun _ _ => barycentreNumber_inj.1

/-- Membership in the simplex of a chain. -/
theorem barycentreNumber_mem_chainCell {s : Finset (Fin N)} {c : Finset (Finset (Fin N))} :
    barycentreNumber s ∈ chainCell c ↔ s ∈ c :=
  ⟨fun h => by
    obtain ⟨t, ht, hts⟩ := mem_image.1 h
    exact barycentreNumber_inj.1 hts ▸ ht, fun h => mem_image_of_mem _ h⟩

/-- Inclusion of the simplices of chains. -/
theorem chainCell_subset_chainCell {c d : Finset (Finset (Fin N))} :
    chainCell c ⊆ chainCell d ↔ c ⊆ d :=
  ⟨fun h _ hs => barycentreNumber_mem_chainCell.1 (h (barycentreNumber_mem_chainCell.2 hs)),
    fun h => image_subset_image h⟩

variable (K : PreAbstractSimplicialComplex (Fin N)) (sgn : Finset (Fin N) → ℤˣ)
  {k : Type u} [Field k] (A : OrbifoldLabels (trivialRTData k))

/-- The label of the simplex of a chain of small faces. -/
theorem label_chainCell {c : Finset (Finset (Fin N))}
    (hc : c ∈ (barycentricSubdivision K).faces) (hcard : ∀ s ∈ c, s.card ≤ 4) :
    (A.dualComplex 0 K sgn).label (chainCell c) =
      some (A.stratum (dualCell c).card (sgn (dualCell c))) := by
  have h : IsNumberedChain K (chainCell c) ∧
      ∀ s ∈ chainOf N (chainCell c), s.card + 0 ≤ 3 + 1 := by
    refine ⟨⟨fun m hm => ?_, (chainOf_chainCell c).symm ▸ hc⟩, ?_⟩
    · obtain ⟨s, -, rfl⟩ := mem_image.1 hm
      rw [vertexSetOf_barycentreNumber]
    · rw [chainOf_chainCell]
      simpa using hcard
  change A.dualLabel 0 K sgn (chainCell c) = _
  rw [OrbifoldLabels.dualLabel, if_pos h, chainOf_chainCell]

/-- A labelled simplex is that of a chain of small faces. -/
theorem exists_chainCell {u : Finset ℕ} {x : Σ i, (trivialRTData k).Label i}
    (hu : (A.dualComplex 0 K sgn).label u = some x) :
    ∃ c, u = chainCell c ∧ c ∈ (barycentricSubdivision K).faces ∧ (∀ s ∈ c, s.card ≤ 4) ∧
      x = A.stratum (dualCell c).card (sgn (dualCell c)) := by
  change A.dualLabel 0 K sgn u = some x at hu
  rw [OrbifoldLabels.dualLabel] at hu
  split_ifs at hu with h
  · refine ⟨chainOf N u, ?_, h.1.2, fun s hs => by simpa using h.2 s hs, (Option.some.inj hu).symm⟩
    rw [chainCell, chainOf, image_image]
    exact ((image_congr fun m hm => h.1.1 m hm).trans image_id).symm

omit sgn in
/-- The least member of a chain lies in it and below its members. -/
theorem dualCell_mem_subset {c : Finset (Finset (Fin N))}
    (hc : c ∈ (barycentricSubdivision K).faces) :
    dualCell c ∈ c ∧ ∀ s ∈ c, dualCell c ⊆ s :=
  dualCell_spec hc.2.2 hc.1

omit sgn in
/-- The least member of a chain given by its first set. -/
theorem dualCell_eq {c : Finset (Finset (Fin N))} (hc : c ∈ (barycentricSubdivision K).faces)
    {a : Finset (Fin N)} (ha : a ∈ c) (hle : ∀ s ∈ c, a ⊆ s) : dualCell c = a :=
  ((dualCell_mem_subset K hc).2 a ha).antisymm (hle _ (dualCell_mem_subset K hc).1)

/-- The index of the stratum dual to a face with `p` vertices. -/
theorem stratum_fst {p : ℕ} (hp : 0 < p) (h : p ≤ 4) (ε : ℤˣ) :
    ((A.stratum p ε).1 : ℕ) = 4 - p := by
  interval_cases p <;> rfl

section Chains

/-- A line cell is a triangle and a tetrahedron around it. -/
theorem exists_lineChain (e : LineCell (A.dualComplex 0 K sgn)) :
    ∃ T σ, σ ∈ K.faces ∧ T.card = 3 ∧ σ.card = 4 ∧ T ⊆ σ ∧
      e.cell = chainCell {T, σ} ∧ e.label = A.label 0 := by
  obtain ⟨c, hu, hc, hsmall, hx⟩ := exists_chainCell K sgn A e.label_eq
  obtain ⟨hmem, hle⟩ := dualCell_mem_subset K hc
  have hne : (dualCell c).Nonempty := (K.isRelLowerSet_faces (hc.2.1 _ hmem)).1
  have hp : (dualCell c).card = 3 := by
    have := congrArg (fun z => (z.1 : ℕ)) hx
    simp only [stratum_fst A hne.card_pos (hsmall _ hmem)] at this
    change (1 : ℕ) = _ at this
    omega
  have h2 : c.card = 2 := by
    have := e.card_eq
    rw [hu, card_chainCell] at this
    omega
  obtain ⟨σ, hσ⟩ := card_eq_one.1 (show (c.erase (dualCell c)).card = 1 by
    rw [card_erase_of_mem hmem, h2])
  have hσc : σ ∈ c := mem_of_mem_erase (hσ.symm ▸ mem_singleton_self σ)
  have hne' : dualCell c ≠ σ := Ne.symm
    (mem_erase.1 (hσ.symm ▸ mem_singleton_self σ : σ ∈ c.erase (dualCell c))).1
  have hlt := card_lt_card ((hle σ hσc).ssubset_of_ne hne')
  have := hsmall σ hσc
  refine ⟨dualCell c, σ, hc.2.1 σ hσc, hp, by omega, hle σ hσc, ?_, ?_⟩
  · rw [hu, ← hσ, insert_erase hmem]
  · rw [hp, show A.stratum 3 (sgn (dualCell c)) = ⟨1, A.label 0⟩ from rfl] at hx
    exact eq_of_heq (Sigma.ext_iff.1 hx).2

/-- A surface cell is an edge, a triangle and a tetrahedron around it. -/
theorem exists_surfaceChain (t : SurfaceCell (A.dualComplex 0 K sgn)) :
    ∃ e T σ, σ ∈ K.faces ∧ e.card = 2 ∧ T.card = 3 ∧ σ.card = 4 ∧ e ⊆ T ∧ T ⊆ σ ∧
      t.cell = chainCell {e, T, σ} ∧ t.label = A.label 1 := by
  obtain ⟨c, hu, hc, hsmall, hx⟩ := exists_chainCell K sgn A t.label_eq
  obtain ⟨hmem, hle⟩ := dualCell_mem_subset K hc
  have hne : (dualCell c).Nonempty := (K.isRelLowerSet_faces (hc.2.1 _ hmem)).1
  have hp : (dualCell c).card = 2 := by
    have := congrArg (fun z => (z.1 : ℕ)) hx
    simp only [stratum_fst A hne.card_pos (hsmall _ hmem)] at this
    change (2 : ℕ) = _ at this
    omega
  have h3 : c.card = 3 := by
    have := t.card_eq
    rw [hu, card_chainCell] at this
    omega
  obtain ⟨T, σ, hTσ, hrest⟩ := card_eq_two.1 (show (c.erase (dualCell c)).card = 2 by
    rw [card_erase_of_mem hmem, h3])
  wlog hsub : T ⊆ σ generalizing T σ
  · have hT : T ∈ c := mem_of_mem_erase (by rw [hrest]; simp : T ∈ c.erase (dualCell c))
    have hσ : σ ∈ c := mem_of_mem_erase (by rw [hrest]; simp : σ ∈ c.erase (dualCell c))
    exact this σ T hTσ.symm (hrest.trans (pair_comm T σ))
      (((hc.2.2.total hT hσ).resolve_left hsub))
  have hT : T ∈ c.erase (dualCell c) := by rw [hrest]; simp
  have hσ : σ ∈ c.erase (dualCell c) := by rw [hrest]; simp
  have h1 := card_lt_card ((hle T (mem_of_mem_erase hT)).ssubset_of_ne (mem_erase.1 hT).1.symm)
  have h2 := card_lt_card (hsub.ssubset_of_ne hTσ)
  have := hsmall σ (mem_of_mem_erase hσ)
  refine ⟨dualCell c, T, σ, hc.2.1 σ (mem_of_mem_erase hσ), hp, by omega, by omega,
    hle T (mem_of_mem_erase hT), hsub, ?_, ?_⟩
  · rw [hu, ← hrest, insert_erase hmem]
  · rw [hp, show A.stratum 2 (sgn (dualCell c)) = ⟨2, A.label 1⟩ from rfl] at hx
    exact eq_of_heq (Sigma.ext_iff.1 hx).2

variable {K}

/-- A chain below a tetrahedron is a chain of faces. -/
theorem mem_subdivision {σ : Finset (Fin N)} (hσ : σ ∈ K.faces) {c : Finset (Finset (Fin N))}
    (hne : c.Nonempty) (hc : IsChain (· ⊆ ·) (c : Set (Finset (Fin N))))
    (hsub : ∀ s ∈ c, s ⊆ σ ∧ s.Nonempty) :
    c ∈ (barycentricSubdivision K).faces :=
  ⟨hne, fun s hs => (K.isRelLowerSet_faces hσ).2 (hsub s hs).1 (hsub s hs).2, hc⟩

variable {T σ e : Finset (Fin N)}

/-- The simplex of a triangle and a tetrahedron is an edge of a line. -/
theorem exists_lineCell (hσ : σ ∈ K.faces) (hT : T.card = 3) (h4 : σ.card = 4) (hsub : T ⊆ σ) :
    ∃ l : LineCell (A.dualComplex 0 K sgn), l.cell = chainCell {T, σ} := by
  have hne : T ≠ σ := fun h => by rw [h, h4] at hT; omega
  have hc : ({T, σ} : Finset (Finset (Fin N))) ∈ (barycentricSubdivision K).faces :=
    mem_subdivision hσ (insert_nonempty _ _)
      (by
        intro a ha b hb hab
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [absurd rfl hab, Or.inl hsub, Or.inr hsub, absurd rfl hab])
      (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
          exact ⟨⟨hsub, card_pos.1 (by omega)⟩, subset_rfl, card_pos.1 (by omega)⟩)
  have hlab := label_chainCell K sgn A hc (by simp [hT, h4])
  rw [dualCell_eq K hc (mem_insert_self _ _) (by simp [hsub]), hT] at hlab
  exact ⟨LineCell.mk _ _ hlab (by rw [card_chainCell, card_pair hne]), rfl⟩

/-- The simplex of an edge, a triangle and a tetrahedron is a triangle of a surface. -/
theorem exists_surfaceCell (hσ : σ ∈ K.faces) (he : e.card = 2) (hT : T.card = 3)
    (h4 : σ.card = 4) (heT : e ⊆ T) (hTσ : T ⊆ σ) :
    ∃ t : SurfaceCell (A.dualComplex 0 K sgn), t.cell = chainCell {e, T, σ} := by
  have h1 : e ≠ T := fun h => by rw [h, hT] at he; omega
  have h2 : e ≠ σ := fun h => by rw [h, h4] at he; omega
  have h3 : T ≠ σ := fun h => by rw [h, h4] at hT; omega
  have hc : ({e, T, σ} : Finset (Finset (Fin N))) ∈ (barycentricSubdivision K).faces :=
    mem_subdivision hσ (insert_nonempty _ _)
      (by
        intro a ha b hb _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first
          | exact Or.inl subset_rfl | exact Or.inl heT | exact Or.inr heT | exact Or.inl hTσ
          | exact Or.inr hTσ | exact Or.inl (heT.trans hTσ) | exact Or.inr (heT.trans hTσ))
      (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
          exact ⟨⟨heT.trans hTσ, card_pos.1 (by omega)⟩, ⟨hTσ, card_pos.1 (by omega)⟩,
            subset_rfl, card_pos.1 (by omega)⟩)
  have hlab := label_chainCell K sgn A hc (by simp [he, hT, h4])
  rw [dualCell_eq K hc (mem_insert_self _ _) (by simp [heT, heT.trans hTσ]), he] at hlab
  exact ⟨SurfaceCell.mk _ _ hlab (by simp [card_chainCell, h1, h2, h3]), rfl⟩

end Chains

section Orientation

/-- The orientation of a flag that ends at a tetrahedron. -/
theorem dualOrientation_map {σ : Finset (Fin N)} (h4 : σ.card = 4)
    (l : List (Finset (Fin 4))) (hne : l ≠ []) (hfull : (flagList ∅ l).toFinset = univ) :
    dualOrientation sgn (l.map (Finset.image (σ.orderEmbOfFin h4))) =
      sgn σ * dualOrientation (fun _ => 1) l := by
  set ι := σ.orderEmbOfFin h4
  have hfl : flagList ∅ (l.map (Finset.image ι)) = (flagList ∅ l).map ι := by
    have := flagList_map (U := (univ : Finset (Fin 4))) (ι.strictMono.strictMonoOn _) l ∅
      (subset_univ _) fun s _ => subset_univ _
    rwa [image_empty] at this
  obtain ⟨s, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [dualOrientation, dualOrientation, List.map_cons, flagSign, flagSign]
  rw [List.map_cons] at hfl
  rw [hfl, List.length_map, card_image_of_injective _ ι.injective, listingSign,
    listingSign, inversions_map_of_strictMono ι.strictMono, one_mul]
  have : ((flagList ∅ (s :: l)).map ι).toFinset = σ := by
    rw [← image_orderEmbOfFin_univ σ h4, ← hfull]
    ext x
    simp [ι]
  rw [this, mul_left_comm]

/-- The orientation of the simplex of a top flag of a tetrahedron of the complex. -/
theorem orient_chainCell {σ : Finset (Fin N)} (hσ : σ ∈ K.faces) (h4 : σ.card = 4)
    (l : List (Finset (Fin 4))) (hl : l.Pairwise (· ⊂ ·)) (hne : ∀ s ∈ l, s.Nonempty)
    {a : Finset (Fin 4)} (hhd : l.head? = some a) (htop : l.length + a.card = 5)
    (hfull : (flagList ∅ l).toFinset = univ) :
    (A.dualComplex 0 K sgn).orient
        (chainCell ((l.map (Finset.image (σ.orderEmbOfFin h4))).toFinset)) =
      sgn σ * dualOrientation (fun _ => 1) l := by
  set ι := σ.orderEmbOfFin h4
  set L := l.map (Finset.image ι)
  have hL : L.Pairwise (· ⊂ ·) := List.pairwise_map.2 (hl.imp fun {x y} h =>
    ⟨image_subset_image h.subset, fun hs => h.2 fun z hz => by
      obtain ⟨w, hw, hwz⟩ := mem_image.1 (hs (mem_image_of_mem ι hz))
      exact ι.injective hwz ▸ hw⟩)
  obtain ⟨m, rfl⟩ : ∃ m, l = a :: m := by
    cases l with
    | nil => simp at hhd
    | cons b m => exact ⟨m, by simp only [List.head?_cons, Option.some.injEq] at hhd; rw [hhd]⟩
  have hnd : L.Nodup := hL.imp fun h => h.ne
  have hc : L.toFinset ∈ (barycentricSubdivision K).faces := by
    refine mem_subdivision hσ ⟨_, List.mem_toFinset.2 (List.mem_cons_self ..)⟩ ?_ fun s hs => ?_
    · intro x hx y hy hxy
      rw [mem_coe, List.mem_toFinset] at hx hy
      have h : L.Pairwise fun x y => x ⊆ y ∨ y ⊆ x := hL.imp fun h => Or.inl h.subset
      have hs : Std.Symm fun x y : Finset (Fin N) => x ⊆ y ∨ y ⊆ x := ⟨fun _ _ => Or.symm⟩
      exact h.forall hx hy hxy
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
      refine ⟨fun y hy => ?_, (hne x hx).image _⟩
      obtain ⟨z, -, rfl⟩ := mem_image.1 hy
      exact orderEmbOfFin_mem σ h4 z
  have hhead : dualCell L.toFinset = a.image ι := by
    refine dualCell_eq K hc (List.mem_toFinset.2 (List.mem_cons_self ..)) fun s hs => ?_
    rw [List.mem_toFinset] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact subset_rfl
    · exact ((List.pairwise_cons.1 hL).1 s hs).subset
  have hsmall : ∀ s ∈ L.toFinset, s.card ≤ 4 := fun s hs => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
    exact card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin 4).le)
  have ha : (a.image ι).card = a.card := card_image_of_injective _ ι.injective
  have hapos : 0 < a.card := (hne a (List.mem_cons_self ..)).card_pos
  have hlab := label_chainCell K sgn A hc hsmall
  rw [hhead, ha] at hlab
  have ha4 : a.card ≤ 4 := (card_le_univ a).trans (Fintype.card_fin 4).le
  have htop' : ∃ x, (A.dualComplex 0 K sgn).label (chainCell L.toFinset) = some x ∧
      (chainCell L.toFinset).card + 0 = x.1 + 1 := by
    refine ⟨_, hlab, ?_⟩
    rw [stratum_fst A hapos ha4, card_chainCell, List.toFinset_card_of_nodup hnd, List.length_map]
    omega
  simp only [OrbifoldLabels.dualComplex] at htop' ⊢
  rw [StratifiedComplex.topOrient, if_pos htop', chainOf_chainCell]
  have hsort : (chainCell L.toFinset).sort (· ≤ ·) = L.map barycentreNumber := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
      (List.pairwise_map.2 (hL.imp fun h => (barycentreNumber_lt_of_ssubset h).le)) ?_
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (hnd.map fun _ _ => barycentreNumber_inj.1)).2 fun x => ?_
    simp [chainCell]
  have hid : vertexSetOf N ∘ barycentreNumber = id := funext vertexSetOf_barycentreNumber
  rw [hsort, List.map_map, hid, List.map_id, hhead, ha,
    dualOrientation_map sgn h4 _ (List.cons_ne_nil _ _) hfull]
  simp [endFactor]

end Orientation

end DefectTQFT.DualCells
