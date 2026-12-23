import Canon.Lemmas.DefectTQFT.TrivialRT.FlagMembers

/-!
# The sphere of a point label of a spherical category

The points of the sphere are dual to the four faces of the tetrahedron and its arcs to the six
edges; the signs and the cyclic order of the sheets at a point are those of the line label.

## Main results

* `DefectTQFT.DatumSphere.lineCell_eq`, `DefectTQFT.DatumSphere.surfaceCell_eq`: the points and
  the arcs at them.
* `DefectTQFT.DatumSphere.exists_marking`: `edgeSlot` numbers the sheets.
* `DefectTQFT.DatumSphere.exists_joined_point`: every arc ends at a point.
-/

noncomputable section

namespace DefectTQFT.DatumSphere
open CategoryTheory MonoidalCategory Finset
universe u v v₁ u₁

/-- The numbers of the triangles' barycentres. -/
def faces₃ : Finset ℕ := {7, 11, 13, 14}

/-- A step that circles `f` positively. -/
def IsStep (f p q : ℕ) : Prop :=
  p ≠ q ∧ p ≠ f ∧ q ≠ f ∧ IsFaceChain (insert p (insert q {f})) ∧
    topValue {f} * topValue (insert p (insert q {f})) * shuffleSign {f} {p, q} *
      (if p < q then 1 else -1) = 1

/-- The barycentre `e` is that of an edge of the face `f`. -/
def IsEdgeOf (f e : ℕ) : Prop :=
  IsFaceChain {f, e} ∧ (faceVertices e).card = 2

/-- The signs opposite to those of the sheets, which are negative for the edge between the least and
the greatest vertex only. -/
theorem sheets_table : ∀ f ∈ faces₃, ∀ e ∈ range 15, IsEdgeOf f e →
    edgeSlot f e < 3 ∧ topValue {f} * topValue {f, e} * shuffleSign {f} {e} =
      (if edgeSlot f e = 0 then 1 else -1) := by
  unfold IsEdgeOf faces₃; decide +kernel

/-- Turning positively from an edge one meets the edge of the next slot. -/
theorem turn_table : ∀ f ∈ faces₃, ∀ e ∈ range 15, IsEdgeOf f e → ∀ v ∈ range 15, IsStep f e v →
    ¬ IsEdgeOf f v ∧ ∀ q ∈ range 15, IsStep f v q →
      IsEdgeOf f q ∧ edgeSlot f q = (edgeSlot f e + 1) % 3 := by
  unfold IsEdgeOf IsStep faces₃; decide +kernel

/-- Every slot has exactly one edge. -/
theorem slot_table : ∀ f ∈ faces₃, ∀ i < 3, ∃ e ∈ range 15, IsEdgeOf f e ∧ edgeSlot f e = i ∧
    ∀ e' ∈ range 15, IsEdgeOf f e' → edgeSlot f e' = i → e' = e := by
  unfold IsEdgeOf faces₃; decide +kernel

section Marking

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C) (ψ : Fin N → kˣ) (φ : kˣ)

/-- The sphere of the point labels of the datum. -/
abbrev datumSphere : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1 :=
  tetrahedronSphere (L := trivialRTLabels k PEmpty.{u + 2}) (ULift.up φ) (sphericalSurface ψ φ)
    (sphericalLine S ψ φ)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The orientation of a top simplex of the sphere. -/
theorem orient_datumSphere {u : Finset ℕ} {x : Σ i, trivialRTLabels k PEmpty.{u + 2} i}
    (hx : (datumSphere S ψ φ).label u = some x) (hc : u.card + 1 = x.1 + 1) :
    (datumSphere S ψ φ).orient u = topValue u := by
  have hu : u ⊆ range 16 := fun m hm => by
    by_cases h : IsFaceChain u
    · exact mem_range.2 (by have := h.2 m hm; omega)
    · simp [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_neg h] at hx
  exact (if_pos ⟨x, hx, hc⟩).trans (topValue_eq hu)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The points are dual to the four faces and carry the line label. -/
theorem lineCell_eq (p : LineCell (datumSphere S ψ φ)) :
    p.label = sphericalLine S ψ φ ∧ ∃ f ∈ faces₃, p.cell = {f} := by
  obtain ⟨cell, label, heq, hcard, rfl⟩ := LineCell.exists_eq_mk p
  obtain ⟨f, rfl⟩ := card_eq_one.1 (show cell.card = 1 by omega)
  by_cases h : IsFaceChain {f}
  swap
  · simp [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_neg h] at heq
  simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos h, min'_singleton,
    Option.some_inj] at heq
  have key : ∀ g < 15, IsFaceChain {g} → (faceVertices g).card = 3 → g ∈ faces₃ := by
    unfold faces₃; decide +kernel
  split_ifs at heq with h1 h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) heq) (by simp)
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) heq) (by simp)
  · obtain ⟨-, h14, -⟩ := h.2 f (mem_singleton_self f)
    have h3 := h.card_add_card_le
    rw [card_singleton, min'_singleton] at h3
    have h0 : ∀ g < 15, 1 ≤ g → 1 ≤ (faceVertices g).card := by decide +kernel
    have := h0 f (by omega) (h.2 f (mem_singleton_self f)).1
    exact ⟨(eq_of_heq (Sigma.mk.inj_iff.1 heq).2).symm, f, key f (by omega) h (by omega), rfl⟩

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- An arc at a point comes from an edge of the face and carries the surface label. -/
theorem surfaceCell_eq {f : ℕ} (hf : f ∈ faces₃) (t : SurfaceCell (datumSphere S ψ φ))
    (hft : f ∈ t.cell) :
    t.label = sphericalSurface ψ φ ∧ ∃ e ∈ range 15, e ≠ f ∧ IsEdgeOf f e ∧ t.cell = {f, e} := by
  obtain ⟨cell, label, heq, hcard, rfl⟩ := SurfaceCell.exists_eq_mk t
  replace hft : f ∈ cell := hft
  by_cases h : IsFaceChain cell
  swap
  · simp [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_neg h] at heq
  simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos h, Option.some_inj] at heq
  split_ifs at heq with h1 h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) heq) (by simp)
  · have hlab : label = sphericalSurface ψ φ := (eq_of_heq (Sigma.mk.inj_iff.1 heq).2).symm
    obtain ⟨e, he⟩ := card_eq_one.1 (show (cell.erase f).card = 1 by
      rw [card_erase_of_mem hft]; omega)
    have hcell : cell = {f, e} := by
      rw [← insert_erase hft, he]
    subst hcell
    have hef : e ≠ f := (mem_erase.1 (he.symm ▸ mem_singleton_self e)).1
    have key : ∀ f ∈ faces₃, ∀ e < 15, IsFaceChain {f, e} → e ≠ f →
        (faceVertices e).card ≤ 2 ∧ faceVertices (min f e) = faceVertices e := by
      unfold faces₃; decide +kernel
    have he15 : e < 15 := by
      have := h.2 e (by simp)
      omega
    have hmin : ({f, e} : Finset ℕ).min' h.1 = min f e := by
      simp [min'_insert]
    rw [hmin, (key f hf e he15 h hef).2] at h2
    exact ⟨hlab, e, mem_range.2 he15, hef,
      ⟨h, h2⟩, rfl⟩
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) heq) (by simp)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- At every point of the sphere of the datum the sheets can be numbered as in
the line label: `edgeSlot` is a marking. -/
theorem exists_marking (p : LineCell (datumSphere S ψ φ)) :
    ∃ m : Marking p, ∀ t, ∀ f ∈ p.cell, ∀ e ∈ t.1.cell, e ≠ f →
      ((m.number t : Fin p.label.size) : ℕ) = edgeSlot f e := by
  classical
  obtain ⟨hlab, f, hf, hcell⟩ := lineCell_eq S ψ φ p
  obtain ⟨cell, label, heq, hcard, rfl⟩ := LineCell.exists_eq_mk p
  simp only [LineCell.label_mk, LineCell.cell_mk] at hlab hcell
  subst hlab hcell
  have hedge : ∀ t : {t : SurfaceCell (datumSphere S ψ φ) // ({f} : Finset ℕ) ⊆ t.cell},
      ∃ e, t.1.label = sphericalSurface ψ φ ∧ e ∈ range 15 ∧ e ≠ f ∧ IsEdgeOf f e ∧
        t.1.cell = {f, e} := fun t => by
    obtain ⟨hl, e, he, hne, hE, ht⟩ := surfaceCell_eq S ψ φ hf t.1 (singleton_subset_iff.1 t.2)
    exact ⟨e, hl, he, hne, hE, ht⟩
  choose edge hl he hne hE ht using hedge
  have honly : ∀ t e, e ∈ t.1.cell → e ≠ f → edge t = e := fun t e h h' => by
    rw [ht t] at h
    simp only [mem_insert, mem_singleton] at h
    exact (h.resolve_left h').symm
  let num : {t : SurfaceCell (datumSphere S ψ φ) // ({f} : Finset ℕ) ⊆ t.cell} → Fin 3 := fun t =>
    ⟨edgeSlot f (edge t), (sheets_table f hf _ (he t) (hE t)).1⟩
  have hnum : Function.Bijective num := by
    refine ⟨fun t t' h => ?_, fun i => ?_⟩
    · obtain ⟨e, -, -, -, huniq⟩ := slot_table f hf _ (num t).isLt
      have h1 := huniq _ (he t) (hE t) rfl
      have h2 := huniq _ (he t') (hE t') (congrArg Fin.val h).symm
      exact Subtype.ext (SurfaceCell.ext_cell (by rw [ht t, ht t', h1, h2]))
    · obtain ⟨e, he', hE', hslot, -⟩ := slot_table f hf _ i.isLt
      have key : ∀ g ∈ faces₃, ∀ e < 15, IsEdgeOf g e → e ≠ g ∧ faceVertices (min g e) =
          faceVertices e := by
        unfold IsEdgeOf faces₃; decide +kernel
      obtain ⟨hef, hmin⟩ := key f hf e (mem_range.1 he') hE'
      have hm : ({f, e} : Finset ℕ).min' hE'.1.1 = min f e := by simp [min'_insert]
      let t : SurfaceCell (datumSphere S ψ φ) :=
        SurfaceCell.mk {f, e} (sphericalSurface ψ φ) (by
            simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos hE'.1, hm, hmin,
              hE'.2]
            rfl) (by simp [card_pair (Ne.symm hef)])
      let t' : {t : SurfaceCell (datumSphere S ψ φ) // ({f} : Finset ℕ) ⊆ t.cell} :=
        ⟨t, by simp [t]⟩
      refine ⟨t', Fin.ext ?_⟩
      change edgeSlot f (edge t') = i
      rw [honly t' e (by simp [t', t]) hef, hslot]
  refine ⟨⟨Equiv.ofBijective num hnum, fun t => ?_, fun t t' hnext => ?_⟩,
    fun t g hg e he' hge => ?_⟩
  · have hsurf : (datumSphere S ψ φ).orient t.1.cell = topValue {f, edge t} := by
      rw [orient_datumSphere S ψ φ t.1.label_eq (by simpa using t.1.card_eq), ht t]
    have hline : (datumSphere S ψ φ).orient {f} = topValue {f} :=
      orient_datumSphere S ψ φ heq (by simp)
    have hd : t.1.cell \ {f} = {edge t} := by
      rw [ht t]
      ext a
      simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h ▸ hne t⟩⟩
    change (sphericalLine S ψ φ).sheet (num t) = _
    simp only [sphericalLine, sheetSign, LineCell.cell_mk, hsurf, hline, hd, hl t, num, Fin.ext_iff,
      Fin.val_zero, pow_one, neg_mul, one_mul,
      (sheets_table f hf _ (he t) (hE t)).2]
    split_ifs <;> simp
  · obtain ⟨-, -, a, q, r, ha, hq, hpath, hturn⟩ := hnext
    have hstep : ∀ x y, IsTurn (LineCell.mk {f} _ heq hcard : LineCell (datumSphere S ψ φ)) x y →
        IsStep f x y ∧ x ∈ range 15 ∧ y ∈ range 15 := fun x y hxy => by
      obtain ⟨hne', hx, hy, hsome, hsign⟩ := hxy
      simp only [LineCell.cell_mk] at hx hy hsome hsign
      by_cases h : IsFaceChain (insert x (insert y {f}))
      swap
      · simp [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_neg h] at hsome
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
      have hx' : x ≠ f := fun h' => hx (by simp [h'])
      have hy' : y ≠ f := fun h' => hy (by simp [h'])
      have hcard3 : (insert x (insert y ({f} : Finset ℕ))).card = 3 := by
        rw [card_insert_of_notMem (by simp [hne', hx']),
          card_insert_of_notMem (by simp [hy']), card_singleton]
      have hle := (datumSphere S ψ φ).card_le hz
      rw [orient_datumSphere S ψ φ heq (by simp),
        orient_datumSphere S ψ φ hz (by rw [hcard3] at hle ⊢; omega)] at hsign
      exact ⟨⟨hne', hx', hy', h, hsign⟩,
        mem_range.2 (by have := h.2 x (by simp); omega),
        mem_range.2 (by have := h.2 y (by simp); omega)⟩
    have hae : a = edge t ∨ a = f := by
      have : a ∈ ({f, edge t} : Finset ℕ) := ht t ▸ ha ▸ mem_insert_self a _
      simpa [or_comm] using this
    have hqe : q = edge t' ∨ q = f := by
      have : q ∈ ({f, edge t'} : Finset ℕ) := ht t' ▸ hq ▸ mem_insert_self q _
      simpa [or_comm] using this
    obtain ⟨hst, -, hq15⟩ := hstep _ _ hturn
    rcases hqe with rfl | rfl
    swap
    · exact absurd rfl hst.2.2.1
    rcases hpath.cases_head with rfl | ⟨v, ⟨hv, hfree⟩, hrest⟩
    · rcases hae with rfl | rfl
      · exact absurd (hE t') (turn_table f hf _ (he t) (hE t) _ hq15 hst).1
      · exact absurd rfl hst.2.1
    obtain ⟨hsv, -, hv15⟩ := hstep _ _ hv
    rcases hae with rfl | rfl
    swap
    · exact absurd rfl hsv.2.1
    obtain ⟨-, hnext'⟩ := turn_table f hf _ (he t) (hE t) _ hv15 hsv
    rcases hrest.cases_head with rfl | ⟨w, ⟨hw, hfree'⟩, -⟩
    · obtain ⟨-, hslot⟩ := hnext' _ hq15 hst
      refine Fin.ext ?_
      change edgeSlot f (edge t') = ((finRotate 3 (num t) : Fin 3) : ℕ)
      rw [hslot, finRotate_apply, Fin.val_add]
      rfl
    · obtain ⟨hsw, -, hw15⟩ := hstep _ _ hw
      obtain ⟨hEw, -⟩ := hnext' _ hw15 hsw
      have key : ∀ g ∈ faces₃, ∀ e < 15, IsEdgeOf g e → faceVertices (min g e) =
          faceVertices e := by
        unfold IsEdgeOf faces₃; decide +kernel
      have hm : ({f, w} : Finset ℕ).min' hEw.1.1 = min f w := by simp [min'_insert]
      refine absurd ?_ (hfree'
        (SurfaceCell.mk {f, w} (sphericalSurface ψ φ) (by
            simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos hEw.1, hm,
              key f hf w (mem_range.1 hw15) hEw, hEw.2]
            rfl) (by simp [card_pair (Ne.symm hsw.2.2.1)])))
      exact pair_comm f w
  · obtain rfl := mem_singleton.1 hg
    change edgeSlot g (edge t) = edgeSlot g e
    rw [honly t e he' hge]
omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- Every arc of the sphere ends at a point. -/
theorem exists_joined_point (t : SurfaceCell (datumSphere S ψ φ)) :
    ∃ (p : LineCell (datumSphere S ψ φ)) (t' : SurfaceCell (datumSphere S ψ φ)),
      p.cell ⊆ t'.cell ∧ SurfaceJoined (datumSphere S ψ φ) ∅ t t' := by
  obtain ⟨cell, label, heq, hcard, rfl⟩ := SurfaceCell.exists_eq_mk t
  by_cases h : IsFaceChain cell
  swap
  · simp [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_neg h] at heq
  have key : ∀ u ∈ (range 15).powersetCard 2, IsFaceChain u → (∀ m ∈ u, 2 ≤ (faceVertices m).card) →
      ∃ f ∈ u, IsFaceChain {f} ∧ (faceVertices f).card = 3 := by
    decide +kernel
  have hmin : ∀ m ∈ cell, 2 ≤ (faceVertices m).card := fun m hm => by
    have hs := (h.2 _ (cell.min'_mem h.1)).2.2 m hm (cell.min'_le m hm)
    refine le_trans ?_ (card_le_card hs)
    have h0 : ∀ g < 15, 1 ≤ g → 1 ≤ (faceVertices g).card := by decide +kernel
    have := h0 _ (by have := h.2 _ (cell.min'_mem h.1); omega) (h.2 _ (cell.min'_mem h.1)).1
    have he := heq
    simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos h, Option.some_inj] at he
    split_ifs at he with h1 h2
    · exact absurd (congrArg (fun z => (z.1 : Fin 4)) he) (by simp)
    · omega
    · omega
  obtain ⟨f, hf, hfc, hf3⟩ := key cell (mem_powersetCard.2 ⟨fun m hm => mem_range.2 (by
    have := h.2 m hm; omega), by omega⟩) h hmin
  refine ⟨LineCell.mk {f} (sphericalLine S ψ φ) ?_ (by simp),
    SurfaceCell.mk cell label heq hcard, singleton_subset_iff.2 ?_, Relation.ReflTransGen.refl⟩
  swap
  · exact hf
  simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos hfc, min'_singleton, hf3]
  rfl

end Marking

end DefectTQFT.DatumSphere

end
