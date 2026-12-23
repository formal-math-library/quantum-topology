import Canon.CobordismLow.DimensionOne.Proofs.Pairing.EdgeFibre

/-!
# The steps between the boundary and the cell of the universal property

Over the base of the cell of the universal property its start, the vertex `0`, is added first.
Over the start the boundary adds the folded edge from the vertex `0` to the apex, and the cell,
locally, the edge of the child from `0` to `1`; both are attached along their ends.

## Main definitions

* `CobordismLow.DimensionOne.baseWith`: the base with a set of faces before the apex.
* `CobordismLow.DimensionOne.startPart`, `childPart`: the start, and the start with the child.

## Main results

* `CobordismLow.DimensionOne.isPushout_outerBoundary_edge`, `isPushout_childPart_edge`: the two
  edges are attached along their ends.
* `CobordismLow.DimensionOne.isLocal_childPart`: the start with the child is local in the cell.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne

open Local

/-- Attaching along a map with given preimage. -/
theorem Sub.isPushout_attach_of_preimage_eq {P F : Diagram} (φ : P ⟶ F) {V W : Sub F}
    {r : Sub P} (hr : Sub.preimage φ V = r) (hVW : V ≤ W)
    (hφ : ∀ {d : Index} {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l), W.Mem ((φ.app d).app l z))
    (hcover : ∀ {d : Index} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l), W.Mem z →
      V.Mem z ∨ ∃ y, (φ.app d).app l y = z)
    (hinj : ∀ (d : Index) (l : SimplexCategoryᵒᵖ), Function.Injective ((φ.app d).app l)) :
    IsPushout (Sub.lift (r.ι ≫ φ) V fun {d l} z ↦ (hr ▸ z.2 : (Sub.preimage φ V).Mem z.1)) r.ι
      (Sub.homOfLE hVW) (Sub.lift φ W hφ) := by
  subst hr
  exact Sub.isPushout_attach φ hVW hφ hcover fun _ _ _ _ e ↦ hinj _ _ e

variable {d : Index} {l : SimplexCategoryᵒᵖ}

/-- The set of faces at the vertex `0`. -/
def startFaces : LowerSet (Face 2 (1 + 1)) where
  carrier := {F | F.1 ⊆ {0}}
  lower' _ _ h hF := h.1.trans hF

/-- The faces at the vertex `0`, and those of the child before the apex. -/
def childFaces : LowerSet (Face 2 (1 + 1)) where
  carrier := {F | F.1 ⊆ {0} ∨ (Fin.last (1 + 1) ∉ F.1 ∧ (0 : Fin 2) ∉ F.2)}
  lower' _ _ h hF := hF.imp h.1.trans fun hF ↦ ⟨fun h' ↦ hF.1 (h.1 h'), fun h' ↦ hF.2 (h.2 h')⟩

/-- The faces before the apex. -/
def bottomFaces : LowerSet (Face 2 (1 + 1)) where
  carrier := {F | Fin.last (1 + 1) ∉ F.1}
  lower' _ _ h hF h' := hF (h.1 h')

/-- The base of the cell of the universal property with a set of faces. -/
def baseWith (L : LowerSet (Face 2 (1 + 1))) : Sub (outerAmbient 1) :=
  Sub.union (outerBase 1) (part L)

/-- The start of the cell of the universal property. -/
abbrev startPart : Sub (outerAmbient 1) :=
  baseWith startFaces

/-- The start with the child. -/
abbrev childPart : Sub (outerAmbient 1) :=
  baseWith childFaces

/-- The part before the apex, with the base. -/
abbrev bottomPart : Sub (outerAmbient 1) :=
  baseWith bottomFaces

/-- An element without the apex in its face is outer. -/
theorem isOuter_of_notMem {n : ℕ} {z : ((outerAmbient n).obj d).obj l}
    (h : Fin.last (n + 1) ∉ (face (elementHom z)).1) : IsOuter z := fun x hx ↦
  absurd (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩) h

/-- The base consists of the outer elements which kill the child or avoid the vertex `0`. -/
theorem mem_outerBase {z : ((outerAmbient 1).obj d).obj l} :
    (outerBase 1).Mem z ↔ IsOuter z ∧
      ((1 : Fin 2) ∉ (face (elementHom z)).2 ∨
        (0 : Fin (1 + 1 + 1)) ∉ (face (elementHom z)).1) := by
  rw [mem_outerPart, killsChild_iff,
    show (0 : Fin (1 + 1 + 1)) = (0 : Fin (1 + 1)).castSucc from rfl, ← mem_elementSpan]
  refine and_congr_right fun _ ↦ or_congr_right ⟨?_, fun h ↦ Or.inr ?_⟩
  · rintro (h | h) h'
    · exact Finset.notMem_empty _ (h ▸ h')
    · exact absurd (Finset.mem_singleton.1 (LowerSet.mem_Iic_iff.1 h h')) (by decide)
  · refine LowerSet.mem_Iic_iff.2 fun i hi ↦ Finset.mem_singleton.2 ?_
    fin_cases i
    · exact absurd hi h
    · rfl

/-- More faces give a larger subdiagram. -/
theorem baseWith_mono {L L' : LowerSet (Face 2 (1 + 1))} (h : L ≤ L') :
    baseWith L ≤ baseWith L' :=
  fun _ _ _ hz ↦ Or.imp id (fun h' ↦ h h') hz

/-- The base lies in it with any set of faces. -/
theorem outerBase_le_baseWith (L : LowerSet (Face 2 (1 + 1))) : outerBase 1 ≤ baseWith L :=
  fun _ _ _ hz ↦ Or.inl hz

/-- The faces at `0` are before the apex. -/
theorem startFaces_le_bottomFaces : startFaces ≤ bottomFaces := fun _ hF h ↦
  absurd (Finset.mem_singleton.1 (hF h)) (by decide)

/-- The faces of the child are before the apex. -/
theorem childFaces_le_bottomFaces : childFaces ≤ bottomFaces := fun _ hF ↦
  hF.elim (fun hF ↦ startFaces_le_bottomFaces hF) And.left

/-- The part before the apex lies in the cell. -/
theorem bottomPart_le_outerCell : bottomPart ≤ outerCell 1 := fun _ _ _ hz ↦
  ⟨hz.elim (fun h ↦ h.1) isOuter_of_notMem,
    Or.inr (Or.inr (LowerSet.mem_Iic_iff.2 (Finset.subset_univ _)))⟩

/-- The start lies in the boundary. -/
theorem startPart_le_outerBoundary : startPart ≤ outerBoundary 1 := fun _ _ z hz ↦
  hz.elim (fun h ↦ outerBase_le_outerBoundary Nat.one_pos z h) fun h ↦
    ⟨isOuter_of_notMem (startFaces_le_bottomFaces h), Or.inr (Or.inr (LowerSet.mem_Iio_iff.2
      (lt_of_le_of_ne (Finset.subset_univ _) fun he ↦ absurd (Finset.mem_singleton.1
        (h (mem_elementSpan.1 (he ▸ Finset.mem_univ (1 : Fin 2))))) (by decide))))⟩

/-- The start lies in the start with the child. -/
theorem startPart_le_childPart : startPart ≤ childPart :=
  baseWith_mono fun _ hF ↦ Or.inl hF

/-- The start with the child lies in the part before the apex. -/
theorem childPart_le_bottomPart : childPart ≤ bottomPart :=
  baseWith_mono childFaces_le_bottomFaces

/-- The start with the child lies in the cell. -/
theorem childPart_le_outerCell : childPart ≤ outerCell 1 :=
  childPart_le_bottomPart.trans bottomPart_le_outerCell

/-- The start lies in the cell. -/
theorem startPart_le_outerCell : startPart ≤ outerCell 1 :=
  startPart_le_childPart.trans childPart_le_outerCell

/-- The vertices before the apex. -/
def bottomEmb : Fin (1 + 1) ↪o Fin (1 + 1 + 1) :=
  Fin.castSuccOrderEmb

/-- The apex is not before itself. -/
theorem last_notMem_map_bottomEmb (s : Finset (Fin (1 + 1))) :
    Fin.last (1 + 1) ∉ s.map bottomEmb.toEmbedding := fun h ↦ by
  obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
  exact Fin.castSucc_ne_last a ha

/-- Faces before the apex are at `0` exactly when they are at `0` before it. -/
theorem map_bottomEmb_subset_zero (s : Finset (Fin (1 + 1))) :
    s.map bottomEmb.toEmbedding ⊆ {0} ↔ s ⊆ {0} := by
  rw [← Finset.map_subset_map (f := bottomEmb.toEmbedding) (s₁ := s), Finset.map_singleton]
  rfl

/-- A set of two vertices avoids the first exactly when it is at the second. -/
theorem zero_notMem_iff_subset_one (s : Finset (Fin (1 + 1))) : (0 : Fin 2) ∉ s ↔ s ⊆ {1} := by
  refine ⟨fun h i hi ↦ ?_, fun h h' ↦ absurd (Finset.mem_singleton.1 (h h')) (by decide)⟩
  fin_cases i
  · exact absurd hi h
  · exact Finset.mem_singleton_self _

/-- The map of the child before the apex. -/
noncomputable abbrev childEdge : corep (Index.mk 1 1) ⟶ outerAmbient 1 :=
  faceMap bottomEmb (singleLabel (1 : Fin 2))

/-- The child meets the start in its ends. -/
theorem preimage_childEdge : Sub.preimage childEdge startPart = endsPart := by
  refine Sub.ext fun {d l} y ↦ ?_
  change (outerBase 1).Mem _ ∨ face (faceHom bottomEmb (singleLabel (1 : Fin 2)) ≫ y) ∈ startFaces ↔
    face (d := d) y ∈ endFaces
  have e := face_faceHom_comp (d := d) bottomEmb (singleLabel (1 : Fin 2)) y
  have ho : IsOuter (((childEdge).app d).app l y) :=
    isOuter_of_notMem ((congrArg (Fin.last (1 + 1) ∉ ·) (congrArg Prod.fst e)).mpr
      (last_notMem_map_bottomEmb _))
  have h₁ : (1 : Fin 2) ∈ (face (d := d) (faceHom bottomEmb (singleLabel (1 : Fin 2)) ≫ y)).2 ↔
      (0 : Fin 1) ∈ (face (d := d) y).2 := by
    rw [e]
    exact Finset.mem_map' (singleLabel (1 : Fin 2)) (a := (0 : Fin 1))
  have h₀ : (0 : Fin (1 + 1 + 1)) ∈
      (face (d := d) (faceHom bottomEmb (singleLabel (1 : Fin 2)) ≫ y)).1 ↔
      (0 : Fin (1 + 1)) ∈ (face (d := d) y).1 := by
    rw [e]
    exact Finset.mem_map' bottomEmb.toEmbedding (a := (0 : Fin (1 + 1)))
  have h₂ : face (d := d) (faceHom bottomEmb (singleLabel (1 : Fin 2)) ≫ y) ∈ startFaces ↔
      (face (d := d) y).1 ⊆ {0} := by
    rw [e]
    exact map_bottomEmb_subset_zero _
  rw [mem_outerBase, h₂, mem_endFaces, ← zero_notMem_iff_subset_one]
  refine ⟨?_, ?_⟩
  · rintro (⟨-, h | h⟩ | h)
    · exact Or.inl fun hy ↦ h (h₁.2 hy)
    · exact Or.inr (Or.inr fun hy ↦ h (h₀.2 hy))
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact Or.inl ⟨ho, Or.inl fun hy ↦ h (h₁.1 hy)⟩
    · exact Or.inr h
    · exact Or.inl ⟨ho, Or.inr fun hy ↦ h (h₀.1 hy)⟩

/-- The child lies in the start with the child. -/
theorem mem_childPart_childEdge (y : ((corep (Index.mk 1 1)).obj d).obj l) :
    childPart.Mem (((childEdge).app d).app l y) := by
  have e := face_faceHom_comp (d := d) bottomEmb (singleLabel (1 : Fin 2)) y
  refine Or.inr ((congrArg (· ∈ childFaces) e).mpr (Or.inr
    ⟨last_notMem_map_bottomEmb _, fun h ↦ ?_⟩))
  obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
  exact absurd hi (show ¬ ((1 : Fin 2) = 0) by decide)

/-- The child is attached along its ends. -/
theorem isPushout_childPart_edge :
    IsPushout
      (Sub.lift (endsPart.ι ≫ childEdge) startPart
        fun {_ _} z ↦ (preimage_childEdge.symm ▸ z.2 : (Sub.preimage childEdge startPart).Mem z.1))
      endsPart.ι (Sub.homOfLE startPart_le_childPart)
      (Sub.lift childEdge childPart mem_childPart_childEdge) := by
  refine Sub.isPushout_attach_of_preimage_eq childEdge preimage_childEdge _ _ (fun {d l} z hz ↦ ?_)
    fun d l y y' e ↦ faceHom_comp_injective (d := d) _ _ e
  rcases hz with hz | hz | hz
  · exact Or.inl (Or.inl hz)
  · exact Or.inl (Or.inr hz)
  · refine Or.inr (exists_faceHom_comp (d := d) bottomEmb (singleLabel (1 : Fin 2)) (f := z)
      ⟨fun a ha ↦ ?_, fun β hβ ↦ ?_⟩)
    · exact Finset.mem_map.2 ⟨a.castPred fun h ↦ hz.1 (h ▸ ha), Finset.mem_univ _,
        Fin.castSucc_castPred _ _⟩
    · fin_cases β
      · exact absurd hβ hz.2
      · exact Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩

/-- The first vertex alone. -/
def startEmb : Fin (0 + 1) ↪o Fin (1 + 1) :=
  pointEmb 0

/-- The map of the folded edge at the vertex `0`. -/
abbrev foldedEdge : corep (Index.mk 1 1) ⟶ outerAmbient 1 :=
  foldPull startEmb

/-- A folded simplex kills the child exactly when it kills its label. -/
theorem killsChild_foldPull {n q : ℕ} (v₀ : Fin (q + 1) ↪o Fin (n + 1))
    (y : ((corep (Index.mk 1 (q + 1))).obj d).obj l) :
    KillsChild (((foldPull v₀).app d).app l y) ↔ (0 : Fin 1) ∉ (face (d := d) y).2 := by
  rw [KillsChild, show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl, elementLabel_foldPull]
  exact ((not_iff_not.2 (mem_labels (d := d) (f := y) (β := 0))).trans not_not).symm

/-- A folded simplex is outer. -/
theorem isOuter_foldPull {n q : ℕ} (v₀ : Fin (q + 1) ↪o Fin (n + 1))
    (y : ((corep (Index.mk 1 (q + 1))).obj d).obj l) :
    IsOuter (((foldPull v₀).app d).app l y) := fun _ _ ↦
  (elementLabel_foldPull v₀ y 0).trans (elementLabel_foldPull v₀ y 1).symm

/-- The vertices of a folded simplex are the images of its vertices. -/
theorem mem_face_foldPull {n q : ℕ} (v₀ : Fin (q + 1) ↪o Fin (n + 1))
    (y : ((corep (Index.mk 1 (q + 1))).obj d).obj l) (i : Fin (n + 1 + 1)) :
    i ∈ (face (elementHom (((foldPull v₀).app d).app l y))).1 ↔
      ∃ j ∈ (face (d := d) y).1, withApex v₀ j = i := by
  refine ⟨fun hi ↦ ?_, fun ⟨j, hj, e⟩ ↦ ?_⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hi
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x),
      (elementVertices_foldPull v₀ y x).symm.trans hx⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hj
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ _,
      (elementVertices_foldPull v₀ y x).trans ((congrArg _ hx).trans e)⟩

/-- The folded edge meets the start in its ends. -/
theorem preimage_foldedEdge : Sub.preimage foldedEdge startPart = endsPart := by
  refine Sub.ext fun {d l} y ↦ ?_
  change (outerBase 1).Mem _ ∨ face (elementHom ((foldedEdge.app d).app l y)) ∈ startFaces ↔
    face (d := d) y ∈ endFaces
  have h₀ : (0 : Fin (1 + 1 + 1)) ∈ (face (elementHom ((foldedEdge.app d).app l y))).1 ↔
      (0 : Fin (1 + 1)) ∈ (face (d := d) y).1 := by
    rw [mem_face_foldPull]
    refine ⟨fun ⟨j, hj, e⟩ ↦ ?_, fun h ↦ ⟨0, h, rfl⟩⟩
    obtain rfl : j = 0 := injective_withApex startEmb (e.trans rfl)
    exact hj
  have h₂ : face (elementHom ((foldedEdge.app d).app l y)) ∈ startFaces ↔
      (face (d := d) y).1 ⊆ {0} := by
    refine ⟨fun h j hj ↦ Finset.mem_singleton.2 (injective_withApex startEmb ?_), fun h i hi ↦ ?_⟩
    · exact (Finset.mem_singleton.1 (h ((mem_face_foldPull startEmb y _).2 ⟨j, hj, rfl⟩))).trans rfl
    · obtain ⟨j, hj, rfl⟩ := (mem_face_foldPull startEmb y i).1 hi
      obtain rfl := Finset.mem_singleton.1 (h hj)
      exact Finset.mem_singleton_self _
  rw [mem_outerBase, ← killsChild_iff, killsChild_foldPull, h₀, h₂, mem_endFaces,
    ← zero_notMem_iff_subset_one]
  exact ⟨fun h ↦ h.elim (fun h ↦ h.2.imp id Or.inr) fun h ↦ Or.inr (Or.inl h),
    fun h ↦ h.elim (fun h ↦ Or.inl ⟨isOuter_foldPull _ y, Or.inl h⟩)
      (Or.rec Or.inr fun h ↦ Or.inl ⟨isOuter_foldPull _ y, Or.inr h⟩)⟩

/-- The folded edge lies in the boundary. -/
theorem mem_outerBoundary_foldedEdge (y : ((corep (Index.mk 1 1)).obj d).obj l) :
    (outerBoundary 1).Mem ((foldedEdge.app d).app l y) := by
  refine ⟨isOuter_foldPull _ y, Or.inr (Or.inr (LowerSet.mem_Iio_iff.2
    (lt_of_le_of_ne (Finset.subset_univ _) fun he ↦ ?_)))⟩
  obtain ⟨j, -, hj⟩ := (mem_face_foldPull startEmb y _).1
    (mem_elementSpan.1 (he ▸ Finset.mem_univ (1 : Fin 2)))
  revert hj
  fin_cases j <;> decide

/-- The folded edge is attached along its ends. -/
theorem isPushout_outerBoundary_edge :
    IsPushout
      (Sub.lift (endsPart.ι ≫ foldedEdge) startPart
        fun {_ _} z ↦
            (preimage_foldedEdge.symm ▸ z.2 : (Sub.preimage foldedEdge startPart).Mem z.1))
      endsPart.ι (Sub.homOfLE startPart_le_outerBoundary)
      (Sub.lift foldedEdge (outerBoundary 1) mem_outerBoundary_foldedEdge) := by
  refine Sub.isPushout_attach_of_preimage_eq foldedEdge preimage_foldedEdge _ _
    (fun {d l} z hz ↦ ?_) (injective_foldPull startEmb)
  by_cases hs : startPart.Mem z
  · exact Or.inl hs
  · have hb : ¬ (outerBase 1).Mem z := fun h ↦ hs (Or.inl h)
    rw [mem_outerBase] at hb
    push Not at hb
    obtain ⟨hk, h0⟩ := hb hz.1
    rcases hz.2 with h | h | h
    · exact absurd hk (killsChild_iff.1 h)
    · exact absurd ((congrArg ((0 : Fin 2) ∈ ·) h).mp (mem_elementSpan.2 h0))
        (Finset.notMem_empty _)
    · have h1 : (1 : Fin 2) ∉ elementSpan z := fun h1 ↦
        (LowerSet.mem_Iio_iff.1 h).ne (Finset.eq_univ_of_forall fun i ↦ by
          fin_cases i
          · exact mem_elementSpan.2 h0
          · exact h1)
      have hnot : ∀ x, elementVertices z x ≠ (1 : Fin 2).castSucc := fun x hx ↦
        h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx⟩)
      have hlast : Fin.last (1 + 1) ∈ (face (elementHom z)).1 := by
        by_contra hl
        refine hs (Or.inr fun i hi ↦ ?_)
        fin_cases i
        · exact Finset.mem_singleton_self _
        · exact absurd (mem_elementSpan.2 hi) h1
        · exact absurd hi hl
      obtain ⟨x₂, -, hx₂⟩ := Finset.mem_image.1 hlast
      refine Or.inr (exists_foldPull_eq startEmb (hz.1 x₂ hx₂) fun x ↦ ?_)
      have := hnot x
      generalize elementVertices z x = i at this ⊢
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact absurd rfl this
      · exact ⟨1, rfl⟩

/-- The map of the part before the apex. -/
noncomputable abbrev bottomFace : corep (Index.mk 2 1) ⟶ outerAmbient 1 :=
  faceMap bottomEmb (Function.Embedding.refl (Fin 2))

/-- The start with the child is local in the part before the apex. -/
theorem isLocal_childPart_bottomPart : IsLocal (Sub.homOfLE childPart_le_bottomPart) := by
  let id' := Function.Embedding.refl (Fin 2)
  have hφ : ∀ {d : Index} {l : SimplexCategoryᵒᵖ} (z : ((corep (Index.mk 2 1)).obj d).obj l),
      bottomPart.Mem ((bottomFace.app d).app l z) := fun {d _} z ↦
    Or.inr ((congrArg (· ∈ bottomFaces) (face_faceHom_comp (d := d) bottomEmb id' z)).mpr
      (last_notMem_map_bottomEmb _))
  refine Sub.isLocal_of_attach bottomFace _ hφ (fun {d l} z hz ↦ ?_)
    (fun {d _} y y' _ _ e ↦ faceHom_comp_injective (d := d) bottomEmb id' e) ?_
  · rcases hz with hz | hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inr (exists_faceHom_comp (d := d) bottomEmb id' (f := z)
        ⟨fun a ha ↦ Finset.mem_map.2 ⟨a.castPred fun h ↦ hz (h ▸ ha), Finset.mem_univ _,
          Fin.castSucc_castPred _ _⟩, fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩)
  let L : LowerSet (Face 2 1) := ⟨{F | (0 : Fin 2) ∉ F.2 ∨ (1 : Fin 2) ∉ F.2 ∨
    (0 : Fin 2) ∉ F.1 ∨ F.1 ⊆ {0}}, fun _ _ h hF ↦ hF.imp (fun hF h' ↦ hF (h.2 h'))
      (Or.imp (fun hF h' ↦ hF (h.2 h')) (Or.imp (fun hF h' ↦ hF (h.1 h')) h.1.trans))⟩
  have hpre : Sub.preimage bottomFace childPart = part L := by
    refine Sub.ext fun {d l} y ↦ ?_
    change (outerBase 1).Mem _ ∨ face (faceHom bottomEmb id' ≫ y) ∈ childFaces ↔
      face (d := d) y ∈ L
    have e := face_faceHom_comp (d := d) bottomEmb id' y
    have ho : IsOuter ((bottomFace.app d).app l y) :=
      isOuter_of_notMem ((congrArg (Fin.last (1 + 1) ∉ ·) (congrArg Prod.fst e)).mpr
        (last_notMem_map_bottomEmb _))
    have h₁ : (1 : Fin 2) ∈ (face (d := d) (faceHom bottomEmb id' ≫ y)).2 ↔
        (1 : Fin 2) ∈ (face (d := d) y).2 := by
      rw [e]
      exact Finset.mem_map' id'
    have h₀ : (0 : Fin (1 + 1 + 1)) ∈ (face (d := d) (faceHom bottomEmb id' ≫ y)).1 ↔
        (0 : Fin (1 + 1)) ∈ (face (d := d) y).1 := by
      rw [e]
      exact Finset.mem_map' bottomEmb.toEmbedding (a := (0 : Fin (1 + 1)))
    have h₂ : face (d := d) (faceHom bottomEmb id' ≫ y) ∈ childFaces ↔
        ((face (d := d) y).1 ⊆ {0} ∨ (0 : Fin 2) ∉ (face (d := d) y).2) := by
      rw [e]
      exact or_congr (map_bottomEmb_subset_zero _)
        ((and_iff_right (last_notMem_map_bottomEmb _)).trans
          (not_congr (Finset.mem_map' id' (a := (0 : Fin 2)))))
    rw [mem_outerBase, h₂]
    refine ⟨?_, ?_⟩
    · rintro (⟨-, h | h⟩ | h | h)
      · exact Or.inr (Or.inl fun hy ↦ h (h₁.2 hy))
      · exact Or.inr (Or.inr (Or.inl fun hy ↦ h (h₀.2 hy)))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl ⟨ho, Or.inl fun hy ↦ h (h₁.1 hy)⟩
      · exact Or.inl ⟨ho, Or.inr fun hy ↦ h (h₀.1 hy)⟩
      · exact Or.inr (Or.inl h)
  rw [hpre]
  refine isLocal_part_of_short (fun F hF a ha b hb ↦ ?_) fun F hF ↦ ?_
  · refine hF.imp id (Or.imp id (Or.imp (fun h h' ↦ h ?_) fun h ↦ ?_))
    · intro i hi
      obtain rfl := Finset.mem_singleton.1 (h hb)
      exact Finset.mem_singleton.2 (Fin.le_zero_iff.1 (Finset.mem_Icc.1 hi).2)
    · obtain rfl : a = 0 := Fin.le_zero_iff.1 (Finset.mem_Icc.1 h').1
      exact ha
  · by_cases h : (0 : Fin 2) ∈ F.2
    · exact Or.inr (Or.inl fun h' ↦ absurd (Finset.card_le_one.1 hF.1 _ h _ h') (by decide))
    · exact Or.inl h

/-- The part before the apex is local in the cell. -/
theorem isLocal_bottomPart_outerCell : IsLocal (Sub.homOfLE bottomPart_le_outerCell) := by
  let v := (OrderIso.refl (Fin (1 + 1))).toOrderEmbedding
  have hv : ∀ i, withApex v i = i := fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact withApex_last v
    | cast i => exact withApex_castSucc v i
  refine Sub.isLocal_of_attach (foldPull v) _
    (fun y ↦ ⟨isOuter_foldPull v y, Or.inr (Or.inr (LowerSet.mem_Iic_iff.2
      (Finset.subset_univ _)))⟩) (fun {d l} z hz ↦ ?_)
    (fun {d l} y y' _ _ e ↦ injective_foldPull v d l e) ?_
  · by_cases h : Fin.last (1 + 1) ∈ (face (elementHom z)).1
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
      exact Or.inr (exists_foldPull_eq v (hz.1 x hx) fun x ↦ ⟨_, hv _⟩)
    · exact Or.inl (Or.inr h)
  rw [show Sub.preimage (foldPull v) bottomPart = part (lastFaces (0 : Fin 1) (1 + 1) 1) from
    Sub.ext fun {d l} y ↦ ?_]
  · exact isLocal_lastFaces 0 le_rfl
  change (outerBase 1).Mem _ ∨ face (elementHom (((foldPull v).app d).app l y)) ∈ bottomFaces ↔
    face (d := d) y ∈ lastFaces 0 (1 + 1) 1
  have h : ∀ i, i ∈ (face (elementHom (((foldPull v).app d).app l y))).1 ↔
      i ∈ (face (d := d) y).1 := fun i ↦ by
    rw [mem_face_foldPull]
    exact ⟨fun ⟨j, hj, e⟩ ↦ (hv j).symm.trans e ▸ hj, fun hi ↦ ⟨i, hi, hv i⟩⟩
  rw [mem_outerBase, ← killsChild_iff, killsChild_foldPull, mem_lastFaces,
    and_iff_right (isOuter_foldPull v y), or_assoc]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro (h' | h')
    · refine Or.inr fun i hi ↦ ?_
      fin_cases i
      · exact absurd ((h _).2 hi) h'
      · exact le_rfl
      · exact Nat.le_succ _
    · exact Or.inl fun hi ↦ h' ((h _).2 hi)
  · rintro (h' | h')
    · exact Or.inr fun hi ↦ h' ((h _).1 hi)
    · exact Or.inl fun hi ↦ absurd (h' 0 ((h _).1 hi)) (by decide)

/-- The start with the child is local in the cell. -/
theorem isLocal_childPart : IsLocal (Sub.homOfLE childPart_le_outerCell) :=
  (congrArg IsLocal (Sub.homOfLE_comp childPart_le_bottomPart bottomPart_le_outerCell)).mp
    (isLocal_childPart_bottomPart.comp isLocal_bottomPart_outerCell)

end CobordismLow.DimensionOne
