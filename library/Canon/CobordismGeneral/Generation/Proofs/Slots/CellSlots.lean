import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachSlots
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Slot
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Split

/-!
# The slots of the cube, in every dimension

The index of the cube has one interval in each of the `n` directions.  A map out of it avoids the
boundary when no label is forgotten and both ends are used in all directions.  Such maps are the
possible positions of a point whose times lie in no interval: its label and, in each direction,
its slot.  A class of families with distinguished points of one position in each family is hence
split over these maps, as needed to attach a cube slot by slot.

## Main definitions

* `CobordismGeneral.Generation.cubeIndex n`: the index of the cube.
* `CobordismGeneral.Generation.slotAt z p`: the map out of the cube given by a point.
* `CobordismGeneral.Generation.IsSiteMarking X P`, `slotMap h`: families with distinguished
  points and their slots.

## Main results

* `CobordismGeneral.Generation.slotAt_map`, `mem_total_map_iff`: points in images of members of
  the cube.
* `CobordismGeneral.Generation.slotAt_eq_of_continuous`: slots are constant on connected sets.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow

open Local (Index vertexMap boundary part)
open Opens (fieldBord fieldBord_map_apply)
open Semiadditive (rank valuesEquiv)
open Sites (IsBetween slot slot_reindex slot_eq_one_iff isLocallyConstant_slot)

variable {n : ℕ}

/-- The index of a cube: one interval in each of the directions. -/
abbrev cubeIndex (n : ℕ) : Fin n → SimplexCategory := fun _ ↦ ⦋1⦌

/-- A face of a cube is proper exactly when it misses an end in some direction or the label. -/
theorem boundary_cubeIndex : boundary 1 (cubeIndex n) = Local.hullBoundary 1 (cubeIndex n) := by
  refine SetLike.ext fun G ↦ not_congr ⟨fun e ↦ ?_, fun h ↦ ?_⟩
  · rw [e]
    exact ⟨fun i ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  · refine Prod.ext (funext fun i ↦ Finset.eq_univ_of_forall fun x ↦ ?_) h.2
    match (x : Fin 2) with
    | 0 => exact (h.1 i).1
    | 1 => exact (h.1 i).2

variable {D : FieldType n} {d : Index n} {L L' : SimplexCategoryᵒᵖ}

/-- The bordism family underlying a member of the diagram of bordisms with fields. -/
abbrev family (z : ((fieldBord D).obj d).obj L) :
    BordismFamily n (rank d.1) (fun i ↦ (d.2.unop i).len) L.unop.len :=
  StructuredFamily.family (z : StructuredFamily (fieldStructure D) _ _ _)

/-- A point of a family all of whose times lie between the intervals. -/
def IsBetweenAll (z : ((fieldBord D).obj d).obj L) (p : Point n L.unop.len) : Prop :=
  p ∈ (family z).total ∧ ∀ i, IsBetween ((family z).intervals i) (p.1.2 i) p.2

/-- The map out of the unit cell given by a point of a family: its label and its slots. -/
def slotAt (z : ((fieldBord D).obj d).obj L) (p : (family z).total) :
    Index.mk 1 (cubeIndex n) ⟶ d :=
  ((valuesEquiv _ _).symm fun _ ↦ (Tower.labelAt (family z) p).succ,
    Quiver.Hom.op fun i ↦
      SimplexCategory.Hom.mk (slot ((family z).intervals i) (p.1.1.2 i) p.1.2))

/-- The label of the map given by a point. -/
theorem valuesEquiv_slotAt (z : ((fieldBord D).obj d).obj L) (p : (family z).total)
    (β : Fin (rank (Index.mk 1 (cubeIndex n)).1)) :
    valuesEquiv _ _ (slotAt z p).1 β = (Tower.labelAt (family z) p).succ :=
  rfl

/-- The vertices of the map given by a point are its slots. -/
theorem vertexMap_slotAt (z : ((fieldBord D).obj d).obj L) (p : (family z).total) (i : Fin n) :
    vertexMap (slotAt z p) i = slot ((family z).intervals i) (p.1.1.2 i) p.1.2 :=
  rfl

/-- A map out of the unit cell is given by a point when it has its label and slots. -/
theorem eq_slotAt {g : Index.mk 1 (cubeIndex n) ⟶ d} (z : ((fieldBord D).obj d).obj L)
    (p : (family z).total)
    (hl : ∀ β, valuesEquiv _ _ g.1 β = (Tower.labelAt (family z) p).succ)
    (hv : ∀ i, vertexMap g i = slot ((family z).intervals i) (p.1.1.2 i) p.1.2) :
    g = slotAt z p :=
  Prod.ext ((valuesEquiv _ _).injective (funext hl))
    (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (hv i)))

/-- A map out of the unit cell lies off the boundary when it keeps the label and sends the ends
to the ends. -/
theorem notMem_boundary_iff {l : SimplexCategoryᵒᵖ} (g : Index.mk 1 (cubeIndex n) ⟶ d) :
    ¬ (part (boundary 1 (cubeIndex n))).Mem (d := d) (l := l) g ↔
      (∀ β, valuesEquiv _ _ g.1 β ≠ 0) ∧
        ∀ i, vertexMap g i 0 = (0 : Fin 2) ∧ vertexMap g i (Fin.last _) = (1 : Fin 2) := by
  change ¬ Local.face g ∈ boundary 1 (cubeIndex n) ↔ _
  rw [boundary_cubeIndex]
  change ¬¬((∀ i, (0 : Fin 2) ∈ Finset.univ.image (vertexMap g i) ∧
    (1 : Fin 2) ∈ Finset.univ.image (vertexMap g i)) ∧ Local.labels g = Finset.univ) ↔ _
  rw [not_not, and_comm]
  refine and_congr (Finset.eq_univ_iff_forall.trans (forall_congr' fun β ↦ Local.mem_labels))
    (forall_congr' fun i ↦ and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact le_antisymm (((vertexMap g i).monotone (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)
  · exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, h⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact le_antisymm (Fin.le_last _) (hj.ge.trans ((vertexMap g i).monotone (Fin.le_last j)))
  · exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, h⟩

/-- A point between the intervals gives a map off the boundary. -/
theorem slotAt_notMem_boundary {l : SimplexCategoryᵒᵖ} {z : ((fieldBord D).obj d).obj L}
    {p : (family z).total} (h : IsBetweenAll z p.1) :
    ¬ (part (boundary 1 (cubeIndex n))).Mem (d := d) (l := l) (slotAt z p) :=
  (notMem_boundary_iff (slotAt z p)).2 ⟨fun _ ↦ Fin.succ_ne_zero _, fun i ↦
    (h.2 i).mem_Ioo_iff.1 ((family z).isBordismFamily_total.mem_box p.1 h.1 i)⟩

/-- The label kept by a map off the boundary. -/
def offLabel (t : Local.Sub.OffPart (part (boundary 1 (cubeIndex n))) d) : Fin (rank d.1) :=
  (valuesEquiv _ _ t.1.1 (0 : Fin 1)).pred (((notMem_boundary_iff t.1).1 t.2).1 0)

/-- A map off the boundary sends the ends to the ends. -/
theorem vertexMap_ends (t : Local.Sub.OffPart (part (boundary 1 (cubeIndex n))) d) (i : Fin n) :
    vertexMap t.1 i 0 = (0 : Fin 2) ∧ vertexMap t.1 i (Fin.last _) = (1 : Fin 2) :=
  ((notMem_boundary_iff t.1).1 t.2).2 i

/-- The map given by a point is the given map off the boundary exactly when the point lies in the
part of its label and has its slots. -/
theorem slotAt_eq_iff (t : Local.Sub.OffPart (part (boundary 1 (cubeIndex n))) d)
    (z : ((fieldBord D).obj d).obj L) (p : (family z).total) :
    slotAt z p = t.1 ↔ p.1 ∈ (family z).part (offLabel t) ∧
      ∀ i, slot ((family z).intervals i) (p.1.1.2 i) p.1.2 = vertexMap t.1 i := by
  have hsucc : (offLabel t).succ = valuesEquiv _ _ t.1.1 (0 : Fin 1) := Fin.succ_pred _ _
  refine ⟨fun h ↦ ⟨?_, fun i ↦ (vertexMap_slotAt z p i).symm.trans (by rw [h])⟩,
    fun ⟨hp, hv⟩ ↦ (eq_slotAt z p (fun β ↦ ?_) fun i ↦ (hv i).symm).symm⟩
  · have e : Tower.labelAt (family z) p = offLabel t := Fin.succ_injective _
      (((valuesEquiv_slotAt z p (0 : Fin 1)).symm.trans (by rw [h])).trans hsucc.symm)
    exact e ▸ Tower.mem_part_labelAt (family z) p
  · rw [Subsingleton.elim (α := Fin 1) β 0, ← hsucc, Tower.labelAt_eq hp]

/-! ### Faces and images -/

/-- A point of a face of a family is a point of the family. -/
theorem mem_total_of_simplicial (f : L ⟶ L') {z : ((fieldBord D).obj d).obj L}
    {p : Point n L'.unop.len} (hp : p ∈ (family (((fieldBord D).obj d).map f z)).total) :
    (p.1, Canon.TopologicalSimplex.map f.unop p.2) ∈ (family z).total :=
  (Stage.isPiece_simplicial 0 f z).mem_total p hp

/-- Slots commute with faces and degeneracies of families. -/
theorem slotAt_simplicial (f : L ⟶ L') (z : ((fieldBord D).obj d).obj L)
    (p : (family (((fieldBord D).obj d).map f z)).total) :
    slotAt (((fieldBord D).obj d).map f z) p =
      slotAt z ⟨(p.1.1, Canon.TopologicalSimplex.map f.unop p.1.2),
        mem_total_of_simplicial f p.2⟩ := by
  refine eq_slotAt _ _ (fun β ↦ ?_) fun i ↦ ?_
  · obtain ⟨-, γ, hγ, hmem⟩ := Tower.mem_part_labelAt (family (((fieldBord D).obj d).map f z)) p
    obtain rfl := Option.some_injective _ hγ
    exact congrArg Fin.succ (Tower.labelAt_eq
      (p := ⟨(p.1.1, Canon.TopologicalSimplex.map f.unop p.1.2),
        mem_total_of_simplicial f p.2⟩) hmem).symm
  · exact slot_reindex ((family z).intervals i) OrderHom.id f.unop (p.1.1.2 i) p.1.2

variable {g : Index.mk 1 (cubeIndex n) ⟶ d}
  {τ : ((fieldBord D).obj (Index.mk 1 (cubeIndex n))).obj L}
  {p : Point n L.unop.len}

/-- The intervals of an image of a member of the cell. -/
theorem intervals_map_apply (i : Fin n) (j : Fin ((d.2.unop i).len + 1)) :
    ((family (((fieldBord D).map g).app L τ)).intervals i).lo j p.2 =
        ((family τ).intervals i).lo (vertexMap g i j) p.2 ∧
      ((family (((fieldBord D).map g).app L τ)).intervals i).hi j p.2 =
        ((family τ).intervals i).hi (vertexMap g i j) p.2 := by
  rw [show (family (((fieldBord D).map g).app L τ)).intervals = _ from Tower.intervals_map g τ]
  exact ⟨congrArg (((family τ).intervals i).lo _) (by simp),
    congrArg (((family τ).intervals i).hi _) (by simp)⟩

/-- A point of an image of a member of the cell is one of the member, and the map keeps the
label. -/
theorem mem_of_mem_map (hp : p ∈ (family (((fieldBord D).map g).app L τ)).total) :
    p ∈ (family τ).total ∧
      ∀ β, valuesEquiv _ _ g.1 β =
        (Tower.labelAt (family (((fieldBord D).map g).app L τ)) ⟨p, hp⟩).succ := by
  obtain ⟨-, β, hβ, hmem⟩ := Tower.mem_part_map.1
    (Tower.mem_part_labelAt (family (((fieldBord D).map g).app L τ)) ⟨p, hp⟩)
  exact ⟨(family τ).mem_total_of_mem_part hmem, fun β' ↦ by
    rw [Subsingleton.elim (α := Fin 1) β' β]
    exact hβ⟩

/-- The slot of a point in an image of a member of the cell is the map. -/
theorem slotAt_map (h : IsBetweenAll (((fieldBord D).map g).app L τ) p) :
    slotAt (((fieldBord D).map g).app L τ) ⟨p, h.1⟩ = g := by
  refine (eq_slotAt _ _ (mem_of_mem_map h.1).2 fun i ↦ OrderHom.ext _ _ (funext fun j ↦ ?_)).symm
  have hbox := (family τ).isBordismFamily_total.mem_box p (mem_of_mem_map h.1).1 i
  have hends := (h.2 i).mem_Ioo_iff.1
    ((family _).isBordismFamily_total.mem_box p h.1 i)
  change vertexMap g i j = if p.1.2 i <
    ((family (((fieldBord D).map g).app L τ)).intervals i).lo j p.2 then 1 else 0
  have h₀ : ¬ p.1.2 i < ((family τ).intervals i).lo (0 : Fin 2) p.2 := not_lt.2 hbox.1.le
  have hlast := (slot_eq_one_iff _).1 hends.2
  rw [(intervals_map_apply i _).1] at hlast ⊢
  obtain ⟨x, hx⟩ : ∃ x : Fin 2, vertexMap g i j = x := ⟨_, rfl⟩
  rw [hx]
  match x with
  | 0 => exact (if_neg h₀).symm
  | 1 =>
    refine (if_pos ?_).symm
    obtain ⟨y, hy⟩ : ∃ y : Fin 2, vertexMap g i (Fin.last _) = y := ⟨_, rfl⟩
    rw [hy] at hlast
    match y with
    | 0 => exact absurd hlast h₀
    | 1 => exact hlast

/-- An image contains a point between the intervals of a member of the cell exactly when the map
lies off the boundary, and the point lies between the intervals of the image then. -/
theorem mem_total_map_iff {l : SimplexCategoryᵒᵖ} (h : IsBetweenAll τ p) :
    p ∈ (family (((fieldBord D).map g).app L τ)).total ↔
      ¬ (part (boundary 1 (cubeIndex n))).Mem (d := d) (l := l) g := by
  have hI : ∀ i, IsBetween ((family (((fieldBord D).map g).app L τ)).intervals i) (p.1.2 i) p.2 :=
    fun i j hj ↦ h.2 i (vertexMap g i j) (by
      rwa [(intervals_map_apply i j).1, (intervals_map_apply i j).2] at hj)
  refine ⟨fun hp ↦ ?_, fun hg ↦ ?_⟩
  · have := slotAt_notMem_boundary (l := l) (p := ⟨p, hp⟩) ⟨hp, hI⟩
    rwa [slotAt_map ⟨hp, hI⟩] at this
  · obtain ⟨hl, hv⟩ := (notMem_boundary_iff g).1 hg
    obtain ⟨γ, hγ⟩ := Fin.exists_succ_eq.2 (hl 0)
    obtain ⟨β, hβ⟩ := mem_iUnion.1 h.1
    refine mem_iUnion.2 ⟨γ, Tower.mem_part_map.2 ⟨fun i ↦ ?_, β, ?_, hβ⟩⟩
    · obtain ⟨h₁, h₂⟩ := (family τ).isBordismFamily_total.mem_box p h.1 i
      exact ⟨(intervals_map_apply i 0).1.trans_lt ((congrArg
          (((family τ).intervals i).lo · p.2) (hv i).1).trans_lt h₁),
        h₂.trans_eq ((congrArg (((family τ).intervals i).hi · p.2) (hv i).2).symm.trans
          (intervals_map_apply i _).2.symm)⟩
    · rw [Subsingleton.elim (α := Fin 1) β 0]
      exact hγ.symm

/-! ### Constancy -/

/-- Along a connected set of points between the intervals the slot does not change. -/
theorem slotAt_eq_of_continuous {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {z : ((fieldBord D).obj d).obj L} {c : X → (family z).total} (hc : Continuous c)
    (h : ∀ x, IsBetweenAll z (c x).1) (x y : X) : slotAt z (c x) = slotAt z (c y) := by
  have hp : Continuous fun x ↦ (c x).1 := continuous_subtype_val.comp hc
  refine eq_slotAt z _ (fun _ ↦ ?_) fun i ↦ ?_
  · rw [valuesEquiv_slotAt]
    exact congrArg Fin.succ
      (((Tower.isLocallyConstant_labelAt (family z)).comp_continuous
        hc).apply_eq_of_preconnectedSpace x y)
  · rw [vertexMap_slotAt]
    exact (isLocallyConstant_slot (((continuous_apply i).comp
      (continuous_snd.comp (continuous_fst.comp hp)))) (continuous_snd.comp hp)
      fun q ↦ (h q).2 i).apply_eq_of_preconnectedSpace x y

/-- When each parameter has one distinguished point, continuously, the slot does not change over
the family. -/
theorem slotAt_eq_of_section {z : ((fieldBord D).obj d).obj L}
    {c : Canon.TopologicalSimplex L.unop.len → (family z).total} (hc : Continuous c)
    (h : ∀ s, IsBetweenAll z (c s).1) (s t : Canon.TopologicalSimplex L.unop.len) :
    slotAt z (c s) = slotAt z (c t) :=
  have : PreconnectedSpace (Canon.TopologicalSimplex L.unop.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  slotAt_eq_of_continuous hc h s t

/-! ### Families with distinguished points -/

/-- Distinguished points of the families of a subcomplex: between the intervals, present in every
family, natural in faces, and with one slot in each family. -/
structure IsSiteMarking (X : ((fieldBord D).obj d).Subcomplex)
    (P : ∀ (L : SimplexCategoryᵒᵖ), ((fieldBord D).obj d).obj L → Point n L.unop.len → Prop) :
    Prop where
  /-- The points lie between the intervals. -/
  isBetweenAll : ∀ {L z p}, z ∈ X.obj L → P L z p → IsBetweenAll z p
  /-- Every family has one. -/
  exists_point : ∀ {L z}, z ∈ X.obj L → ∃ p, P L z p
  /-- Those of a face are those of the family. -/
  of_simplicial : ∀ {L L'} (f : L ⟶ L') {z p}, z ∈ X.obj L →
    P L' (((fieldBord D).obj d).map f z) p →
      P L z (p.1, Canon.TopologicalSimplex.map f.unop p.2)
  /-- A family has one slot. -/
  slotAt_eq : ∀ {L z} {p p' : (family z).total}, z ∈ X.obj L → P L z p.1 → P L z p'.1 →
    slotAt z p = slotAt z p'

variable {X : ((fieldBord D).obj d).Subcomplex}
  {P : ∀ (L : SimplexCategoryᵒᵖ), ((fieldBord D).obj d).obj L → Point n L.unop.len → Prop}

/-- The slot of the families with distinguished points. -/
def slotMap (h : IsSiteMarking X P) :
    (X : SSet.{0}) ⟶
      Canon.discreteSSet (Local.Sub.OffPart (part (boundary 1 (cubeIndex n))) d) where
  app L := ↾fun z ↦
    ⟨slotAt z.1 ⟨(h.exists_point z.2).choose,
        (h.isBetweenAll z.2 (h.exists_point z.2).choose_spec).1⟩,
      slotAt_notMem_boundary (h.isBetweenAll z.2 (h.exists_point z.2).choose_spec)⟩
  naturality L L' f := by
    ext z
    refine Subtype.ext ?_
    have hz := ((X : SSet.{0}).map f z).2
    exact (slotAt_simplicial f z.1 ⟨(h.exists_point hz).choose,
      (h.isBetweenAll hz (h.exists_point hz).choose_spec).1⟩).trans
        (h.slotAt_eq z.2 (h.of_simplicial f z.2 (h.exists_point hz).choose_spec)
          (h.exists_point z.2).choose_spec)

/-- The slot of a family is that of each of its distinguished points. -/
theorem slotMap_apply (h : IsSiteMarking X P) (z : (X : SSet.{0}).obj L) {p : Point n L.unop.len}
    (hp : P L z.1 p) :
    ((slotMap h).app L z : Local.Sub.OffPart (part (boundary 1 (cubeIndex n))) d).1 =
      slotAt z.1 ⟨p, (h.isBetweenAll z.2 hp).1⟩ :=
  h.slotAt_eq z.2 (h.exists_point z.2).choose_spec hp

/-- The slot of an image of a member of the cell is the map. -/
theorem slotMap_map (h : IsSiteMarking X P)
    (hz : ((fieldBord D).map g).app L τ ∈ X.obj L) :
    ((slotMap h).app L ⟨_, hz⟩ : Local.Sub.OffPart (part (boundary 1 (cubeIndex n))) d).1 = g := by
  obtain ⟨p, hp⟩ := h.exists_point hz
  exact (slotMap_apply h ⟨_, hz⟩ hp).trans (slotAt_map (h.isBetweenAll hz hp))

/-- The maps of the diagram of a cell with parameters come from the unit. -/
theorem app_eq_map {S : SSet.{0}}
    (φ : Local.corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S ⟶ fieldBord D)
    (z : ((Local.corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj d).obj L) :
    (φ.app d).app L z =
      ((fieldBord D).map z.1).app L ((φ.app _).app L (𝟙 (Index.mk 1 (cubeIndex n)), z.2)) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality z.1) L)
    ((𝟙 (Index.mk 1 (cubeIndex n)), z.2) :
      ((Local.corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj _).obj L)
  have hz : z = ((Local.corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).map z.1).app L
      (𝟙 (Index.mk 1 (cubeIndex n)), z.2) :=
    Prod.ext (Category.id_comp (X := Index.mk 1 (cubeIndex n)) (Y := d) z.1).symm rfl
  exact (congrArg ((φ.app d).app L) hz).trans e

end CobordismGeneral.Generation
