import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Ends

/-!
# The Segal condition of the total simplicial space

The union of the two ends of a triangle is the pushout of two smaller triangles along a point, so
in a cartesian target the total simplicial space satisfies the Segal condition at every label.

## Main results

* `FusionFieldTheory.Codiagonal.exists_isPushout_intervals`.
* `FusionFieldTheory.Codiagonal.isSegalSpace_slice_obj`.
-/

open CategoryTheory Simplicial Opposite HigherCat Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Face Index part part_mono faceMap embFace topFace face IsTarget model
  Sub vertexIndex corepMap)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The index of a simplex at a number of labels. -/
abbrev simplexIndex (r : ℕ) (n : SimplexCategory) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ :=
  ((r : SegalGamma), op fun _ ↦ n)

/-- The map of indices of a map of simplices. -/
abbrev simplexHom (r : ℕ) {p n : SimplexCategory} (f : p ⟶ n) :
    simplexIndex r n ⟶ simplexIndex r p :=
  (𝟙 _, Quiver.Hom.op fun _ ↦ f)

variable {r : ℕ} {p n : SimplexCategory} {f : p ⟶ n}

/-- An injective map of simplices as embeddings of the vertices of the squares. -/
def planeVertices (hf : Function.Injective f.toOrderHom) (i : Fin 2) :
    Fin ((plane p i).len + 1) ↪o Fin ((plane n i).len + 1) :=
  OrderEmbedding.ofStrictMono f.toOrderHom (f.toOrderHom.monotone.strictMono_of_injective hf)

/-- The value of an injective map of simplices on a simplex of a triangle. -/
theorem shapeMap_app_val (hf : Function.Injective f.toOrderHom) (d : Index 2)
    (l : SimplexCategoryᵒᵖ) (y : (((part (triangle r p)).toDiagram).obj d).obj l) :
    (((shapeMap (simplexHom r f)).app d).app l y).1 =
      ((faceMap (planeVertices hf) (Function.Embedding.refl (Fin r))).app d).app l y.1 :=
  congrArg (fun g : Index.mk r (plane n) ⟶ Index.mk r (plane p) ↦ g ≫ y.1)
    (CobordismLow.Local.faceHom_refl (planeVertices hf) (fun _ ↦ f) fun _ _ ↦ rfl).symm

/-- The face of the image of a simplex is the image of its face. -/
theorem face_shapeMap (hf : Function.Injective f.toOrderHom) (d : Index 2)
    (l : SimplexCategoryᵒᵖ) (y : (((part (triangle r p)).toDiagram).obj d).obj l) :
    face (d := d) (((shapeMap (simplexHom r f)).app d).app l y).1 =
      embFace (planeVertices hf) (Function.Embedding.refl (Fin r)) (face (d := d) y.1) :=
  (congrArg (face (d := d)) (shapeMap_app_val hf d l y)).trans
    (CobordismLow.Local.face_faceHom_comp (d := d) (planeVertices hf) _ y.1)

/-- A simplex in the image of an injective map of simplices lies in the image of the smaller
triangle. -/
theorem exists_shapeMap (hf : Function.Injective f.toOrderHom) {d : Index 2}
    {l : SimplexCategoryᵒᵖ} (z : (((part (triangle r n)).toDiagram).obj d).obj l)
    (h : ∀ i, ∀ x ∈ (face (d := d) z.1).1 i, ∃ y, f.toOrderHom y = x) :
    ∃ y, ((shapeMap (simplexHom r f)).app d).app l y = z := by
  obtain ⟨g, hg⟩ := CobordismLow.Local.exists_faceHom_comp (d := d) (planeVertices hf)
    (Function.Embedding.refl (Fin r)) (f := z.1) ((le_embFace_top_iff _ _).2 h)
  have hmem : face (d := d) g ∈ triangle r p := fun a ha b hb ↦ by
    have htri : embFace (planeVertices hf) (Function.Embedding.refl (Fin r))
        (face (d := d) g) ∈ triangle r n := by
      rw [← CobordismLow.Local.face_faceHom_comp, hg]
      exact z.2
    exact Fin.val_le_of_le ((planeVertices hf 0).le_iff_le.1
      (Fin.le_def.2 (htri _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ hb))))
  refine ⟨⟨g, hmem⟩, Subtype.ext ?_⟩
  exact (shapeMap_app_val hf d l ⟨g, hmem⟩).trans hg

/-- An injective map of simplices gives an injective map of triangles. -/
theorem shapeMap_injective (hf : Function.Injective f.toOrderHom) (d : Index 2)
    (l : SimplexCategoryᵒᵖ) :
    Function.Injective (((shapeMap (simplexHom r f)).app d).app l) := by
  intro y y' e
  exact Subtype.ext (CobordismLow.Local.faceHom_comp_injective (d := d) _ _
    (((shapeMap_app_val hf d l y).symm.trans (congrArg Subtype.val e)).trans
      (shapeMap_app_val hf d l y')))

/-- The vertices of the image of a triangle are values of the map of simplices. -/
theorem exists_eq_of_mem_face_shapeMap (hf : Function.Injective f.toOrderHom) {d : Index 2}
    {l : SimplexCategoryᵒᵖ} (y : (((part (triangle r p)).toDiagram).obj d).obj l) (i : Fin 2)
    {x : Fin ((plane n i).len + 1)}
    (hx : x ∈ (face (d := d) (((shapeMap (simplexHom r f)).app d).app l y).1).1 i) :
    ∃ a, f.toOrderHom a = x := by
  rw [face_shapeMap hf] at hx
  obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hx
  exact ⟨a, ha⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The two intervals cover the ends**: the part of a triangle over its two intervals is
their union along the common end. -/
theorem exists_isPushout_intervals (r m n : ℕ) :
    ∃ (fA : (part (triangle r ⦋m⦌)).toDiagram ⟶ (part (ends r ⦋m + n⦌ m)).toDiagram)
      (fB : (part (triangle r ⦋n⦌)).toDiagram ⟶ (part (ends r ⦋m + n⦌ m)).toDiagram),
      IsPushout (shapeMap (simplexHom r (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))))
        (shapeMap (simplexHom r (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))) fA fB ∧
      fA ≫ Sub.homOfLE (part_mono ends_le_triangle) =
        shapeMap (simplexHom r (SimplexCategory.subinterval (n := m + n) 0 m (by omega))) ∧
      fB ≫ Sub.homOfLE (part_mono ends_le_triangle) =
        shapeMap (simplexHom r (SimplexCategory.subinterval (n := m + n) m n le_rfl)) := by
  let gA := SimplexCategory.subinterval (n := m + n) 0 m (by omega)
  let gB := SimplexCategory.subinterval (n := m + n) m n le_rfl
  let cA := SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)
  let cB := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  have hgA : Function.Injective gA.toOrderHom := fun x y e ↦
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val e :))
  have hgB : Function.Injective gB.toOrderHom := fun x y e ↦
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val e :))
  have hcA : Function.Injective cA.toOrderHom :=
    fun x y _ ↦ Subsingleton.elim (α := Fin 1) x y
  let N : SimplexCategory := ⦋m + n⦌
  let upper : LowerSet (Face r (plane N)) :=
    ⟨{G | G ∈ triangle r N ∧ ∀ i, ∀ x ∈ G.1 i, m ≤ x.val}, fun _ _ hle h ↦
      ⟨(triangle r N).lower hle h.1, fun i x hx ↦ h.2 i x (hle.1 i hx)⟩⟩
  have hupper : upper ≤ ends r N m := fun _ h ↦ ⟨h.1, Or.inr (h.2 1)⟩
  let V := part upper
  let W := part (ends r N m)
  let hWT := part_mono (ends_le_triangle (r := r) (n := N) (a := m))
  let φ := shapeMap (simplexHom r gA) ≫ (part (triangle r N)).ι
  have hφ : ∀ {d : Index 2} {l} (y : (((part (triangle r ⦋m⦌)).toDiagram).obj d).obj l),
      W.Mem ((φ.app d).app l y) := fun {d l} y ↦
    ⟨(((shapeMap (simplexHom r gA)).app d).app l y).2, Or.inl fun x hx ↦ by
      obtain ⟨a, rfl⟩ := exists_eq_of_mem_face_shapeMap hgA y 0 hx
      exact (Fin.is_le a : _)⟩
  have hlower : ∀ {d : Index 2} {l} (z : (((part (triangle r N)).toDiagram).obj d).obj l),
      (∀ x ∈ (face (d := d) z.1).1 0, x.val ≤ m) →
        ∃ y, (φ.app d).app l y = z.1 := fun {d l} z h ↦ by
    obtain ⟨y, hy⟩ := exists_shapeMap hgA z fun i x hx ↦ by
      have hxm : x.val ≤ m := by
        fin_cases i
        · exact h x hx
        · obtain ⟨b, hb⟩ := (CobordismLow.Local.face_nonempty (d := d) z.1) 0
          exact (z.2 x hx b hb).trans (h b hb)
      exact ⟨⟨x.val, Nat.lt_succ_of_le hxm⟩, rfl⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  have sq := Sub.isPushout_attach φ (part_mono hupper) hφ
    (fun {d l} z hz ↦ by
      rcases hz.2 with h | h
      · exact Or.inr (hlower ⟨z, hz.1⟩ h)
      · refine Or.inl ⟨hz.1, fun i x hx ↦ ?_⟩
        fin_cases i
        · obtain ⟨a, ha⟩ := (CobordismLow.Local.face_nonempty (d := d) z) 1
          exact (h a ha).trans (hz.1 a ha x hx)
        · exact h x hx)
    (fun {d l} y y' _ _ e ↦ shapeMap_injective hgA d l (Subtype.ext e))
  let j := Sub.lift (shapeMap (simplexHom r gB) ≫ (part (triangle r N)).ι) V fun {d l} y ↦
    ⟨(((shapeMap (simplexHom r gB)).app d).app l y).2, fun i x hx ↦ by
      obtain ⟨a, rfl⟩ := exists_eq_of_mem_face_shapeMap hgB y i hx
      exact Nat.le_add_left m a.val⟩
  have : IsIso j := Sub.isIso_lift _ _ _
    (fun {d l} y y' e ↦ shapeMap_injective hgB d l (Subtype.ext e))
    fun {d l} z hz ↦ by
      obtain ⟨y, hy⟩ := exists_shapeMap hgB ⟨z, hz.1⟩ fun i x hx ↦
        ⟨⟨x.val - m, show x.val - m < n + 1 by
          have := x.isLt
          change x.val < m + n + 1 at this
          omega⟩, Fin.ext (Nat.sub_add_cancel (hz.2 i x hx))⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  let o := Sub.lift (shapeMap (simplexHom r cA)) (Sub.preimage φ V) fun {d l} y ↦
    ⟨(((shapeMap (simplexHom r gA)).app d).app l _).2, fun i x hx ↦ by
      obtain ⟨a, rfl⟩ := exists_eq_of_mem_face_shapeMap hgA _ i hx
      have ha : a = Fin.last m := by
        have hx' : gA.toOrderHom a ∈ (face (d := d) (((shapeMap (simplexHom r gA)).app d).app l
          (((shapeMap (simplexHom r cA)).app d).app l y)).1).1 i := hx
        rw [face_shapeMap hgA] at hx'
        obtain ⟨b, hb, hba⟩ := Finset.mem_map.1 hx'
        obtain ⟨c, rfl⟩ := exists_eq_of_mem_face_shapeMap hcA y i hb
        exact (hgA hba).symm
      exact ha ▸ le_rfl⟩
  have : IsIso o := Sub.isIso_lift _ _ _ (fun {d l} ↦ shapeMap_injective hcA d l)
    fun {d l} z hz ↦ exists_shapeMap hcA z fun i x hx ↦ ⟨0, Fin.ext (by
      have h : m ≤ (gA.toOrderHom x).val :=
        hz.2 i _ ((congrArg (fun G : Face r (plane N) ↦ gA.toOrderHom x ∈ G.1 i)
          (face_shapeMap hgA d l z)).mpr
            (Finset.mem_map_of_mem (planeVertices hgA i).toEmbedding hx))
      have := x.isLt
      change m ≤ x.val + 0 at h
      change x.val < m + 1 at this
      change m = x.val
      omega)⟩
  have hcomm : simplexHom r gA ≫ simplexHom r cA = simplexHom r gB ≫ simplexHom r cB := by
    refine Prod.ext rfl (congrArg Quiver.Hom.op (funext fun _ ↦ ?_))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Fin.ext (Nat.zero_add m).symm))
  have ha : o ≫ Sub.lift ((Sub.preimage φ V).ι ≫ φ) V (fun z ↦ z.2) =
      shapeMap (simplexHom r cB) ≫ j := by
    rw [← cancel_mono V.ι]
    change (shapeMap (simplexHom r cA) ≫ shapeMap (simplexHom r gA)) ≫ (part (triangle r N)).ι =
      (shapeMap (simplexHom r cB) ≫ shapeMap (simplexHom r gB)) ≫ (part (triangle r N)).ι
    rw [← shapeMap_comp, ← shapeMap_comp, hcomm]
  refine ⟨Sub.lift φ W hφ, j ≫ Sub.homOfLE (part_mono hupper),
    sq.flip.of_iso (asIso o).symm (Iso.refl _) (asIso j).symm (Iso.refl _) ?_ ?_ ?_ ?_, rfl, rfl⟩
  · exact (Category.comp_id _).trans ((IsIso.eq_inv_comp o).2 rfl)
  · exact (IsIso.comp_inv_eq j).2 (((IsIso.eq_inv_comp o).2 ha).trans (Category.assoc _ _ _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (IsIso.inv_hom_id_assoc j _).symm

/-- An injective map of simplices gives a monomorphism of triangles. -/
theorem mono_shapeMap (hf : Function.Injective f.toOrderHom) : Mono (shapeMap (simplexHom r f)) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun d ↦ @NatTrans.mono_of_mono_app _ _ _ _ _ _ _
    fun l ↦ (mono_iff_injective _).2 (shapeMap_injective hf d l)

/-- The square of restrictions of a triangle to two intervals with a common end is a homotopy
pullback in a cartesian target. -/
theorem isHomotopyPullback_intervals (hC : IsTarget C) (hcart : IsCartesian C) (r m n : ℕ) :
    IsHomotopyPullback
      (Canon.mapSpace.precomp (shapeMap (simplexHom r
        (SimplexCategory.subinterval (n := m + n) 0 m (by omega)))) (model C))
      (Canon.mapSpace.precomp (shapeMap (simplexHom r
        (SimplexCategory.subinterval (n := m + n) m n le_rfl))) (model C))
      (Canon.mapSpace.precomp (shapeMap (simplexHom r
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))) (model C))
      (Canon.mapSpace.precomp (shapeMap (simplexHom r
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))) (model C)) := by
  obtain ⟨fA, fB, sq, hA, hB⟩ := exists_isPushout_intervals r m n
  let Z := model C
  let incl := Sub.homOfLE (part_mono (ends_le_triangle (r := r) (n := ⦋m + n⦌) (a := m)))
  have := mono_shapeMap (r := r) (f := SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))
    fun x y _ ↦ Subsingleton.elim (α := Fin 1) x y
  have : Fibration (Canon.mapSpace.precomp (shapeMap (simplexHom r
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))) Z) :=
    CobordismLow.Local.fibration_precomp_model _ hC
  have := fun X : CobordismLow.Local.Diagram 2 ↦
    CobordismLow.Local.kanComplex_mapSpace_model hC X
  have pb := Canon.mapSpace.isPullback_precomp sq Z
  have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst pb
  have he := (Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_precomp_ends hC hcart (r := r) (n := ⦋m + n⦌) (a := m)
      (Nat.le_add_right m n))
  have w : Canon.mapSpace.precomp (fA ≫ incl) Z ≫ _ =
      Canon.mapSpace.precomp (fB ≫ incl) Z ≫ _ :=
    (congrArg (· ≫ _) (Canon.mapSpace.precomp_comp fA incl Z)).trans ((Category.assoc _ _ _).trans
      ((congrArg (Canon.mapSpace.precomp incl Z ≫ ·) pb.w).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Canon.mapSpace.precomp_comp fB incl Z).symm))))
  have hlift : hoPullback.lift w = Canon.mapSpace.precomp incl Z ≫ hoPullback.lift pb.w := by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (Canon.mapSpace.precomp_comp _ _ _)
      (Canon.mapSpace.precomp_comp _ _ _)
  have := IsHomotopyPullback.of_isWeakEquivalence_lift w (hlift.symm ▸ he.comp hl)
  rwa [hA, hB] at this

/-- The total simplicial space of a cartesian target satisfies the Segal condition at every
label. -/
theorem isSegalSpace_slice_obj (hC : IsTarget C) (hcart : IsCartesian C) (r : ℕ)
    (k : Fin 1 → SimplexCategory) : IsSegalSpace (((obj C).obj (r : SegalGamma)).slice 0 k) := by
  have h : sliceFunctor (0 : Fin 1) k = Functor.pi' fun _ ↦ 𝟭 SimplexCategory :=
    congrArg Functor.pi' (funext fun j ↦ if_pos (Subsingleton.elim j 0))
  rw [NUpleSimplicialSpace.slice, h]
  exact ⟨fun n ↦ CobordismLow.Local.kanComplex_mapSpace_model hC _,
    fun m n ↦ isHomotopyPullback_intervals hC hcart r m n⟩

end FusionFieldTheory.Codiagonal
