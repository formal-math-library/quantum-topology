import Canon.AlgebraicTopology.SimplicialSpace.Segal
import Mathlib.AlgebraicTopology.SimplicialSet.Path
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

universe v₁ u₁ u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace CategoryTheory.SimplicialObject

section General

variable {C : Type u₁} [Category.{v₁} C] [HasLimits C] (Z : SimplicialObject C)

/-- The `i`-th vertex `Z(S_n) ⟶ Z_0`, the projection of the multiequalizer to a vertex. -/
noncomputable def spineVertex (n : ℕ) (i : Fin (n + 1)) : Z.segalTarget n ⟶ Z _⦋0⦌ :=
  Multiequalizer.ι (Z.spineIndex n) (.inl i)

/-- The `i`-th edge `Z(S_n) ⟶ Z_1`, the projection of the multiequalizer to an edge. -/
noncomputable def spineEdge (n : ℕ) (i : Fin n) : Z.segalTarget n ⟶ Z _⦋1⦌ :=
  Multiequalizer.ι (Z.spineIndex n) (.inr i)

/-- The source `d_1` of the `i`-th edge is the `i`-th vertex. -/
@[reassoc (attr := simp)]
theorem spineEdge_δ_one (n : ℕ) (i : Fin n) :
    Z.spineEdge n i ≫ Z.δ 1 = Z.spineVertex n i.castSucc :=
  (Multiequalizer.condition (Z.spineIndex n) (.inl i)).trans (Category.comp_id _)

/-- The target `d_0` of the `i`-th edge is the `(i + 1)`-st vertex. -/
@[reassoc (attr := simp)]
theorem spineEdge_δ_zero (n : ℕ) (i : Fin n) :
    Z.spineEdge n i ≫ Z.δ 0 = Z.spineVertex n i.succ :=
  (Multiequalizer.condition (Z.spineIndex n) (.inr i)).trans (Category.comp_id _)

/-- Maps into `Z(S_n)` agree when their vertex and edge components agree. -/
theorem segalTarget_hom_ext {W : C} {n : ℕ} {f g : W ⟶ Z.segalTarget n}
    (hv : ∀ i, f ≫ Z.spineVertex n i = g ≫ Z.spineVertex n i)
    (he : ∀ i, f ≫ Z.spineEdge n i = g ≫ Z.spineEdge n i) : f = g := by
  apply Multiequalizer.hom_ext
  rintro (i | i)
  · exact hv i
  · exact he i

/-- The map into `Z(S_n)` with given vertices and edges, each edge running from its vertex `i`
(by `d_1`) to its vertex `i + 1` (by `d_0`). -/
noncomputable def spineLift {W : C} (n : ℕ) (v : Fin (n + 1) → (W ⟶ Z _⦋0⦌))
    (e : Fin n → (W ⟶ Z _⦋1⦌)) (hs : ∀ i, e i ≫ Z.δ 1 = v i.castSucc)
    (ht : ∀ i, e i ≫ Z.δ 0 = v i.succ) : W ⟶ Z.segalTarget n :=
  Multiequalizer.lift _ _
    (fun a => match a with
      | .inl i => v i
      | .inr i => e i)
    (by
      rintro (i | i)
      · exact (hs i).trans (Category.comp_id _).symm
      · exact (ht i).trans (Category.comp_id _).symm)

/-- The vertices of `spineLift` are the given ones. -/
@[reassoc (attr := simp)]
theorem spineLift_vertex {W : C} (n : ℕ) (v : Fin (n + 1) → (W ⟶ Z _⦋0⦌))
    (e : Fin n → (W ⟶ Z _⦋1⦌)) (hs : ∀ i, e i ≫ Z.δ 1 = v i.castSucc)
    (ht : ∀ i, e i ≫ Z.δ 0 = v i.succ) (i : Fin (n + 1)) :
    Z.spineLift n v e hs ht ≫ Z.spineVertex n i = v i :=
  Multiequalizer.lift_ι _ _ _ _ _

/-- The edges of `spineLift` are the given ones. -/
@[reassoc (attr := simp)]
theorem spineLift_edge {W : C} (n : ℕ) (v : Fin (n + 1) → (W ⟶ Z _⦋0⦌))
    (e : Fin n → (W ⟶ Z _⦋1⦌)) (hs : ∀ i, e i ≫ Z.δ 1 = v i.castSucc)
    (ht : ∀ i, e i ≫ Z.δ 0 = v i.succ) (i : Fin n) :
    Z.spineLift n v e hs ht ≫ Z.spineEdge n i = e i :=
  Multiequalizer.lift_ι _ _ _ _ _

/-- The vertex components of the Segal map are the restrictions to the vertices. -/
@[reassoc (attr := simp)]
theorem segalMap_spineVertex (n : ℕ) (i : Fin (n + 1)) :
    Z.segalMap n ≫ Z.spineVertex n i = Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op :=
  Multiequalizer.lift_ι _ _ _ _ _

/-- The edge components of the Segal map are the restrictions to the consecutive edges. -/
@[reassoc (attr := simp)]
theorem segalMap_spineEdge (n : ℕ) (i : Fin n) :
    Z.segalMap n ≫ Z.spineEdge n i = Z.map (mkOfSucc i).op :=
  Multiequalizer.lift_ι _ _ _ _ _

/-- `Z(S_0) ≅ Z_0`: the spine `S_0` is one vertex and no edge, so the multiequalizer is `Z_0`,
by the projection to the vertex. -/
noncomputable def segalTargetZeroIso : Z.segalTarget 0 ≅ Z _⦋0⦌ where
  hom := Z.spineVertex 0 0
  inv := Z.spineLift 0 (fun _ => 𝟙 _) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  hom_inv_id := by
    apply Z.segalTarget_hom_ext
    · intro i
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      simp
    · intro i
      exact i.elim0
  inv_hom_id := Z.spineLift_vertex _ _ _ _ _ _

/-- The Segal map `s_0` followed by the projection to the vertex is the identity of `Z_0`. -/
theorem segalMap_zero_spineVertex : Z.segalMap 0 ≫ Z.spineVertex 0 0 = 𝟙 _ := by
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _))
  rw [segalMap_spineVertex, h0, op_id, Z.map_id]

/-- The restriction `Z(S_{n+1}) ⟶ Z(S_n)` along the inclusion of the spine `S_n` as the first
`n` edges of `S_{n+1}`. -/
noncomputable def segalRestrict (n : ℕ) : Z.segalTarget (n + 1) ⟶ Z.segalTarget n :=
  Z.spineLift n (fun i => Z.spineVertex (n + 1) i.castSucc)
    (fun i => Z.spineEdge (n + 1) i.castSucc) (fun i => Z.spineEdge_δ_one (n + 1) i.castSucc)
    (fun i => (Z.spineEdge_δ_zero (n + 1) i.castSucc).trans (by rw [Fin.succ_castSucc]))

/-- The vertices of the restriction `Z(S_{n+1}) ⟶ Z(S_n)`. -/
@[reassoc (attr := simp)]
theorem segalRestrict_spineVertex (n : ℕ) (i : Fin (n + 1)) :
    Z.segalRestrict n ≫ Z.spineVertex n i = Z.spineVertex (n + 1) i.castSucc :=
  Z.spineLift_vertex _ _ _ _ _ _

/-- The edges of the restriction `Z(S_{n+1}) ⟶ Z(S_n)`. -/
@[reassoc (attr := simp)]
theorem segalRestrict_spineEdge (n : ℕ) (i : Fin n) :
    Z.segalRestrict n ≫ Z.spineEdge n i = Z.spineEdge (n + 1) i.castSucc :=
  Z.spineLift_edge _ _ _ _ _ _

/-- The map `Z(S_n) ×_{Z_0} Z_1 ⟶ Z(S_{n+1})` that appends an edge, whose source is the last
vertex, to a path of length `n`. -/
noncomputable def segalAppend (n : ℕ) :
    pullback (Z.spineVertex n (Fin.last n)) (Z.δ 1) ⟶ Z.segalTarget (n + 1) :=
  Z.spineLift (n + 1)
    (fun i => Fin.lastCases (pullback.snd _ _ ≫ Z.δ 0)
      (fun j => pullback.fst _ _ ≫ Z.spineVertex n j) i)
    (fun i => Fin.lastCases (pullback.snd _ _)
      (fun j => pullback.fst _ _ ≫ Z.spineEdge n j) i)
    (fun i => by
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact pullback.condition.symm
      | cast j => simp [Fin.lastCases_castSucc])
    (fun i => by
      induction i using Fin.lastCases with
      | last => simp [Fin.lastCases_last]
      | cast j =>
        rw [Fin.succ_castSucc]
        simp only [Fin.lastCases_castSucc, Category.assoc, spineEdge_δ_zero])

/-- The last vertex of an appended path is the target of the appended edge. -/
@[reassoc (attr := simp)]
theorem segalAppend_spineVertex_last (n : ℕ) :
    Z.segalAppend n ≫ Z.spineVertex (n + 1) (Fin.last (n + 1)) = pullback.snd _ _ ≫ Z.δ 0 := by
  simp [segalAppend, Fin.lastCases_last]

/-- The earlier vertices of an appended path are those of the path. -/
@[reassoc (attr := simp)]
theorem segalAppend_spineVertex_castSucc (n : ℕ) (j : Fin (n + 1)) :
    Z.segalAppend n ≫ Z.spineVertex (n + 1) j.castSucc =
      pullback.fst _ _ ≫ Z.spineVertex n j := by
  simp [segalAppend, Fin.lastCases_castSucc]

/-- The last edge of an appended path is the appended edge. -/
@[reassoc (attr := simp)]
theorem segalAppend_spineEdge_last (n : ℕ) :
    Z.segalAppend n ≫ Z.spineEdge (n + 1) (Fin.last n) = pullback.snd _ _ := by
  simp [segalAppend, Fin.lastCases_last]

/-- The earlier edges of an appended path are those of the path. -/
@[reassoc (attr := simp)]
theorem segalAppend_spineEdge_castSucc (n : ℕ) (j : Fin n) :
    Z.segalAppend n ≫ Z.spineEdge (n + 1) j.castSucc = pullback.fst _ _ ≫ Z.spineEdge n j := by
  simp [segalAppend, Fin.lastCases_castSucc]

/-- `Z(S_{n+1}) ≅ Z(S_n) ×_{Z_0} Z_1`, the last vertex of `S_n` against the source `d_1` of the
last edge; the first projection is the restriction to `S_n`, the second the last edge. -/
noncomputable def segalTargetSuccIso (n : ℕ) :
    Z.segalTarget (n + 1) ≅ pullback (Z.spineVertex n (Fin.last n)) (Z.δ 1) where
  hom := pullback.lift (Z.segalRestrict n) (Z.spineEdge (n + 1) (Fin.last n)) (by simp)
  inv := Z.segalAppend n
  hom_inv_id := by
    apply Z.segalTarget_hom_ext
    · intro i
      induction i using Fin.lastCases <;>
        simp [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Fin.succ_last]
    · intro i
      induction i using Fin.lastCases <;>
        simp [pullback.lift_fst_assoc, pullback.lift_snd]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply Z.segalTarget_hom_ext <;> intro i <;> simp [pullback.lift_fst_assoc]
    · simp [pullback.lift_snd]

/-- The first projection of `Z(S_{n+1}) ≅ Z(S_n) ×_{Z_0} Z_1` is the restriction to `S_n`. -/
@[reassoc (attr := simp)]
theorem segalTargetSuccIso_hom_fst (n : ℕ) :
    (Z.segalTargetSuccIso n).hom ≫ pullback.fst _ _ = Z.segalRestrict n :=
  pullback.lift_fst _ _ _

/-- The second projection of `Z(S_{n+1}) ≅ Z(S_n) ×_{Z_0} Z_1` is the last edge. -/
@[reassoc (attr := simp)]
theorem segalTargetSuccIso_hom_snd (n : ℕ) :
    (Z.segalTargetSuccIso n).hom ≫ pullback.snd _ _ = Z.spineEdge (n + 1) (Fin.last n) :=
  pullback.lift_snd _ _ _

/-- `Z(S_{n+1})` is the fibre product of `Z(S_n)` (by its last vertex) and `Z_1` (by `d_1`) over
`Z_0`, by an isomorphism compatible with both projections: the first is the restriction to the
first `n` edges, the second the projection to the last edge. -/
theorem segalTarget_succ_iso_pullback_both (n : ℕ) :
    ∃ φ : Z.segalTarget (n + 1) ≅
        pullback (Multiequalizer.ι (Z.spineIndex n) (Sum.inl (Fin.last n))) (Z.δ 1),
      φ.hom ≫ pullback.fst _ _ = Z.segalRestrict n ∧
      φ.hom ≫ pullback.snd _ _ =
        Multiequalizer.ι (Z.spineIndex (n + 1)) (Sum.inr (Fin.last n)) :=
  ⟨Z.segalTargetSuccIso n, Z.segalTargetSuccIso_hom_fst n, Z.segalTargetSuccIso_hom_snd n⟩

/-- The fibre product `Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` of `m + 1` copies of `Z_1`, bracketed to the
left, together with its map to `Z_0` by `d_0` of the last factor. -/
noncomputable def fibreProductAux (m : ℕ) : Σ P : C, P ⟶ Z _⦋0⦌ :=
  match m with
  | 0 => ⟨Z _⦋1⦌, Z.δ 0⟩
  | m + 1 => ⟨pullback (fibreProductAux m).2 (Z.δ 1), pullback.snd _ _ ≫ Z.δ 0⟩

/-- The target of the `n`-th Segal map as written in the source: the iterated fibre product of `n`
copies of `Z_1` over `Z_0`, `d_0` of each factor against `d_1` of the next; `Z_0` for `n = 0`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered. -/
noncomputable def iteratedFibreProduct (n : ℕ) : C :=
  match n with
  | 0 => Z _⦋0⦌
  | m + 1 => (Z.fibreProductAux m).1

/-- The projections of `Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` (`m + 1` factors) to its factors. -/
noncomputable def fibreProductAuxπ (m : ℕ) (i : Fin (m + 1)) :
    (Z.fibreProductAux m).1 ⟶ Z _⦋1⦌ :=
  match m, i with
  | 0, _ => 𝟙 _
  | m + 1, i => Fin.lastCases (pullback.snd (Z.fibreProductAux m).2 (Z.δ 1))
      (fun j => pullback.fst (Z.fibreProductAux m).2 (Z.δ 1) ≫ fibreProductAuxπ m j) i

/-- The projections of the printed iterated fibre product `Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` to its `n`
factors.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered. -/
noncomputable def iteratedFibreProductπ (n : ℕ) (i : Fin n) :
    Z.iteratedFibreProduct n ⟶ Z _⦋1⦌ :=
  match n, i with
  | m + 1, i => Z.fibreProductAuxπ m i

/-- The last factor projection of a fibre product of `m + 2` factors is the second projection. -/
theorem fibreProductAuxπ_succ_last (m : ℕ) :
    Z.fibreProductAuxπ (m + 1) (Fin.last (m + 1)) =
      pullback.snd (Z.fibreProductAux m).2 (Z.δ 1) := by
  rw [fibreProductAuxπ]
  exact Fin.lastCases_last

/-- The earlier factor projections of a fibre product of `m + 2` factors factor through the first
projection. -/
theorem fibreProductAuxπ_succ_castSucc (m : ℕ) (j : Fin (m + 1)) :
    Z.fibreProductAuxπ (m + 1) j.castSucc =
      pullback.fst (Z.fibreProductAux m).2 (Z.δ 1) ≫ Z.fibreProductAuxπ m j := by
  rw [fibreProductAuxπ]
  exact Fin.lastCases_castSucc _

/-- Maps into `Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` agree when all their factor components agree. -/
theorem fibreProductAux_hom_ext {X : C} (m : ℕ) : ∀ {g g' : X ⟶ (Z.fibreProductAux m).1},
    (∀ i, g ≫ Z.fibreProductAuxπ m i = g' ≫ Z.fibreProductAuxπ m i) → g = g' := by
  induction m with
  | zero =>
    intro g g' h
    exact (Category.comp_id g).symm.trans ((h 0).trans (Category.comp_id g'))
  | succ m ih =>
    intro g g' h
    refine pullback.hom_ext (f := (Z.fibreProductAux m).2) (g := Z.δ 1) ?_ ?_
    · apply ih
      intro j
      have := h j.castSucc
      rw [fibreProductAuxπ_succ_castSucc] at this
      exact (Category.assoc _ _ _).trans (this.trans (Category.assoc _ _ _).symm)
    · have := h (Fin.last (m + 1))
      rwa [fibreProductAuxπ_succ_last] at this

/-- The map into `Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` (`m + 1` factors) with given factor components,
`d_0` of each against `d_1` of the next, together with its composite with the last vertex. -/
noncomputable def fibreProductAuxLift {X : C} (m : ℕ) (f : Fin (m + 1) → (X ⟶ Z _⦋1⦌))
    (h : ∀ i : Fin m, f i.castSucc ≫ Z.δ 0 = f i.succ ≫ Z.δ 1) :
    {g : X ⟶ (Z.fibreProductAux m).1 // g ≫ (Z.fibreProductAux m).2 = f (Fin.last m) ≫ Z.δ 0} :=
  match m, f, h with
  | 0, f, _ => ⟨f (Fin.last 0), rfl⟩
  | m + 1, f, h =>
    ⟨pullback.lift (f := (Z.fibreProductAux m).2) (g := Z.δ 1)
        (fibreProductAuxLift m (fun i => f i.castSucc) (fun i => h i.castSucc)).1
        (f (Fin.last (m + 1)))
        ((fibreProductAuxLift m (fun i => f i.castSucc) (fun i => h i.castSucc)).2.trans
          (h (Fin.last m))),
      pullback.lift_snd_assoc _ _ _ _⟩

/-- The factor components of `fibreProductAuxLift` are the given maps. -/
theorem fibreProductAuxLift_π {X : C} (m : ℕ) : ∀ (f : Fin (m + 1) → (X ⟶ Z _⦋1⦌))
    (h : ∀ i : Fin m, f i.castSucc ≫ Z.δ 0 = f i.succ ≫ Z.δ 1) (i : Fin (m + 1)),
    (Z.fibreProductAuxLift m f h).1 ≫ Z.fibreProductAuxπ m i = f i := by
  induction m with
  | zero =>
    intro f h i
    obtain rfl := Subsingleton.elim (α := Fin 1) i (Fin.last 0)
    exact Category.comp_id _
  | succ m ih =>
    intro f h i
    induction i using Fin.lastCases with
    | last =>
      rw [fibreProductAuxπ_succ_last]
      exact pullback.lift_snd _ _ _
    | cast j =>
      rw [fibreProductAuxπ_succ_castSucc]
      exact (pullback.lift_fst_assoc _ _ _ _).trans (ih _ _ j)

omit [HasLimits C] in
/-- Consecutive edges of an `(m + 1)`-simplex meet: `d_0` of the `i`-th edge is `d_1` of the
next one. -/
theorem map_mkOfSucc_castSucc_δ_zero (m : ℕ) (i : Fin m) :
    Z.map (mkOfSucc (n := m + 1) i.castSucc).op ≫ Z.δ 0 =
      Z.map (mkOfSucc i.succ).op ≫ Z.δ 1 := by
  rw [SimplicialObject.δ_def, SimplicialObject.δ_def, ← Z.map_comp, ← Z.map_comp, ← op_comp,
    ← op_comp, δ_zero_mkOfSucc, δ_one_mkOfSucc, Fin.succ_castSucc]

/-- The `n`-th Segal map `s_n : Z_n → Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` as written in the source, whose
`i`-th factor is the restriction to the `i`-th consecutive edge `{i, i+1}` of `Δ[n]`; the identity
of `Z_0` for `n = 0`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered. -/
noncomputable def printedSegalMap (n : ℕ) : Z _⦋n⦌ ⟶ Z.iteratedFibreProduct n :=
  match n with
  | 0 => 𝟙 _
  | m + 1 => (Z.fibreProductAuxLift m (fun i => Z.map (mkOfSucc i).op)
      (Z.map_mkOfSucc_castSucc_δ_zero m)).1

/-- The factor components of the printed Segal map are the restrictions to the consecutive
edges. -/
theorem printedSegalMap_π (n : ℕ) (i : Fin n) :
    Z.printedSegalMap n ≫ Z.iteratedFibreProductπ n i = Z.map (mkOfSucc i).op := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact Z.fibreProductAuxLift_π m _ _ i

/-- Helper for the induction: `Z(S_{m+1})` is the fibre product of `m + 1` copies of `Z_1`,
compatibly with all factor projections and with the last vertex. -/
theorem segalTarget_succ_iso_fibreProductAux (m : ℕ) :
    ∃ φ : Z.segalTarget (m + 1) ≅ (Z.fibreProductAux m).1,
      (∀ i : Fin (m + 1), φ.hom ≫ Z.fibreProductAuxπ m i = Z.spineEdge (m + 1) i) ∧
      φ.hom ≫ (Z.fibreProductAux m).2 = Z.spineVertex (m + 1) (Fin.last (m + 1)) := by
  induction m with
  | zero =>
    have : IsIso (Z.spineVertex 0 (Fin.last 0)) := (Z.segalTargetZeroIso).isIso_hom
    let e := asIso (pullback.snd (Z.spineVertex 0 (Fin.last 0)) (Z.δ 1))
    refine ⟨Z.segalTargetSuccIso 0 ≪≫ e, ?_, ?_⟩
    · intro i
      obtain rfl := Subsingleton.elim (α := Fin 1) i (Fin.last 0)
      exact (Category.comp_id _).trans (Z.segalTargetSuccIso_hom_snd 0)
    · show ((Z.segalTargetSuccIso 0).hom ≫ pullback.snd _ _) ≫ Z.δ 0 = _
      exact (Category.assoc _ _ _).trans ((Z.segalTargetSuccIso_hom_snd_assoc 0 (Z.δ 0)).trans
        (Z.spineEdge_δ_zero 1 (Fin.last 0)))
  | succ m ih =>
    obtain ⟨φ, hπ, ht⟩ := ih
    have e₁ : Z.spineVertex (m + 1) (Fin.last (m + 1)) ≫ 𝟙 _ =
        φ.hom ≫ (Z.fibreProductAux m).2 := by
      rw [ht, Category.comp_id]
    have e₂ : Z.δ (n := 0) 1 ≫ 𝟙 _ = 𝟙 _ ≫ Z.δ 1 := by
      rw [Category.comp_id, Category.id_comp]
    let ψ := asIso (pullback.map _ _ _ _ φ.hom (𝟙 _) (𝟙 _) e₁ e₂)
    show ∃ φ : Z.segalTarget (m + 1 + 1) ≅ pullback (Z.fibreProductAux m).2 (Z.δ 1),
      (∀ i : Fin (m + 1 + 1),
        φ.hom ≫ Z.fibreProductAuxπ (m + 1) i = Z.spineEdge (m + 1 + 1) i) ∧
      φ.hom ≫ pullback.snd _ _ ≫ Z.δ 0 = Z.spineVertex (m + 1 + 1) (Fin.last (m + 1 + 1))
    refine ⟨Z.segalTargetSuccIso (m + 1) ≪≫ ψ, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [fibreProductAuxπ_succ_last]
        simp [ψ, pullback.lift_snd]
      | cast j =>
        rw [fibreProductAuxπ_succ_castSucc]
        simp [ψ, pullback.lift_fst_assoc, hπ]
    · simp [ψ, pullback.lift_snd_assoc, Fin.succ_last]

/-- The multiequalizer `Z(S_n)` of the spine diagram is the printed iterated fibre product
`Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` (`n` factors, `d_0` of each factor against `d_1` of the next; `Z_0`
for `n = 0`), by an isomorphism compatible with every factor projection (the `i`-th factor is the
`i`-th edge of the spine) and carrying the Segal map `segalMap` to the printed Segal map `s_n`. -/
theorem segalTarget_iso_iteratedFibreProduct (n : ℕ) :
    ∃ φ : Z.segalTarget n ≅ Z.iteratedFibreProduct n,
      (∀ i : Fin n, φ.hom ≫ Z.iteratedFibreProductπ n i =
        Multiequalizer.ι (Z.spineIndex n) (Sum.inr i)) ∧
      Z.segalMap n ≫ φ.hom = Z.printedSegalMap n := by
  cases n with
  | zero => exact ⟨Z.segalTargetZeroIso, fun i => i.elim0, Z.segalMap_zero_spineVertex⟩
  | succ m =>
    show ∃ φ : Z.segalTarget (m + 1) ≅ (Z.fibreProductAux m).1,
      (∀ i : Fin (m + 1), φ.hom ≫ Z.fibreProductAuxπ m i =
        Multiequalizer.ι (Z.spineIndex (m + 1)) (Sum.inr i)) ∧
      Z.segalMap (m + 1) ≫ φ.hom = (Z.fibreProductAuxLift m (fun i => Z.map (mkOfSucc i).op)
        (Z.map_mkOfSucc_castSucc_δ_zero m)).1
    obtain ⟨φ, hπ, -⟩ := Z.segalTarget_succ_iso_fibreProductAux m
    refine ⟨φ, hπ, ?_⟩
    apply Z.fibreProductAux_hom_ext m
    intro i
    rw [Category.assoc, hπ, segalMap_spineEdge, Z.fibreProductAuxLift_π]

/-- For `n ≥ 1` the isomorphism of `segalTarget_iso_iteratedFibreProduct` is unique: an
isomorphism compatible with every factor projection is determined. -/
theorem segalTarget_iso_iteratedFibreProduct_unique (m : ℕ)
    (φ ψ : Z.segalTarget (m + 1) ≅ Z.iteratedFibreProduct (m + 1))
    (hφ : ∀ i, φ.hom ≫ Z.iteratedFibreProductπ (m + 1) i =
      Multiequalizer.ι (Z.spineIndex (m + 1)) (Sum.inr i))
    (hψ : ∀ i, ψ.hom ≫ Z.iteratedFibreProductπ (m + 1) i =
      Multiequalizer.ι (Z.spineIndex (m + 1)) (Sum.inr i)) :
    φ = ψ :=
  Iso.ext (Z.fibreProductAux_hom_ext m fun i => (hφ i).trans (hψ i).symm)

/-- For `n = 0` the multiequalizer is `Z_0`, by the projection to the vertex, which carries the
Segal map `s_0` to the identity of `Z_0`. -/
theorem segalTarget_zero_iso :
    ∃ φ : Z.segalTarget 0 ≅ Z _⦋0⦌,
      φ.hom = Multiequalizer.ι (Z.spineIndex 0) (Sum.inl 0) ∧ Z.segalMap 0 ≫ φ.hom = 𝟙 _ :=
  ⟨Z.segalTargetZeroIso, rfl, Z.segalMap_zero_spineVertex⟩

end General

/-- For a simplicial set `X`, `X(S_n)` is the set of paths of length `n` in `X` (the data of a
map `S_n ⟶ X`): a point of the multiequalizer is its family of vertices and edges. -/
noncomputable def segalTargetEquivPath (X : SSet.{u}) (n : ℕ) :
    segalTarget X n ≃ SSet.Path X n where
  toFun x :=
    { vertex := fun i => Multiequalizer.ι (spineIndex X n) (.inl i) x
      arrow := fun i => Multiequalizer.ι (spineIndex X n) (.inr i) x
      arrow_src := fun i =>
        types_congr_hom (Multiequalizer.condition (spineIndex X n) (Sum.inl i)) x
      arrow_tgt := fun i =>
        types_congr_hom (Multiequalizer.condition (spineIndex X n) (Sum.inr i)) x }
  invFun p := Multiequalizer.lift (spineIndex X n) PUnit.{u + 1}
      (fun a => match a with
        | .inl i => TypeCat.ofHom fun _ => p.vertex i
        | .inr i => TypeCat.ofHom fun _ => p.arrow i)
      (by
        rintro (i | i)
        · ext
          exact p.arrow_src i
        · ext
          exact p.arrow_tgt i) PUnit.unit
  left_inv x := Concrete.multiequalizer_ext (I := spineIndex X n) _ _ (by
    rintro (i | i)
    · exact types_congr_hom (Multiequalizer.lift_ι (spineIndex X n) _ _ _ (Sum.inl i)) _
    · exact types_congr_hom (Multiequalizer.lift_ι (spineIndex X n) _ _ _ (Sum.inr i)) _)
  right_inv p := SSet.Path.ext
    (funext fun i => types_congr_hom (Multiequalizer.lift_ι (spineIndex X n) _ _ _ (.inl i)) _)
    (funext fun i => types_congr_hom (Multiequalizer.lift_ι (spineIndex X n) _ _ _ (.inr i)) _)

/-- The bijection `X(S_n) ≃ Path X n` carries the Segal map to Mathlib's spine map
`X_n → Path X n`. -/
theorem segalTargetEquivPath_segalMap (X : SSet.{u}) (n : ℕ) (x : X _⦋n⦌) :
    segalTargetEquivPath X n (segalMap X n x) = X.spine n x := by
  refine SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)
  · show (segalMap X n ≫ Multiequalizer.ι (spineIndex X n) (.inl i)) x = _
    exact types_congr_hom (segalMap_spineVertex X n i) x
  · show (segalMap X n ≫ Multiequalizer.ι (spineIndex X n) (.inr i)) x = _
    exact types_congr_hom (segalMap_spineEdge X n i) x

end CategoryTheory.SimplicialObject

namespace CategoryTheory.NFoldSimplicialObject

/-- A simplicial direction of `X_i` is the direction one further of `X`: the simplicial space of
`X_i` in direction `p`, the other coordinates at `k'`, is that of `X` in direction `p + 1`, the
other coordinates at `([i], k')`. -/
theorem pi'_comp_level {C : Type u₁} [Category.{v₁} C] {n : ℕ}
    (X : NFoldSimplicialObject (n + 1) C) (i : ℕ) (p : Fin n) (k' : Fin n → SimplexCategoryᵒᵖ) :
    Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k' j)) ⋙ level X i =
      Functor.pi' (fun j => if j = p.succ then 𝟭 SimplexCategoryᵒᵖ else
        (Functor.const SimplexCategoryᵒᵖ).obj
          ((Fin.cons (op ⦋i⦌) k' : Fin (n + 1) → SimplexCategoryᵒᵖ) j)) ⋙ X := by
  show Functor.pi' (fun j => Functor.prod' ((Functor.const _).obj (op ⦋i⦌))
      (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k' j))) ⋙
      Fin.insertNth (α := fun _ => SimplexCategoryᵒᵖ × (Fin n → SimplexCategoryᵒᵖ) ⥤
        SimplexCategoryᵒᵖ) 0 (CategoryTheory.Prod.fst _ _)
          (fun j' => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ j') j) ⋙ X = _
  congr 2
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_zero, if_neg (Fin.succ_ne_zero p).symm]
    rfl
  | succ j =>
    rw [Fin.insertNth_zero', Fin.cons_succ, Fin.cons_succ]
    by_cases h : j = p
    · subst h
      rw [if_pos rfl]
      exact (Functor.pi'_eval _ _).trans (if_pos rfl)
    · rw [if_neg (fun e => h (Fin.succ_injective _ e))]
      exact (Functor.pi'_eval _ _).trans (if_neg h)

/-- An `(n + 1)`-fold simplicial space is strictly Segal in every direction exactly when its
Segal maps in the first direction are weak homotopy equivalences and every `X_i` is strictly Segal
in every direction: the recursive reading of ⸤Local⸥ in Definition 5.5.
See more: Schommer-Pries, Invertible topological field theories, §5.1.2, Definition 5.5 (Local and
Segal Condition) with the remark following it. -/
theorem satisfiesStrictSegalInEachDirection_iff {n : ℕ}
    (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{u}) :
    SatisfiesStrictSegalInEachDirection X ↔
      (∀ (k : Fin (n + 1) → SimplexCategoryᵒᵖ) (m : ℕ),
        DeltaGenerated.weakHomotopyEquivalences (SimplicialObject.segalMap
        (Functor.pi' (fun j => if j = 0 then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ X) m)) ∧
        ∀ i : ℕ, SatisfiesStrictSegalInEachDirection (level X i) := by
  constructor
  · intro h
    refine ⟨h 0, fun i p k' => ?_⟩
    rw [pi'_comp_level]
    exact h p.succ _
  · rintro ⟨h0, hl⟩ p k
    cases p using Fin.cases with
    | zero => exact h0 k
    | succ q =>
      have e := pi'_comp_level X (k 0).unop.len q (Fin.tail k)
      have hk : (Fin.cons (op ⦋(k 0).unop.len⦌) (Fin.tail k) : Fin (n + 1) → SimplexCategoryᵒᵖ)
          = k := Fin.cons_self_tail k
      rw [hk] at e
      rw [← e]
      exact hl _ q _

end CategoryTheory.NFoldSimplicialObject
