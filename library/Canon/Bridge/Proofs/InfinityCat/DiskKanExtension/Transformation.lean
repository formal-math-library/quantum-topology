/-
Pushes to the coordinates given by coCartesian transformations of the fibres.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Existence
import Canon.Bridge.Proofs.InfinityCat.SliceProducts

/-!
# Pushes from coCartesian transformations

A coCartesian transformation from the inclusion of a fibre to a map to another fibre which keeps
a property of vertices gives the cylinder of a push between the simplices over the identities in
the slices: to a simplex ending at `x` it joins its images, ending at the image of `x`.

## Main results

* `InfinityCat.DiskKanExtension.exists_cylinder_of_homotopy`
* `InfinityCat.DiskKanExtension.exists_isPush_of_transformation`
* `InfinityCat.DiskKanExtension.isCoordinatePush_of_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.Rectification (idPart toSegalNerve)
open Canon (SegalGamma)
open Canon.RelativeExtension Canon.RelativeJoin

noncomputable section

namespace InfinityCat.DiskKanExtension

variable {X : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {s t : NFin.{u} _⦋0⦌}

/-- A simplex over the identity in the slice over a vertex over `s` is in the fibre over `s`. -/
theorem mem_fibre_of_idPart {x : X _⦋0⦌} (hx : π.app _ x = s) {a : SimplexCategoryᵒᵖ}
    (σ : (idPart π P x : SSet.{u}).obj a) :
    σ.1.1.1 ∈ (fibre π s).obj (op ⦋a.unop.len + 1⦌) := by
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 σ.2
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ ⦋0⦌ 0, ?_⟩
  refine Eq.trans ?_ (congrArg Subtype.val hθ)
  show (NFin.{u}).map _ s = (NFin.{u}).map _ ((NFin.{u}).map _ (π.app _ x))
  rw [hx, ← Functor.map_comp_apply]
  exact congrArg (fun k ↦ (NFin.{u}).map k s)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A monotone map to `⦋1⦌`, with the last vertex sent to `1` added. -/
def tailOne {a : SimplexCategory} (c : a ⟶ ⦋1⦌) : ⦋a.len + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases 1 c.toOrderHom
      monotone' := fun i j hij ↦ by
        induction j using Fin.lastCases with
        | last =>
          refine le_trans ?_ (le_of_eq (Fin.lastCases_last (motive := fun _ ↦ Fin 2)).symm)
          exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
          | cast i => simpa using c.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 hij) }

theorem tailOne_castSucc {a : SimplexCategory} (c : a ⟶ ⦋1⦌) (i : Fin (a.len + 1)) :
    (tailOne c).toOrderHom i.castSucc = c.toOrderHom i :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin 2) i

theorem tailOne_last {a : SimplexCategory} (c : a ⟶ ⦋1⦌) :
    (tailOne c).toOrderHom (Fin.last _) = 1 :=
  Fin.lastCases_last (motive := fun _ ↦ Fin 2)

theorem tailOne_natural {a b : SimplexCategory} (g : a ⟶ b) (c : b ⟶ ⦋1⦌) :
    tailOne (g ≫ c) = SSet.overVertex.extendLast g ≫ tailOne c :=
  hom_ext fun i ↦ by
    show _ = (tailOne c).toOrderHom ((SSet.overVertex.extendLast g).toOrderHom i)
    induction i using Fin.lastCases with
    | last => rw [SSet.overVertex.extendLast_last, tailOne_last, tailOne_last]
    | cast i =>
      rw [SSet.overVertex.extendLast_castSucc, tailOne_castSucc, tailOne_castSucc]
      rfl

/-- The join with `⦋1⦌`, onto `⦋1⦌`: the left goes to `0`. -/
def joinToOne (a : SimplexCategory) : joinObj 1 a ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun z ↦ ⟨(z : ℕ) - (a.len + 1), by
        have h2 : (z : ℕ) < a.len + 1 + 1 + 1 := z.isLt
        show _ < 2
        omega⟩
      monotone' := fun z z' h ↦ by
        simp only [Fin.le_def] at h ⊢
        omega }

/-- The join with `⦋1⦌`, onto the join with a point. -/
def joinToLast (a : SimplexCategory) : joinObj 1 a ⟶ ⦋a.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun z ↦ ⟨min (z : ℕ) (a.len + 1), by
        show _ < a.len + 1 + 1
        omega⟩
      monotone' := fun z z' h ↦ by
        simp only [Fin.le_def] at h ⊢
        omega }

theorem tailOne_const_one {a : SimplexCategory} :
    tailOne (SimplexCategory.const a ⦋1⦌ 1) = SimplexCategory.const _ ⦋1⦌ 1 :=
  hom_ext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact tailOne_last _
    | cast i => exact tailOne_castSucc _ i

theorem joinToOne_natural {a b : SimplexCategory} (g : a ⟶ b) :
    joinMap 1 g ≫ joinToOne b = joinToOne a :=
  hom_ext fun z ↦ by
    show (joinToOne b).toOrderHom (joinFun g z) = _
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := 1) z
    · rw [joinFun_left]
      exact Fin.ext (show (g.toOrderHom i : ℕ) - _ = (i : ℕ) - _ by omega)
    · rw [joinFun_right]
      exact Fin.ext (show b.len + 1 + (i : ℕ) - _ = a.len + 1 + (i : ℕ) - _ by omega)

theorem joinToLast_natural {a b : SimplexCategory} (g : a ⟶ b) :
    joinMap 1 g ≫ joinToLast b = joinToLast a ≫ SSet.overVertex.extendLast g :=
  hom_ext fun z ↦ by
    show (joinToLast b).toOrderHom (joinFun g z) =
      (SSet.overVertex.extendLast g).toOrderHom ((joinToLast a).toOrderHom z)
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := 1) z
    · rw [joinFun_left,
        show (joinToLast a).toOrderHom (left i) = i.castSucc from
          Fin.ext (show min (i : ℕ) (a.len + 1) = i by omega),
        SSet.overVertex.extendLast_castSucc]
      exact Fin.ext (show min (g.toOrderHom i : ℕ) (b.len + 1) = g.toOrderHom i by omega)
    · rw [joinFun_right,
        show (joinToLast a).toOrderHom (right i) = Fin.last _ from
          Fin.ext (show min (a.len + 1 + (i : ℕ)) (a.len + 1) = a.len + 1 by omega),
        SSet.overVertex.extendLast_last]
      exact Fin.ext (show min (b.len + 1 + (i : ℕ)) (b.len + 1) = b.len + 1 by omega)

section Cylinder

variable {A : SSet.{u}} (h : A ⊗ Δ[1] ⟶ X)

/-- The value of a cylinder at a simplex and a map to `⦋1⦌`. -/
abbrev value {a : SimplexCategory} (z : A.obj (op a)) (c : a ⟶ ⦋1⦌) : X.obj (op a) :=
  h.app (op a) (z, stdSimplex.objEquiv.symm c)

theorem map_value {a b : SimplexCategory} (g : a ⟶ b) (z : A.obj (op b)) (c : b ⟶ ⦋1⦌) :
    X.map g.op (value h z c) = value h (A.map g.op z) (g ≫ c) :=
  (NatTrans.naturality_apply h g.op
    ((z, stdSimplex.objEquiv.symm c) : (A ⊗ Δ[1]).obj (op b))).symm

theorem map_vertexMap_value {a : SimplexCategory} (z : A.obj (op a)) (c : a ⟶ ⦋1⦌)
    (i : Fin (a.len + 1)) :
    X.map (vertexMap i).op (value h z c) =
      value h (A.map (vertexMap i).op z) (SimplexCategory.const ⦋0⦌ ⦋1⦌ (c.toOrderHom i)) :=
  map_value h (vertexMap i) z c

/-- The component of a cylinder at a vertex. -/
abbrev componentEdge (x : A _⦋0⦌) : X _⦋1⦌ :=
  yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)

theorem componentEdge_eq (x : A _⦋0⦌) :
    componentEdge h x = value h (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) (𝟙 _) :=
  rfl

theorem map_componentEdge (x : A _⦋0⦌) (v : Fin 2) :
    X.map (vertexMap v).op (componentEdge h x) =
      value h x (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) := by
  rw [componentEdge_eq]
  refine (map_vertexMap_value _ _ _ v).trans (congrArg (fun z ↦ value h z _) ?_)
  rw [← Functor.map_comp_apply]
  exact (congrArg (fun k ↦ A.map k x)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans (A.map_id_apply _ x)

/-- A family of simplices ending at a vertex is carried by a cylinder, when its values there have
a property at the vertices, to one over the component and a cylinder in the slice over the end of
the component, from the values at the start to those at the end. -/
theorem exists_cylinder_of_homotopy (x : A _⦋0⦌) {K : SSet.{u}}
    (j : K ⟶ SSet.overVertex x)
    (hj : ∀ {a : SimplexCategoryᵒᵖ} (σ : K.obj a) (i : Fin (a.unop.len + 1)) (v : Fin 2),
      P (value h (A.map (vertexMap i.castSucc).op (j.app a σ).1)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v))) :
    ∃ (T : K ⟶ overSimplex P (componentEdge h x))
      (H : K ⊗ Δ[1] ⟶
        (slice P (X.map (vertexMap (1 : Fin 2)).op (componentEdge h x)) : SSet.{u})),
      (∀ a σ, ((T ≫ toSlice P (componentEdge h x) 0).app a σ).1.1 =
        value h (j.app a σ).1 (SimplexCategory.const _ ⦋1⦌ 0)) ∧
      ι₀ ≫ H = T ≫ toSlice P (componentEdge h x) 1 ∧
      (∀ a σ, ((ι₁ ≫ H).app a σ).1.1 =
        value h (j.app a σ).1 (SimplexCategory.const _ ⦋1⦌ 1)) ∧
      ∀ a, (SSet.overVertex.forget _).app _ (H.app (op ⦋1⦌) (K.σ 0 a, stdSimplex.objMk₁ 1)).1 =
        componentEdge h ((SSet.overVertex.forget x).app _ (j.app _ a)) := by
  let e := componentEdge h x
  -- the cylinder
  let Hv : ∀ {a : SimplexCategoryᵒᵖ} (w : (K ⊗ Δ[1]).obj a),
      (slice P (X.map (vertexMap (1 : Fin 2)).op e) : SSet.{u}).obj a := fun {a} w ↦
    ⟨⟨value h (j.app a w.1).1 (tailOne (stdSimplex.objEquiv w.2)), by
      refine (map_vertexMap_value _ _ _ _).trans ?_
      rw [tailOne_last, show A.map (vertexMap (Fin.last _)).op (j.app a w.1).1 = x from
        (j.app a w.1).2]
      exact (map_componentEdge h x 1).symm⟩, fun i ↦ by
      refine (congrArg P ((NatTrans.naturality_apply (SSet.overVertex.forget _) _ _).trans
        ((map_vertexMap (SSet.overVertex.initialFace a.unop) _ i).trans
          (map_vertexMap_value _ _ _ _)))).mpr ?_
      exact hj w.1 i _⟩
  let H : K ⊗ Δ[1] ⟶ (slice P (X.map (vertexMap (1 : Fin 2)).op e) : SSet.{u}) :=
    { app := fun a ↦ ↾fun w ↦ Hv w
      naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext (Subtype.ext (by
        refine Eq.trans ?_ (map_value h (SSet.overVertex.extendLast g.unop) _ _).symm
        refine congrArg₂ (fun z c ↦ value h z c) ?_
          (tailOne_natural g.unop (stdSimplex.objEquiv w.2))
        exact congrArg Subtype.val (NatTrans.naturality_apply j g w.1))) }
  -- the simplices over the edge
  let τ : K ⟶ overSimplex P e :=
    { app := fun a ↦ ↾fun σ ↦
        ⟨value h (A.map (joinToLast a.unop).op (j.app a σ).1) (joinToOne a.unop), by
        refine ⟨(map_value h _ _ _).trans ?_, fun i ↦ ?_⟩
        · have e₁ : rightIncl 1 a.unop ≫ joinToOne a.unop = 𝟙 _ := hom_ext fun j ↦
            Fin.ext (show a.unop.len + 1 + (j : ℕ) - _ = j by omega)
          have e₂ : rightIncl 1 a.unop ≫ joinToLast a.unop =
              SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ vertexMap (Fin.last _) := hom_ext fun j ↦
            Fin.ext (show min (a.unop.len + 1 + (j : ℕ)) _ = a.unop.len + 1 by omega)
          rw [← Functor.map_comp_apply, ← op_comp, e₁, e₂, op_comp, Functor.map_comp_apply,
            show A.map (vertexMap (Fin.last _)).op (j.app a σ).1 = x from (j.app a σ).2]
          rfl
        · refine (congrArg P (map_vertexMap_value h _ _ _)).mpr ?_
          refine (congrArg (fun z ↦ P (value h z _)) ?_).mpr (hj σ i _)
          refine (map_vertexMap (joinToLast a.unop) (j.app a σ).1 (left i)).trans ?_
          refine congrArg (fun z ↦ A.map (vertexMap z).op (j.app a σ).1) (Fin.ext ?_)
          show min (i : ℕ) _ = i
          omega⟩
      naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
        refine Eq.trans ?_ (map_value h (joinMap 1 g.unop) _ _).symm
        refine congrArg₂ (fun z c ↦ value h z c) ?_ (joinToOne_natural g.unop).symm
        refine Eq.trans (congrArg (A.map (joinToLast b.unop).op)
          (congrArg Subtype.val (NatTrans.naturality_apply j g σ))) ?_
        refine Eq.trans ?_ (Functor.map_comp_apply A (joinToLast a.unop).op
          (joinMap 1 g.unop).op (j.app a σ).1)
        refine ((Functor.map_comp_apply A (SSet.overVertex.extendLast g.unop).op
          (joinToLast b.unop).op (j.app a σ).1).symm).trans ?_
        exact congrArg (fun k ↦ A.map k (j.app a σ).1)
          (congrArg Quiver.Hom.op (joinToLast_natural g.unop)).symm) }
  refine ⟨τ, H, fun a σ ↦ ?_, ?_, fun a σ ↦ ?_, fun a ↦ ?_⟩
  · refine (map_value h (rightMap (vertexMap 0) a.unop) _ _).trans ?_
    have e₁ : rightMap (vertexMap (a := ⦋1⦌) 0) a.unop ≫ joinToOne a.unop =
        SimplexCategory.const _ ⦋1⦌ 0 := hom_ext fun z ↦ by
      show (joinToOne a.unop).toOrderHom (rightFun (n := 1) (k := 0) (a := a.unop) _ z) = 0
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.unop.len) (n := 0) z
      · rw [rightFun_left]
        exact Fin.ext (show (i : ℕ) - _ = 0 by omega)
      · rw [rightFun_right]
        exact Fin.ext (show a.unop.len + 1 + 0 - _ = 0 by omega)
    have e₂ : rightMap (vertexMap (a := ⦋1⦌) 0) a.unop ≫ joinToLast a.unop = 𝟙 _ :=
      hom_ext fun z ↦ by
        show (joinToLast a.unop).toOrderHom (rightFun (n := 1) (k := 0) (a := a.unop) _ z) = z
        obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.unop.len) (n := 0) z
        · rw [rightFun_left]
          exact Fin.ext (show min (i : ℕ) _ = i by omega)
        · rw [rightFun_right]
          exact Fin.ext (show min (a.unop.len + 1 + 0) _ = a.unop.len + 1 + (i : ℕ) by omega)
    rw [e₁, ← Functor.map_comp_apply, ← op_comp, e₂, op_id, Functor.map_id_apply]
  · refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (Subtype.ext ?_)
    refine Eq.symm ((map_value h (rightMap (vertexMap 1) a.unop) _ _).trans ?_)
    have e₁ : rightMap (vertexMap (a := ⦋1⦌) 1) a.unop ≫ joinToOne a.unop =
        tailOne (SimplexCategory.const a.unop ⦋1⦌ 0) := hom_ext fun z ↦ by
      show (joinToOne a.unop).toOrderHom (rightFun (n := 1) (k := 0) (a := a.unop) _ z) = _
      induction z using Fin.lastCases with
      | last =>
        rw [show Fin.last (a.unop.len + 1) = right (m := a.unop.len) (n := 0) 0 from Fin.ext rfl,
          rightFun_right]
        exact (Fin.ext (show a.unop.len + 1 + 1 - _ = 1 by omega)).trans
          (tailOne_last _).symm
      | cast i =>
        rw [show i.castSucc = left (n := 0) i from rfl, rightFun_left]
        exact (Fin.ext (show (i : ℕ) - _ = 0 by
          have : (i : ℕ) < a.unop.len + 1 := i.isLt
          omega)).trans (tailOne_castSucc _ i).symm
    have e₂ : rightMap (vertexMap (a := ⦋1⦌) 1) a.unop ≫ joinToLast a.unop = 𝟙 _ :=
      hom_ext fun z ↦ by
        show (joinToLast a.unop).toOrderHom (rightFun (n := 1) (k := 0) (a := a.unop) _ z) = z
        obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.unop.len) (n := 0) z
        · rw [rightFun_left]
          exact Fin.ext (show min (i : ℕ) _ = i by omega)
        · rw [rightFun_right]
          exact Fin.ext (show min (a.unop.len + 1 + 1) _ = a.unop.len + 1 + (i : ℕ) by omega)
    rw [e₁, ← Functor.map_comp_apply, ← op_comp, e₂, op_id, Functor.map_id_apply]
    rfl
  · exact congrArg (value h (j.app a σ).1) tailOne_const_one
  · refine (map_value h (SSet.overVertex.initialFace ⦋1⦌) _ _).trans ?_
    refine Eq.trans ?_ (componentEdge_eq h ((SSet.overVertex.forget x).app _ (j.app _ a))).symm
    have e₁ : SSet.overVertex.initialFace ⦋1⦌ ≫
        tailOne (stdSimplex.objEquiv (stdSimplex.objMk₁.{u} (n := 1) 1)) = 𝟙 _ := hom_ext fun i ↦ by
      show (tailOne _).toOrderHom i.castSucc = i
      rw [tailOne_castSucc]
      fin_cases i <;> rfl
    refine congrArg₂ (fun z c ↦ value h z c) ?_ e₁
    refine Eq.trans (congrArg (A.map (SSet.overVertex.initialFace ⦋1⦌).op)
      (congrArg Subtype.val (NatTrans.naturality_apply j (SimplexCategory.σ (0 : Fin 1)).op a))) ?_
    refine ((Functor.map_comp_apply A
      (SSet.overVertex.extendLast (SimplexCategory.σ (0 : Fin 1))).op
      (SSet.overVertex.initialFace ⦋1⦌).op (j.app _ a).1).symm).trans ?_
    refine Eq.trans ?_ (Functor.map_comp_apply A
      (SSet.overVertex.initialFace ⦋0⦌).op (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app _ a).1)
    refine congrArg (fun k ↦ A.map k (j.app _ a).1) (Quiver.Hom.unop_inj (hom_ext fun i ↦ ?_))
    show (SSet.overVertex.extendLast _).toOrderHom i.castSucc = Fin.castSucc 0
    rw [SSet.overVertex.extendLast_castSucc]
    exact congrArg Fin.castSucc (Subsingleton.elim (α := Fin 1) _ _)

end Cylinder

variable {F : (fibre π s : SSet.{u}) ⟶ (fibre π t : SSet.{u})}
  {h : (fibre π s : SSet.{u}) ⊗ Δ[1] ⟶ X}


theorem value_zero (h₀ : ι₀ ≫ h = (fibre π s).ι) {a : SimplexCategory}
    (z : (fibre π s : SSet.{u}).obj (op a)) :
    value h z (SimplexCategory.const a ⦋1⦌ 0) = z.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op a)) z

theorem value_one (h₁ : ι₁ ≫ h = F ≫ (fibre π t).ι) {a : SimplexCategory}
    (z : (fibre π s : SSet.{u}).obj (op a)) :
    value h z (SimplexCategory.const a ⦋1⦌ 1) = (F.app (op a) z).1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op a)) z


/-- A vertex of a value has the property when the vertex of the simplex has it. -/
theorem value_vertex_property (h₀ : ι₀ ≫ h = (fibre π s).ι) (h₁ : ι₁ ≫ h = F ≫ (fibre π t).ι)
    (hP : ∀ v : (fibre π s : SSet.{u}) _⦋0⦌, P v.1 → P (F.app _ v).1)
    (v : (fibre π s : SSet.{u}) _⦋0⦌) (hv : P v.1) (j : Fin 2) :
    P (value h v (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) := by
  fin_cases j
  · exact (congrArg P (value_zero h₀ v)).mpr hv
  · exact (congrArg P (value_one h₁ v)).mpr (hP v hv)

/-- The simplex in the fibre of a simplex over the identity in a slice. -/
abbrev fibreSimplex {x : X _⦋0⦌} (hx : π.app _ x = s) {a : SimplexCategoryᵒᵖ}
    (σ : (idPart π P x : SSet.{u}).obj a) : (fibre π s : SSet.{u}).obj (op ⦋a.unop.len + 1⦌) :=
  ⟨σ.1.1.1, mem_fibre_of_idPart hx σ⟩

theorem fibreSimplex_property {x : X _⦋0⦌} (hx : π.app _ x = s) {a : SimplexCategoryᵒᵖ}
    (σ : (idPart π P x : SSet.{u}).obj a) (i : Fin (a.unop.len + 1)) :
    P ((fibre π s : SSet.{u}).map (vertexMap i.castSucc).op (fibreSimplex hx σ)).1 :=
  (congrArg P (map_vertexMap (SSet.overVertex.initialFace a.unop) σ.1.1.1 i)).mp
    (forget_mem P σ.1 i)

/-- A coCartesian transformation that keeps a property of vertices gives a push along its
component at a vertex, by its end. -/
theorem exists_isPush_of_transformation
    (hc : ∀ v, IsCoCartesianEdge π (componentEdge h v))
    (h₀ : ι₀ ≫ h = (fibre π s).ι) (h₁ : ι₁ ≫ h = F ≫ (fibre π t).ι)
    (hP : ∀ v : (fibre π s : SSet.{u}) _⦋0⦌, P v.1 → P (F.app _ v).1)
    (x : (fibre π s : SSet.{u}) _⦋0⦌) :
    ∃ (_ : X.map (vertexMap (0 : Fin 2)).op (componentEdge h x) = x.1)
      (_ : X.map (vertexMap (1 : Fin 2)).op (componentEdge h x) = (F.app _ x).1)
      (hx' : π.app _ (X.map (vertexMap (0 : Fin 2)).op (componentEdge h x)) = s)
      (r : (idPart π P (X.map (vertexMap (0 : Fin 2)).op (componentEdge h x)) : SSet.{u}) ⟶
        (idPart π P (X.map (vertexMap (1 : Fin 2)).op (componentEdge h x)) : SSet.{u})),
      IsPush π P (componentEdge h x) r ∧ ∀ a σ, (r.app a σ).1.1.1 =
        (F.app (op ⦋a.unop.len + 1⦌) (fibreSimplex hx' σ)).1 := by
  have hx₀ : X.map (vertexMap (0 : Fin 2)).op (componentEdge h x) = x.1 :=
    (map_componentEdge h x 0).trans (value_zero h₀ x)
  have hy₁ : X.map (vertexMap (1 : Fin 2)).op (componentEdge h x) = (F.app _ x).1 :=
    (map_componentEdge h x 1).trans (value_one h₁ x)
  have hx : π.app _ (X.map (vertexMap (0 : Fin 2)).op (componentEdge h x)) = s :=
    (congrArg (π.app _) hx₀).trans ((vertex_mem_fibre_iff _ _ _).1 x.2)
  have hy : π.app _ (X.map (vertexMap (1 : Fin 2)).op (componentEdge h x)) = t :=
    (congrArg (π.app _) hy₁).trans ((vertex_mem_fibre_iff _ _ _).1 (F.app _ x).2)
  let j : (idPart π P (X.map (vertexMap (0 : Fin 2)).op (componentEdge h x)) : SSet.{u}) ⟶
      SSet.overVertex x :=
    { app := fun a ↦ ↾fun σ ↦ ⟨fibreSimplex hx σ, Subtype.ext (σ.1.1.2.trans hx₀)⟩
      naturality := fun _ _ _ ↦ rfl }
  obtain ⟨τ, H, hτ, hH₀, hH₁, hHc⟩ := exists_cylinder_of_homotopy (P := P) h x j
    fun σ i v ↦ value_vertex_property h₀ h₁ hP _ (fibreSimplex_property hx σ i) v
  have key : ∀ {a : SimplexCategoryᵒᵖ}
      (σ : (idPart π P (X.map (vertexMap (0 : Fin 2)).op (componentEdge h x)) : SSet.{u}).obj a),
      ((ι₁ ≫ H).app a σ).1.1 = (F.app _ (fibreSimplex hx σ)).1 := fun σ ↦
    (hH₁ _ σ).trans (value_one h₁ _)
  -- the push
  let r : (idPart π P (X.map (vertexMap (0 : Fin 2)).op (componentEdge h x)) : SSet.{u}) ⟶
      (idPart π P (X.map (vertexMap (1 : Fin 2)).op (componentEdge h x)) : SSet.{u}) :=
    Subcomplex.lift (ι₁ ≫ H) (by
      rintro m - ⟨σ, rfl⟩
      obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1
        (F.app _ (fibreSimplex hx σ)).2
      refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const m.unop ⦋0⦌ 0, Subtype.ext ?_⟩
      show (NFin.{u}).map _ ((NFin.{u}).map _
        (π.app _ (X.map (vertexMap (1 : Fin 2)).op (componentEdge h x)))) =
          π.app _ ((ι₁ ≫ H).app m σ).1.1
      rw [hy, key, ← Functor.map_comp_apply]
      exact (congrArg (fun k ↦ (NFin.{u}).map k t)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans hθ)
  refine ⟨hx₀, hy₁, hx, r, ⟨τ, H, ?_, hH₀, (Subfunctor.lift_ι _ _).symm, fun a ↦ ?_⟩,
    fun a σ ↦ key σ⟩
  · exact SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
      Subtype.ext (Subtype.ext ((hτ a σ).trans (value_zero h₀ _)))
  · exact (congrArg (IsCoCartesianEdge π) (hHc a)).mpr (hc _)

/-- A coCartesian transformation over the projection to a coordinate that keeps a property of
vertices gives a push to that coordinate, by its end. -/
theorem isCoordinatePush_of_transformation {n : ℕ} {i : Fin n}
    {F : (fibre π (NFin.pt n) : SSet.{u}) ⟶ (fibre π (NFin.pt 1) : SSet.{u})}
    {h : (fibre π (NFin.pt n) : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hh : IsCoCartesianTransformation π (NFin.rho n i).edge h)
    (h₀ : ι₀ ≫ h = (fibre π (NFin.pt n)).ι) (h₁ : ι₁ ≫ h = F ≫ (fibre π (NFin.pt 1)).ι)
    (hP : ∀ v : (fibre π (NFin.pt n) : SSet.{u}) _⦋0⦌, P v.1 → P (F.app _ v).1)
    (x : (fibre π (NFin.pt n) : SSet.{u}) _⦋0⦌)
    (j : Fin (vertexObj (π ≫ toSegalNerve) x.1).card) (hj : (j : ℕ) = i) :
    ∃ r : (idPart π P x.1 : SSet.{u}) ⟶ (idPart π P (F.app _ x).1 : SSet.{u}),
      IsCoordinatePush π P j r ∧ ∀ a σ, (r.app a σ).1.1.1 = (F.app (op ⦋a.unop.len + 1⦌)
        (fibreSimplex ((vertex_mem_fibre_iff _ _ _).1 x.2) σ)).1 := by
  obtain ⟨hx₀, hy₁, hx, r', hp, hr'⟩ := exists_isPush_of_transformation (P := P) hh.2 h₀ h₁ hP x
  have key : ∀ {x' y' : X _⦋0⦌} (ex : x' = x.1) (_ : y' = (F.app _ x).1) (hx' : π.app _ x' = NFin.pt n)
      (r' : (idPart π P x' : SSet.{u}) ⟶ (idPart π P y' : SSet.{u})),
      (∀ a σ, (r'.app a σ).1.1.1 = (F.app (op ⦋a.unop.len + 1⦌) (fibreSimplex hx' σ)).1) →
      ∃ r : (idPart π P x.1 : SSet.{u}) ⟶ (idPart π P (F.app _ x).1 : SSet.{u}), r' ≍ r ∧
        ∀ a σ, (r.app a σ).1.1.1 = (F.app (op ⦋a.unop.len + 1⦌)
          (fibreSimplex ((vertex_mem_fibre_iff _ _ _).1 x.2) σ)).1 := by
    intro x' y' ex ey hx' r' hr'
    subst ex ey
    exact ⟨r', HEq.rfl, hr'⟩
  obtain ⟨r, hr, hr₁⟩ := key hx₀ hy₁ hx r' hr'
  have hedge : π.app _ (componentEdge h x) = (NFin.rho n i).edge := by
    refine (yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hh.1]
    exact component_snd_yonedaEquiv_symm _ _
  have segal : ∀ (c : ComposableArrows SegalGamma 1),
      c = ((NFin.rho n i).edge : ComposableArrows FinPtd.{u} 1) ⋙ FinPtd.toSegal →
      ∀ {A B : SegalGamma} (q : A = c.obj 0) (_ : B = c.obj 0) (j : Fin B.card),
        (j : ℕ) = i → ∀ (hlast : c.obj (Fin.last 1) = SegalGamma.mk 1) (hA : A = SegalGamma.mk B.card),
        (eqToHom q ≫ c.map (homOfLE (Fin.zero_le (Fin.last 1)))) ≫ eqToHom hlast =
          eqToHom hA ≫ SegalGamma.proj _ j := by
    intro c hc A B q hB j hj hlast hA
    subst hc
    subst q
    subst hB
    have e : j = i := Fin.ext hj
    rw [eqToHom_refl, Category.id_comp, e]
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl
  have hbase : baseChain (π ≫ toSegalNerve) (componentEdge h x) =
      ((NFin.rho n i).edge : ComposableArrows FinPtd.{u} 1) ⋙ FinPtd.toSegal :=
    congrArg (fun c : NFin.{u} _⦋1⦌ ↦ (c : ComposableArrows FinPtd.{u} 1) ⋙ FinPtd.toSegal) hedge
  have hlast : (baseChain (π ≫ toSegalNerve) (componentEdge h x)).obj (Fin.last 1) =
      SegalGamma.mk 1 := (Functor.congr_obj hbase _).trans rfl
  refine ⟨r, ⟨componentEdge h x, hx₀, hy₁, r', eqToHom hlast, hp, hr, ?_⟩, hr₁⟩
  exact segal _ hbase _ ((congrArg (vertexObj (π ≫ toSegalNerve)) hx₀).symm.trans
    (Functor.congr_obj (baseChain_map (π ≫ toSegalNerve) (vertexMap (0 : Fin 2)).op
      (componentEdge h x)) 0)) j hj hlast _

end InfinityCat.DiskKanExtension
