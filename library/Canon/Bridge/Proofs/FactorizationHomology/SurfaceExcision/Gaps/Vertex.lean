/-
Colimit cocones joined by an invertible homotopy that moves the cone point along a family.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleDiagram

/-!
# Invariance of colimit cocones with a moving cone point

Over an index for which constant cylinders are colimits, an invertible homotopy of cylinders with
constant ends keeps colimit cylinders, although its restriction to the ends need not be constant
in the index: that restriction is a colimit cylinder of a constant diagram, so it is joined to a
constant one, and the homotopy is moved along.

## Main results

* `FactorizationHomology.Bridge.isInvertible_of_homotopy`
* `FactorizationHomology.Bridge.isColimitCylinder_iff_of_isInvertible`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

universe u

namespace FactorizationHomology.Bridge

variable {K X : SSet.{u}} [SSet.Quasicategory X]

/-- The two triangles of the square of parameters. -/
def squareTriangle (b : Bool) : (Δ[1] : SSet.{u}) _⦋2⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨cond b ![0, 1, 1] ![0, 0, 1], by cases b <;> decide⟩)

/-- A homotopy invertibly homotopic to an invertible one is invertible. -/
theorem isInvertible_of_homotopy {f g f' g' : K ⟶ X} (L : SSet.Homotopy f g) (hL : L.IsInvertible)
    (L' : SSet.Homotopy f' g') (M : SSet.Homotopy L.h L'.h) (hM : M.IsInvertible) :
    L'.IsInvertible := fun v ↦ by
  let s : K _⦋2⦌ := K.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v
  let P : Bool → X _⦋2⦌ := fun b ↦
    M.h.app (op ⦋2⦌) ((s, squareTriangle b), squareTriangle (!b))
  let side : (Δ[1] : SSet.{u}) _⦋1⦌ → (Δ[1] : SSet.{u}) _⦋1⦌ → X _⦋1⦌ := fun t r ↦
    M.h.app (op ⦋1⦌) ((K.σ 0 v, t), r)
  have face : ∀ b i, X.δ i (P b) =
      side ((Δ[1] : SSet.{u}).δ i (squareTriangle b))
        ((Δ[1] : SSet.{u}).δ i (squareTriangle (!b))) :=
    fun b i ↦ by
    refine (NatTrans.naturality_apply M.h (SimplexCategory.δ i).op _).symm.trans
      (congrArg (M.h.app (op ⦋1⦌)) (Prod.ext (Prod.ext ?_ rfl) rfl))
    change K.δ i s = K.σ 0 v
    simp only [s, SimplicialObject.δ_def, SimplicialObject.σ_def, ← Functor.map_comp_apply,
      ← op_comp]
    exact congrArg (fun q ↦ K.map (Quiver.Hom.op q) v) (Subsingleton.elim _ _)
  let edge : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objMk₁ 1
  let pt : Fin 2 → (Δ[1] : SSet.{u}) _⦋1⦌ := fun j ↦ stdSimplex.const 1 j _
  have hL₀ : IsEquivalenceEdge_o (Edge.mk' (side edge (pt 0))) := by
    refine isEquivalenceEdge_of_edge_eq (e := L.track v) ?_ (hL v)
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app M.h₀ (op ⦋1⦌))
      ((K.σ 0 v, edge) : (K ⊗ Δ[1]).obj (op ⦋1⦌))).symm).trans ?_
    exact congrArg (M.h.app (op ⦋1⦌)) (Prod.ext rfl (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))))
  have hv : ∀ j : Fin 2, IsEquivalenceEdge_o (Edge.mk' (side (pt j) edge)) := fun j ↦ by
    refine isEquivalenceEdge_of_edge_eq (e := M.track (v, stdSimplex.obj₀Equiv.symm j)) ?_
      (hM (v, stdSimplex.obj₀Equiv.symm j))
    exact congrArg (M.h.app (op ⦋1⦌)) (Prod.ext (Prod.ext rfl (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))) rfl)
  have ext : ∀ {a b : (Δ[1] : SSet.{u}) _⦋1⦌}, (∀ i, stdSimplex.asOrderHom a i =
      stdSimplex.asOrderHom b i) → a = b := fun {a b} h ↦ stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))
  have hdiag : IsEquivalenceEdge_o (Edge.mk' (side edge edge)) := by
    refine isEquivalenceEdge_of_edge_eq ?_ ((Canon.isEquivalenceEdge_triangle (P true) ?_).1 ?_)
    · exact (face true 1).trans (congr_arg₂ side (ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
        (ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
    · rw [face true 0, show (Δ[1] : SSet.{u}).δ (0 : Fin 3) (squareTriangle true) = pt 1 from
          ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
        show (Δ[1] : SSet.{u}).δ (0 : Fin 3) (squareTriangle (!true)) = edge from
          ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
      exact hv 1
    · rw [face true 2, show (Δ[1] : SSet.{u}).δ (2 : Fin 3) (squareTriangle true) = edge from
          ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
        show (Δ[1] : SSet.{u}).δ (2 : Fin 3) (squareTriangle (!true)) = pt 0 from
          ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
      exact hL₀
  refine isEquivalenceEdge_of_edge_eq ?_
    ((Canon.isEquivalenceEdge_triangle_left (P false) ?_).2 ?_)
  · refine (face false 0).trans ((congr_arg₂ side
      (show (Δ[1] : SSet.{u}).δ (0 : Fin 3) (squareTriangle false) = edge from
        ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (show (Δ[1] : SSet.{u}).δ (0 : Fin 3) (squareTriangle (!false)) = pt 1 from
        ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))).trans ?_)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app M.h₁ (op ⦋1⦌))
      ((K.σ 0 v, edge) : (K ⊗ Δ[1]).obj (op ⦋1⦌)))
    exact congrArg (M.h.app (op ⦋1⦌)) (Prod.ext rfl (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))))
  · rw [face false 2, show (Δ[1] : SSet.{u}).δ (2 : Fin 3) (squareTriangle false) = pt 0 from
        ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
      show (Δ[1] : SSet.{u}).δ (2 : Fin 3) (squareTriangle (!false)) = edge from
        ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
    exact hv 0
  · rw [face false 1, show (Δ[1] : SSet.{u}).δ (1 : Fin 3) (squareTriangle false) = edge from
        ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
      show (Δ[1] : SSet.{u}).δ (1 : Fin 3) (squareTriangle (!false)) = edge from
        ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
    exact hdiag

/-- Swapping the two parameters of a family of cylinders. -/
def swapParameters (K : SSet.{u}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

theorem ι₀_whiskerRight_swapParameters (K : SSet.{u}) :
    ι₀ ▷ Δ[1] ≫ swapParameters K = ι₀ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

theorem ι₁_whiskerRight_swapParameters (K : SSet.{u}) :
    ι₁ ▷ Δ[1] ≫ swapParameters K = ι₁ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

theorem ι₀_eq_lift (P : SSet.{u}) :
    (ι₀ : P ⟶ P ⊗ Δ[1]) = lift (𝟙 P) (const ((Δ[1] : SSet.{u}).δ 1 (stdSimplex.objMk₁ 1))) := by
  refine SSet.hom_ext fun m ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun q ↦ ?_
  exact Prod.ext rfl (stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))

theorem ι₁_eq_lift (P : SSet.{u}) :
    (ι₁ : P ⟶ P ⊗ Δ[1]) = lift (𝟙 P) (const ((Δ[1] : SSet.{u}).δ 0 (stdSimplex.objMk₁ 1))) := by
  refine SSet.hom_ext fun m ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun q ↦ ?_
  exact Prod.ext rfl (stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))

/-- A cylinder of a constant diagram with invertible legs is invertibly homotopic to a constant
one, by a homotopy constant at the start and moving the cone point along one equivalence. -/
theorem exists_contraction (hK : ∀ w : X _⦋0⦌, IsColimitCylinder (const w : K ⊗ Δ[1] ⟶ X) w)
    {k : K ⊗ Δ[1] ⟶ X} {x y : X _⦋0⦌} (h₀ : ι₀ ≫ k = const x) (h₁ : ι₁ ≫ k = const y)
    (hleg : ∀ v, IsEquivalenceEdge_o (Edge.mk' (leg k v))) :
    ∃ (H : SSet.Homotopy k (const x : K ⊗ Δ[1] ⟶ X)) (e : Edge y x), IsEquivalenceEdge_o e ∧
      H.IsInvertible ∧ ι₀ ▷ Δ[1] ≫ H.h = const x ∧
      ι₁ ▷ Δ[1] ≫ H.h = snd _ _ ≫ yonedaEquiv.symm e.edge := by
  let Hk : SSet.Homotopy (const x : K ⟶ X) (const y) := SSet.Homotopy.ofCylinder k h₀ h₁
  let Hc : SSet.Homotopy (const x : K ⟶ X) (const x) :=
    SSet.Homotopy.ofCylinder (const x) (comp_const _ _) (comp_const _ _)
  have hηk : IsColimitCocone_o (coconeSpace_o.ofHomotopy Hk) :=
    (isColimitCylinder_iff Hk).1 (isColimitCylinder_of_equivalences hK h₁ hleg)
  have hηc : IsColimitCocone_o (coconeSpace_o.ofHomotopy Hc) :=
    (isColimitCylinder_iff Hc).1 (hK x)
  obtain ⟨c⟩ := NerveCocone.edge_of_isInitialVertex hηk (coconeSpace_o.ofHomotopy Hc)
  let s : CoconeSimplex (const x : K ⟶ X) (op ⦋1⦌) := c.edge
  let e : Edge y x := c.map (coconeSpace_o.apex _)
  have he : IsEquivalenceEdge_o e :=
    (isEquivalenceEdge_of_isInitialVertex hηk hηc c).map fun I ↦ I.map (coconeSpace_o.apex _)
  have hstart : ι₀ ▷ Δ[1] ≫ swapParameters K ≫ s.hom = const x := by
    rw [← Category.assoc, ι₀_whiskerRight_swapParameters, s.hom_zero, comp_const]
  have hend : ι₁ ▷ Δ[1] ≫ swapParameters K ≫ s.hom = snd _ _ ≫ yonedaEquiv.symm e.edge := by
    rw [← Category.assoc, ι₁_whiskerRight_swapParameters, s.hom_one]
    rfl
  have hface : ∀ (i : Fin 2) {w : X _⦋0⦌} (H : SSet.Homotopy (const x : K ⟶ X) (const w)),
      (coconeSpace_o _).δ i s = coconeSpace_o.ofHomotopy H →
      lift (𝟙 (K ⊗ Δ[1])) (const ((Δ[1] : SSet.{u}).δ i (stdSimplex.objMk₁ 1))) ≫
        swapParameters K ≫ s.hom = H.h := fun i {w} H h ↦ by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, t⟩ ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg CoconeSimplex.hom h)
      m) (((p, stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _)), t) :
        (((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u})).obj m))
    refine congrArg (s.hom.app m) (Prod.ext (Prod.ext rfl ?_) rfl)
    exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l ↦ by fin_cases i <;> rfl)))
  have h₀' : ι₀ ≫ swapParameters K ≫ s.hom = k := by
    rw [ι₀_eq_lift]
    exact hface 1 Hk c.src_eq
  have h₁' : ι₁ ≫ swapParameters K ≫ s.hom = const x := by
    rw [ι₁_eq_lift]
    exact hface 0 Hc c.tgt_eq
  obtain ⟨S, hS⟩ : ∃ S, S = swapParameters K ≫ s.hom := ⟨_, rfl⟩
  rw [← hS] at h₀' h₁' hstart hend
  refine ⟨SSet.Homotopy.ofCylinder S h₀' h₁', e, he, ?_, hstart, hend⟩
  rintro ⟨v, a⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  fin_cases i
  · refine isEquivalenceEdge_of_edge_eq (e := Edge.id x) ?_ ⟨Edge.InvStruct.invStructId _⟩
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hstart (op ⦋1⦌))
      ((K.σ 0 v, stdSimplex.objMk₁ 1) : (K ⊗ Δ[1]).obj (op ⦋1⦌))).symm.trans
        (congrArg (S.app (op ⦋1⦌)) (Prod.ext (Prod.ext rfl (stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))) rfl)))
    rw [Edge.id_edge, const_app]
    exact congrArg (fun r ↦ X.map (Quiver.Hom.op r) x) (Subsingleton.elim _ _)
  · refine isEquivalenceEdge_of_edge_eq (e := e) ?_ he
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hend (op ⦋1⦌))
      ((K.σ 0 v, stdSimplex.objMk₁ 1) : (K ⊗ Δ[1]).obj (op ⦋1⦌))).symm.trans
        (congrArg (S.app (op ⦋1⦌)) (Prod.ext (Prod.ext rfl (stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))) rfl)))
    refine ((yonedaEquiv_symm_app_objEquiv_symm e.edge (𝟙 _)).trans (X.map_id_apply _ _)).symm.trans
      (congrArg ((yonedaEquiv.symm e.edge).app _) (stdSimplex.objEquiv.injective ?_))
    ext j; fin_cases j <;> rfl

theorem ι_interchange (K : SSet.{u}) :
    (ι₁ : K ⟶ _) ≫ (ι₀ : K ⊗ Δ[1] ⟶ _) = ι₀ ≫ ι₁ ▷ Δ[1] ∧
      (ι₁ : K ⟶ _) ≫ (ι₁ : K ⊗ Δ[1] ⟶ _) = ι₁ ≫ ι₁ ▷ Δ[1] :=
  ⟨(ι₀_comp ι₁).symm, (ι₁_comp ι₁).symm⟩

omit [SSet.Quasicategory X] in
theorem const_eq_snd_id (P : SSet.{u}) (x : X _⦋0⦌) :
    (const x : P ⊗ Δ[1] ⟶ X) = snd _ _ ≫ yonedaEquiv.symm (Edge.id x).edge := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
  rw [Edge.id_edge, const_app]
  exact (congrArg (fun r ↦ X.map (Quiver.Hom.op r) x) (Subsingleton.elim _ _)).trans
    (X.map_comp_apply (SimplexCategory.σ (0 : Fin 1)).op (stdSimplex.objEquiv q.2).op x)

/-- Invertibly homotopic cylinders with constant ends are colimit cylinders at the same time, over
an index whose constant cylinders are colimits. -/
theorem isColimitCylinder_iff_of_isInvertible
    (hK : ∀ w : X _⦋0⦌, IsColimitCylinder (const w : K ⊗ Δ[1] ⟶ X) w)
    {k k' : K ⊗ Δ[1] ⟶ X} {x y : X _⦋0⦌} (L : SSet.Homotopy k k') (hL : L.IsInvertible)
    (hx : ι₁ ≫ k = const x) (hy : ι₁ ≫ k' = const y) :
    IsColimitCylinder k x ↔ IsColimitCylinder k' y := by
  obtain ⟨H, e, he, hH, H₀, H₁⟩ := exists_contraction hK (k := ι₁ ▷ Δ[1] ≫ L.h)
    (by rw [ι₀_comp_assoc, L.h₀, hx]) (by rw [ι₁_comp_assoc, L.h₁, hy]) fun v ↦
    isEquivalenceEdge_of_edge_eq (e := (L.precomp ι₁).track v) rfl (hL.precomp ι₁ v)
  have : IsSplitMono ((ι₁ : K ⟶ _) ▷ (Δ[1] : SSet.{u})) :=
    IsSplitMono.mk' { retraction := fst _ _ ▷ Δ[1]
                      id := by rw [← comp_whiskerRight, ι₁_fst, id_whiskerRight] }
  obtain ⟨G, M, hM, hG, hMH⟩ := SSet.exists_homotopy_extension_forward (ι₁ ▷ Δ[1]) L.h H hH
  let L' : SSet.Homotopy (ι₀ ≫ G) (ι₁ ≫ G) := SSet.Homotopy.ofCylinder G rfl rfl
  have hG' : L'.IsInvertible := isInvertible_of_homotopy L hL L' M hM
  let M₀ : SSet.Homotopy k (ι₀ ≫ G) :=
    SSet.Homotopy.ofCylinder (ι₀ ▷ Δ[1] ≫ M.h) ((M.precomp ι₀).h₀.trans L.h₀) (M.precomp ι₀).h₁
  let M₁ : SSet.Homotopy k' (ι₁ ≫ G) :=
    SSet.Homotopy.ofCylinder (ι₁ ▷ Δ[1] ≫ M.h) ((M.precomp ι₁).h₀.trans L.h₁) (M.precomp ι₁).h₁
  have hid : IsEquivalenceEdge_o (Edge.id x) := ⟨Edge.InvStruct.invStructId _⟩
  refine (IsColimitCylinder.iff_of_homotopy M₀
    (fun v ↦ isEquivalenceEdge_of_edge_eq (e := (M.precomp ι₀).track v) rfl (hM.precomp ι₀ v))
    (Edge.id x) hid ?_).trans ((IsColimitCylinder.iff_of_homotopy L' hG' (Edge.id x) hid ?_).trans
    (IsColimitCylinder.iff_of_homotopy M₁
      (fun v ↦ isEquivalenceEdge_of_edge_eq (e := (M.precomp ι₁).track v) rfl (hM.precomp ι₁ v))
      e he ?_).symm)
  · show ι₁ ▷ Δ[1] ≫ ι₀ ▷ Δ[1] ≫ M.h = _
    refine Eq.trans ?_ ((congrArg (ι₀ ▷ Δ[1] ≫ ·) hMH).trans (H₀.trans (const_eq_snd_id _ x)))
    rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
    exact congrArg (fun q ↦ q ▷ Δ[1] ≫ M.h) (ι_interchange K).1
  · exact hG.trans (const_eq_snd_id _ x)
  · show ι₁ ▷ Δ[1] ≫ ι₁ ▷ Δ[1] ≫ M.h = _
    refine Eq.trans ?_ ((congrArg (ι₁ ▷ Δ[1] ≫ ·) hMH).trans H₁)
    rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
    exact congrArg (fun q ↦ q ▷ Δ[1] ≫ M.h) (ι_interchange K).2

end FactorizationHomology.Bridge
