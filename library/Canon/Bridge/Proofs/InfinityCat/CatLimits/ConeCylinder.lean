import Canon.Lemmas.InfinityCat.CatElements.TransportValues
import Canon.Lemmas.InfinityCat.CatLimits.ConeLifting
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts

/-!
# Extending cones along a cylinder

Let `T₀` be a simplicial subset of `T`.  A cone over a diagram of infinity-categories whose apex
is the union of `{0} × T` and `Δ[1] × T₀`, with invertible edges over the vertices of `T₀`,
extends to a cone with apex `Δ[1] × T` with invertible edges over all vertices of `T`, relatively
to every simplicial subset of the shape.

## Main results

* `InfinityCat.extendsOverCellsWith_cylinder`: the extension over one cell.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

namespace CatObj

variable {X Y : CatObj.{u}}

/-- Invertibility of an edge respects equality with the infinity-category. -/
theorem isInvertibleEdge_castPt (h : X = Y) {x : X.carrier _⦋1⦌}
    (hx : X.carrier.IsInvertibleEdge x) : Y.carrier.IsInvertibleEdge (castPt h x) := by
  subst h
  exact hx

end CatObj

/-- The initial vertex of the interval, as a simplicial subset. -/
abbrev initialEnd : (Δ[1] : SSet.{u}).Subcomplex :=
  Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

variable {T : SSet.{u}}

/-- The edge of a cylinder over a vertex of its base. -/
noncomputable abbrev verticalEdge (t : T _⦋0⦌) : ((Δ[1] : SSet.{u}) ⊗ T) _⦋1⦌ :=
  (stdSimplex.objEquiv.symm (𝟙 _), T.σ 0 t)

variable (T) in
/-- The values at the vertical edges of a cylinder are invertible. -/
def invertibleVertically : LegCondition ((Δ[1] : SSet.{u}) ⊗ T) := fun X φ =>
  ∀ t : T _⦋0⦌, X.carrier.IsInvertibleEdge (φ (op ⦋1⦌) (verticalEdge t))

/-- The values at the vertical edges over a simplicial subset of the base are invertible. -/
def invertibleVerticallyOn (T₀ : T.Subcomplex) :
    LegCondition (Subcomplex.unionProd initialEnd T₀ : SSet.{u}) := fun X φ =>
  ∀ (t : T _⦋0⦌) (ht : t ∈ T₀.obj (op ⦋0⦌)), X.carrier.IsInvertibleEdge
    (φ (op ⦋1⦌) ⟨verticalEdge t, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (T₀.map _ ht))⟩)

/-- At all vertices of the base, a pointwise invertible homotopy with invertible edges at the
initial end has invertible edges at both ends. -/
theorem mem_core_of_cylinder {X S : SSet.{u}} [Quasicategory X]
    {H : (Δ[1] : SSet.{u}) ⊗ (S ⊗ T) ⟶ X} (hH : IsPointwiseInvertible H)
    (h₀ : ∀ (s : S _⦋1⦌) (t : T _⦋0⦌),
      X.IsInvertibleEdge ((atTime 0 (S ⊗ T) ≫ H).app _ (s, T.σ 0 t)))
    {d : SimplexCategoryᵒᵖ} (v : S.obj d) (b : ((Δ[1] : SSet.{u}) ⊗ T) _⦋0⦌) :
    (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ H).app d
      ((v, ((Δ[1] : SSet.{u}) ⊗ T : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op b) :
        (S ⊗ ((Δ[1] : SSet.{u}) ⊗ T) : SSet.{u}).obj d) ∈ (core X).obj d := by
  intro e
  refine (isInvertibleEdge_iff_edge _).2 ?_
  obtain ⟨r, t⟩ := b
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, r = stdSimplex.obj₀Equiv.symm i :=
    ⟨_, (stdSimplex.obj₀Equiv.symm_apply_apply r).symm⟩
  let w : (S ⊗ T : SSet.{u}) _⦋1⦌ := (S.map e.op v, T.σ 0 t)
  have hi : X.IsInvertibleEdge ((atTime i (S ⊗ T) ≫ H).app _ w) := by
    fin_cases i
    · exact h₀ _ _
    · exact hH.isEquivalenceEdge_atTime_one w (h₀ _ _)
  refine cast (congrArg X.IsInvertibleEdge ?_) hi
  refine Eq.trans ?_ (NatTrans.naturality_apply
    (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ H) e.op
    ((v, ((Δ[1] : SSet.{u}) ⊗ T : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm i, t)) : (S ⊗ ((Δ[1] : SSet.{u}) ⊗ T) : SSet.{u}).obj d))
  refine congrArg (H.app _) (Prod.ext ?_ (Prod.ext rfl ?_))
  · exact (congrArg (fun φ => (Δ[1] : SSet.{u}).map φ (stdSimplex.obj₀Equiv.symm i))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans (Functor.map_comp_apply _ _ _ _)
  · exact (congrArg (fun φ => T.map φ t)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans (Functor.map_comp_apply _ _ _ _)

open BotStages in
/-- Over a cell, the values forced at the last vertex by a cone on the boundary with the whole
cylinder as apex and a cone on the simplex with the smaller apex form a start and a pointwise
invertible partial homotopy. -/
theorem exists_cylinder_data (T₀ : T.Subcomplex) {n : ℕ}
    {p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u}}
    (M : ConeData (bdDiagram p) ((Δ[1] : SSet.{u}) ⊗ T))
    (N : ConeData p (Subcomplex.unionProd initialEnd T₀ : SSet.{u}))
    (h : M.comap (Subcomplex.unionProd initialEnd T₀).ι = N.shapeMap ∂Δ[n].ι)
    (hM : M.SatisfiesAtVertices (invertibleVertically T))
    (hN : N.SatisfiesAtVertices (invertibleVerticallyOn T₀)) :
    ∃ (f₀ : BotStages (op ⦋n⦌) (lastIdx n) ⊗ T ⟶
        ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨lastIdx n⟩).carrier)
      (hA : (Δ[1] : SSet.{u}) ⊗ (Subcomplex.unionProd (proper n) T₀ : SSet.{u}) ⟶
        ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨lastIdx n⟩).carrier),
      IsPointwiseInvertible hA ∧
      atTime 0 _ ≫ hA = (Subcomplex.unionProd (proper n) T₀).ι ≫ f₀ ∧
      (∀ (d : SimplexCategoryᵒᵖ) (v : (BotStages (op ⦋n⦌) (lastIdx n)).obj d) (t : T.obj d)
        (hu : ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : T ⟶ Δ[1]).app d t, t) ∈
          (Subcomplex.unionProd initialEnd T₀).obj d),
        f₀.app d (v, t) = N.leg (topSimplex (op ⦋n⦌)) (lastIdx n) v ⟨_, hu⟩) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (r : (Δ[1] : SSet.{u}).obj d)
        (a : (Subcomplex.unionProd (proper n) T₀ : SSet.{u}).obj d)
        (hv : a.1.1 ∈ (proper n).obj d),
        hA.app d (r, a) = M.properMap.app d (⟨a.1.1, hv⟩, (r, a.1.2))) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (r : (Δ[1] : SSet.{u}).obj d)
        (a : (Subcomplex.unionProd (proper n) T₀ : SSet.{u}).obj d)
        (hu : (r, a.1.2) ∈ (Subcomplex.unionProd initialEnd T₀).obj d),
        hA.app d (r, a) = N.leg (topSimplex (op ⦋n⦌)) (lastIdx n) a.1.1 ⟨_, hu⟩ := by
  classical
  let top := topSimplex.{u} (op ⦋n⦌)
  let X := ((simplexValue p top).obj ⟨lastIdx n⟩).carrier
  let S := BotStages.{u} (op ⦋n⦌) (lastIdx n)
  let U := Subcomplex.unionProd (initialEnd.{u}) T₀
  let A := Subcomplex.unionProd (proper.{u} n) T₀
  let c₀ : T ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  have hc₀ : ∀ {d : SimplexCategoryᵒᵖ} (t : T.obj d), (c₀.app d t, t) ∈ U.obj d := fun t =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩))
  let f₀ : S ⊗ T ⟶ X :=
    { app := fun d => ↾fun x => N.leg top (lastIdx n) x.1 ⟨(c₀.app d x.2, x.2), hc₀ x.2⟩
      naturality := fun d d' θ => by
        ext ⟨v, t⟩
        refine Eq.trans ?_ (N.leg_map top (lastIdx n) θ v _)
        refine congrArg (N.leg top (lastIdx n) _) (Subtype.ext (Prod.ext ?_ rfl))
        exact NatTrans.naturality_apply c₀ θ t }
  let val (d : SimplexCategoryᵒᵖ) (r : (Δ[1] : SSet.{u}).obj d) (a : (A : SSet.{u}).obj d) :
      X.obj d :=
    if hv : a.1.1 ∈ (proper n).obj d then M.properMap.app d (⟨a.1.1, hv⟩, (r, a.1.2))
    else N.leg top (lastIdx n) a.1.1
      ⟨(r, a.1.2), (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl (((Subcomplex.mem_unionProd_iff _ _ _).1 a.2).resolve_right hv))⟩
  have val_proper : ∀ {d : SimplexCategoryᵒᵖ} (r : (Δ[1] : SSet.{u}).obj d)
      (a : (A : SSet.{u}).obj d) (hv : a.1.1 ∈ (proper n).obj d),
      val d r a = M.properMap.app d (⟨a.1.1, hv⟩, (r, a.1.2)) := fun r a hv => dif_pos hv
  have val_leg : ∀ {d : SimplexCategoryᵒᵖ} (r : (Δ[1] : SSet.{u}).obj d)
      (a : (A : SSet.{u}).obj d) (hu : (r, a.1.2) ∈ U.obj d),
      val d r a = N.leg top (lastIdx n) a.1.1 ⟨(r, a.1.2), hu⟩ := by
    intro d r a hu
    by_cases hv : a.1.1 ∈ (proper n).obj d
    · rw [val_proper r a hv]
      exact ConeData.properMap_eq_leg U.ι M N h ⟨_, hv⟩ ⟨_, hu⟩
    · exact dif_neg hv
  let hA : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ X :=
    { app := fun d => ↾fun x => val d x.1 x.2
      naturality := fun d d' θ => by
        ext ⟨r, a⟩
        change val d' ((Δ[1] : SSet.{u}).map θ r) ((A : SSet.{u}).map θ a) =
          X.map θ (val d r a)
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 a.2 with ht | hv
        · have hu : (r, a.1.2) ∈ U.obj d :=
            (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ht)
          rw [val_leg r a hu]
          refine Eq.trans ?_ (N.leg_map top (lastIdx n) θ a.1.1 ⟨_, hu⟩)
          exact val_leg ((Δ[1] : SSet.{u}).map θ r) ((A : SSet.{u}).map θ a) (U.map θ hu)
        · rw [val_proper r a hv]
          refine Eq.trans ?_ (NatTrans.naturality_apply M.properMap θ
            (show ((proper n : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ T) : SSet.{u}).obj d from
              (⟨a.1.1, hv⟩, (r, a.1.2))))
          exact val_proper ((Δ[1] : SSet.{u}).map θ r) ((A : SSet.{u}).map θ a) ((proper n).map θ hv) }
  have hinv : IsPointwiseInvertible hA := by
    rintro ⟨⟨v, t⟩, hvt⟩
    change X.IsInvertibleEdge (val _ _ ((A : SSet.{u}).σ 0 ⟨(v, t), hvt⟩))
    by_cases hv : v ∈ (proper n).obj (op ⦋0⦌)
    · have hσ : S.σ 0 v = S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v :=
        congrArg (fun φ => S.map (Quiver.Hom.op φ) v)
          (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
      have hbd : ∀ (j : Idx.{u} (op ⦋n⦌)) (a : (BotStages (op ⦋n⦌) j) _⦋0⦌)
          (ha : Small ((BotStages (op ⦋n⦌) j).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a)),
          ((simplexValue p top).obj ⟨j⟩).carrier.IsInvertibleEdge
            (M.bdLeg _ ha (verticalEdge t)) := fun j a ha =>
        CatObj.isInvertibleEdge_castPt _ (hM _ _ j a t)
      have hmem : S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v ∈ (proper n).obj (op ⦋1⦌) :=
        (proper n).map _ hv
      have key : X.IsInvertibleEdge (M.properMap.app (op ⦋1⦌) (⟨_, hmem⟩, verticalEdge t)) := by
        rcases hv with hs | ⟨c, hc, hcv⟩
        · rw [M.properMap_small hmem (hs.map _)]
          exact hbd _ v _
        · rw [show M.properMap.app (op ⦋1⦌) (⟨_, hmem⟩, verticalEdge t) =
            M.properValue hmem (verticalEdge t) from rfl,
            M.properValue_through hmem hc (hcv.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op), ConeData.throughValue,
            cutRight_map hcv,
            NatTrans.naturality_apply ((simplexValue p top).map ⟨c⟩ ⟨lastIdx n⟩)]
          refine CatObj.isInvertibleEdge_act _ ?_
          rw [M.bdLeg_congr (cutLeft_map hcv _) _ ((small_of_ne_last _ hc).map _)]
          exact hbd c (cutLeft hcv) _
      have hmem' : S.σ 0 v ∈ (proper n).obj (op ⦋1⦌) := (proper n).map _ hv
      refine cast (congrArg X.IsInvertibleEdge (Eq.symm ?_)) key
      refine (val_proper _ _ hmem').trans ?_
      exact congrArg (fun x : (proper n : SSet.{u}) _⦋1⦌ =>
        M.properMap.app (op ⦋1⦌) (x, verticalEdge t)) (Subtype.ext hσ)
    · have ht : t ∈ T₀.obj (op ⦋0⦌) :=
        ((Subcomplex.mem_unionProd_iff _ _ _).1 hvt).resolve_right hv
      refine cast (congrArg X.IsInvertibleEdge (Eq.symm ?_)) (hN _ top (lastIdx n) v t ht)
      have hu : verticalEdge t ∈ U.obj (op ⦋1⦌) :=
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (T₀.map _ ht))
      refine (val_leg _ ((A : SSet.{u}).σ 0 ⟨(v, t), hvt⟩) hu).trans ?_
      exact congrArg (fun x => N.leg top (lastIdx n) x _)
        (congrArg (fun φ => S.map (Quiver.Hom.op φ) v)
          (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
  refine ⟨f₀, hA, hinv, ?_, fun d v t hu => rfl, fun d r a hv => val_proper r a hv,
    fun d r a hu => val_leg r a hu⟩
  ext d ⟨⟨v, t⟩, hvt⟩
  exact val_leg _ _ (hc₀ t)

open BotStages in
/-- Cones extend over cells from the union of the initial end of a cylinder and a cylinder over a
simplicial subset of the base to the whole cylinder, with invertible vertical edges. -/
theorem extendsOverCellsWith_cylinder (T₀ : T.Subcomplex) :
    ExtendsOverCellsWith (Subcomplex.unionProd initialEnd T₀).ι (invertibleVerticallyOn T₀)
      (invertibleVertically T) := by
  intro n p M N h hM hN
  let top := topSimplex.{u} (op ⦋n⦌)
  let X := ((simplexValue p top).obj ⟨lastIdx n⟩).carrier
  let S := BotStages.{u} (op ⦋n⦌) (lastIdx n)
  obtain ⟨f₀, hA, hinv, hstart, hf₀, hAproper, hAleg⟩ := exists_cylinder_data T₀ M N h hM hN
  obtain ⟨H, hH₀, hHA, hH⟩ := exists_cylinder_extension hasEquivalenceHornFillers
    (Subcomplex.unionProd (proper n) T₀) f₀ hA hinv hstart
  let g : S ⊗ ((Δ[1] : SSet.{u}) ⊗ T) ⟶ X :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ H
  have hg₁ : ((proper n).ι ▷ _) ≫ g = M.properMap := by
    ext d ⟨⟨v, hv⟩, ⟨r, t⟩⟩
    let a : (Subcomplex.unionProd (proper n) T₀ : SSet.{u}).obj d :=
      ⟨(v, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hv)⟩
    exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (Subcomplex.unionProd (proper n) T₀ : SSet.{u})
      ⟶ X => φ.app d (r, a)) hHA).trans (hAproper d r a hv)
  have hg₂ : ∀ (d : SimplexCategoryᵒᵖ) (v : S.obj d)
      (x : (Subcomplex.unionProd initialEnd T₀ : SSet.{u}).obj d),
      g.app d (v, (Subcomplex.unionProd initialEnd T₀).ι.app d x) =
        N.leg top (lastIdx n) v x := by
    rintro d v ⟨⟨r, t⟩, hu⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hu with ht | hr
    · let a : (Subcomplex.unionProd (proper n) T₀ : SSet.{u}).obj d :=
        ⟨(v, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ht)⟩
      exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (Subcomplex.unionProd (proper n) T₀ : SSet.{u})
        ⟶ X => φ.app d (r, a)) hHA).trans (hAleg d r a hu)
    · obtain rfl : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : T ⟶ Δ[1]).app d t =
          r := by
        obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hr
        exact congrArg (fun φ => (Δ[1] : SSet.{u}).map φ _)
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      exact (congrArg (fun φ : S ⊗ T ⟶ X => φ.app d (v, t)) hH₀).trans (hf₀ d v t hu)
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := M.exists_extension _ N h g hg₁ hg₂ fun d v b =>
    mem_core_of_cylinder hH (fun s t => by
      rw [hH₀]
      have ht : ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : T ⟶ Δ[1]).app _ t, t) ∈
          (Subcomplex.unionProd initialEnd T₀).obj (op ⦋0⦌) :=
        (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inr ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩))
      have hcore := (isInvertibleEdge_iff_edge _).1
        (N.leg_mem_core top (lastIdx n) s ⟨_, ht⟩ (𝟙 _))
      refine cast (congrArg X.IsInvertibleEdge ?_) hcore
      change X.map (𝟙 _) _ = _
      rw [Functor.map_id_apply]
      refine Eq.trans ?_ (hf₀ _ s (T.σ 0 t) ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)))).symm
      refine congrArg (N.leg top (lastIdx n) s) (Subtype.ext (Prod.ext ?_ ?_))
      · exact (congrArg (fun φ => (Δ[1] : SSet.{u}).map φ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans rfl
      · exact congrArg (fun φ => T.map (Quiver.Hom.op φ) t)
          (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)) v b
  refine ⟨L, hL₁, hL₂, fun e σ j v t => ?_⟩
  have htop : ∀ (k : Idx.{u} (op ⦋n⦌)) (a : (BotStages (op ⦋n⦌) k) _⦋0⦌),
      ((simplexValue p top).obj ⟨k⟩).carrier.IsInvertibleEdge (L.leg top k
        ((BotStages (op ⦋n⦌) k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) (verticalEdge t)) := by
    intro k a
    by_cases hk : k = lastIdx n
    · subst hk
      refine cast (congrArg X.IsInvertibleEdge (Eq.symm ?_)) (hH (a, t))
      refine (hL₃ _ _ _).trans ?_
      refine congrArg (H.app _) (Prod.ext rfl (Prod.ext ?_ rfl))
      exact congrArg (fun φ => S.map (Quiver.Hom.op φ) a)
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
    · rw [← ConeData.bdLeg_shapeMap L _ (small_of_ne_last _ hk) (verticalEdge t), hL₁]
      exact CatObj.isInvertibleEdge_castPt _ (hM _ _ k a t)
  exact CatObj.isInvertibleEdge_congr
    ((L.leg_congr (map_topSimplex σ) rfl _).symm.trans
      (L.leg_push (simplexOperator σ) top j _ _)).symm
    (htop _ (BotStages.push (simplexOperator σ) v))

end InfinityCat
