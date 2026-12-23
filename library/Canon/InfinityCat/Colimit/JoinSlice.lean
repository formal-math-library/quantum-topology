import Canon.InfinityCat.AltSlice
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# From the slice under a diagram to the alternative slice

Let `p : K ⟶ C` be a map of simplicial sets.  The `n`-simplices of the slice `C_{p/}`, which is
`SSet.sliceUnder p`, are the maps `K ⋆ Δ[n] ⟶ C` that restrict to `p` on `K`.  Those of the
alternative slice `C^{p/}`, which is `InfinityCat.altSlice p`, are the maps `K ◇ Δ[n] ⟶ C` that
restrict to `p` on `K`, where `K ◇ L` is `K × L × Δ[1]` with its end `K × L × {0}` collapsed to `K`
and its end `K × L × {1}` collapsed to `L`.  There is one map `K ◇ L ⟶ K ⋆ L` over `Δ[1]` that is
the identity on `K` and on `L`, and composition with it is a map from `C_{p/}` to `C^{p/}`.

## Main definitions

* `ComparisonTheorems.ColimitSlice.projection p`: the projection `C_{p/} ⟶ C` to the cone point.
* `ComparisonTheorems.ColimitSlice.comparison p`: the map `C_{p/} ⟶ C^{p/}`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AugmentedSimplexCategory (inclusion inl' inr' tensorObjOf tensorHomOf inl_comp_tensorHom
  inr_comp_tensorHom)

namespace ComparisonTheorems.ColimitSlice

section Collapse

variable {l m n k : SimplexCategory}

/-- The operator `[m] ⟶ [m] ⋆ [n]` of a pair of operators `f : [m] ⟶ [n]` and `t : [m] ⟶ [1]`.  It
is the inclusion of `[m]` on the vertices that `t` sends to `0`, and `f` followed by the inclusion
of `[n]` on those that `t` sends to `1`. -/
def collapse (f : m ⟶ n) (t : m ⟶ ⦋1⦌) : m ⟶ tensorObjOf m n :=
  SimplexCategory.mkHom
    { toFun i := if t.toOrderHom i = 0 then (inl' m n).toOrderHom i
        else (inr' m n).toOrderHom (f.toOrderHom i)
      monotone' i j hij := by
        have ht := t.toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact (inl' m n).toOrderHom.monotone hij
        · rw [AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval, Fin.le_def]
          simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
          omega
        · exact absurd (le_antisymm (hj ▸ ht) (Fin.zero_le _)) hi
        · exact (inr' m n).toOrderHom.monotone (f.toOrderHom.monotone hij) }

/-- If `t` is constant at `0`, then `collapse f t` is the inclusion of `[m]`. -/
lemma collapse_zero (f : m ⟶ n) (t : m ⟶ ⦋1⦌) (ht : ∀ i, t.toOrderHom i = 0) :
    collapse f t = inl' m n :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ if_pos (ht i)))

/-- If `t` is constant at `1`, then `collapse f t` is `f` followed by the inclusion of `[n]`. -/
lemma collapse_one (f : m ⟶ n) (t : m ⟶ ⦋1⦌) (ht : ∀ i, t.toOrderHom i = 1) :
    collapse f t = f ≫ inr' m n :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
    if_neg (by rw [ht i]; decide)))

/-- Restriction of `f` and `t` along an operator into `[m]`. -/
lemma comp_collapse (θ : l ⟶ m) (f : m ⟶ n) (t : m ⟶ ⦋1⦌) :
    θ ≫ collapse f t = collapse (θ ≫ f) (θ ≫ t) ≫ tensorHomOf θ (𝟙 n) := by
  have h₁ : inl' l n ≫ tensorHomOf θ (𝟙 n) = θ ≫ inl' m n :=
    inl_comp_tensorHom (x₁ := WithInitial.of l) (y₁ := WithInitial.of m) θ (𝟙 (WithInitial.of n))
  have h₂ : inr' l n ≫ tensorHomOf θ (𝟙 n) = 𝟙 n ≫ inr' m n :=
    inr_comp_tensorHom (x₁ := WithInitial.of l) (y₁ := WithInitial.of m) θ (𝟙 (WithInitial.of n))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  refine Eq.trans ?_ (apply_ite (tensorHomOf θ (𝟙 n)).toOrderHom _ _ _).symm
  exact ite_congr rfl (fun _ ↦ (congrArg (fun φ ↦ φ.toOrderHom i) h₁).symm)
    (fun _ ↦ (congrArg (fun φ ↦ φ.toOrderHom (f.toOrderHom (θ.toOrderHom i))) h₂).symm)

/-- Composition of `f` with an operator out of `[n]`. -/
lemma collapse_comp (f : m ⟶ n) (t : m ⟶ ⦋1⦌) (θ : n ⟶ k) :
    collapse f t ≫ tensorHomOf (𝟙 m) θ = collapse (f ≫ θ) t := by
  have h₁ : inl' m n ≫ tensorHomOf (𝟙 m) θ = 𝟙 m ≫ inl' m k :=
    inl_comp_tensorHom (x₂ := WithInitial.of n) (y₂ := WithInitial.of k) (𝟙 (WithInitial.of m)) θ
  have h₂ : inr' m n ≫ tensorHomOf (𝟙 m) θ = θ ≫ inr' m k :=
    inr_comp_tensorHom (x₂ := WithInitial.of n) (y₂ := WithInitial.of k) (𝟙 (WithInitial.of m)) θ
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  refine (apply_ite (tensorHomOf (𝟙 m) θ).toOrderHom _ _ _).trans ?_
  exact ite_congr rfl (fun _ ↦ congrArg (fun φ ↦ φ.toOrderHom i) h₁)
    (fun _ ↦ congrArg (fun φ ↦ φ.toOrderHom (f.toOrderHom i)) h₂)

end Collapse

variable {K C : SSet.{u}}

/-- The projection `C_{p/} ⟶ C` of the slice under a diagram `p : K ⟶ C`: an `n`-simplex of the
slice, a map `K ⋆ Δ[n] ⟶ C` that restricts to `p` on `K`, goes to its restriction to `Δ[n]`.  So a
cocone on `p` goes to its cone point.  For a diagram on a point this is the projection
`InfinityFoundations.sliceUnderVertexForget` of the slice under a vertex.

See more: lurie-htt p.259 ; lurie-htt p.61
Convention: defined for every simplicial set `C`. -/
noncomputable def projection (p : K ⟶ C) : sliceUnder p ⟶ C :=
  sliceUnder.apexMap p

variable {p : K ⟶ C} {m n : SimplexCategoryᵒᵖ}

/-- The simplex `Δ[m] ⋆ Δ[n] ⟶ K ⋆ Δ[n] ⟶ C` of an `n`-simplex `η` of the slice, a map
`K ⋆ Δ[n] ⟶ C`, and an `m`-simplex `σ` of `K`. -/
def onJoin (η : (sliceUnder p).obj n) (σ : K.obj m) : C.obj (op (tensorObjOf m.unop n.unop)) :=
  η.1.app (op (WithInitial.of m.unop)) σ

/-- The simplices `onJoin η σ` are natural in `σ`. -/
lemma onJoin_map (η : (sliceUnder p).obj n) {l : SimplexCategoryᵒᵖ} (θ : m ⟶ l) (σ : K.obj m) :
    onJoin η (K.map θ σ) = C.map (tensorHomOf θ.unop (𝟙 n.unop)).op (onJoin η σ) :=
  NatTrans.naturality_apply η.1 (inclusion.op.map θ) σ

/-- A simplex of the slice is `p` on `K`. -/
lemma map_inl_onJoin (η : (sliceUnder p).obj n) (σ : K.obj m) :
    C.map (inl' m.unop n.unop).op (onJoin η σ) = p.app m σ :=
  η.2 (op (WithInitial.of m.unop)) σ

/-- A simplex of the slice restricts to one simplex of `C` on `Δ[n]`. -/
lemma map_inr_onJoin (η : (sliceUnder p).obj n) (σ : K.obj m) :
    C.map (inr' m.unop n.unop).op (onJoin η σ) = (sliceUnder.apexMap p).app n η :=
  (NatTrans.naturality_apply η.1
    (WithInitial.starInitial.to (WithInitial.of m.unop)).op σ).symm.trans
      (congrArg (η.1.app (op WithInitial.star)) (Subsingleton.elim (α := ⊤_ (Type u)) _ _))

/-- The composite `(K × Δ[n]) × Δ[1] ⟶ K ⋆ Δ[n] ⟶ C` for an `n`-simplex `η` of the slice, a map
`K ⋆ Δ[n] ⟶ C`.  The first map is the natural one: it takes an `m`-simplex `((σ, f), t)` to the join
of the face of `σ` where `t` is `0` with the face of `f` where `t` is `1`. -/
def cylinder (η : (sliceUnder p).obj n) : (K ⊗ SSet.stdSimplex.obj n.unop) ⊗ Δ[1] ⟶ C where
  app m := ↾fun z ↦ C.map (collapse (stdSimplex.objEquiv z.1.2) (stdSimplex.objEquiv z.2)).op
    (onJoin η z.1.1)
  naturality m l θ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change C.map (collapse (θ.unop ≫ stdSimplex.objEquiv z.1.2)
      (θ.unop ≫ stdSimplex.objEquiv z.2)).op (onJoin η (K.map θ z.1.1)) =
        C.map θ (C.map (collapse _ _).op (onJoin η z.1.1))
    rw [onJoin_map, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← comp_collapse]
    rfl

/-- At time `0` the cylinder of a simplex of the slice is the diagram. -/
lemma ι₀_cylinder (η : (sliceUnder p).obj n) : ι₀ ≫ cylinder η = fst K _ ≫ p := by
  ext m z
  refine Eq.trans ?_ (map_inl_onJoin η z.1)
  refine congrArg (fun φ ↦ C.map φ.op (onJoin η z.1)) (collapse_zero _ _ fun i ↦ ?_)
  rfl

/-- At time `1` the cylinder of a simplex of the slice is its restriction to `Δ[n]`. -/
lemma ι₁_cylinder (η : (sliceUnder p).obj n) :
    ι₁ ≫ cylinder η = snd K _ ≫ SSet.yonedaEquiv.symm ((sliceUnder.apexMap p).app n η) := by
  ext m z
  refine Eq.trans ?_ (congrArg (C.map (stdSimplex.objEquiv z.2).op) (map_inr_onJoin η z.1))
  refine Eq.trans ?_ (Functor.map_comp_apply C _ _ _)
  refine congrArg (fun φ ↦ C.map φ.op (onJoin η z.1)) (collapse_one _ _ fun i ↦ ?_)
  rfl

/-- The cylinders are natural in the simplex of the slice. -/
lemma cylinder_map (η : (sliceUnder p).obj n) (θ : n ⟶ m) :
    cylinder ((sliceUnder p).map θ η) =
      (K ◁ SSet.stdSimplex.map θ.unop) ▷ Δ[1] ≫ cylinder η := by
  ext l z
  exact (Functor.map_comp_apply C _ _ _).symm.trans
    (congrArg (fun φ ↦ C.map φ.op (onJoin η z.1.1)) (collapse_comp _ _ θ.unop))

/-- The natural map `C_{p/} ⟶ C^{p/}` from the slice under a diagram `p : K ⟶ C` to the alternative
slice.  An `n`-simplex of the slice, a map `K ⋆ Δ[n] ⟶ C` that restricts to `p` on `K`, goes to its
composite with the natural map `K ◇ Δ[n] ⟶ K ⋆ Δ[n]`.  For a diagram on a point this is the map
`InfinityFoundations.sliceUnderToFat` of the slices under a vertex.

See more: lurie-htt p.259 ; lurie-htt p.258 ; lurie-htt p.257
Convention: defined for every simplicial set `C`. -/
noncomputable def comparison (p : K ⟶ C) : sliceUnder p ⟶ InfinityCat.altSlice p where
  app n := ↾fun η ↦ ⟨⟨cylinder η, SSet.yonedaEquiv.symm ((sliceUnder.apexMap p).app n η)⟩,
    ι₀_cylinder η, ι₁_cylinder η⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun η ↦ Subtype.ext (Prod.ext (cylinder_map η θ)
    ((congrArg SSet.yonedaEquiv.symm (NatTrans.naturality_apply (sliceUnder.apexMap p) θ η)).trans
      (SSet.yonedaEquiv_symm_naturality_left θ.unop _).symm))

end ComparisonTheorems.ColimitSlice
