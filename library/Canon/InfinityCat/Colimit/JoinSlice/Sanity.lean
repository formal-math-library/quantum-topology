import Canon.AlgebraicTopology.Quasicategory.JoinSlice.Sanity
import Canon.InfinityCat.Colimit.JoinSlice
import Canon.InfinityCat.Colimit.JoinSlice.Witnesses.JoinMaps
import Canon.InfinityFoundations.MappingSpace
import Canon.Published3.InfinityCategory.CoconeSlice.Sanity

/-!
# Tests for the comparison of the two slices under a diagram

* The legs of a cocone end at its projection.  The comparison lies over `C` and keeps the legs.
* The simplices of the slice under `p : K ⟶ C` are the maps `K ⋆ Δ[n] ⟶ C` that are `p` on `K`.  The
  projection restricts such a map to `Δ[n]`.  The comparison composes it with the only map from the
  alternative join `K ◇ Δ[n]` to `K ⋆ Δ[n]` that is the identity on `K` and on `Δ[n]`.
* For an empty diagram the projection and the comparison are isomorphisms.
* For a diagram with one vertex they are those of `Canon.InfinityFoundations.MappingSpace`.
* A cocone under a functor of categories gives an object of each of the two slices under its nerve,
  and the comparison sends one to the other.
-/

namespace ComparisonTheorems.ColimitSlice.JoinSliceSanity

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AugmentedSimplexCategory (tensorHomOf)
open SSet.JoinSliceSanity (cosliceEquivSliceUnder)

variable {K C : SSet.{u}}

/-! ### Cone point and legs -/

/-- The leg of a cocone at a vertex `k` of the diagram ends at the projection of the cocone. -/
theorem δ_zero_leg_eq_projection (p : K ⟶ C) (c : (sliceUnder p) _⦋0⦌) (k : K _⦋0⦌) :
    C.δ 0 (c.1.app (op (WithInitial.of ⦋0⦌)) k : C _⦋1⦌) = (projection p).app _ c :=
  sliceUnder.δ_zero_leg p c k

/-- The comparison commutes with the projections. -/
theorem comparison_comp_apex (p : K ⟶ C) :
    comparison p ≫ Published3.CoconeSlice.apex p = projection p := by
  ext n η
  exact SSet.yonedaEquiv.apply_symm_apply _

/-- The comparison keeps the legs of a cocone. -/
theorem legEdge_comparison (p : K ⟶ C) (c : (sliceUnder p) _⦋0⦌) (k : K _⦋0⦌) :
    InfinityCat.altSlice.legEdge ((comparison p).app _ c) k =
      (c.1.app (op (WithInitial.of ⦋0⦌)) k : C _⦋1⦌) := by
  refine Eq.trans (congrArg (C.map _) (onJoin_map c (SimplexCategory.σ (0 : Fin 1)).op k)) ?_
  refine (Functor.map_comp_apply C _ _ _).symm.trans ?_
  refine Eq.trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ ↦ C.map φ.op (onJoin c k)) ?_)
    (C.map_id_apply _ _)
  refine JoinMaps.hom_ext fun i ↦ ?_
  fin_cases i <;> rfl

/-! ### Maps out of the join -/

section Join

variable (K : SSet.{u}) (n : SimplexCategory)

/-- The inclusion of `K` in the join `K ⋆ Δ[n]`. -/
noncomputable def diagramPart : K ⟶ join.obj (K, SSet.stdSimplex.obj n) :=
  (joinInl K).app (SSet.stdSimplex.obj n)

/-- The inclusion of `Δ[n]` in the join `K ⋆ Δ[n]`. -/
noncomputable def simplexPart : SSet.stdSimplex.obj n ⟶ join.obj (K, SSet.stdSimplex.obj n) :=
  (joinInr (SSet.stdSimplex.obj n)).app K

variable {K} in
/-- The `n`-simplices of the slice under `p : K ⟶ C` are the maps `K ⋆ Δ[n] ⟶ C` that are `p` on
`K`. -/
noncomputable def joinEquiv (p : K ⟶ C) :
    { g : join.obj (K, SSet.stdSimplex.obj n) ⟶ C // diagramPart K n ≫ g = p } ≃
      (sliceUnder p).obj (op n) :=
  cosliceEquivSliceUnder p n

variable {K} in
/-- The projection restricts a map `K ⋆ Δ[n] ⟶ C` to `Δ[n]`. -/
theorem projection_joinEquiv (p : K ⟶ C)
    (g : { g : join.obj (K, SSet.stdSimplex.obj n) ⟶ C // diagramPart K n ≫ g = p }) :
    (projection p).app (op n) (joinEquiv n p g) = SSet.yonedaEquiv (simplexPart K n ≫ g.1) :=
  rfl

/-- The map from the cylinder that the comparison gives for the identity of `K ⋆ Δ[n]`. -/
noncomputable def cylinderToJoin :
    (K ⊗ SSet.stdSimplex.obj n) ⊗ Δ[1] ⟶ join.obj (K, SSet.stdSimplex.obj n) :=
  cylinder (joinEquiv n (diagramPart K n) ⟨𝟙 _, Category.comp_id _⟩)

/-- The map `cylinderToJoin K n` is the projection to `K` at time `0`. -/
lemma ι₀_cylinderToJoin : ι₀ ≫ cylinderToJoin K n = fst K _ ≫ diagramPart K n :=
  ι₀_cylinder _

/-- The map `cylinderToJoin K n` is the projection to `Δ[n]` at time `1`. -/
lemma ι₁_cylinderToJoin : ι₁ ≫ cylinderToJoin K n = snd K _ ≫ simplexPart K n :=
  (ι₁_cylinder _).trans (congrArg (snd K _ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply
    (simplexPart K n)))

variable {K n}

/-- Let `J` be the alternative join `K ◇ Δ[n]`: the pushout of the cylinder on `K × Δ[n]` in which
its end at time `0` is collapsed to `K` and its end at time `1` to `Δ[n]`.  There is exactly one map
`ν` from `J` to the join `K ⋆ Δ[n]` that is the identity on `K` and on `Δ[n]`.  The comparison
composes a map `K ⋆ Δ[n] ⟶ C` with `ν`. -/
theorem comparison_joinEquiv {J : SSet.{u}} {a : (K ⊗ SSet.stdSimplex.obj n) ⊗ Δ[1] ⟶ J}
    {b : K ⨿ SSet.stdSimplex.obj n ⟶ J}
    (hJ : IsPushout (Limits.coprod.desc (ι₀ : K ⊗ SSet.stdSimplex.obj n ⟶ _) ι₁)
      (Limits.coprod.map (fst K _) (snd K _)) a b) :
    ∃ ν : J ⟶ join.obj (K, SSet.stdSimplex.obj n),
      (∀ ν' : J ⟶ join.obj (K, SSet.stdSimplex.obj n), ν' = ν ↔
        Limits.coprod.inl ≫ b ≫ ν' = diagramPart K n ∧
        Limits.coprod.inr ≫ b ≫ ν' = simplexPart K n) ∧
      ∀ {C : SSet.{u}} (p : K ⟶ C)
        (g : { g : join.obj (K, SSet.stdSimplex.obj n) ⟶ C // diagramPart K n ≫ g = p }),
        ((comparison p).app (op n) (joinEquiv n p g)).1 =
          (a ≫ ν ≫ g.1, Limits.coprod.inr ≫ b ≫ ν ≫ g.1) := by
  have w : Limits.coprod.desc (ι₀ : K ⊗ SSet.stdSimplex.obj n ⟶ _) ι₁ ≫ cylinderToJoin K n =
      Limits.coprod.map (fst K _) (snd K _) ≫
        Limits.coprod.desc (diagramPart K n) (simplexPart K n) := by
    ext : 1
    · rw [Limits.coprod.inl_desc_assoc, Limits.coprod.inl_map_assoc, Limits.coprod.inl_desc]
      exact ι₀_cylinderToJoin K n
    · rw [Limits.coprod.inr_desc_assoc, Limits.coprod.inr_map_assoc, Limits.coprod.inr_desc]
      exact ι₁_cylinderToJoin K n
  refine ⟨hJ.desc _ _ w, fun ν ↦ ⟨?_, fun h ↦ hJ.hom_ext ?_ ?_⟩, fun p g ↦ ?_⟩
  · rintro rfl
    rw [hJ.inr_desc, Limits.coprod.inl_desc, Limits.coprod.inr_desc]
    exact ⟨rfl, rfl⟩
  · rw [hJ.inl_desc]
    refine JoinMaps.cylinder_hom_ext ?_ ?_ (ι₀_cylinderToJoin K n) (ι₁_cylinderToJoin K n)
    · have e := Limits.coprod.inl ≫= hJ.w =≫ ν
      simp only [Category.assoc, Limits.coprod.inl_desc_assoc, Limits.coprod.inl_map_assoc] at e
      exact e.trans (congrArg (fst K _ ≫ ·) h.1)
    · have e := Limits.coprod.inr ≫= hJ.w =≫ ν
      simp only [Category.assoc, Limits.coprod.inr_desc_assoc, Limits.coprod.inr_map_assoc] at e
      exact e.trans (congrArg (snd K _ ≫ ·) h.2)
  · rw [hJ.inr_desc]
    ext : 1
    · rw [h.1, Limits.coprod.inl_desc]
    · rw [h.2, Limits.coprod.inr_desc]
  · rw [hJ.inl_desc_assoc, hJ.inr_desc_assoc, Limits.coprod.inr_desc_assoc]
    refine Prod.ext ?_ (SSet.yonedaEquiv.symm_apply_apply (simplexPart K n ≫ g.1))
    ext m z
    exact (NatTrans.naturality_apply g.1 _ _).symm

end Join

/-! ### The slice under an empty diagram -/

/-- Under an empty diagram a cocone is its cone point, so the projection and the comparison are
isomorphisms. -/
theorem isIso_of_isInitial (hK : Limits.IsInitial K) (p : K ⟶ C) :
    IsIso (projection p) ∧ IsIso (comparison p) := by
  have h : IsIso (projection p) := sliceUnder.isIso_apexMap hK p
  have hE {m : SimplexCategoryᵒᵖ} (k : K.obj m) : False :=
    PEmpty.elim ((hK.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty)).app m k)
  have (n : SimplexCategoryᵒᵖ) : IsIso ((comparison p).app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun s t e ↦ ?_, fun y ↦ ?_⟩
    · exact (sliceUnder.apexMap_app_bijective hK p n).1
        (SSet.yonedaEquiv.symm.injective (congrArg (fun y ↦ y.1.2) e))
    · obtain ⟨s, hs⟩ := (sliceUnder.apexMap_app_bijective hK p n).2 (SSet.yonedaEquiv y.1.2)
      refine ⟨s, Subtype.ext (Prod.ext (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        (hE z.1.1).elim) ((congrArg SSet.yonedaEquiv.symm hs).trans (Equiv.symm_apply_apply _ _)))⟩
  exact ⟨h, NatIso.isIso_of_isIso_app _⟩

/-! ### The slice under a vertex -/

/-- For the diagram with one vertex `x` the projection is the one of the slice under `x`. -/
theorem projection_const (x : C _⦋0⦌) :
    projection (SSet.const x : Δ[0] ⟶ C) = InfinityFoundations.sliceUnderVertexForget x := by
  ext n η
  exact (C.map_id_apply n _).symm

/-- For the diagram with one vertex `x` the comparison is the one of the slice under `x`. -/
theorem comparison_const (x : C _⦋0⦌) :
    comparison (SSet.const x : Δ[0] ⟶ C) = InfinityFoundations.sliceUnderToFat x := by
  ext n η
  refine Subtype.ext (Prod.ext ?_ (congrArg
    (fun f : sliceUnder (SSet.const x : Δ[0] ⟶ C) ⟶ C ↦ SSet.yonedaEquiv.symm (f.app n η))
      (projection_const x)))
  ext m z
  let c : m.unop ⟶ ⦋0⦌ := SimplexCategory.const m.unop ⦋0⦌ 0
  have hk : (Δ[0] : SSet.{u}).map c.op InfinityFoundations.conePoint = z.1.1 :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  refine Eq.trans (congrArg (C.map _)
    ((congrArg (onJoin η) hk.symm).trans (onJoin_map η c.op _))) ?_
  refine (Functor.map_comp_apply C _ _ _).symm.trans
    (Eq.trans ?_ (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm)
  refine congrArg (fun φ ↦ C.map (Quiver.Hom.op φ) (InfinityFoundations.coneUnder η))
    (JoinMaps.hom_ext fun i ↦ ?_)
  refine (apply_ite (tensorHomOf c (𝟙 n.unop)).toOrderHom _ _ _).trans ?_
  exact ite_congr rfl
    (fun _ ↦ congrArg (fun φ ↦ φ.toOrderHom i) (JoinMaps.inl_tensorHomOf c (𝟙 n.unop)))
    (fun _ ↦ congrArg (fun φ ↦ φ.toOrderHom ((SSet.stdSimplex.objEquiv z.1.2).toOrderHom i))
      (JoinMaps.inr_tensorHomOf c (𝟙 n.unop)))

/-! ### Cocones in a category -/

section Nerve

variable {J A : Type (max u v)} [Category.{v} J] [Category.{v} A]

/-- A cocone `s` under a functor `F` of categories gives an object of each of the two slices under
the nerve of `F`.  The comparison sends the first to the second, and the projection sends the first
to the cone point of `s`. -/
theorem comparison_coconeMap (F : J ⥤ A) (s : Limits.Cocone F) :
    (comparison (nerveMap F)).app (op ⦋0⦌)
      ((sliceUnder.coconeMap F).app (op ⦋0⦌) (nerveEquiv.symm s)) =
        Published3.CoconeSlice.ofHomotopy (Published3.CoconeSliceSanity.coconeHomotopy s) ∧
    (projection (nerveMap F)).app (op ⦋0⦌)
      ((sliceUnder.coconeMap F).app (op ⦋0⦌) (nerveEquiv.symm s)) = nerveEquiv.symm s.pt := by
  obtain ⟨h₀, hl, -⟩ := sliceUnder.coconeSimplex_mk₀ F s
  refine ⟨InfinityCat.altSlice.vertex_ext ?_ fun k ↦ ?_, h₀⟩
  · refine Eq.trans ?_ (Published3.CoconeSliceSanity.apex_ofHomotopy _).symm
    exact (SSet.yonedaEquiv.apply_symm_apply _).trans h₀
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
    rw [Published3.CoconeSliceSanity.legEdge_ofHomotopy_coconeHomotopy]
    exact (legEdge_comparison _ _ _).trans (hl j)

end Nerve

end ComparisonTheorems.ColimitSlice.JoinSliceSanity
