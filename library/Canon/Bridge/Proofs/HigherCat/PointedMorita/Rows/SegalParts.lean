/-
Parts of homotopy pullback squares given by images.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullPartMonomorphism
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PowerMaps
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowZero
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SquareFibres
import Canon.Bridge.Proofs.HigherCat.FibrationComponents

/-!
# Full parts on images and homotopy pullback squares

In a homotopy pullback square the image of a space whose map to the base is a homotopy
monomorphism is detected by the two legs, and a map into a quasicategory lies in a full part up to
equivalence as soon as its values at the vertices do.

## Main results

* `HigherCat.Bridge.exists_image_of_isHomotopyPullback`
* `HigherCat.Bridge.exists_fullPart_chain`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace HigherCat.Bridge

section Kan

variable {A W X Y Z : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex W] [SSet.KanComplex X]
  [SSet.KanComplex Y] [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

omit [SSet.KanComplex W] in
/-- In a homotopy pullback square a point whose two images lie in the components of the images of
a space over the top corner, homotopy monomorphic over the base, lies in that of the image of
this space. -/
theorem exists_image_of_isHomotopyPullback (h : IsHomotopyPullback a b f g) (G : A ⟶ W)
    (hG : IsHomotopyPullback (𝟙 A) (𝟙 A) (G ≫ a ≫ f) (G ≫ a ≫ f)) (z : W _⦋0⦌) (x y : A _⦋0⦌)
    (hx : SSet.π₀.mk ((G ≫ a).app _ x) = SSet.π₀.mk (a.app _ z))
    (hy : SSet.π₀.mk ((G ≫ b).app _ y) = SSet.π₀.mk (b.app _ z)) :
    ∃ c : A _⦋0⦌, SSet.π₀.mk (G.app _ c) = SSet.π₀.mk z := by
  have := fibration_hoPullback_snd (G ≫ a) (𝟙 X)
  have := fibration_hoPullback_snd (G ≫ b) (𝟙 Y)
  have := kanComplex_hoPullback (G ≫ a) (𝟙 X)
  have := kanComplex_hoPullback (G ≫ b) (𝟙 Y)
  have := kanComplex_hoPullback f g
  let p := hoPullback.snd (G ≫ a) (𝟙 X)
  let q := hoPullback.snd (G ≫ b) (𝟙 Y)
  let j : A ⟶ hoPullback (G ≫ a) (𝟙 X) := hoPullback.lift (a := 𝟙 A) (b := G ≫ a) (by simp)
  let k : A ⟶ hoPullback (G ≫ b) (𝟙 Y) := hoPullback.lift (a := 𝟙 A) (b := G ≫ b) (by simp)
  have hj : j ≫ p = G ≫ a := hoPullback.lift_snd _
  have hk : k ≫ q = G ≫ b := hoPullback.lift_snd _
  obtain ⟨x', hx'⟩ := exists_app_eq_of_π₀_mk_eq p (j.app _ x) _
    (Eq.trans (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hj _) x)) hx)
  obtain ⟨y', hy'⟩ := exists_app_eq_of_π₀_mk_eq q (k.app _ y) _
    (Eq.trans (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hk _) y)) hy)
  -- the comparison of the space with the fibre product of the two fibrations
  have hf : (G ≫ a ≫ f) ≫ 𝟙 Z = j ≫ p ≫ f := by rw [Category.comp_id, reassoc_of% hj]
  have hg : (G ≫ a ≫ f) ≫ 𝟙 Z = k ≫ q ≫ g := by rw [Category.comp_id, reassoc_of% hk, h.w]
  let L : A ⟶ hoPullback (p ≫ f) (q ≫ g) :=
    hoPullback.lift hG.w ≫ hoPullback.map j k (𝟙 Z) hf hg
  have hL : IsWeakEquivalence L := hG.isWeakEquivalence_lift.comp
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_hoPullback_lift_id _) (isWeakEquivalence_hoPullback_lift_id _)
      (isWeakEquivalence_id Z) hf hg)
  have hxe : SSet.yonedaEquiv.symm x' ≫ p = SSet.yonedaEquiv.symm z ≫ a := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hx']
  have hye : SSet.yonedaEquiv.symm y' ≫ q = SSet.yonedaEquiv.symm z ≫ b := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hy']
  have hw : SSet.yonedaEquiv.symm x' ≫ p ≫ f = SSet.yonedaEquiv.symm y' ≫ q ≫ g := by
    rw [reassoc_of% hxe, reassoc_of% hye, h.w]
  let N : hoPullback (p ≫ f) (q ≫ g) ⟶ hoPullback f g :=
    hoPullback.map p q (𝟙 Z) (Category.comp_id _) (Category.comp_id _)
  obtain ⟨c, hc⟩ := hL.bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift hw)))
  induction c using SSet.π₀.rec with | _ c =>
  refine ⟨c, h.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_⟩
  have hLN : L ≫ N = G ≫ hoPullback.lift h.w := by
    rw [Category.assoc, hoPullback.map_comp, hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (by rw [Category.id_comp, hj])
      (by rw [Category.id_comp, hk])
  have hzN : hoPullback.lift hw ≫ N = SSet.yonedaEquiv.symm z ≫ hoPullback.lift h.w := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hxe hye
  have hNw : N.app _ (SSet.yonedaEquiv (hoPullback.lift hw)) =
      (hoPullback.lift h.w).app _ z := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hzN).trans ?_)
    exact (congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_comp _ _)).trans
      (Equiv.apply_symm_apply _ _)
  have e₁ : (L ≫ N).app (op ⦋0⦌) c = (hoPullback.lift h.w).app _ (G.app _ c) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hLN (op ⦋0⦌)) c
  have e₂ : SSet.π₀.mk ((L ≫ N).app (op ⦋0⦌) c) =
      SSet.π₀.mk ((hoPullback.lift h.w).app (op ⦋0⦌) z) :=
    (congrArg (SSet.mapπ₀ N) hc).trans (congrArg SSet.π₀.mk hNw)
  exact (congrArg SSet.π₀.mk e₁).symm.trans e₂

end Kan

variable {K W X Y Z A : SSet.{u}} [SSet.Quasicategory W] [SSet.Quasicategory X]
  [SSet.Quasicategory Y] [SSet.Quasicategory Z]

omit [SSet.Quasicategory X] in
/-- The value at a vertex of a map seen as a vertex of maps. -/
theorem evalAt_app_vertex (v : K _⦋0⦌) (z : ((ihom K).obj X) _⦋0⦌) :
    (evalAt v X).app _ z = ((InfinityCat.homVertexEquiv K X).symm z).app _ v := by
  obtain ⟨φ, rfl⟩ := (InfinityCat.homVertexEquiv K X).surjective z
  rw [Equiv.symm_apply_apply]
  have hφ : InfinityCat.homVertexEquiv K X φ = SSet.yonedaEquiv
      (MonoidalClosed.curry (CartesianMonoidalCategory.fst K Δ[0] ≫ φ)) := by
    apply Functor.functorHom_ext
    intro Y f
    rfl
  rw [hφ, ← SSet.yonedaEquiv_comp, evalAt,
    InfinityCat.comp_lift_const_uncurry v
      (MonoidalClosed.curry (CartesianMonoidalCategory.fst K Δ[0] ≫ φ)) (𝟙 _) _ (𝟙 X) (by simp),
    MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp,
    Category.comp_id, SSet.yonedaEquiv_const]

/-- Chains in one component have equivalent values. -/
theorem coreClass_eq_of_π₀_mk_eq (v : K _⦋0⦌)
    {z z' : (SSet.core ((ihom K).obj X) : SSet.{u}) _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk z') :
    coreClass ((evalAt v X).app _ z.1) = coreClass ((evalAt v X).app _ z'.1) :=
  congrArg (SSet.mapπ₀ (SSet.coreMap (evalAt v X))) h

/-- A chain lies in the component of one in a full part as soon as each of its values is
equivalent to a vertex of the part. -/
theorem exists_fullPart_chain (P : X _⦋0⦌ → Prop)
    (z : (SSet.core ((ihom K).obj X) : SSet.{u}) _⦋0⦌)
    (h : ∀ v : K _⦋0⦌, ∃ a, P a ∧ coreClass a = coreClass ((evalAt v X).app _ z.1)) :
    ∃ z' : (SSet.core ((ihom K).obj (X.fullSubcomplex_o P : SSet.{u})) : SSet.{u}) _⦋0⦌,
      SSet.π₀.mk ((SSet.coreMap ((ihom K).map (X.fullSubcomplex_o P).ι)).app _ z') =
        SSet.π₀.mk z := by
  let Q : X _⦋0⦌ → Prop := fun x => ∃ a, P a ∧ coreClass a = coreClass x
  have := SSet.quasicategory_fullSubcomplex (X := X) P
  have := SSet.quasicategory_fullSubcomplex (X := X) Q
  have hPQ : ∀ a, P a → Q ((𝟙 X : X ⟶ X).app _ a) := fun a ha => ⟨a, ha, rfl⟩
  have hcat := SSet.isCategoricalEquivalence_fullPartMap
    (SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ (𝟙 X))) hPQ
    fun x ⟨a, ha, h⟩ => by
      obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq (X := (SSet.core X : SSet.{u})) h
      refine ⟨a, e.map (SSet.core X).ι, ha, ?_⟩
      have he := e.edge.2 (𝟙 _)
      rw [op_id, X.map_id_apply] at he
      exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' e.edge.1) rfl he
  let φ : K ⟶ (X.fullSubcomplex_o Q : SSet.{u}) := SSet.Subcomplex.lift
    ((InfinityCat.homVertexEquiv K X).symm z.1) (by
      rintro m _ ⟨x, rfl⟩ i
      obtain ⟨a, ha, e⟩ := h (K.map (SimplexCategory.const ⦋0⦌ m.unop i).op x)
      refine ⟨a, ha, e.trans (congrArg coreClass ?_)⟩
      exact (evalAt_app_vertex _ _).trans
        (NatTrans.naturality_apply ((InfinityCat.homVertexEquiv K X).symm z.1) _ x))
  let zQ : (SSet.core ((ihom K).obj (X.fullSubcomplex_o Q : SSet.{u})) : SSet.{u}) _⦋0⦌ :=
    ⟨InfinityCat.homVertexEquiv K _ φ, Canon.vertex_mem_core _⟩
  have hzQ : (SSet.coreMap ((ihom K).map (X.fullSubcomplex_o Q).ι)).app _ zQ = z := by
    refine Subtype.ext ((InfinityCat.homVertexEquiv K X).symm.injective ?_)
    refine (InfinityCat.homVertexEquiv_symm_ihom_map _ _).trans ?_
    refine (congrArg (· ≫ _) ((InfinityCat.homVertexEquiv K _).symm_apply_apply φ)).trans ?_
    exact SSet.Subcomplex.lift_ι _ _
  obtain ⟨d, hd⟩ := ((isWeakEquivalence_iff _).1
    (SSet.isWeakEquivalence_coreMap (K := K) hcat)).bijective_mapπ₀.2 (SSet.π₀.mk zQ)
  induction d using SSet.π₀.rec with | _ d =>
  refine ⟨d, ?_⟩
  have e : SSet.coreMap ((ihom K).map (X.fullSubcomplex_o P).ι) =
      SSet.coreMap ((ihom K).map (SSet.fullPartMap (𝟙 X) hPQ)) ≫
        SSet.coreMap ((ihom K).map (X.fullSubcomplex_o Q).ι) := by
    rw [← SSet.coreMap_comp, ← (ihom K).map_comp]
    rfl
  rw [← SSet.mapπ₀_mk, e, SSet.mapπ₀_comp_apply, hd, SSet.mapπ₀_mk, hzQ]

end HigherCat.Bridge
