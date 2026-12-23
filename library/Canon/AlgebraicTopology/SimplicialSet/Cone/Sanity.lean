import Canon.AlgebraicTopology.SimplicialSet.Cone
import Mathlib.SetTheory.Cardinal.Finite

open CategoryTheory Limits Opposite Simplicial MonoidalCategory TypeCat

namespace SSet.ConeSanity

open AugmentedSimplexCategory MonoidalCategory.ExternalProduct

/-- Presheaves with subsingleton values, inhabited at the same objects, are isomorphic. -/
noncomputable def isoOfSubsingleton {C : Type*} [Category C] {F G : C ⥤ Type}
    (hF : ∀ c, Subsingleton (F.obj c)) (hG : ∀ c, Subsingleton (G.obj c))
    (h : ∀ c, Nonempty (F.obj c) ↔ Nonempty (G.obj c)) : F ≅ G :=
  NatIso.ofComponents (fun c ↦ Equiv.toIso
    { toFun := fun x ↦ Classical.choice ((h c).1 ⟨x⟩)
      invFun := fun y ↦ Classical.choice ((h c).2 ⟨y⟩)
      left_inv := fun _ ↦ (hF c).elim _ _
      right_inv := fun _ ↦ (hG c).elim _ _ })
    (fun _ ↦ by ext; exact (hG _).elim _ _)

/-- The join of augmented representables is representable at the ordinal sum. -/
theorem presheafJoin_yoneda (a b : AugmentedSimplexCategory) :
    Nonempty (Augmented.presheafJoin.{0}.obj (yoneda.obj a, yoneda.obj b) ≅
      yoneda.obj (a ⊗ b)) := by
  let L := tensor AugmentedSimplexCategoryᵒᵖ
  let F := (externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ
    Type).obj (yoneda.obj a, yoneda.obj b)
  let eF : F ≅ coyoneda.obj (op (op a, op b)) :=
    NatIso.ofComponents (fun c ↦ Equiv.toIso (Equiv.prodCongr
      (opEquiv (op a) c.1).symm (opEquiv (op b) c.2).symm)) (fun _ ↦ rfl)
  let e : ((evaluation AugmentedSimplexCategoryᵒᵖ Type).obj (op (a ⊗ b))).CorepresentableBy
      (L.lan.obj F) :=
    { homEquiv := ((L.lan.obj F).homEquivOfIsLeftKanExtension (L.lanUnit.app F) _).trans
        ((eF.homCongr (Iso.refl _)).trans coyonedaEquiv)
      homEquiv_comp _ _ := rfl }
  let e' : ((evaluation AugmentedSimplexCategoryᵒᵖ Type).obj (op (a ⊗ b))).CorepresentableBy
      (yoneda.obj (a ⊗ b)) :=
    { homEquiv {G} := CategoryTheory.yonedaEquiv (X := a ⊗ b) (F := G)
      homEquiv_comp _ _ := rfl }
  exact ⟨e.uniqueUpToIso e'⟩

/-- The trivial augmentation, read as a presheaf on `Δ₊`. -/
noncomputable abbrev aug (K : SSet.{0}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation Type).obj K)

/-- The chosen terminal type has at most one element. -/
lemma terminal_subsingleton : Subsingleton (⊤_ Type) :=
  ⟨fun _ _ ↦ Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)⟩

/-- `Δ⁰` trivially augmented is the augmented representable at `⦋0⦌`. -/
noncomputable def augStdSimplexZero : aug Δ[0] ≅ yoneda.obj (WithInitial.of ⦋0⦌) :=
  isoOfSubsingleton
    (by rintro ⟨_ | _⟩
        · change Subsingleton (ULift (_ ⟶ ⦋0⦌)); infer_instance
        · exact terminal_subsingleton)
    (by rintro ⟨_ | _⟩
        · change Subsingleton (_ ⟶ ⦋0⦌); infer_instance
        · change Subsingleton PUnit; infer_instance)
    (by rintro ⟨_ | _⟩
        · exact ⟨fun _ ↦ ⟨SimplexCategory.const _ _ 0⟩,
            fun _ ↦ ⟨ULift.up (SimplexCategory.const _ _ 0)⟩⟩
        · exact ⟨fun _ ↦ ⟨PUnit.unit⟩,
            fun _ ↦ ⟨Types.terminalIso.toEquiv.symm PUnit.unit⟩⟩)

/-- An empty simplicial set trivially augmented is the augmented representable at `⦋-1⦌`. -/
noncomputable def augEmpty (K : SSet.{0}) (hK : ∀ n, IsEmpty (K.obj n)) :
    aug K ≅ yoneda.obj WithInitial.star :=
  isoOfSubsingleton
    (by rintro ⟨_ | _⟩
        · exact ⟨fun x ↦ ((hK _).false x).elim⟩
        · exact terminal_subsingleton)
    (by rintro ⟨_ | _⟩
        · change Subsingleton PEmpty; infer_instance
        · change Subsingleton PUnit; infer_instance)
    (by rintro ⟨_ | _⟩
        · exact ⟨fun ⟨x⟩ ↦ ((hK _).false x).elim, fun ⟨x⟩ ↦ (x : PEmpty).elim⟩
        · exact ⟨fun _ ↦ ⟨PUnit.unit⟩,
            fun _ ↦ ⟨Types.terminalIso.toEquiv.symm PUnit.unit⟩⟩)

/-- Dropping the augmentation of the augmented representable at `⦋n⦌` gives `Δ[n]`. -/
noncomputable def dropYoneda (n : SimplexCategory) :
    inclusion.op ⋙ yoneda.obj (WithInitial.of n) ≅ stdSimplex.{0}.obj n :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.symm.toIso) (fun _ ↦ rfl)

/-- The join of two augmented representables, with the augmentation dropped. -/
noncomputable def dropJoin {K L : SSet.{0}} {a b : AugmentedSimplexCategory}
    (eK : aug K ≅ yoneda.obj a) (eL : aug L ≅ yoneda.obj b) :
    join.obj (K, L) ≅ inclusion.op ⋙ yoneda.obj (a ⊗ b) :=
  ((Functor.whiskeringLeft _ _ _).obj inclusion.op).mapIso
    (Augmented.presheafJoin.mapIso (Iso.prod eK eL) ≪≫ (presheafJoin_yoneda a b).some)

/-- `Δ⁰^⊳ ≅ Δ¹`: the cone on a point is an edge. Fails if the cone point is adjoined
without the cone edges (`K ⨿ Δ⁰`), or if the cone is taken on a wrong base.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem leftCone_stdSimplex_zero : Nonempty (leftCone Δ[0] ≅ (Δ[1] : SSet.{0})) :=
  ⟨dropJoin augStdSimplexZero augStdSimplexZero ≪≫ dropYoneda ⦋1⦌⟩

/-- `Δ⁰^⊲ ≅ Δ¹`: the cocone on a point is an edge. Fails if the cone point is adjoined
without the cone edges (`K ⨿ Δ⁰`).
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem rightCone_stdSimplex_zero : Nonempty (rightCone Δ[0] ≅ (Δ[1] : SSet.{0})) :=
  ⟨dropJoin augStdSimplexZero augStdSimplexZero ≪≫ dropYoneda ⦋1⦌⟩

/-- Degenerate case `∅^⊳ ≅ Δ⁰`: the cone on the empty simplicial set is the cone point alone.
Fails for a cylinder `K × Δ¹` or any construction that is empty on empty input.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem leftCone_empty (K : SSet.{0}) (hK : ∀ n, IsEmpty (K.obj n)) :
    Nonempty (leftCone K ≅ Δ[0]) :=
  ⟨dropJoin augStdSimplexZero (augEmpty K hK) ≪≫ dropYoneda ⦋0⦌⟩

/-- Degenerate case `∅^⊲ ≅ Δ⁰`. Fails for a cylinder `K × Δ¹`.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem rightCone_empty (K : SSet.{0}) (hK : ∀ n, IsEmpty (K.obj n)) :
    Nonempty (rightCone K ≅ Δ[0]) :=
  ⟨dropJoin (augEmpty K hK) augStdSimplexZero ≪≫ dropYoneda ⦋0⦌⟩

/-- Maps out of a simplicial set into a trivially augmented one ignore the augmentation. -/
noncomputable def dropHomEquiv (A : SimplicialObject.Augmented Type) (Z : SSet.{0}) :
    (SimplicialObject.Augmented.drop.obj A ⟶ Z) ≃
      (A ⟶ (SimplicialObject.trivAugmentation Type).obj Z) where
  toFun g :=
    { left := g
      right := terminal.from A.right
      w := by ext; exact terminal_subsingleton.elim _ _ }
  invFun f := f.left
  left_inv _ := rfl
  right_inv _ := Comma.hom_ext _ _ rfl (terminal.hom_ext _ _)

variable {D : Type} [Category D] [MonoidalCategory D]

/-- Yoneda in the left factor of an external product. -/
def leftYonedaEquiv (A : D) (Y W : D ⥤ Type) :
    ((externalProductBifunctor D D Type).obj (coyoneda.obj (op A), Y) ⟶ tensor D ⋙ W) ≃
      (Y ⟶ tensorLeft A ⋙ W) where
  toFun α :=
    { app m := ↾fun y ↦ α.app (A, m) (𝟙 A, y)
      naturality m m' g := by
        ext y
        have h := (NatTrans.naturality_apply α ((𝟙 A, g) : (A, m) ⟶ (A, m'))) (𝟙 A, y)
        simp only [Functor.comp_obj, tensor_obj, externalProductBifunctor_obj_obj,
          Functor.flip_obj_obj, yoneda_obj_obj, externalProductBifunctor_obj_map,
          Functor.flip_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app, id_whiskerRight,
          Category.id_comp, Functor.comp_map, tensor_map, MonoidalCategory.id_tensorHom,
          curriedTensor_obj_obj, Fun.toFun_apply, comp_apply, hom_ofHom, Fun.coe_mk,
          curriedTensor_obj_map] at h ⊢
        exact h }
  invFun β :=
    { app c := ↾fun (p : (A ⟶ c.1) × Y.obj c.2) ↦ W.map (p.1 ▷ c.2) (β.app c.2 p.2)
      naturality c c' f := by
        ext p
        have e : A ◁ f.2 ≫ (p.1 ≫ f.1) ▷ c'.2 = p.1 ▷ c.2 ≫ (f.1 ⊗ₘ f.2) := by
          simp only [Functor.flip_obj_obj, yoneda_obj_obj, comp_whiskerRight,
            whisker_exchange_assoc, whisker_exchange, tensorHom_def]
        change W.map ((p.1 ≫ f.1) ▷ c'.2) (β.app c'.2 (Y.map f.2 p.2)) =
          W.map (f.1 ⊗ₘ f.2) (W.map (p.1 ▷ c.2) (β.app c.2 p.2))
        rw [NatTrans.naturality_apply]
        simp only [Functor.comp_map]
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        exact congrArg (fun g ↦ W.map g (β.app c.2 p.2)) e }
  left_inv α := by
    ext c p
    have h := (NatTrans.naturality_apply α ((p.1, 𝟙 c.2) : (A, c.2) ⟶ c)) (𝟙 A, p.2)
    simp only [Functor.comp_obj, tensor_obj, externalProductBifunctor_obj_obj, Functor.flip_obj_obj,
      yoneda_obj_obj, externalProductBifunctor_obj_map, Functor.flip_obj_map, yoneda_map_app,
      CategoryTheory.Functor.map_id, whiskerLeft_id, Category.comp_id, Functor.comp_map, tensor_map,
      MonoidalCategory.tensorHom_id, curriedTensor_obj_obj, hom_ofHom, Fun.coe_mk,
      Fun.toFun_apply] at h ⊢
    exact h.symm.trans (congrArg _ (Prod.ext (Category.id_comp p.1) rfl))
  right_inv β := by
    ext
    simp only [Functor.comp_obj, curriedTensor_obj_obj, externalProductBifunctor_obj_obj,
      Functor.flip_obj_obj, yoneda_obj_obj, tensor_obj, hom_ofHom, Fun.coe_mk, id_whiskerRight,
      CategoryTheory.Functor.map_id, id_apply, ofHom_eq, Fun.toFun_apply]

/-- Yoneda in the right factor of an external product. -/
def rightYonedaEquiv (A : D) (X W : D ⥤ Type) :
    ((externalProductBifunctor D D Type).obj (X, coyoneda.obj (op A)) ⟶ tensor D ⋙ W) ≃
      (X ⟶ tensorRight A ⋙ W) where
  toFun α :=
    { app m := ↾fun x ↦ α.app (m, A) (x, 𝟙 A)
      naturality m m' g := by
        ext x
        have h := (NatTrans.naturality_apply α ((g, 𝟙 A) : (m, A) ⟶ (m', A))) (x, 𝟙 A)
        simp only [Functor.comp_obj, tensor_obj, externalProductBifunctor_obj_obj,
          Functor.flip_obj_obj, yoneda_obj_obj, externalProductBifunctor_obj_map,
          Functor.flip_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app, whiskerLeft_id,
          Category.comp_id, Functor.comp_map, tensor_map, MonoidalCategory.tensorHom_id,
          curriedTensor_obj_obj, Fun.toFun_apply, comp_apply, hom_ofHom, Fun.coe_mk,
          curriedTensor_map_app] at h ⊢
        exact h }
  invFun β :=
    { app c := ↾fun (p : X.obj c.1 × (A ⟶ c.2)) ↦ W.map (c.1 ◁ p.2) (β.app c.1 p.1)
      naturality c c' f := by
        ext p
        have e : f.1 ▷ A ≫ c'.1 ◁ (p.2 ≫ f.2) = c.1 ◁ p.2 ≫ (f.1 ⊗ₘ f.2) := by
          simp only [Functor.flip_obj_obj, yoneda_obj_obj, whiskerLeft_comp, tensorHom_def,
            whisker_exchange_assoc]
        change W.map (c'.1 ◁ (p.2 ≫ f.2)) (β.app c'.1 (X.map f.1 p.1)) =
          W.map (f.1 ⊗ₘ f.2) (W.map (c.1 ◁ p.2) (β.app c.1 p.1))
        rw [NatTrans.naturality_apply]
        simp only [Functor.comp_map]
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        exact congrArg (fun g ↦ W.map g (β.app c.1 p.1)) e }
  left_inv α := by
    ext c p
    have h := (NatTrans.naturality_apply α ((𝟙 c.1, p.2) : (c.1, A) ⟶ c)) (p.1, 𝟙 A)
    simp only [Functor.comp_obj, tensor_obj, externalProductBifunctor_obj_obj, Functor.flip_obj_obj,
      yoneda_obj_obj, externalProductBifunctor_obj_map, CategoryTheory.Functor.map_id,
      id_whiskerRight, Functor.flip_obj_map, yoneda_map_app, Category.id_comp, Functor.comp_map,
      tensor_map, MonoidalCategory.id_tensorHom, curriedTensor_obj_obj, hom_ofHom, Fun.coe_mk,
      Fun.toFun_apply] at h ⊢
    exact h.symm.trans (congrArg _ (Prod.ext rfl (Category.id_comp p.2)))
  right_inv β := by
    ext
    simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      externalProductBifunctor_obj_obj, yoneda_obj_obj, tensor_obj, hom_ofHom, Fun.coe_mk,
      whiskerLeft_id, CategoryTheory.Functor.map_id, id_apply, ofHom_eq, Fun.toFun_apply]

/-- `Δ⁰` trivially augmented, as a corepresentable functor on `Δ₊ᵒᵖ`. -/
noncomputable def augStdSimplexZero' :
    aug Δ[0] ≅ coyoneda.obj (op (op (WithInitial.of ⦋0⦌))) :=
  augStdSimplexZero ≪≫
    NatIso.ofComponents (fun c ↦ (opEquiv (op (WithInitial.of ⦋0⦌)) c).symm.toIso) (fun _ ↦ rfl)

/-- The join with the augmentation dropped, as maps out of the external product. -/
noncomputable def joinHomEquiv (K L Z : SSet.{0}) :
    (join.obj (K, L) ⟶ Z) ≃ ((externalProductBifunctor _ _ Type).obj (aug K, aug L) ⟶
      tensor AugmentedSimplexCategoryᵒᵖ ⋙ aug Z) :=
  (dropHomEquiv _ Z).trans <|
    (equivAugmentedSimplicialObject.toAdjunction.homEquiv _ _).trans <|
      Functor.homEquivOfIsLeftKanExtension _ ((tensor _).lanUnit.app _) _

/-- Characterisation of `K^⊳ = Δ⁰ ⋆ K` (cone point first, initial): maps `K^⊳ → Z` are maps
from `K` (trivially augmented) to the décalage `m ↦ Z_{⦋0⦌ ⊕ m}` that strips the FIRST vertex.
Fails for the opposite orientation `K ⋆ Δ⁰`, whose maps out strip the last vertex.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem leftCone_homEquiv (K Z : SSet.{0}) :
    Nonempty ((leftCone K ⟶ Z) ≃
      (aug K ⟶ tensorLeft (op (WithInitial.of ⦋0⦌)) ⋙ aug Z)) :=
  ⟨(joinHomEquiv Δ[0] K Z).trans <| (((externalProductBifunctor _ _ Type).mapIso
    (Iso.prod augStdSimplexZero' (Iso.refl _))).homCongr (Iso.refl _)).trans
      (leftYonedaEquiv _ _ _)⟩

/-- Characterisation of `K^⊲ = K ⋆ Δ⁰` (cone point last, final): maps `K^⊲ → Z` are maps from
`K` to the décalage `m ↦ Z_{m ⊕ ⦋0⦌}` that strips the LAST vertex. Fails for `Δ⁰ ⋆ K`.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem rightCone_homEquiv (K Z : SSet.{0}) :
    Nonempty ((rightCone K ⟶ Z) ≃
      (aug K ⟶ tensorRight (op (WithInitial.of ⦋0⦌)) ⋙ aug Z)) :=
  ⟨(joinHomEquiv K Δ[0] Z).trans <| (((externalProductBifunctor _ _ Type).mapIso
    (Iso.prod (Iso.refl _) augStdSimplexZero')).homCongr (Iso.refl _)).trans
      (rightYonedaEquiv _ _ _)⟩

/-- The face of a join simplex `(x, y)` opposite the right part lies in the left factor. -/
lemma presheafJoin_map_inl (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type)
    (a b : AugmentedSimplexCategory) (x : X.obj (op a)) (y : Y.obj (op b)) :
    (Augmented.presheafJoin.obj (X, Y)).map (inl a b).op
      (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y))).app (op a, op b)
        ((x, y) : X.obj (op a) × Y.obj (op b))) =
    (Augmented.presheafJoinInl X Y (Y.map (WithInitial.starInitial.to b).op y)).app (op a) x := by
  have h := NatTrans.naturality_apply
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y)))
    ((𝟙 (op a), (WithInitial.starInitial.to b).op) : (op a, op b) ⟶ (op a, 𝟙_ _))
    ((x, y) : X.obj (op a) × Y.obj (op b))
  dsimp [Augmented.presheafJoinInl] at h ⊢
  simp only [CategoryTheory.Functor.map_id] at h
  erw [h, ← CategoryTheory.Functor.map_comp_apply]
  rfl

/-- The face of a join simplex `(x, y)` opposite the left part lies in the right factor. -/
lemma presheafJoin_map_inr (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type)
    (a b : AugmentedSimplexCategory) (x : X.obj (op a)) (y : Y.obj (op b)) :
    (Augmented.presheafJoin.obj (X, Y)).map (inr a b).op
      (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y))).app (op a, op b)
        ((x, y) : X.obj (op a) × Y.obj (op b))) =
    (Augmented.presheafJoinInr X Y (X.map (WithInitial.starInitial.to a).op x)).app (op b) y := by
  have h := NatTrans.naturality_apply
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y)))
    (((WithInitial.starInitial.to a).op, 𝟙 (op b)) : (op a, op b) ⟶ (𝟙_ _, op b))
    ((x, y) : X.obj (op a) × Y.obj (op b))
  dsimp [Augmented.presheafJoinInr] at h ⊢
  simp only [CategoryTheory.Functor.map_id] at h
  erw [h, ← CategoryTheory.Functor.map_comp_apply]
  rfl

/-- `d¹ : Δ⁰ → Δ¹` is the left summand inclusion of `⦋0⦌ ⊕ ⦋0⦌`. -/
lemma δ_one_eq_inl : inclusion.map (SimplexCategory.δ (1 : Fin 2)) =
    inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
  change WithInitial.down _ = inl' ⦋0⦌ ⦋0⦌
  ext i : 3
  fin_cases i
  rw [inl'_eval]
  rfl

/-- `d⁰ : Δ⁰ → Δ¹` is the right summand inclusion of `⦋0⦌ ⊕ ⦋0⦌`. -/
lemma δ_zero_eq_inr : inclusion.map (SimplexCategory.δ (0 : Fin 2)) =
    inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
  change WithInitial.down _ = inr' ⦋0⦌ ⦋0⦌
  ext i : 3
  fin_cases i
  rw [inr'_eval]
  rfl

/-- The cone point `−∞` of `K^⊳` is the source of an edge to every vertex of the base `K`.
Fails if the cone point is put last (then `−∞` is the target of those edges), or if the cone
point and the base are not joined by edges.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem leftCone_edge_from_point (K : SSet.{0}) (v : K _⦋0⦌) :
    ∃ σ : (leftCone K) _⦋1⦌, (leftCone K).δ 1 σ = yonedaEquiv (leftConePoint.app K) ∧
      (leftCone K).δ 0 σ = (leftConeIncl.app K).app _ v := by
  refine ⟨((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj
    (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf K))).app
      (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌))
      ((yonedaEquiv (𝟙 _), v) : Δ[0] _⦋0⦌ × K _⦋0⦌), ?_, ?_⟩
  · change (Augmented.presheafJoin.obj (trivAugmentationPresheaf Δ[0],
      trivAugmentationPresheaf K)).map (inclusion.map (SimplexCategory.δ 1)).op _ = _
    rw [δ_one_eq_inl]
    refine (presheafJoin_map_inl (trivAugmentationPresheaf Δ[0]) (trivAugmentationPresheaf K)
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) (yonedaEquiv (𝟙 Δ[0])) v).trans ?_
    exact congrArg (fun p ↦ (Augmented.presheafJoinInl (trivAugmentationPresheaf Δ[0]) _ p).app
      (op (WithInitial.of ⦋0⦌)) (yonedaEquiv (𝟙 Δ[0]))) (Subsingleton.elim _ _)
  · change (Augmented.presheafJoin.obj (trivAugmentationPresheaf Δ[0],
      trivAugmentationPresheaf K)).map (inclusion.map (SimplexCategory.δ 0)).op _ = _
    rw [δ_zero_eq_inr]
    refine (presheafJoin_map_inr (trivAugmentationPresheaf Δ[0]) (trivAugmentationPresheaf K)
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) (yonedaEquiv (𝟙 Δ[0])) v).trans ?_
    exact congrArg (fun p ↦ (Augmented.presheafJoinInr _ (trivAugmentationPresheaf K) p).app
      (op (WithInitial.of ⦋0⦌)) v) (Subsingleton.elim _ _)

/-- The cone point `∞` of `K^⊲` is the target of an edge from every vertex of the base `K`.
Fails if the cone point is put first, or if the cone point and the base are not joined by edges.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem rightCone_edge_to_point (K : SSet.{0}) (v : K _⦋0⦌) :
    ∃ σ : (rightCone K) _⦋1⦌, (rightCone K).δ 1 σ = (rightConeIncl.app K).app _ v ∧
      (rightCone K).δ 0 σ = yonedaEquiv (rightConePoint.app K) := by
  refine ⟨((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj
    (trivAugmentationPresheaf K, trivAugmentationPresheaf Δ[0]))).app
      (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌))
      ((v, yonedaEquiv (𝟙 _)) : K _⦋0⦌ × Δ[0] _⦋0⦌), ?_, ?_⟩
  · change (Augmented.presheafJoin.obj (trivAugmentationPresheaf K,
      trivAugmentationPresheaf Δ[0])).map (inclusion.map (SimplexCategory.δ 1)).op _ = _
    rw [δ_one_eq_inl]
    refine (presheafJoin_map_inl (trivAugmentationPresheaf K) (trivAugmentationPresheaf Δ[0])
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) v (yonedaEquiv (𝟙 Δ[0]))).trans ?_
    exact congrArg (fun p ↦ (Augmented.presheafJoinInl (trivAugmentationPresheaf K)
      (trivAugmentationPresheaf Δ[0]) p).app (op (WithInitial.of ⦋0⦌)) v)
      (Subsingleton.elim _ _)
  · change (Augmented.presheafJoin.obj (trivAugmentationPresheaf K,
      trivAugmentationPresheaf Δ[0])).map (inclusion.map (SimplexCategory.δ 0)).op _ = _
    rw [δ_zero_eq_inr]
    refine (presheafJoin_map_inr (trivAugmentationPresheaf K) (trivAugmentationPresheaf Δ[0])
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) v (yonedaEquiv (𝟙 Δ[0]))).trans ?_
    exact congrArg (fun p ↦ (Augmented.presheafJoinInr (trivAugmentationPresheaf K)
      (trivAugmentationPresheaf Δ[0]) p).app (op (WithInitial.of ⦋0⦌)) (yonedaEquiv (𝟙 Δ[0])))
      (Subsingleton.elim _ _)

/-- The map to the terminal object `⦋0⦌` of `Δ₊`. -/
def toPt : (a : AugmentedSimplexCategory) → (a ⟶ WithInitial.of ⦋0⦌)
  | .of p => (SimplexCategory.const p ⦋0⦌ 0 : p ⟶ ⦋0⦌)
  | .star => WithInitial.starInitial.to _

/-- Maps to `⦋0⦌` are unique. -/
lemma toPt_unique {a : AugmentedSimplexCategory} (f g : a ⟶ WithInitial.of ⦋0⦌) : f = g := by
  cases a with
  | of p => exact Subsingleton.elim (α := p ⟶ ⦋0⦌) f g
  | star => rfl

/-- `inr` out of the unit `⦋-1⦌` is the unitor. -/
lemma inr_star (b : AugmentedSimplexCategory) : inr WithInitial.star b = (λ_ b).inv := by
  rw [inr, show WithInitial.starInitial.to WithInitial.star = 𝟙 _ from rfl, id_whiskerRight]
  exact Category.comp_id _

/-- `inr'` is a monomorphism. -/
lemma inr'_cancel {n p q : SimplexCategory} (g g' : n ⟶ q) (h : g ≫ inr' p q = g' ≫ inr' p q) :
    g = g' := by
  ext i : 3
  have := congrArg (fun m : n ⟶ _ ↦ (m.toOrderHom i : ℕ)) h
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    inr'_eval, Fin.val_cast, Fin.val_natAdd] at this
  omega

/-- `inr` is injective on maps from a nonempty ordinal. -/
lemma inr_cancel {n : SimplexCategory} {a b : AugmentedSimplexCategory}
    (g g' : WithInitial.of n ⟶ b) (h : g ≫ inr a b = g' ≫ inr a b) : g = g' := by
  cases a with
  | star => rwa [inr_star, cancel_mono] at h
  | of p =>
    cases b with
    | star => exact (g : PEmpty).elim
    | of q =>
      exact inr'_cancel g g' h

/-- A map into `p ⊕ q` missing the first summand factors through `inr'`. -/
lemma exists_comp_inr' {n p q : SimplexCategory} (h : n ⟶ tensorObjOf p q)
    (hv : ∀ i, p.len + 1 ≤ (h.toOrderHom i : ℕ)) : ∃ g : n ⟶ q, g ≫ inr' p q = h := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (n.len + 1) →o Fin (q.len + 1),
      ∀ i, (f i : ℕ) = (h.toOrderHom i : ℕ) - (p.len + 1) := by
    refine ⟨⟨fun i ↦ ⟨(h.toOrderHom i : ℕ) - (p.len + 1), ?_⟩, fun i j hij ↦ ?_⟩, fun _ ↦ rfl⟩
    · have := (h.toOrderHom i).isLt
      simp only [SimplexCategory.len_mk] at this
      omega
    · have := h.toOrderHom.monotone hij
      simp only [Fin.le_def] at this ⊢
      omega
  refine ⟨SimplexCategory.mkHom f, ?_⟩
  ext i : 3
  rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inr'_eval,
    Fin.ext_iff]
  simp only [SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk, Fin.val_cast,
    Fin.val_natAdd]
  have := hv i
  have := hf i
  omega

/-- A map whose collapse to `⦋0⦌ ⊕ ⦋0⦌` is the last vertex misses the first summand. -/
lemma le_of_comp_tensorHomOf {n p q : SimplexCategory} (h : n ⟶ tensorObjOf p q) (w : n ⟶ ⦋0⦌)
    (hw : h ≫ tensorHomOf (SimplexCategory.const p ⦋0⦌ 0) (SimplexCategory.const q ⦋0⦌ 0) =
      w ≫ inr' ⦋0⦌ ⦋0⦌) (i : Fin (n.len + 1)) : p.len + 1 ≤ (h.toOrderHom i : ℕ) := by
  have := congrArg (fun m : n ⟶ _ ↦ (m.toOrderHom i : ℕ)) hw
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    inr'_eval, Fin.val_cast, Fin.val_natAdd] at this
  by_contra hlt
  dsimp [tensorHomOf] at this
  simp only [OrderHom.id_comp, SimplexCategory.eqToHom_toOrderHom, OrderHom.comp_coe,
    OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding, Function.comp_apply,
    Fin.castOrderIso_apply, Fin.val_eq_zero, add_zero] at this
  have hx : ∀ e, Fin.cast e (h.toOrderHom i) =
      Fin.castAdd (q.len + 1) (⟨h.toOrderHom i, by omega⟩ : Fin (p.len + 1)) :=
        fun _ ↦ Fin.ext rfl
  rw [hx] at this
  erw [OrderHom.coe_mk, Fin.addCases_left] at this
  exact absurd this (by decide)

/-- A map into `p ⊕ ⦋-1⦌ = p` does not collapse onto the last vertex of `⦋0⦌ ⊕ ⦋0⦌`. -/
lemma not_comp_castAdd {n p : SimplexCategory} (h : n ⟶ p) (w : n ⟶ ⦋0⦌)
    (e : ⦋(⦋0⦌ : SimplexCategory).len + 1⦌ = ⦋0 + 0 + 1⦌)
    (hw : h ≫ (SimplexCategory.const p ⦋0⦌ 0 ≫
      (SimplexCategory.mkHom (Fin.castAddOrderEmb (0 + 1)).toOrderHom ≫ eqToHom e)) =
      w ≫ inr' ⦋0⦌ ⦋0⦌) : False := by
  have := congrArg (fun m : n ⟶ _ ↦ (m.toOrderHom 0 : ℕ)) hw
  simp only [Nat.add_zero, Nat.reduceAdd, Fin.isValue, SimplexCategory.mkHom, eqToHom_refl,
    Category.comp_id, SimplexCategory.const_comp, SimplexCategory.Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply, SimplexCategory.const_apply, inr'_eval, Nat.succ_eq_add_one,
    Fin.natAdd_eq_addNat, Fin.addNat_one, Fin.cast_eq_self, Fin.val_succ, Fin.val_eq_zero,
    zero_add] at this
  exact absurd this (by decide)

/-- A map into `a ⊕ b` whose collapse to `⦋0⦌ ⊕ ⦋0⦌` is the last vertex factors through
`inr`. -/
lemma exists_comp_inr {n : SimplexCategory} {a b : AugmentedSimplexCategory}
    (h : WithInitial.of n ⟶ a ⊗ b) (w : WithInitial.of n ⟶ WithInitial.of ⦋0⦌)
    (hw : h ≫ (toPt a ⊗ₘ toPt b) = w ≫ inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌)) :
    ∃ g, g ≫ inr a b = h := by
  cases a with
  | star =>
    refine ⟨h ≫ (λ_ b).hom, ?_⟩
    rw [inr_star]
    exact (Category.assoc _ _ _).trans ((congrArg _ (λ_ b).hom_inv_id).trans (Category.comp_id _))
  | of p =>
    cases b with
    | star => exact (not_comp_castAdd h w _ hw).elim
    | of q => exact exists_comp_inr' h (le_of_comp_tensorHomOf h w hw)

/-- A simplex of the join, as an object of the colimit diagram, lies in the right factor. -/
def InRight (n : SimplexCategory)
    (f : CostructuredArrow (tensor AugmentedSimplexCategoryᵒᵖ) (op (WithInitial.of n))) : Prop :=
  ∃ g : WithInitial.of n ⟶ f.left.2.unop, g ≫ inr f.left.1.unop f.left.2.unop = f.hom.unop

open scoped Classical in
/-- The cocone reading off the right-factor part of a simplex of the join. -/
noncomputable def rightPart (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type) (n : SimplexCategory) :
    Cocone (CostructuredArrow.proj (tensor AugmentedSimplexCategoryᵒᵖ) (op (WithInitial.of n)) ⋙
      (externalProductBifunctor _ _ Type).obj (X, Y)) where
  pt := Option (Y.obj (op (WithInitial.of n)))
  ι :=
    { app f := ↾fun (p : X.obj f.left.1 × Y.obj f.left.2) ↦
        if h : InRight n f then some (Y.map h.choose.op p.2) else none
      naturality f₁ f₂ φ := by
        ext p
        have hw : f₂.hom.unop ≫ (φ.left.1.unop ⊗ₘ φ.left.2.unop) = f₁.hom.unop :=
          congrArg Quiver.Hom.unop (CostructuredArrow.w φ)
        change (if h : InRight n f₂ then some (Y.map h.choose.op (Y.map φ.left.2 p.2)) else none) =
          (if h : InRight n f₁ then some (Y.map h.choose.op p.2) else none)
        by_cases h₂ : InRight n f₂
        · have h₁ : InRight n f₁ := ⟨h₂.choose ≫ φ.left.2.unop, by
            rw [Category.assoc, ← inr_comp_tensorHom φ.left.1.unop, ← Category.assoc,
              h₂.choose_spec, hw]⟩
          have e : h₁.choose = h₂.choose ≫ φ.left.2.unop := inr_cancel _ _ (by
            rw [h₁.choose_spec, Category.assoc, ← inr_comp_tensorHom φ.left.1.unop,
              ← Category.assoc, h₂.choose_spec, hw])
          rw [dif_pos h₂, dif_pos h₁, e, op_comp, Quiver.Hom.op_unop]
          erw [CategoryTheory.Functor.map_comp_apply]
        · have h₁ : ¬ InRight n f₁ := fun ⟨g, hg⟩ ↦ h₂ (exists_comp_inr f₂.hom.unop
            (g ≫ toPt _) (by
              rw [Category.assoc, ← inr_comp_tensorHom (toPt f₁.left.1.unop)
                (toPt f₁.left.2.unop), ← Category.assoc, hg, ← hw, Category.assoc,
                MonoidalCategory.tensorHom_comp_tensorHom,
                toPt_unique (φ.left.1.unop ≫ _) (toPt _),
                toPt_unique (φ.left.2.unop ≫ _) (toPt _)]))
          rw [dif_neg h₂, dif_neg h₁] }

/-- The right-factor part of a simplex of `X ⋆ Y`, read off through the colimit formula. -/
noncomputable def rightPartOf (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type) (n : SimplexCategory)
    (s : (Augmented.presheafJoin.obj (X, Y)).obj (op (WithInitial.of n))) :
    Option (Y.obj (op (WithInitial.of n))) :=
  colimit.desc _ (rightPart X Y n) ((Functor.leftKanExtensionObjIsoColimit (tensor _)
    ((externalProductBifunctor _ _ Type).obj (X, Y)) (op (WithInitial.of n))).hom s)

open scoped Classical in
/-- A simplex of the right factor is read off as itself. -/
lemma rightPartOf_inr (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type) (n : SimplexCategory)
    (x : X.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (y : Y.obj (op (WithInitial.of n))) :
    rightPartOf X Y n ((Augmented.presheafJoinInr X Y x).app _ y) = some y := by
  have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom
    (Functor.ι_leftKanExtensionObjIsoColimit_hom (tensor _)
      ((externalProductBifunctor _ _ Type).obj (X, Y)) (op (WithInitial.of n))
      (CostructuredArrow.mk (Y := ((𝟙_ _, op (WithInitial.of n))))
        (λ_ (op (WithInitial.of n))).hom)))
  dsimp at h
  unfold rightPartOf
  erw [h, colimit.ι_desc_apply]
  have hf : InRight n (CostructuredArrow.mk (Y := ((𝟙_ _, op (WithInitial.of n))))
      (λ_ (op (WithInitial.of n))).hom) :=
    ⟨𝟙 _, (Category.id_comp _).trans (inr_star (WithInitial.of n))⟩
  change (if h : InRight n (CostructuredArrow.mk (Y := ((𝟙_ _, op (WithInitial.of n))))
      (λ_ (op (WithInitial.of n))).hom) then some (Y.map h.choose.op y) else none) = some y
  rw [dif_pos hf, inr_cancel hf.choose (𝟙 _) (hf.choose_spec.trans
    ((Category.id_comp _).trans (inr_star (WithInitial.of n))).symm), op_id]
  erw [CategoryTheory.Functor.map_id_apply]

open scoped Classical in
/-- A simplex of the left factor has no right-factor part. -/
lemma rightPartOf_inl (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type) (n : SimplexCategory)
    (y : Y.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (x : X.obj (op (WithInitial.of n))) :
    rightPartOf X Y n ((Augmented.presheafJoinInl X Y y).app _ x) = none := by
  have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom
    (Functor.ι_leftKanExtensionObjIsoColimit_hom (tensor _)
      ((externalProductBifunctor _ _ Type).obj (X, Y)) (op (WithInitial.of n))
      (CostructuredArrow.mk (Y := ((op (WithInitial.of n), 𝟙_ _)))
        (ρ_ (op (WithInitial.of n))).hom)))
  dsimp at h
  unfold rightPartOf
  erw [h, colimit.ι_desc_apply]
  have hf : ¬ InRight n (CostructuredArrow.mk (Y := ((op (WithInitial.of n), 𝟙_ _)))
      (ρ_ (op (WithInitial.of n))).hom) := fun ⟨g, _⟩ ↦ (g : PEmpty).elim
  change (if h : InRight n (CostructuredArrow.mk (Y := ((op (WithInitial.of n), 𝟙_ _)))
      (ρ_ (op (WithInitial.of n))).hom) then some (Y.map h.choose.op y) else none) = none
  rw [dif_neg hf]

/-- The base inclusion `K ⟶ K^⊳` is a monomorphism, and no vertex of the base is the cone
point `−∞`. Proved through the colimit formula for the Kan extension, with a cocone that reads off
the part of a join simplex lying in the right factor. Fails if the base inclusion identifies
simplices, or if the cone point is taken to be a base vertex.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem leftConeIncl_mono (K : SSet.{0}) :
    Mono (leftConeIncl.app K) ∧
      ∀ v : K _⦋0⦌, (leftConeIncl.app K).app _ v ≠ yonedaEquiv (leftConePoint.app K) := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · have (m : SimplexCategoryᵒᵖ) : Mono ((leftConeIncl.app K).app m) :=
      (mono_iff_injective _).2 fun y y' hy ↦ by
        have := congrArg (rightPartOf _ _ m.unop) hy
        erw [rightPartOf_inr, rightPartOf_inr] at this
        exact Option.some_injective _ this
    exact NatTrans.mono_of_mono_app _
  · have := congrArg (rightPartOf _ _ ⦋0⦌) hv
    erw [rightPartOf_inr, rightPartOf_inl] at this
    exact Option.some_ne_none _ this

/-- Maps out of the trivially augmented discrete simplicial set on two points are pairs of
vertices with the same augmentation. -/
noncomputable def augConstHomEquiv (W : AugmentedSimplexCategoryᵒᵖ ⥤ Type) :
    (aug ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)) ⟶ W) ≃
      {p : W.obj (op (WithInitial.of ⦋0⦌)) × W.obj (op (WithInitial.of ⦋0⦌)) //
        W.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op p.1 =
          W.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op p.2} where
  toFun α := ⟨(α.app _ (0 : Fin 2), α.app _ (1 : Fin 2)), by
    have h (i : Fin 2) := NatTrans.naturality_apply α
      (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op
      (show (aug ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2))).obj
        (op (WithInitial.of ⦋0⦌)) from i)
    exact (h 0).symm.trans ((congrArg _ (terminal_subsingleton.elim _ _)).trans (h 1))⟩
  invFun p :=
    { app c := match c with
        | op (WithInitial.of n) => ↾fun (i : Fin 2) ↦ W.map (toPt (WithInitial.of n)).op
            (if i = 0 then p.1.1 else p.1.2)
        | op WithInitial.star => ↾fun _ ↦
            W.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op p.1.1
      naturality c c' f := by
        rcases c with ⟨c | c⟩ <;> rcases c' with ⟨c' | c'⟩
        · ext (i : Fin 2)
          change W.map (toPt _).op (if i = 0 then p.1.1 else p.1.2) =
            W.map f (W.map (toPt (WithInitial.of c)).op (if i = 0 then p.1.1 else p.1.2))
          have e : (toPt (WithInitial.of c)).op ≫ f = (toPt (WithInitial.of c')).op :=
            Quiver.Hom.unop_inj (toPt_unique _ _)
          rw [← Functor.map_comp_apply, e]
        · ext (i : Fin 2)
          change W.map _ p.1.1 =
            W.map f (W.map (toPt (WithInitial.of c)).op (if i = 0 then p.1.1 else p.1.2))
          have e : (toPt (WithInitial.of c)).op ≫ f =
              (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op :=
            Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)
          rw [← Functor.map_comp_apply, e]
          fin_cases i
          · rfl
          · exact p.2
        · exact (f.unop : PEmpty).elim
        · ext i
          have e : f = 𝟙 _ := Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)
          subst e
          exact (Functor.map_id_apply W _ _).symm }
  left_inv α := by
    ext c x
    rcases c with ⟨c | c⟩
    · change Fin 2 at x
      have h := NatTrans.naturality_apply α (toPt (WithInitial.of c)).op
        (show (aug ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2))).obj
          (op (WithInitial.of ⦋0⦌)) from x)
      refine Eq.trans ?_ h.symm
      fin_cases x <;> rfl
    · have h := NatTrans.naturality_apply α
        (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op
        (show (aug ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2))).obj
          (op (WithInitial.of ⦋0⦌)) from (0 : Fin 2))
      exact h.symm.trans (congrArg _ (terminal_subsingleton.elim _ _))
  right_inv p := by
    have e : (toPt (WithInitial.of ⦋0⦌)).op = 𝟙 _ := Quiver.Hom.unop_inj (toPt_unique _ _)
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
    · change W.map (toPt _).op _ = _
      rw [e]
      exact Functor.map_id_apply W _ _

/-- The poset `VPoset`: a bottom element and two incomparable elements above it. -/
abbrev VPoset := {x : Bool × Bool // x ≠ (true, true)}

/-- The edges of the nerve of `VPoset` are the pairs `a ≤ b`. -/
def nerveEdgeEquiv : ComposableArrows VPoset 1 ≃ {p : VPoset × VPoset // p.1 ≤ p.2} where
  toFun σ := ⟨(σ.obj 0, σ.obj 1), leOfHom (σ.map' 0 1)⟩
  invFun p := ComposableArrows.mk₁ (homOfLE p.2)
  left_inv σ := ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  right_inv p := rfl

/-- Pairs of edges of the nerve of `VPoset` with the same source: `3 * 3 + 1 + 1 = 11`. -/
lemma card_hom_decalage_left :
    Nat.card (aug ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)) ⟶
      tensorLeft (op (WithInitial.of ⦋0⦌)) ⋙ aug (nerve VPoset)) = 11 := by
  have hL : (tensorLeft (op (WithInitial.of ⦋0⦌)) ⋙ aug (nerve VPoset)).map
      (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op = (nerve VPoset).δ 1 := by
    change (aug (nerve VPoset)).map (inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌)).op = _
    rw [← δ_one_eq_inl]
    rfl
  rw [Nat.card_congr ((augConstHomEquiv _).trans
    (Equiv.subtypeEquiv (q := fun r ↦ r.1.1.1 = r.2.1.1)
      (nerveEdgeEquiv.prodCongr nerveEdgeEquiv) fun p ↦ ?_)),
    Nat.card_eq_fintype_card]
  · decide
  · rw [hL]
    exact ⟨fun h ↦ congrArg (fun x : ComposableArrows VPoset 0 ↦ x.obj 0) h,
      fun h ↦ ComposableArrows.ext₀ h⟩

/-- Pairs of edges of the nerve of `VPoset` with the same target: `1 + 2 * 2 + 2 * 2 = 9`. -/
lemma card_hom_decalage_right :
    Nat.card (aug ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)) ⟶
      tensorRight (op (WithInitial.of ⦋0⦌)) ⋙ aug (nerve VPoset)) = 9 := by
  have hR : (tensorRight (op (WithInitial.of ⦋0⦌)) ⋙ aug (nerve VPoset)).map
      (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op = (nerve VPoset).δ 0 := by
    change (aug (nerve VPoset)).map (inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌)).op = _
    rw [← δ_zero_eq_inr]
    rfl
  rw [Nat.card_congr ((augConstHomEquiv _).trans
    (Equiv.subtypeEquiv (q := fun r ↦ r.1.1.2 = r.2.1.2)
      (nerveEdgeEquiv.prodCongr nerveEdgeEquiv) fun p ↦ ?_)),
    Nat.card_eq_fintype_card]
  · decide
  · rw [hR]
    exact ⟨fun h ↦ congrArg (fun x : ComposableArrows VPoset 0 ↦ x.obj 0) h,
      fun h ↦ ComposableArrows.ext₀ h⟩

/-- Orientation check: for the discrete base `K` on two points, `K^⊳ = Δ⁰ ⋆ K` is the horn `Λ²₀`
(two edges out of the cone point) and `K^⊲ = K ⋆ Δ⁰` is `Λ²₂` (two edges into it), and the two
are not isomorphic: maps into the nerve of `VPoset` number `11` out of the first and `9` out of the
second. Fails whenever both cones get the same orientation: `leftCone K := K ⋆ Δ⁰` or
`rightCone K := Δ⁰ ⋆ K`, under which the two cones are equal.
Catalogue: ht-def-cocone-cone-on-a-simplicial-set. -/
theorem leftCone_not_iso_rightCone :
    IsEmpty (leftCone ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)) ≅
      rightCone ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2))) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨eL⟩ :=
    leftCone_homEquiv ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)) (nerve VPoset)
  obtain ⟨eR⟩ :=
    rightCone_homEquiv ((Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)) (nerve VPoset)
  have h := Nat.card_congr ((eL.symm.trans (e.homCongr (Iso.refl _))).trans eR)
  rw [card_hom_decalage_left, card_hom_decalage_right] at h
  exact absurd h (by decide)

end SSet.ConeSanity
