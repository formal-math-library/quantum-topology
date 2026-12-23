/-
Module functor structures on the adjoints of a module functor.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid

/-!
# Module functor structures on the adjoints of a module functor

Let a monoidal category `C` act on the left on categories `M` and `N`, and let `F ⊣ G` be an
adjunction between `M` and `N`.

* `Functor.leftLinearOfRightRigid`: over a category with right duals, a lax module functor is a
  module functor; `Functor.leftLinearOfLeftRigid`: over a category with left duals, an oplax
  module functor is a module functor.
* `Adjunction.rightAdjointLeftLinear`: if `F` is a module functor and `C` has right duals, then
  `G` is a module functor.
* `Adjunction.leftAdjointLeftLinear`: if `G` is a module functor and `C` has left duals, then
  `F` is a module functor.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

namespace Functor

section Lax

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalLeftAction C D] {D' : Type u₃} [Category.{v₃} D'] [MonoidalLeftAction C D']
  (G : D ⥤ D') [G.LaxLeftLinear C]

/-- The candidate inverse `G (c ⊙ₗ x) ⟶ c ⊙ₗ G x` of the structure map `c ⊙ₗ G x ⟶ G (c ⊙ₗ x)`
of a lax module functor at an object `c` with a right dual `cᘁ`: the coevaluation
`𝟙_ C ⟶ c ⊗ cᘁ` acting on `G (c ⊙ₗ x)`, then `c` acting on the structure map at `cᘁ` followed
by `G` of the evaluation `cᘁ ⊗ c ⟶ 𝟙_ C` acting on `x`. -/
noncomputable def laxLineatorInv (c : C) [HasRightDual c] (x : D) :
    G.obj (c ⊙ₗ x) ⟶ c ⊙ₗ G.obj x :=
  (λₗ (G.obj (c ⊙ₗ x))).inv ≫ η_ c cᘁ ⊵ₗ G.obj (c ⊙ₗ x) ≫ (αₗ c cᘁ (G.obj (c ⊙ₗ x))).hom ≫
    c ⊴ₗ (μₗ G cᘁ (c ⊙ₗ x) ≫ G.map ((αₗ cᘁ c x).inv ≫ ε_ c cᘁ ⊵ₗ x ≫ (λₗ x).hom))

theorem laxLineatorInv_comp_μₗ (c : C) [HasRightDual c] (x : D) :
    G.laxLineatorInv c x ≫ μₗ G c x = 𝟙 _ := by
  simp only [laxLineatorInv, actionHomRight_comp, Category.assoc]
  rw [μₗ_naturality_right, ← μₗ_associativity_assoc, μₗ_naturality_left_assoc,
    μₗ_unitality_inv_assoc]
  simp only [← Functor.map_comp]
  rw [actionZigzag, Functor.map_id]

theorem μₗ_comp_μₗ_comp_map_evaluation (c : C) [HasRightDual c] (x : D) :
    cᘁ ⊴ₗ μₗ G c x ≫ μₗ G cᘁ (c ⊙ₗ x) ≫
        G.map ((αₗ cᘁ c x).inv ≫ ε_ c cᘁ ⊵ₗ x ≫ (λₗ x).hom) =
      (αₗ cᘁ c (G.obj x)).inv ≫ ε_ c cᘁ ⊵ₗ G.obj x ≫ (λₗ (G.obj x)).hom := by
  rw [Functor.map_comp, μₗ_associativity_inv_assoc, Functor.map_comp,
    ← μₗ_naturality_left_assoc, ← μₗ_unitality]

theorem μₗ_comp_laxLineatorInv (c : C) [HasRightDual c] (x : D) :
    μₗ G c x ≫ G.laxLineatorInv c x = 𝟙 _ := by
  simp only [laxLineatorInv]
  rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, tensor_actionHomRight_assoc,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp, μₗ_comp_μₗ_comp_map_evaluation, actionZigzag]

variable (C) in
/-- Over a monoidal category in which every object has a right dual, a lax module functor is a
module functor: its structure maps are invertible, with inverses `laxLineatorInv`. -/
@[instance_reducible]
noncomputable def leftLinearOfRightRigid [RightRigidCategory C] : G.LeftLinear C where
  toLaxLeftLinear := ‹G.LaxLeftLinear C›
  δₗ c x := G.laxLineatorInv c x
  δₗ_naturality_left f x := comp_eq_of_inverse (G.laxLineatorInv_comp_μₗ _ x)
    (G.μₗ_comp_laxLineatorInv _ x) (μₗ_naturality_left G f x)
  δₗ_naturality_right c _ _ f := comp_eq_of_inverse (G.laxLineatorInv_comp_μₗ c _)
    (G.μₗ_comp_laxLineatorInv c _) (μₗ_naturality_right G c f)
  δₗ_associativity c c' x := by
    refine (comp_eq_of_inverse (G.laxLineatorInv_comp_μₗ (c ⊗ c') x) ?_
      (μₗ_associativity G c c' x).symm).symm
    simp only [Category.assoc]
    rw [reassoc_of% (G.μₗ_comp_laxLineatorInv c (c' ⊙ₗ x)), ← actionHomRight_comp,
      μₗ_comp_laxLineatorInv, actionHomRight_id]
  δₗ_unitality_inv x := by
    rw [← μₗ_unitality_inv_assoc G x, μₗ_comp_laxLineatorInv, Category.comp_id]
  μₗ_comp_δₗ c x := G.μₗ_comp_laxLineatorInv c x
  δₗ_comp_μₗ c x := G.laxLineatorInv_comp_μₗ c x

end Lax

end Functor

namespace MonoidalCategory.MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalLeftAction C D]

theorem actionZigzagLeftDual (d c : C) [ExactPairing d c] (y : D) :
    c ⊴ₗ ((λₗ y).inv ≫ η_ d c ⊵ₗ y ≫ (αₗ d c y).hom) ≫
      (αₗ c d (c ⊙ₗ y)).inv ≫ ε_ d c ⊵ₗ (c ⊙ₗ y) ≫ (λₗ (c ⊙ₗ y)).hom = 𝟙 _ := by
  have h := congrArg (fun f => f ⊵ₗ y) (ExactPairing.coevaluation_evaluation d c)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
    rightUnitor_actionHom, Category.assoc] at h
  have hA : c ⊴ₗ (αₗ d c y).hom ≫ (αₗ c d (c ⊙ₗ y)).inv =
      (αₗ c (d ⊗ c) y).inv ≫ (α_ c d c).inv ⊵ₗ y ≫ (αₗ (c ⊗ d) c y).hom := by
    rw [← cancel_mono (αₗ c d (c ⊙ₗ y)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← associator_actionHom]
    simp only [inv_hom_actionHomLeft_assoc, Iso.inv_hom_id_assoc]
  have hX : c ⊴ₗ η_ d c ⊵ₗ y ≫ (αₗ c (d ⊗ c) y).inv ≫ (α_ c d c).inv ⊵ₗ y ≫
      (αₗ (c ⊗ d) c y).hom ≫ ε_ d c ⊵ₗ (c ⊙ₗ y) = c ⊴ₗ (λₗ y).hom ≫ (λₗ (c ⊙ₗ y)).inv := by
    have h2 := (cancel_epi _).mp h
    rw [← cancel_mono (αₗ (𝟙_ C) c y).inv]
    simp only [Category.assoc] at h2 ⊢
    rw [h2]
    congr 1
    rw [← cancel_epi ((λ_ c).hom ⊵ₗ y), hom_inv_actionHomLeft, leftUnitor_actionHom]
    simp
  simp only [actionHomRight_comp, Category.assoc]
  rw [reassoc_of% hA, reassoc_of% hX]
  simp

end MonoidalCategory.MonoidalLeftAction

namespace Functor

section Oplax

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalLeftAction C D] {D' : Type u₃} [Category.{v₃} D'] [MonoidalLeftAction C D']
  (F : D ⥤ D') [F.OplaxLeftLinear C]

/-- The candidate inverse `c ⊙ₗ F x ⟶ F (c ⊙ₗ x)` of the structure map `F (c ⊙ₗ x) ⟶ c ⊙ₗ F x`
of an oplax module functor at an object `c` with a left dual `ᘁc`: `c` acting on `F` of the
coevaluation `𝟙_ C ⟶ ᘁc ⊗ c` followed by the structure map at `ᘁc`, then the evaluation
`c ⊗ ᘁc ⟶ 𝟙_ C` acting on `F (c ⊙ₗ x)`. -/
noncomputable def oplaxLineatorInv (c : C) [HasLeftDual c] (x : D) :
    c ⊙ₗ F.obj x ⟶ F.obj (c ⊙ₗ x) :=
  c ⊴ₗ (F.map ((λₗ x).inv ≫ η_ (ᘁc : C) c ⊵ₗ x ≫ (αₗ (ᘁc : C) c x).hom) ≫
      δₗ F (ᘁc : C) (c ⊙ₗ x)) ≫
    (αₗ c (ᘁc : C) (F.obj (c ⊙ₗ x))).inv ≫ ε_ (ᘁc : C) c ⊵ₗ F.obj (c ⊙ₗ x) ≫
      (λₗ (F.obj (c ⊙ₗ x))).hom

theorem map_coevaluation_comp_δₗ_comp_δₗ (d c : C) [ExactPairing d c] (x : D) :
    F.map ((λₗ x).inv ≫ η_ d c ⊵ₗ x ≫ (αₗ d c x).hom) ≫ δₗ F d (c ⊙ₗ x) ≫ d ⊴ₗ δₗ F c x =
      (λₗ (F.obj x)).inv ≫ η_ d c ⊵ₗ F.obj x ≫ (αₗ d c (F.obj x)).hom := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← δₗ_associativity, δₗ_naturality_left_assoc, ← δₗ_unitality_inv_assoc]

theorem δₗ_comp_oplaxLineatorInv (c : C) [HasLeftDual c] (x : D) :
    δₗ F c x ≫ F.oplaxLineatorInv c x = 𝟙 _ := by
  simp only [oplaxLineatorInv, actionHomRight_comp, Category.assoc]
  rw [← δₗ_naturality_right_assoc, δₗ_associativity_inv_assoc, ← δₗ_naturality_left_assoc,
    δₗ_unitality_hom]
  simp only [← Functor.map_comp]
  rw [actionZigzagLeftDual, Functor.map_id]

theorem oplaxLineatorInv_comp_δₗ (c : C) [HasLeftDual c] (x : D) :
    F.oplaxLineatorInv c x ≫ δₗ F c x = 𝟙 _ := by
  simp only [oplaxLineatorInv, Category.assoc]
  rw [actionUnitIso_hom_naturality, ← action_exchange_assoc, tensor_actionHomRight_assoc,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, Category.assoc,
    map_coevaluation_comp_δₗ_comp_δₗ, actionZigzagLeftDual]

variable (C) in
/-- Over a monoidal category in which every object has a left dual, an oplax module functor is
a module functor: its structure maps are invertible, with inverses `oplaxLineatorInv`. -/
@[instance_reducible]
noncomputable def leftLinearOfLeftRigid [LeftRigidCategory C] : F.LeftLinear C where
  μₗ c x := F.oplaxLineatorInv c x
  μₗ_naturality_left f x := comp_eq_of_inverse (F.oplaxLineatorInv_comp_δₗ _ x)
    (F.δₗ_comp_oplaxLineatorInv _ x) (δₗ_naturality_left F f x)
  μₗ_naturality_right c _ _ f := comp_eq_of_inverse (F.oplaxLineatorInv_comp_δₗ c _)
    (F.δₗ_comp_oplaxLineatorInv c _) (δₗ_naturality_right F c f)
  μₗ_associativity c c' x := by
    refine (comp_eq_of_inverse (F.oplaxLineatorInv_comp_δₗ (c ⊗ c') x) ?_
      (δₗ_associativity F c c' x).symm).symm
    simp only [Category.assoc]
    rw [← actionHomRight_comp_assoc, δₗ_comp_oplaxLineatorInv, actionHomRight_id,
      Category.id_comp, δₗ_comp_oplaxLineatorInv]
  μₗ_unitality x := by
    have h := @oplaxLineatorInv_comp_δₗ C _ _ D _ _ D' _ _ F _ (𝟙_ C)
      (LeftRigidCategory.leftDual _) x
    rw [← δₗ_unitality_hom F x, ← Category.assoc, h, Category.id_comp]
  toOplaxLeftLinear := ‹F.OplaxLeftLinear C›
  μₗ_comp_δₗ c x := F.oplaxLineatorInv_comp_δₗ c x
  δₗ_comp_μₗ c x := F.δₗ_comp_oplaxLineatorInv c x

end Oplax

end Functor

namespace Adjunction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G)

section RightAdjoint

variable [F.OplaxLeftLinear C]

/-- The module functor structure on a right adjoint of a module functor. Let `C` be a monoidal
category in which every object `c` has a right dual `cᘁ` (an exact pairing with evaluation
`cᘁ ⊗ c ⟶ 𝟙_ C`; the source calls `cᘁ` the left dual of `c`), acting on the left on the
categories `M` and `N`, and let `F ⊣ G` be an adjunction between `M` and `N` whose left adjoint
`F` is a `C`-module functor, with structure maps `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` (they need not be
invertible here). Then `G` is a `C`-module functor with invertible structure maps: the map
`c ⊙ₗ G n ⟶ G (c ⊙ₗ n)` is `rightAdjointLeftLinear.mate`, and its inverse
`G (c ⊙ₗ n) ⟶ c ⊙ₗ G n` is built from the coevaluation of `c`, the map
`rightAdjointLeftLinear.mate` at the dual `cᘁ`, and the evaluation.
This inverse is the isomorphism that corresponds, by the Yoneda lemma, to the chain of bijections
`Hom(m, G (c ⊙ₗ n)) ≃ Hom(F m, c ⊙ₗ n) ≃ Hom(cᘁ ⊙ₗ F m, n) ≃ Hom(F (cᘁ ⊙ₗ m), n)
≃ Hom(cᘁ ⊙ₗ m, G n) ≃ Hom(m, c ⊙ₗ G n)` (`rightAdjointLeftLinear_δₗ_eq_chain`).

See more: egno-tensor-categories p.172
See more: egno-tensor-categories p.172 -/
@[instance_reducible]
noncomputable def rightAdjointLeftLinear [RightRigidCategory C] : G.LeftLinear C :=
  letI : G.LaxLeftLinear C :=
    { μₗ := rightAdjointLeftLinear.mate adj
      μₗ_naturality_left := rightAdjointLeftLinear.mate_naturality_left adj
      μₗ_naturality_right := rightAdjointLeftLinear.mate_naturality_right adj
      μₗ_associativity := rightAdjointLeftLinear.mate_associativity adj
      μₗ_unitality := rightAdjointLeftLinear.mate_unitality adj }
  Functor.leftLinearOfRightRigid C G

theorem rightAdjointLeftLinear_δₗ_eq_chain [RightRigidCategory C]
    (c : C) (n : N) {m : M} (f : m ⟶ G.obj (c ⊙ₗ n)) :
    f ≫ (adj.rightAdjointLeftLinear (C := C)).δₗ c n =
      (λₗ m).inv ≫ η_ c cᘁ ⊵ₗ m ≫ (αₗ c cᘁ m).hom ≫
        c ⊴ₗ adj.homEquiv _ _ (δₗ F cᘁ m ≫ cᘁ ⊴ₗ (F.map f ≫ adj.counit.app (c ⊙ₗ n)) ≫
          (αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom) := by
  have key : cᘁ ⊴ₗ f ≫ rightAdjointLeftLinear.mate adj cᘁ (c ⊙ₗ n) ≫
        G.map ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom) =
      adj.homEquiv _ _ (δₗ F cᘁ m ≫ cᘁ ⊴ₗ (F.map f ≫ adj.counit.app (c ⊙ₗ n)) ≫
        (αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom) := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, homEquiv_naturality_left_symm, homEquiv_naturality_right_symm,
      rightAdjointLeftLinear.mate, Equiv.symm_apply_apply]
    simp only [Category.assoc, δₗ_naturality_right_assoc, actionHomRight_comp]
  change f ≫ (λₗ (G.obj (c ⊙ₗ n))).inv ≫ η_ c cᘁ ⊵ₗ G.obj (c ⊙ₗ n) ≫
    (αₗ c cᘁ (G.obj (c ⊙ₗ n))).hom ≫ c ⊴ₗ (rightAdjointLeftLinear.mate adj cᘁ (c ⊙ₗ n) ≫
      G.map ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom)) = _
  rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, tensor_actionHomRight_assoc,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp, key]

end RightAdjoint

section LeftAdjoint

variable [G.LaxLeftLinear C]

namespace leftAdjointLeftLinear

/-- The structure map `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` of a left adjoint `F` of a module functor `G`:
the morphism corresponding under the adjunction to
`c ⊙ₗ m ⟶ c ⊙ₗ G (F m) ⟶ G (c ⊙ₗ F m)`, the unit followed by the structure map of `G`. -/
noncomputable def mate (c : C) (m : M) : F.obj (c ⊙ₗ m) ⟶ c ⊙ₗ F.obj m :=
  (adj.homEquiv _ _).symm (c ⊴ₗ adj.unit.app m ≫ μₗ G c (F.obj m))

theorem mate_naturality_left {c c' : C} (f : c ⟶ c') (m : M) :
    F.map (f ⊵ₗ m) ≫ mate adj c' m = mate adj c m ≫ f ⊵ₗ F.obj m :=
  (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_left, homEquiv_naturality_right]
    simp only [mate, Equiv.apply_symm_apply, Category.assoc, ← μₗ_naturality_left]
    exact (action_exchange_assoc f (adj.unit.app m) _).symm)

theorem mate_naturality_right (c : C) {m m' : M} (g : m ⟶ m') :
    F.map (c ⊴ₗ g) ≫ mate adj c m' = mate adj c m ≫ c ⊴ₗ F.map g :=
  (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_left, homEquiv_naturality_right]
    simp only [mate, Equiv.apply_symm_apply, Category.assoc, ← μₗ_naturality_right]
    simp only [← actionHomRight_comp_assoc, unit_naturality])

theorem mate_associativity (c c' : C) (m : M) :
    mate adj (c ⊗ c') m ≫ (αₗ c c' (F.obj m)).hom =
      F.map (αₗ c c' m).hom ≫ mate adj c (c' ⊙ₗ m) ≫ c ⊴ₗ mate adj c' m :=
  (adj.homEquiv _ _).injective (by
    have key : adj.unit.app (c' ⊙ₗ m) ≫ G.map (mate adj c' m) =
        c' ⊴ₗ adj.unit.app m ≫ μₗ G c' (F.obj m) :=
      (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    rw [homEquiv_naturality_right, homEquiv_naturality_left, homEquiv_naturality_right]
    simp only [mate, Equiv.apply_symm_apply, Category.assoc, μₗ_associativity]
    rw [← μₗ_naturality_right, ← actionHomRight_comp_assoc, ← mate, key,
      tensor_actionHomRight_assoc]
    dsimp only [Functor.comp_obj]
    rw [Iso.inv_hom_id_assoc, actionHomRight_comp_assoc])

theorem mate_unitality_inv (m : M) :
    (λₗ (F.obj m)).inv = F.map (λₗ m).inv ≫ mate adj (𝟙_ C) m :=
  (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_left, mate, Equiv.apply_symm_apply, homEquiv_unit,
      actionUnitIso_inv_naturality_assoc]
    dsimp only [Functor.comp_obj]
    rw [μₗ_unitality_inv])

end leftAdjointLeftLinear

/-- The module functor structure on a left adjoint of a module functor. Let `C` be a monoidal
category in which every object `c` has a left dual `ᘁc` (an exact pairing with evaluation
`c ⊗ ᘁc ⟶ 𝟙_ C`), acting on the left on the categories `M` and `N`, and let `F ⊣ G` be an
adjunction between `M` and `N` whose right adjoint `G` is a `C`-module functor, with structure
maps `c ⊙ₗ G n ⟶ G (c ⊙ₗ n)` (they need not be invertible here). Then `F` is a `C`-module
functor with invertible structure maps: the map `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` is
`leftAdjointLeftLinear.mate`, and its inverse `c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` is built from the
coevaluation of `c`, the map `leftAdjointLeftLinear.mate` at the dual `ᘁc`, and the evaluation.

See more: egno-tensor-categories p.172
See more: egno-tensor-categories p.172 -/
@[instance_reducible]
noncomputable def leftAdjointLeftLinear [LeftRigidCategory C] : F.LeftLinear C :=
  letI : F.OplaxLeftLinear C :=
    { δₗ := leftAdjointLeftLinear.mate adj
      δₗ_naturality_left := leftAdjointLeftLinear.mate_naturality_left adj
      δₗ_naturality_right := leftAdjointLeftLinear.mate_naturality_right adj
      δₗ_associativity := leftAdjointLeftLinear.mate_associativity adj
      δₗ_unitality_inv := leftAdjointLeftLinear.mate_unitality_inv adj }
  Functor.leftLinearOfLeftRigid C F

end LeftAdjoint

end Adjunction

end CategoryTheory
