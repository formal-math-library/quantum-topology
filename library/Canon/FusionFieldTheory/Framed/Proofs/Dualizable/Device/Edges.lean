import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.AdjointCells
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Edges

/-!
# Classes of 1-morphisms of a symmetric monoidal 3-fold Segal space

Every point of a level over `⟨m⟩` has classes of 1-morphisms of the underlying space, one for each
morphism `⟨m⟩ ⟶ ⟨1⟩` and each edge of the level. A set of classes is closed when it contains the
identities at the ends of its members and the classes over `⟨0⟩` and is stable under composition
and tensor products. Then all classes of a point are in the set as soon as those of its
components are.

## Main definitions and results

* `FusionFieldTheory.Dualizable.edgeClass`: the class of 1-morphisms of a point along an edge.
* `FusionFieldTheory.Dualizable.IsClosedEdges`: closed sets of classes.
* `FusionFieldTheory.Dualizable.IsClosedEdges.mem_of_segalMorphism`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace FusionFieldTheory.Dualizable

/-- The index of the 1-morphisms. -/
abbrev edgeIndex : Fin 3 → SimplexCategory :=
  (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The classes of objects of the underlying space up to paths. -/
abbrev ObjClasses : Type :=
  SSet.π₀ ((A.obj (1 : ℕ)).obj (op (zeroIndex 3)))

/-- The classes of 1-morphisms of the underlying space up to paths. -/
abbrev EdgeClasses : Type :=
  SSet.π₀ ((A.obj (1 : ℕ)).obj (op edgeIndex))

variable {A}

/-- The class of an identity 1-morphism. -/
def idClass (c : ObjClasses A) : EdgeClasses A :=
  SSet.mapπ₀ ((A.obj (1 : ℕ)).map (toZero edgeIndex).op) c

/-- An end of the edge, as a vertex of its index. -/
abbrev endVertex (i : Fin 2) : zeroIndex 3 ⟶ edgeIndex := fun j => match j with
  | ⟨0, _⟩ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  | ⟨1, _⟩ => 𝟙 _
  | ⟨2, _⟩ => 𝟙 _

/-- The class of an end of a 1-morphism. -/
def endClass (i : Fin 2) (c : EdgeClasses A) : ObjClasses A :=
  SSet.mapπ₀ ((A.obj (1 : ℕ)).map (endVertex i).op) c

/-- Both ends of an identity are its object. -/
theorem endClass_idClass (i : Fin 2) (c : ObjClasses A) : endClass i (idClass c) = c := by
  obtain ⟨x, rfl⟩ := c.mk_surjective
  rw [idClass, endClass, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, hom_zeroIndex_ext (endVertex i ≫ toZero edgeIndex) (𝟙 _), op_id,
    (A.obj (1 : ℕ)).map_id]
  rfl

/-- The class of the 1-morphism of a point along an edge of its level and a morphism to `⟨1⟩`. -/
def edgeClass {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K : Fin 3 → SimplexCategory}
    (v : edgeIndex ⟶ K) (z : ((A.obj m).obj (op K)) _⦋0⦌) : EdgeClasses A :=
  SSet.π₀.mk (((A.map g).app (op edgeIndex)).app (op ⦋0⦌)
    (((A.obj m).map v.op).app (op ⦋0⦌) z))

/-- The classes of 1-morphisms of a point depend on its path component only. -/
theorem edgeClass_congr {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K : Fin 3 → SimplexCategory}
    (v : edgeIndex ⟶ K) {z w : ((A.obj m).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk w) : edgeClass g v z = edgeClass g v w :=
  π₀_mk_app_eq ((A.map g).app _) (π₀_mk_app_eq ((A.obj m).map v.op) h)

/-- The classes of 1-morphisms of a restriction are classes of 1-morphisms of the point. -/
theorem edgeClass_map {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K K' : Fin 3 → SimplexCategory}
    (v : edgeIndex ⟶ K') (f : K' ⟶ K) (z : ((A.obj m).obj (op K)) _⦋0⦌) :
    edgeClass g v (((A.obj m).map f.op).app (op ⦋0⦌) z) = edgeClass g (v ≫ f) z := by
  simp only [edgeClass, op_comp, Functor.map_comp, NatTrans.comp_app_apply]

/-- The classes of 1-morphisms of an image are classes of 1-morphisms of the point. -/
theorem edgeClass_gammaMap {m m' : SegalGamma} (h : m ⟶ m') (g : m' ⟶ (1 : ℕ))
    {K : Fin 3 → SimplexCategory} (v : edgeIndex ⟶ K) (z : ((A.obj m).obj (op K)) _⦋0⦌) :
    edgeClass g v (((A.map h).app (op K)).app (op ⦋0⦌) z) = edgeClass (h ≫ g) v z := by
  rw [edgeClass, edgeClass, Functor.map_comp]
  exact congrArg (fun x => SSet.π₀.mk (((A.map g).app (op edgeIndex)).app (op ⦋0⦌) x))
    (congrArg (fun t => t.app (op ⦋0⦌) z) ((A.map h).naturality v.op)).symm

/-- A class along an edge that factors through a vertex is that of an identity. -/
theorem edgeClass_toZero {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K : Fin 3 → SimplexCategory}
    (u : zeroIndex 3 ⟶ K) (z : ((A.obj m).obj (op K)) _⦋0⦌) :
    edgeClass g (toZero edgeIndex ≫ u) z = idClass (SSet.π₀.mk
      (((A.map g).app (op (zeroIndex 3))).app (op ⦋0⦌)
        (((A.obj m).map u.op).app (op ⦋0⦌) z))) := by
  rw [← edgeClass_map, idClass, SSet.mapπ₀_mk, edgeClass]
  exact congrArg SSet.π₀.mk
    (congrArg (fun t => t.app (op ⦋0⦌) (((A.obj m).map u.op).app (op ⦋0⦌) z))
      ((A.map g).naturality (toZero edgeIndex).op))

/-- A set of classes of 1-morphisms that contains the identities at the ends of its members and
the classes over `⟨0⟩` and is stable under composition and tensor products. -/
structure IsClosedEdges (F : Set (EdgeClasses A)) : Prop where
  /-- The identities at the ends of members are members. -/
  ident : ∀ c ∈ F, ∀ i, idClass (endClass i c) ∈ F
  /-- The long side of a triangle with short sides in the set is in the set. -/
  comp : ∀ s : levelPoint ((A.obj (1 : ℕ)).cells 1) 2,
    SSet.π₀.mk (edgeOf _ s 0 1) ∈ F → SSet.π₀.mk (edgeOf _ s 1 2) ∈ F →
      SSet.π₀.mk (edgeOf _ s 0 2) ∈ F
  /-- The 1-morphisms over `⟨0⟩` go to members. -/
  unit : ∀ t : levelPoint ((A.obj (0 : ℕ)).cells 1) 1,
    SSet.π₀.mk (mapPoint (cellsMap 1 (A.map (SegalGamma.unitHom (1 : ℕ)))) t) ∈ F
  /-- A 1-morphism over `⟨2⟩` with both components in the set folds to a member. -/
  fold : ∀ t : levelPoint ((A.obj (2 : ℕ)).cells 1) 1,
    SSet.π₀.mk (mapPoint (cellsMap 1 (A.map (SegalGamma.segalMorphism 2 0))) t) ∈ F →
    SSet.π₀.mk (mapPoint (cellsMap 1 (A.map (SegalGamma.segalMorphism 2 1))) t) ∈ F →
      SSet.π₀.mk (mapPoint (cellsMap 1 (A.map gammaFold)) t) ∈ F

/-- When the classes of the components of a point are in a closed set, so are all its classes. -/
theorem IsClosedEdges.mem_of_segalMorphism {F : Set (EdgeClasses A)} (hF : IsClosedEdges F)
    {m : ℕ} {K : Fin 3 → SimplexCategory} (v : edgeIndex ⟶ K)
    (z : ((A.obj m).obj (op K)) _⦋0⦌)
    (hz : ∀ β, edgeClass (SegalGamma.segalMorphism m β) v z ∈ F)
    (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : edgeClass g v z ∈ F := by
  let t : levelPoint ((A.obj (m : ℕ)).cells 1) 1 := ((A.obj (m : ℕ)).map v.op).app (op ⦋0⦌) z
  have image : ∀ {p : ℕ} (h : @Quiver.Hom SegalGamma _ m p)
      (f : @Quiver.Hom SegalGamma _ p (1 : ℕ)),
      SSet.π₀.mk (mapPoint (cellsMap 1 (A.map f)) (mapPoint (cellsMap 1 (A.map h)) t)) =
        edgeClass (h ≫ f) v z := fun h f => by
    rw [edgeClass, Functor.map_comp]
    rfl
  have key : ∀ s : Finset (Fin m),
      edgeClass (SegalGamma.ofFun fun i => if i ∈ s then 1 else 0) v z ∈ F := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [show SegalGamma.ofFun (m' := 1) (fun i : Fin m => if i ∈ (∅ : Finset (Fin m)) then 1
            else 0) = gammaToZero m ≫ SegalGamma.unitHom (1 : ℕ) from
          SegalGamma.hom_ext fun j => Fin.cases rfl (fun i => by simp; rfl) j, ← image]
      exact hF.unit _
    | @insert β s hβ ih =>
      let σ : GammaSplit (SegalGamma.segalMorphism m β)
          (SegalGamma.ofFun fun i => if i ∈ s then 1 else 0)
          (SegalGamma.ofFun fun i => if i ∈ insert β s then 1 else 0) :=
        GammaSplit.ofValues fun j => by
          refine Fin.cases (Or.inl ⟨(SegalGamma.segalMorphism m β).hom.map_point, rfl⟩)
            (fun i => ?_) j
          by_cases hi : i = β
          · subst hi
            exact Or.inr ⟨if_neg hβ, (if_pos (Finset.mem_insert_self i s)).trans
              (if_pos rfl).symm⟩
          · exact Or.inl ⟨if_neg fun h => hi (Fin.succ_injective _ (Fin.ext h)),
              if_congr (by simp [hi]) rfl rfl⟩
      rw [← σ.fold_eq, ← image]
      exact hF.fold _ (by rw [image, σ.fst_eq]; exact hz β) (by rw [image, σ.snd_eq]; exact ih)
  have hg : g = SegalGamma.ofFun (fun i => if i ∈ Finset.univ.filter
      (fun i : Fin m => g.hom.toFun i.succ = 1) then 1 else 0) :=
    SegalGamma.hom_ext fun j => Fin.cases g.hom.map_point (fun i => by
      have e : ∀ x : Fin 2, x = if x = 1 then 1 else 0 := by decide
      exact (e _).trans (if_congr (by simp) rfl rfl)) j
  rw [hg]
  exact key _

end FusionFieldTheory.Dualizable
